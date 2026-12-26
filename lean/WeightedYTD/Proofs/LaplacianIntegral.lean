/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
module

public import WeightedYTD.Inputs.Slopes
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic

/-!
# The integral of the Laplacian of a function on a compact Kähler manifold is zero

The Laplacian is twice the trace of `i ∂∂bar f`, so its integral is the derivative of the volume of the
class of `β + t i ∂∂bar f`, which does not change. The parts on the Christoffel symbols and on the
Hessian are copies of proofs in `PaperLib.Geometry.ComplexGeometricAnalysis` (`KahlerCharts`,
`KahlerLaplacian`).
-/

@[expose] public section

noncomputable section

section Hessian

open Bundle FiberBundle Filter Matrix MeasureTheory Module Set Topology VectorField
open scoped ContDiff ComplexConjugate ComplexOrder Manifold Matrix RealInnerProductSpace
open scoped TauCeti.ComplexManifold

namespace TauCeti

open TauCeti.Manifold CovariantDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Equipping `M` with a `RiemannianBundle` whose inner product is `σ(u, J_M v)` makes the
canonical complex structure `ofComplexManifold E M` a Kähler structure (`∇ J_M = 0`). -/
private theorem isKahlerStructure_of_inner_eq
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hH : J.IsRiemannianHermitian := by
    intro x u v
    rw [hg, hg, SmoothTwoForm.invariant_iff.mp hσ.invariant x u (J x v)]
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero]
  refine ⟨hH, ?_, SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold⟩
  have hfund : J.fundamentalTwoForm = σ := by
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [hH.fundamentalTwoForm_eval₂_eq, hg]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u v
  rw [hfund]
  exact hσ.isClosed

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The tangent trivialization inverse at `x₀` applied to `(y, w)` equals `tangentCoordChange`. -/
private theorem trivializationAt_symm_eq_tangentCoordChange (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (w : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y w =
      tangentCoordChange 𝓘(ℝ, E) x₀ y y w := by
  have hbase : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_apply (R := ℝ) hbase,
    TangentBundle.symmL_trivializationAt_eq_core (by simpa using hy),
    tangentBundleCore_coordChange]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- On a complex manifold, the tangent trivialization inverse `e.symm y` intertwines `I • ·` with
`ofComplexManifold E M y`. -/
private theorem trivializationAt_symm_smul_I (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • v) =
      SmoothAlmostComplexStructure.ofComplexManifold E M y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v) := by
  have hy_inter : y ∈ (chartAt E x₀).source ∩ (chartAt E y).source :=
    ⟨by simpa using hy, mem_chart_source E y⟩
  have hsmul : tangentCoordChange 𝓘(ℝ, E) x₀ y y (Complex.I • v) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y v := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      𝓘(ℂ, E).tangentCoordChange_smul ℝ hy_inter Complex.I v
  rw [trivializationAt_symm_eq_tangentCoordChange x₀ hy (Complex.I • v),
    trivializationAt_symm_eq_tangentCoordChange x₀ hy v, hsmul]
  exact (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y _).symm

omit [T2Space M] in
private lemma christoffelMap_smul_I_left
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (bℝ : Basis ι ℝ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap bℝ ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
      (s := e.baseSet))
    Γ y (Complex.I • v) u = Complex.I • Γ y v u := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hJ := isKahlerStructure_of_inner_eq hσ hg
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hsymm_eq : (fun z ↦ J z (e.symm z v)) =ᶠ[𝓝 y] fun z ↦ e.symm z (Complex.I • v) := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with z hz
    exact (trivializationAt_symm_smul_I x₀ hz v).symm
  have hV_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) z (e.symm z v)) y :=
    ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) v).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hcovJ : cov (fun z ↦ J z (e.symm z v)) y (e.symm y u) =
      J y (cov (fun z ↦ e.symm z v) y (e.symm y u)) := by
    have h0 := hJ.leviCivita_hom_eq_zero y (e.symm y u) (e.symm y v)
    rw [cov.hom_apply cov (J.toEndomorphism.contMDiff.mdifferentiableAt (x := y) (by simp))
      hV_mdiff (e.symm y u)] at h0
    exact sub_eq_zero.mp h0
  have hVI_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) z (e.symm z (Complex.I • v))) y :=
    ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) (Complex.I • v)).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hJV_mdiff := hVI_mdiff.congr_of_eventuallyEq
    (hsymm_eq.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz)
  have hcongr := congrArg (fun L ↦ L (e.symm y u))
    (hcov.congr_of_eventuallyEq hJV_mdiff hVI_mdiff (e.open_baseSet.mem_nhds hbase) hsymm_eq)
  rw [hcongr,
    covariantDerivative_symm_apply_symm bℝ hcov hbase,
    covariantDerivative_symm_apply_symm bℝ hcov hbase,
    ← trivializationAt_symm_smul_I x₀ hy] at hcovJ
  have h1 := congrArg (fun w : TangentSpace 𝓘(ℝ, E) y ↦ (e ⟨y, w⟩).2) hcovJ
  simpa only [e, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hbase] using h1

omit [T2Space M] in
/-- **Kähler Christoffel `ℂ`-bilinearity**: in any holomorphic chart, the Christoffel map
`Γ y : E →L[ℝ] E →L[ℝ] E` of the Levi-Civita connection commutes with `Complex.I • ·` in both
arguments. -/
private theorem christoffelMap_smul_I
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (bℝ : Basis ι ℝ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap bℝ ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
      (s := e.baseSet))
    Γ y (Complex.I • v) u = Complex.I • Γ y v u ∧
      Γ y v (Complex.I • u) = Complex.I • Γ y v u := by
  refine ⟨christoffelMap_smul_I_left hσ hg bℝ x₀ hy v u, ?_⟩
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have htf : (leviCivitaConnection 𝓘(ℝ, E) M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
  rw [christoffelMap_comm htf bℝ x₀ hy v (Complex.I • u),
    christoffelMap_smul_I_left hσ hg bℝ x₀ hy u v,
    christoffelMap_comm htf bℝ x₀ hy u v]

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Directional derivative of `F : M → V` in direction `e.symm y u` equals the Euclidean Fréchet
derivative of `F ∘ (extChartAt x₀).symm` at `extChartAt x₀ y` in direction `u`. -/
private theorem mvfderiv_symm_eq_fderiv_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) {F : M → V}
    (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F y) (u : E) :
    mvfderiv 𝓘(ℝ, E) F y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u) =
      fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y) u := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : extChartAt 𝓘(ℝ, E) x₀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₀ y) :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hcomp_diff : DifferentiableAt ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀ y) := by
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (extChartAt 𝓘(ℝ, E) x₀ y) :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) x₀).contMDiffAt hz_nhds).mdifferentiableAt
        one_ne_zero
    have hFy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F
        ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ y)) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact mdifferentiableAt_iff_differentiableAt.mp (hFy.comp _ hsymm)
  have hloc : F =ᶠ[𝓝 y] (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘ extChartAt 𝓘(ℝ, E) x₀ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with y' hy'
    dsimp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy']
  have hchart : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hy)
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F y =
      (fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y) :=
    (((hcomp_diff.hasFDerivAt.hasMFDerivAt).comp y hchart.hasMFDerivAt).congr_of_eventuallyEq
      hloc).mfderiv
  have hφ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (e.symm y u) = u := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hy),
      ← e.symmL_apply (R := ℝ) hbase]
    exact e.continuousLinearMapAt_symmL hbase u
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F y (e.symm y u) = _
  rw [hmf]
  change fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (e.symm y u)) = _
  rw [hφ]

omit [T2Space M] in
/-- **Kähler Hessian cancellation**: for any `C²` function `f` and any vector `u : E`,
`Hess f(u, u) + Hess f(I • u, I • u) = D²f_c(u, u) + D²f_c(I • u, I • u)`. -/
private lemma hessian_add_I_smul_eq_fderiv_add
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source)
    {f : M → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f y) (u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let fc := f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
    let z := extChartAt 𝓘(ℝ, E) x₀ y
    hessian 𝓘(ℝ, E) f y (e.symm y u) (e.symm y u) +
      hessian 𝓘(ℝ, E) f y (e.symm y (Complex.I • u)) (e.symm y (Complex.I • u)) =
      fderiv ℝ (fderiv ℝ fc) z u u +
        fderiv ℝ (fderiv ℝ fc) z (Complex.I • u) (Complex.I • u) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let bℝ := Module.finBasis ℝ E
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap bℝ hcov
  let fc := f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hfc : ContDiffAt ℝ 2 fc z := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x₀).symm z :=
      (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x₀).contMDiffAt hz_nhds
    have hfy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f ((extChartAt 𝓘(ℝ, E) x₀).symm z) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact contMDiffAt_iff_contDiffAt.mp (hfy.comp z hsymm)
  have hhess (w : E) :
      hessian 𝓘(ℝ, E) f y (e.symm y w) (e.symm y w) =
        fderiv ℝ (fderiv ℝ fc) z w w - fderiv ℝ fc z (Γ y w w) := by
    have hW : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y' ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) y' (e.symm y' w)) y :=
      ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) w).contMDiffAt
        (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
    rw [hessian_apply_eq_mvfderiv_sub y hf (fun y' ↦ e.symm y' w) (fun y' ↦ e.symm y' w) hW,
      covariantDerivative_symm_apply_symm bℝ hcov hbase]
    have hf_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f y := hf.mdifferentiableAt (by simp)
    have h1 : mvfderiv 𝓘(ℝ, E) f y (e.symm y (Γ y w w)) = fderiv ℝ fc z (Γ y w w) :=
      mvfderiv_symm_eq_fderiv_comp_symm x₀ hy hf_mdiff (Γ y w w)
    have hloc : (fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) =ᶠ[𝓝 y]
        fun y' ↦ fderiv ℝ fc (extChartAt 𝓘(ℝ, E) x₀ y') w := by
      have hcont_c : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀) y :=
        (continuousOn_extChartAt x₀).continuousAt ((isOpen_extChartAt_source x₀).mem_nhds hy)
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy,
        hcont_c.eventually (hfc.eventually (by simp : (2 : ℕ∞) ≠ ∞))] with y' hy' hfc'
      have hmdiff_y' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f y' := by
        have hcomp := (hfc'.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp y'
          (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hy')).hasMFDerivAt
        have heq_f : f =ᶠ[𝓝 y'] fc ∘ extChartAt 𝓘(ℝ, E) x₀ := by
          filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy'] with y'' hy''
          simp only [fc, Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hy'']
        exact (hcomp.congr_of_eventuallyEq heq_f).mdifferentiableAt
      exact mvfderiv_symm_eq_fderiv_comp_symm x₀ hy' hmdiff_y' w
    have hdf_c1 : DifferentiableAt ℝ (fun w' ↦ fderiv ℝ fc w' w) z :=
      (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp z
        ((hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    have hmdiff_df : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) y :=
      ((hdf_c1.hasFDerivAt.hasMFDerivAt.comp y
        (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hy)).hasMFDerivAt
        ).congr_of_eventuallyEq hloc).mdifferentiableAt
    have h2 : mvfderiv 𝓘(ℝ, E) (fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) y (e.symm y w) =
        fderiv ℝ (fderiv ℝ fc) z w w := by
      rw [mvfderiv_symm_eq_fderiv_comp_symm x₀ hy hmdiff_df w]
      have hloc2 : ((fun y' ↦ mvfderiv 𝓘(ℝ, E) f y' (e.symm y' w)) ∘
          (extChartAt 𝓘(ℝ, E) x₀).symm) =ᶠ[𝓝 z] fun w' ↦ fderiv ℝ fc w' w := by
        have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀).symm z :=
          (continuousOn_extChartAt_symm x₀).continuousAt hz_nhds
        filter_upwards [hz_nhds,
          hcont.eventually ((extChartAt 𝓘(ℝ, E) x₀).left_inv hy ▸ hloc)] with w' hw' hEq
        simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).right_inv hw'] at hEq ⊢
        exact hEq
      rw [hloc2.fderiv_eq]
      have h := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
        ((hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) h
    rw [h1, h2]
  dsimp only
  rw [hhess u, hhess (Complex.I • u)]
  have hΓ_neg : Γ y (Complex.I • u) (Complex.I • u) = -(Γ y u u) := by
    rw [(christoffelMap_smul_I hσ hg bℝ x₀ hy u (Complex.I • u)).1,
      (christoffelMap_smul_I hσ hg bℝ x₀ hy u u).2, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hΓ_neg, map_neg]
  ring

end TauCeti

end Hessian

open Module TauCeti Filter Topology Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

section Diag

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A real `2`-form on a complex vector space that is invariant under `I`. -/
private structure IsInvForm (B : V → V → ℝ) : Prop where
  add : ∀ u u' v, B (u + u') v = B u v + B u' v
  smul : ∀ (a : ℝ) u v, B ((a : ℂ) • u) v = a * B u v
  swap : ∀ u v, B v u = -B u v
  inv : ∀ u v, B (Complex.I • u) (Complex.I • v) = B u v

namespace IsInvForm

variable {B : V → V → ℝ}

/-- The Hermitian form of an invariant `2`-form. -/
private def herm (B : V → V → ℝ) (u v : V) : ℂ := (B u (Complex.I • v) : ℂ) + Complex.I * (B u v : ℂ)

private theorem neg_left (h : IsInvForm B) (u v : V) : B (-u) v = -B u v := by
  have := h.smul (-1) u v
  simpa using this

private theorem I_left (h : IsInvForm B) (u v : V) : B (Complex.I • u) v = -B u (Complex.I • v) := by
  rw [← h.inv, smul_smul, Complex.I_mul_I, neg_one_smul, h.neg_left]

private theorem herm_add (h : IsInvForm B) (u u' v : V) : herm B (u + u') v = herm B u v + herm B u' v := by
  simp only [herm, h.add, Complex.ofReal_add]; ring

private theorem herm_smul (h : IsInvForm B) (c : ℂ) (u v : V) :
    herm B (c • u) v = (starRingEnd ℂ) c * herm B u v := by
  have hc : c • u = (c.re : ℂ) • u + (c.im : ℂ) • (Complex.I • u) := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  have h1 : ∀ v, B (c • u) v = c.re * B u v - c.im * B u (Complex.I • v) := fun v => by
    rw [hc, h.add, h.smul, h.smul, h.I_left]; ring
  have h2 : B u (Complex.I • Complex.I • v) = -B u v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, h.swap (-v) u, h.neg_left, neg_neg, h.swap u v]
  apply Complex.ext
  · simp [herm, h1, h2]
  · simp [herm, h1, h2]; ring

private theorem herm_conj (h : IsInvForm B) (u v : V) : (starRingEnd ℂ) (herm B v u) = herm B u v := by
  have h1 : B v (Complex.I • u) = B u (Complex.I • v) := by
    rw [h.swap, h.I_left, neg_neg]
  simp [herm, h1, h.swap u v]

private theorem herm_add_right (h : IsInvForm B) (u v v' : V) :
    herm B u (v + v') = herm B u v + herm B u v' := by
  rw [← h.herm_conj, h.herm_add, map_add, h.herm_conj, h.herm_conj]

private theorem herm_smul_right (h : IsInvForm B) (c : ℂ) (u v : V) :
    herm B u (c • v) = c * herm B u v := by
  rw [← h.herm_conj, h.herm_smul, map_mul, h.herm_conj, Complex.conj_conj]

private theorem herm_self (h : IsInvForm B) (u : V) : herm B u u = (B u (Complex.I • u) : ℂ) := by
  have h0 : B u u = 0 := by linarith [h.swap u u]
  simp [herm, h0]

/-- The inner product of a positive invariant form. -/
@[instance_reducible] private def core (h : IsInvForm B) (hpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) :
    InnerProductSpace.Core ℂ V where
  inner u v := herm B u v
  conj_inner_symm u v := h.herm_conj u v
  re_inner_nonneg u := by
    rw [h.herm_self]
    by_cases hu : u = 0
    · subst hu
      have := h.smul 0 (0 : V) (Complex.I • (0 : V))
      simp at this
      simp [this]
    · simpa using (hpos u hu).le
  add_left u v w := h.herm_add u v w
  smul_left u v c := h.herm_smul c u v
  definite u hu := by
    by_contra hne
    have := hpos u hne
    rw [h.herm_self] at hu
    have h2 : B u (Complex.I • u) = 0 := by exact_mod_cast hu
    linarith

/-- Simultaneous diagonalization. -/
private theorem exists_diag [FiniteDimensional ℂ V] {n : ℕ} (hn : finrank ℂ V = n) (h : IsInvForm B)
    (hpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) {R : V → V → ℝ} (hR : IsInvForm R) :
    ∃ (e : Basis (Fin n) ℂ V) (μ : Fin n → ℝ),
      (∀ i j, B (e i) (e j) = 0) ∧ (∀ i j, B (e i) (Complex.I • e j) = if i = j then 1 else 0) ∧
      (∀ i j, R (e i) (e j) = 0) ∧ (∀ i j, R (e i) (Complex.I • e j) = if i = j then μ i else 0) := by
  let c := h.core hpos
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have hin : ∀ u v : V, inner ℂ u v = herm B u v := fun u v => rfl
  let b := stdOrthonormalBasis ℂ V
  let A : V →ₗ[ℂ] V :=
    { toFun := fun u => ∑ i, herm R (b i) u • b i
      map_add' := fun u v => by simp only [hR.herm_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [hR.herm_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hsum : ∀ (u : V) (s : Finset (Fin (finrank ℂ V))) (f : Fin (finrank ℂ V) → V),
      herm R u (∑ i ∈ s, f i) = ∑ i ∈ s, herm R u (f i) := fun u s f => by
    have h0 : herm R u 0 = 0 := by simpa using hR.herm_smul_right 0 u 0
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hR.herm_add_right, ih]
  have hA : ∀ u v, inner ℂ (A u) v = herm R u v := fun u v => by
    change inner ℂ (∑ i, herm R (b i) u • b i) v = _
    rw [sum_inner]
    conv_rhs => rw [← b.sum_repr v]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, hR.herm_conj, hR.herm_smul_right, b.repr_apply_apply, mul_comm]
  have hS : A.IsSymmetric := fun u v => by
    rw [hA, ← inner_conj_symm, hA, hR.herm_conj]
  let e := hS.eigenvectorBasis hn
  have hB : ∀ i j, herm B (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    rw [← hin]; exact orthonormal_iff_ite.1 e.orthonormal i j
  have hRe : ∀ i j, herm R (e i) (e j) = if i = j then (hS.eigenvalues hn i : ℂ) else 0 :=
    fun i j => by
      rw [← hA, hS.apply_eigenvectorBasis hn i, inner_smul_left, hin, hB]
      split_ifs <;> simp
  have key : ∀ {C : V → V → ℝ} {u v : V} {t : ℝ}, herm C u v = (t : ℂ) →
      C u (Complex.I • v) = t ∧ C u v = 0 := fun {C u v t} hh => by
    have h1 := congrArg Complex.re hh
    have h2 := congrArg Complex.im hh
    simp [herm] at h1 h2
    exact ⟨h1, h2⟩
  have hB' : ∀ i j, herm B (e i) (e j) = ((if i = j then 1 else 0 : ℝ) : ℂ) := fun i j => by
    rw [hB]; split_ifs <;> simp
  have hR' : ∀ i j, herm R (e i) (e j) = ((if i = j then hS.eigenvalues hn i else 0 : ℝ) : ℂ) :=
    fun i j => by rw [hRe]; split_ifs <;> simp
  refine ⟨e.toBasis, hS.eigenvalues hn, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa using (key (hB' i j)).2
  · simpa using (key (hB' i j)).1
  · simpa using (key (hR' i j)).2
  · simpa using (key (hR' i j)).1

end IsInvForm

end Diag

section Poly

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

omit [FiniteDimensional ℂ F] in
/-- The powers of a two-parameter affine family of forms are polynomials in the parameters. -/
private theorem exists_wedgePow_coeff (β θ κ : SmoothTwoForm 𝓘(ℝ, F) N) (m : ℕ) :
    ∃ C : ℕ → ℕ → SmoothForm 𝓘(ℝ, F) N ℝ (2 * m), ∀ s t : ℝ, (β + s • θ + t • κ).wedgePow m =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (s ^ j * t ^ k) • C j k := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => β.wedgePow 0, fun s t => ?_⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, one_smul]
    exact SmoothForm.wedgePow_zero_eq _ _
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    let W : SmoothForm 𝓘(ℝ, F) N ℝ (2 * m) → SmoothTwoForm 𝓘(ℝ, F) N →
        SmoothForm 𝓘(ℝ, F) N ℝ (2 * (m + 1)) := fun φ ψ => SmoothForm.wedge φ ψ
    let c : ℕ → ℕ → SmoothForm 𝓘(ℝ, F) N ℝ (2 * m) := fun j k => if j ≤ m ∧ k ≤ m then C j k else 0
    refine ⟨fun j k => W (c j k) β + (if j = 0 then 0 else W (c (j - 1) k) θ) +
      (if k = 0 then 0 else W (c j (k - 1)) κ), fun s t => ?_⟩
    have hW0 : ∀ ψ, W 0 ψ = 0 := fun ψ => by simp [W]
    have hc : ∀ j k, m < j ∨ m < k → c j k = 0 := fun j k h => by
      simp only [c]; rw [ite_eq_right]; omega
    have hsum : (β + s • θ + t • κ).wedgePow m =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (s ^ j * t ^ k) • c j k := by
      rw [hC]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hj hk
      simp only [c]; rw [ite_eq_left ⟨by omega, by omega⟩]
    have hWsum : ∀ ψ, W ((β + s • θ + t • κ).wedgePow m) ψ =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (s ^ j * t ^ k) • W (c j k) ψ := by
      intro ψ
      rw [hsum]
      simp only [W, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    have hstep : (β + s • θ + t • κ).wedgePow (m + 1) = W ((β + s • θ + t • κ).wedgePow m) β +
        s • W ((β + s • θ + t • κ).wedgePow m) θ + t • W ((β + s • θ + t • κ).wedgePow m) κ := by
      rw [SmoothForm.wedgePow_succ, map_add, map_add, map_smul, map_smul]
    rw [hstep]
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [hWsum, Finset.sum_range_succ _ (m + 1)]
        rw [Finset.sum_eq_zero (s := Finset.range (m + 1 + 1)) (f := fun k => (s ^ (m + 1) * t ^ k) •
          W (c (m + 1) k) β) fun k _ => by rw [hc _ _ (Or.inl (by omega)), hW0, smul_zero], add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ _ (m + 1), hc _ (m + 1) (Or.inr (by omega)), hW0, smul_zero, add_zero]
      · rw [hWsum, Finset.sum_range_succ' _ (m + 1)]
        simp only [ite_true, smul_zero, Finset.sum_const_zero, add_zero, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ _ (m + 1)]
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [hc _ (m + 1) (Or.inr (by omega)), hW0, smul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, pow_succ]; congr 1; ring
    · rw [hWsum, Finset.sum_range_succ _ (m + 1)]
      rw [Finset.sum_eq_zero (s := Finset.range (m + 1 + 1)) (f := fun k => (s ^ (m + 1) * t ^ k) •
        (if k = 0 then 0 else W (c (m + 1) (k - 1)) κ)) fun k _ => by
          rw [hc _ _ (Or.inl (by omega)), hW0, ite_self, smul_zero], add_zero]
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [ite_true, smul_zero, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, pow_succ]; congr 1; ring

private theorem hasDerivAt_poly (c : ℕ → ℝ) (m : ℕ) :
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k * c k)
      (if 1 ≤ m then c 1 else 0) 0 := by
  have h : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k * c k)
      (∑ k ∈ Finset.range (m + 1), ((k : ℝ) * (0 : ℝ) ^ (k - 1)) * c k) 0 :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k (0 : ℝ)).mul_const (c k)
  convert h using 1
  split_ifs with hm
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · simp
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · obtain rfl : m = 0 := by omega
    simp

/-- The mixed integral is a polynomial in the first class, and its value is the integral of the
derivative of the top power. -/
private theorem exists_intMixed_coeff [CompactSpace N] (hF : 0 < finrank ℂ F)
    (β θ κ : SmoothTwoForm 𝓘(ℝ, F) N) :
    ∃ C : ℕ → SmoothForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F),
      (∀ s : ℝ, intMixed (β + s • θ) κ = (finrank ℂ F : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (finrank ℂ F + 1), s ^ j *
          integralTopForm (complexManifoldOrientation F N) (C j).val) ∧
      ∀ x v, HasDerivAt (fun t : ℝ => ((β + t • κ).val x).wedgePow (finrank ℂ F) v)
        ((C 0).val x v) 0 := by
  obtain ⟨C, hC⟩ := exists_wedgePow_coeff β θ κ (finrank ℂ F)
  refine ⟨fun j => C j 1, fun s => ?_, fun x v => ?_⟩
  · have h1 : ∀ t : ℝ, (intPow (β + s • θ + t • κ) fun _ => 1) =
        ∑ k ∈ Finset.range (finrank ℂ F + 1), t ^ k * ∑ j ∈ Finset.range (finrank ℂ F + 1),
          s ^ j * integralTopForm (complexManifoldOrientation F N) (C j k).val := fun t => by
      simp only [intPow, one_smul]
      change integralTopForm _ ((β + s • θ + t • κ).wedgePow (finrank ℂ F)).val = _
      rw [hC, ← SmoothForm.integralTopFormₗ_apply]
      simp only [map_sum, map_smul, SmoothForm.integralTopFormₗ_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold intMixed
    congr 1
    simp only [h1]
    rw [(hasDerivAt_poly _ _).deriv, ite_eq_left (Nat.succ_le_of_lt hF)]
  · have h1 : ∀ t : ℝ, ((β + t • κ).val x).wedgePow (finrank ℂ F) v =
        ∑ k ∈ Finset.range (finrank ℂ F + 1), t ^ k * (C 0 k).val x v := fun t => by
      have h2 := hC 0 t
      rw [zero_smul, add_zero] at h2
      rw [← SmoothForm.wedgePow_apply, h2]
      let L : SmoothForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) →ₗ[ℝ] ℝ :=
        { toFun := fun φ => φ.val x v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      change L _ = ∑ k ∈ Finset.range (finrank ℂ F + 1), t ^ k * L (C 0 k)
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; simp at h
    simp only [h1]
    have := hasDerivAt_poly (fun k => (C 0 k).val x v) (finrank ℂ F)
    rwa [ite_eq_left (Nat.succ_le_of_lt hF)] at this

end Poly

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

private theorem isInvForm_eval₂ {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F N)) (x : N) :
    IsInvForm (V := F) fun u v => β.eval₂ x u v where
  add u u' v := SmoothBundleForm.eval₂_add_left β x u u' v
  smul a u v := by
    have h : ((a : ℂ) • u : F) = a • u := Complex.coe_smul a u
    rw [h]
    exact SmoothBundleForm.eval₂_smul_left β x a u v
  swap u v := SmoothBundleForm.eval₂_swap β x v u
  inv u v := by
    have h := SmoothTwoForm.invariant_iff.mp hβ x u v
    simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h

/-- Simultaneous diagonalization of a Kähler form and an invariant form at a point. -/
private theorem exists_frame {β κ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    (hκ : κ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F N)) (x : N) :
    ∃ (e : Basis (Fin (finrank ℂ F)) ℂ F) (μ : Fin (finrank ℂ F) → ℝ),
      (∀ i j, β.eval₂ x (e i) (e j) = 0) ∧
      (∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0) ∧
      (∀ i, κ.eval₂ x (e i) (Complex.I • e i : F) = μ i) ∧
      ∀ t : ℝ, ((β + t • κ).val x).wedgePow (finrank ℂ F) =
        (∏ i, (1 + t * μ i)) • (β.val x).wedgePow (finrank ℂ F) := by
  obtain ⟨e, μ, h1, h2, h3, h4⟩ := (isInvForm_eval₂ hβ.invariant x).exists_diag rfl
    (fun v hv => by
      have h := SmoothTwoForm.tames_iff.mp hβ.tames x v hv
      simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h)
    (isInvForm_eval₂ hκ x)
  refine ⟨e, μ, h1, h2, fun i => by simpa using h4 i i, fun t => ?_⟩
  let b : Basis (Fin (2 * finrank ℂ F)) ℝ F :=
    e.complexToReal.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (finrank ℂ F) 2)))
  let A : ℝ → F [⋀^Fin 2]→L[ℝ] ℝ := fun s => (β + s • κ).val x
  have hA : ∀ (s : ℝ) (u v : F), A s ![u, v] = β.eval₂ x u v + s * κ.eval₂ x u v := fun s u v => by
    refine (SmoothBundleForm.eval₂_apply (β + s • κ) x u v).symm.trans ?_
    refine (SmoothBundleForm.eval₂_add β (s • κ) x u v).trans ?_
    exact congrArg _ (SmoothForm.eval₂_smul s κ x u v)
  have hb0 : ∀ i, e.complexToReal (i, 0) = e i := fun i => by simp
  have hb1 : ∀ i, e.complexToReal (i, 1) = Complex.I • e i := fun i => by simp
  have hb : ∀ s : ℝ, (A s).wedgePow (finrank ℂ F) b =
      (finrank ℂ F).factorial * ∏ i, (1 + s * μ i) := fun s => by
    have h := ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod
      (E := F) (A s) (fun p => e.complexToReal p) (fun i => 1 + s * μ i)
      (fun i j => by rw [hb0, hb0, hA, h1, h3, mul_zero, add_zero])
      (fun i j => by rw [hb0, hb1, hA, h2, h4]; split_ifs <;> simp)
    rw [← h]
    congr 1
    funext r
    simp only [b, Basis.reindex_apply]
    rfl
  have hA0 : A 0 = β.val x := by
    change (β + (0 : ℝ) • κ).val x = _
    rw [zero_smul, add_zero]
  have h0 := hb 0
  simp only [zero_mul, add_zero, Finset.prod_const_one, mul_one] at h0
  have key : (A t).wedgePow (finrank ℂ F) = (∏ i, (1 + t * μ i)) • (A 0).wedgePow (finrank ℂ F) := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ContinuousAlternatingMap.apply_eq_det_mul ((A t).wedgePow (finrank ℂ F)) b,
      _root_.smul_apply, ContinuousAlternatingMap.apply_eq_det_mul ((A 0).wedgePow (finrank ℂ F)) b,
      hb, h0, smul_eq_mul]
    ring
  rw [hA0] at key
  exact key


omit [FiniteDimensional ℂ F] in
/-- A smooth function in the preferred chart at `x₀`. -/
private abbrev inChart (u : SmoothFun F N) (x₀ : N) : F → ℝ := u ∘ (extChartAt 𝓘(ℝ, F) x₀).symm

private theorem contDiffOn_inChart (u : SmoothFun F N) (x₀ : N) :
    ContDiffOn ℝ ∞ (inChart u x₀) (extChartAt 𝓘(ℝ, F) x₀).target :=
  contMDiffOn_iff_contDiffOn.mp (u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

private theorem contDiffAt_inChart (u : SmoothFun F N) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) : ContDiffAt ℝ ∞ (inChart u x₀) z :=
  (contDiffOn_inChart u x₀ z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)

/-- The form `realHalfDC u` in a chart, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential`. -/
private theorem realHalfDC_inChartAt (φ : SmoothFun F N) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    RoughForm.inChartAt (realHalfDC F φ).val x₀ z ![v] =
      -(2⁻¹ : ℝ) * fderiv ℝ (inChart φ x₀) z (Complex.I • v) := by
  rw [RoughForm.inChartAt_apply]
  have hv : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm
        (Set.range 𝓘(ℝ, F)) z ((![v] : Fin 1 → F) i)) =
      ![mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm (Set.range 𝓘(ℝ, F)) z v] := by
    ext i; fin_cases i; rfl
  rw [hv, realHalfDC_apply]
  congr 1
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_mfderivWithin_extChartAt_symm hz]
  have hsymm_open : (extChartAt 𝓘(ℝ, F) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, F)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt hsymm_open
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, F) x₀).symm z) :=
    φ.contMDiff.mdifferentiable (by simp) _
  have hmf : mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm (Set.range 𝓘(ℝ, F)) z =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm z := by
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [hmf]
  have hcomp := mfderiv_comp z hφ_mdiff hsymm_mdiff
  have hcomp_v := congrArg
    (fun L : TangentSpace 𝓘(ℝ, F) z →L[ℝ] TangentSpace 𝓘(ℝ, ℝ)
        (φ ((extChartAt 𝓘(ℝ, F) x₀).symm z)) ↦ L (Complex.I • v)) hcomp
  rw [mfderiv_eq_fderiv] at hcomp_v
  exact hcomp_v.symm

/-- The form `realIDelDelBar u` in a chart, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential`. -/
private theorem realIDelDelBar_inChartAt (φ : SmoothFun F N) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v w : F) :
    RoughForm.inChartAt (realIDelDelBar F φ).val x₀ z ![v, w] =
      2⁻¹ * (fderiv ℝ (fderiv ℝ (inChart φ x₀)) z w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v (Complex.I • w)) := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, F) x₀).target := isOpen_extChartAt_target x₀
  have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, F) x₀).target := by rwa [hopen.interior_eq]
  have hΘ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt (realHalfDC F φ).val x₀)
      (extChartAt 𝓘(ℝ, F) x₀).target := by
    simpa only [hopen.interior_eq] using
      (realHalfDC F φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hΘ_diff : DifferentiableAt ℝ (RoughForm.inChartAt (realHalfDC F φ).val x₀) z :=
    ((hΘ_sm z hz).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  rw [coe_realIDelDelBar,
    ((realHalfDC F φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hz_int,
    extDeriv_apply_pair_of_differentiableAt hΘ_diff v w]
  have hd : DifferentiableAt ℝ (fderiv ℝ (inChart φ x₀)) z :=
    ((contDiffAt_inChart φ x₀ hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hder (u a : F) :
      fderiv ℝ (fun y ↦ RoughForm.inChartAt (realHalfDC F φ).val x₀ y (fun _ ↦ u)) z a =
        -(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (inChart φ x₀)) z a (Complex.I • u) := by
    have heval : (fun y ↦ RoughForm.inChartAt (realHalfDC F φ).val x₀ y (fun _ ↦ u)) =ᶠ[𝓝 z]
        fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (inChart φ x₀) y (Complex.I • u) := by
      filter_upwards [hopen.mem_nhds hz] with y hy
      have hfun : (fun _ : Fin 1 ↦ u) = ![u] := by ext i; fin_cases i; rfl
      rw [hfun, realHalfDC_inChartAt φ x₀ hy u]
    have hd1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • u) z)).const_mul
      (-(2⁻¹ : ℝ))
    rw [heval.fderiv_eq, hd1.fderiv]
    simp
  rw [hder w v, hder v w]
  ring

private theorem intMixed_add_realIDelDelBar [CompactSpace N] [T2Space N] (hF : 0 < finrank ℂ F)
    {β κ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsClosed) (hκ : κ.IsClosed) (u : SmoothFun F N) :
    intMixed β (κ + realIDelDelBar F u) = intMixed β κ := by
  unfold intMixed
  congr 2
  funext t
  have hc : (β + t • κ).IsClosed := hβ.add (hκ.smul t)
  have h := hc.integralTopForm_perturbedForm_wedgePow_eq hF (complexManifoldOrientation F N) (t • u)
  rw [SmoothTwoForm.perturbedForm_def, map_smul] at h
  simp only [intPow, one_smul, smul_add, ← add_assoc]
  exact h


/-- The Laplacian is twice the trace of `i ∂∂bar f`. -/
private theorem laplacian_eq_sum [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    (f : SmoothFun F N) (x : N) {n : ℕ} (e : Basis (Fin n) ℂ F)
    (h1 : ∀ i j, β.eval₂ x (e i) (e j) = 0)
    (h2 : ∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0) :
    laplacian β f x = -(2 * ∑ i, (realIDelDelBar F f).eval₂ x (e i) (Complex.I • e i : F)) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have hsymm : ∀ u : F, ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).symm x u : F) = u := fun u =>
    (TauCeti.trivializationAt_symm_eq_tangentCoordChange (E := F) x (mem_extChartAt_source x) u).trans
      (tangentCoordChange_self (I := 𝓘(ℝ, F)) (E := F) (mem_extChartAt_source x))
  let g := hβ.toContMDiffRiemannianMetric
  let J : F → F := fun v => Complex.I • v
  have hJ : ∀ (y : N) (v : F), SmoothAlmostComplexStructure.ofComplexManifold F N y v = J v :=
    fun y v => SmoothAlmostComplexStructure.ofComplexManifold_apply y v
  have hB := isInvForm_eval₂ hβ.invariant x
  let _ : Bundle.RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, F) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hin' : ∀ (y : N) (u v : TangentSpace 𝓘(ℝ, F) y), inner ℝ u v =
      β.eval₂ y u (SmoothAlmostComplexStructure.ofComplexManifold F N y v) := fun y u v =>
    hβ.toContMDiffRiemannianMetric_inner y u v
  have hin : ∀ u v : F, inner ℝ (show TangentSpace 𝓘(ℝ, F) x from u)
      (show TangentSpace 𝓘(ℝ, F) x from v) = β.eval₂ x u (J v) := fun u v => by
    have h := hin' x u v
    rw [hJ x v] at h
    exact h
  have hJJ : ∀ u v : F, β.eval₂ x (J u) (J v) = β.eval₂ x u v := hB.inv
  have hJ2 : ∀ u : F, J (J u) = -u := fun u => by
    simp only [J]; rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hb0 : ∀ i, e.complexToReal (i, 0) = e i := fun i => by simp
  have hb1 : ∀ i, e.complexToReal (i, 1) = J (e i) := fun i => by simp [J]
  let v : Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, F) x) := e.complexToReal
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, k⟩ ⟨j, l⟩
    have h3 : ∀ i j, β.eval₂ x (e i) (-e j) = 0 := fun i j => by
      have h := SmoothBundleForm.eval₂_neg_right β x (e i) (e j)
      rw [h1, neg_zero] at h
      exact h
    refine (hin _ _).trans ?_
    fin_cases k <;> fin_cases l
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb0 i) (hb0 j)).trans ?_
      refine (h2 i j).trans ?_
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb0 i) (hb1 j)).trans ?_
      simp only [hJ2, h3]
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb1 i) (hb0 j)).trans ?_
      simp only [hJJ, h1]
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb1 i) (hb1 j)).trans ?_
      simp only [hJJ]
      refine (h2 i j).trans ?_
      simp
  let b := v.toOrthonormalBasis hv
  have hbv : ∀ p, b p = e.complexToReal p := fun p => by
    simp only [b, Basis.coe_toOrthonormalBasis]
    rfl
  have hhess : ∀ u : F, TauCeti.Manifold.hessian 𝓘(ℝ, F) f x u u +
      TauCeti.Manifold.hessian 𝓘(ℝ, F) f x (J u) (J u) =
        2 * (realIDelDelBar F f).eval₂ x u (J u) := fun u => by
    have h3 := TauCeti.hessian_add_I_smul_eq_fderiv_add hβ hin' x (mem_extChartAt_source x)
      (f := f) ((f.contMDiff x).of_le (by simp)) u
    dsimp only at h3
    have h4 := realIDelDelBar_inChartAt f x (mem_extChartAt_target x) u (J u)
    rw [RoughForm.inChartAt_extChartAt_self] at h4
    have h5 := (SmoothBundleForm.eval₂_apply (realIDelDelBar F f) x u (J u)).trans h4
    rw [h5]
    have h6 : Complex.I • J u = -u := hJ2 u
    rw [h6, map_neg]
    refine Eq.trans ?_ (h3.trans ?_)
    · exact (congrArg₂ (· + ·)
        (congrArg₂ (fun a b : F => TauCeti.Manifold.hessian 𝓘(ℝ, F) f x a b) (hsymm u) (hsymm u))
        (congrArg₂ (fun a b : F => TauCeti.Manifold.hessian 𝓘(ℝ, F) f x a b)
          (hsymm (J u)) (hsymm (J u)))).symm
    · change fderiv ℝ (fderiv ℝ (inChart f x)) _ u u +
        fderiv ℝ (fderiv ℝ (inChart f x)) _ (J u) (J u) = _
      simp only [J]
      ring
  have hs : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, F) f x =
      2 * ∑ i, (realIDelDelBar F f).eval₂ x (e i) (Complex.I • e i : F) := by
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, F) f x b, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two, hbv, hbv, hb0, hb1]
    exact hhess (e i)
  unfold laplacian
  rw [dite_eq_left hβ]
  refine (zero_sub _).trans (congrArg Neg.neg ?_)
  exact hs

private theorem intMixed_zero (β : SmoothTwoForm 𝓘(ℝ, F) N) : intMixed β 0 = 0 := by
  unfold intMixed
  simp

/-- The integral of the Laplacian of a smooth function on a compact Kähler manifold is zero. -/
theorem intDiv_laplacian [T2Space N] [CompactSpace N] (hF : 0 < finrank ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (f : SmoothFun F N) :
    intDiv β (laplacian β f) = 0 := by
  let κ := realIDelDelBar F f
  have hκ : κ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F N) :=
    invariant_realIDelDelBar f
  obtain ⟨C, hC1, hC2⟩ := exists_intMixed_coeff hF β 0 κ
  have h0 : intMixed β κ = 0 := by
    have h := intMixed_add_realIDelDelBar hF hβ.isClosed (κ := 0) (SmoothForm.isClosed_zero) f
    rwa [zero_add, intMixed_zero] at h
  have h1 : integralTopForm (complexManifoldOrientation F N) (C 0).val = 0 := by
    have h := hC1 0
    rw [zero_smul, add_zero, h0, Finset.sum_eq_single 0] at h
    · rw [pow_zero, one_mul] at h
      have h5 : (finrank ℂ F : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hF.ne')
      exact (mul_eq_zero.1 h.symm).resolve_left h5
    · intro j _ hj; rw [zero_pow hj, zero_mul]
    · intro hn; simp at hn
  have h2 : (C 0).val = fun x => (-(1 / 2 : ℝ) * laplacian β f x) • (β.wedgePow (finrank ℂ F)).val x := by
    funext x
    obtain ⟨e, μ, he1, he2, he3, he4⟩ := exists_frame hβ hκ x
    have hs : -(1 / 2 : ℝ) * laplacian β f x = ∑ i, μ i := by
      rw [laplacian_eq_sum hβ f x e he1 he2, Finset.sum_congr rfl fun i _ => he3 i]; ring
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h3 : HasDerivAt (fun t : ℝ => (∏ i, (1 + t * μ i)) * (β.val x).wedgePow (finrank ℂ F) v)
        ((∑ i, μ i) * (β.val x).wedgePow (finrank ℂ F) v) 0 := by
      refine HasDerivAt.mul_const ?_ _
      have h4 := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i (t : ℝ) => 1 + t * μ i)
        (f' := μ) (x := 0) fun i _ => by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (μ i)).const_add 1
      simpa using h4
    have h5 : (fun t : ℝ => ((β + t • κ).val x).wedgePow (finrank ℂ F) v) =
        fun t => (∏ i, (1 + t * μ i)) * (β.val x).wedgePow (finrank ℂ F) v := by
      funext t; rw [he4 t]; rfl
    have h6 := hC2 x v
    rw [h5] at h6
    rw [hs, SmoothForm.wedgePow_apply]
    exact h6.unique h3
  have h3 : -(1 / 2 : ℝ) * intPow β (laplacian β f) = 0 := by
    rw [← h1, h2]
    exact (integralTopForm_mul_smul _ (-(1 / 2 : ℝ)) (laplacian β f) _).symm
  rw [intDiv, (mul_eq_zero.1 h3).resolve_left (by norm_num), mul_zero]

end WeightedYTD
