/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
module

public import WeightedYTD.Inputs.Symmetry
public import WeightedYTD.Proofs.Assembly
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Constancy
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Extremal metrics and constant scalar curvature

The steps of the proof of Corollary 1.2, and small facts on weights and normalized rays.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

namespace KahlerTorus

/-- The product of a weight and an affine function is a weight. -/
theorem IsWeight.mul_affine {w : (Fin r → ℝ) → ℝ} (hw : D.IsWeight w) (c₀ : ℝ) (c : Fin r → ℝ) :
    D.IsWeight fun y => w y * (c₀ + ∑ i, c i * y i) := by
  obtain ⟨O, hO, hsub, hw⟩ := hw
  refine ⟨O, hO, hsub, hw.mul (ContDiff.contDiffOn ?_)⟩
  exact contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply (n := ∞) ℝ (fun _ : Fin r => ℝ) i))

variable (D) in
/-- The constant weight `1`. -/
theorem isPosWeight_one : D.IsPosWeight fun _ => 1 :=
  ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩, fun _ _ => one_pos⟩

/-! ### Pullback under a biholomorphic map -/

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem contMDiff_real (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g :=
  (g.isLocalDiffeomorph.restrictScalars ℝ).contMDiff

omit [FiniteDimensional ℂ E] in
/-- A form with the values of the pullback is the pullback. -/
private theorem eq_mpullback (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) {β β' : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : ∀ x (y z : E), β.eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) = β'.eval₂ x y z) :
    β' = SmoothForm.mpullback g (contMDiff_real g) β := by
  refine SmoothBundleForm.ext_eval₂ fun x v w => ?_
  rw [SmoothForm.eval₂_mpullback]
  exact (h x v w).symm

private theorem isKahlerForm_of_pullback (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    {β β' : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E)
    (h : ∀ x (y z : E), β.eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) = β'.eval₂ x y z) : β'.IsKahlerForm E := by
  rw [eq_mpullback g h]
  exact hβ.mpullback_diffeomorph g

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mfderiv_smul_I (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x (Complex.I • v : E) =
      Complex.I • (id (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v) : E) := by
  have hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) g x := g.contMDiff.mdifferentiable (by simp) x
  exact hg.mfderiv_modelWithCornersSelf_smul ℝ Complex.I v

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem isInvertible_real (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x).IsInvertible :=
  (g.isLocalDiffeomorph.restrictScalars ℝ).isInvertible_mfderiv (by simp) x

section

variable [T2Space M]

omit [T2Space M] in
private theorem inner_kahler {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) (x : M)
    (v w : E) : hβ.toContMDiffRiemannianMetric.inner x v w = β.eval₂ x v (Complex.I • w : E) := by
  refine (SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hβ x v w).trans ?_
  exact congrArg (β.eval₂ x v) (SmoothAlmostComplexStructure.ofComplexManifold_apply x w)

open Bundle in
/-- Two metrics that correspond under a local diffeomorphism have the same scalar curvature. -/
private theorem scalarCurvature_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {X Y : Type*} [TopologicalSpace X] [ChartedSpace F X]
    [IsManifold 𝓘(ℝ, F) ∞ X] [T2Space X] [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y]
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (G' : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : X => TangentSpace 𝓘(ℝ, F) x))
    {f : X → Y} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ f)
    (hinv : ∀ x, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f x).IsInvertible)
    (h : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, F) x),
      G.inner (f x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f x w) =
        G'.inner x v w) (x : X) : G'.scalarCurvature x = G.scalarCurvature (f x) := by
  let _ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, F) x) := ⟨G'.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, F) y) := ⟨G.toRiemannianMetric⟩
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, F) f := ⟨hf, hinv, h⟩
  rw [ContMDiffRiemannianMetric.scalarCurvature_def, ContMDiffRiemannianMetric.scalarCurvature_def,
    hiso.scalarCurvature_map x]

private theorem scal_pullback_aux (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) {β β' : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E)
    (h : ∀ x (y z : E), β.eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) = β'.eval₂ x y z) (x : M) :
    scal β' x = scal β (g x) := by
  have hβ' : β'.IsKahlerForm E := isKahlerForm_of_pullback g hβ h
  rw [scal, scal, dite_eq_left hβ', dite_eq_left hβ]
  have key : hβ'.toContMDiffRiemannianMetric.scalarCurvature x =
      hβ.toContMDiffRiemannianMetric.scalarCurvature (g x) := by
    have hin : ∀ (y : M) (v w : E),
        hβ.toContMDiffRiemannianMetric.inner (g y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g y v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g y w) = hβ'.toContMDiffRiemannianMetric.inner y v w := by
      intro y v w
      refine (inner_kahler hβ (g y) _ _).trans (Eq.trans ?_ (inner_kahler hβ' y v w).symm)
      refine Eq.trans ?_ (h y v (Complex.I • w))
      exact congrArg (β.eval₂ (g y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g y v)) (mfderiv_smul_I g y w).symm
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    exact (scalarCurvature_aux _ _ (contMDiff_real g) (isInvertible_real g) hin x)
  exact key

omit [T2Space M] in
private theorem mfderiv_real_apply (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v = (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) g x v : E) := by
  have hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) g x := g.contMDiff.mdifferentiable (by simp) x
  exact hg.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v

private theorem contMDiff_scal {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (scal β) := by
  have h : scal β = hβ.toContMDiffRiemannianMetric.scalarCurvature := funext fun x => by
    rw [scal, dite_eq_left hβ]
  rw [h]
  exact Bundle.ContMDiffRiemannianMetric.contMDiff_scalarCurvature _

end

/-! ### Functions with `dd^c φ = 0` -/

section

/-- A smooth function in the preferred chart at `x₀`. -/
private abbrev inChart (u : SmoothFun E M) (x₀ : M) : E → ℝ := u ∘ (extChartAt 𝓘(ℝ, E) x₀).symm

omit [FiniteDimensional ℂ E] in
private theorem contDiffOn_inChart (u : SmoothFun E M) (x₀ : M) :
    ContDiffOn ℝ ∞ (inChart u x₀) (extChartAt 𝓘(ℝ, E) x₀).target :=
  contMDiffOn_iff_contDiffOn.mp (u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

omit [FiniteDimensional ℂ E] in
private theorem contDiffAt_inChart (u : SmoothFun E M) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) : ContDiffAt ℝ ∞ (inChart u x₀) z :=
  (contDiffOn_inChart u x₀ z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)

omit [FiniteDimensional ℂ E] in
/-- The form `realHalfDC u` in a chart, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential`. -/
private theorem realHalfDC_inChartAt (φ : SmoothFun E M) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    RoughForm.inChartAt (realHalfDC E φ).val x₀ z ![v] =
      -(2⁻¹ : ℝ) * fderiv ℝ (inChart φ x₀) z (Complex.I • v) := by
  rw [RoughForm.inChartAt_apply]
  have hv : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (Set.range 𝓘(ℝ, E)) z ((![v] : Fin 1 → E) i)) =
      ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (Set.range 𝓘(ℝ, E)) z v] := by
    ext i; fin_cases i; rfl
  rw [hv, realHalfDC_apply]
  congr 1
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_mfderivWithin_extChartAt_symm hz]
  have hsymm_open : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt hsymm_open
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z) :=
    φ.contMDiff.mdifferentiable (by simp) _
  have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (Set.range 𝓘(ℝ, E)) z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z := by
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [hmf]
  have hcomp := mfderiv_comp z hφ_mdiff hsymm_mdiff
  have hcomp_v := congrArg
    (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, ℝ)
        (φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) ↦ L (Complex.I • v)) hcomp
  rw [mfderiv_eq_fderiv] at hcomp_v
  exact hcomp_v.symm

omit [FiniteDimensional ℂ E] in
/-- The form `realIDelDelBar u` in a chart, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential`. -/
private theorem realIDelDelBar_inChartAt (φ : SmoothFun E M) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v w : E) :
    RoughForm.inChartAt (realIDelDelBar E φ).val x₀ z ![v, w] =
      2⁻¹ * (fderiv ℝ (fderiv ℝ (inChart φ x₀)) z w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v (Complex.I • w)) := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by rwa [hopen.interior_eq]
  have hΘ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt (realHalfDC E φ).val x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa only [hopen.interior_eq] using
      (realHalfDC E φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hΘ_diff : DifferentiableAt ℝ (RoughForm.inChartAt (realHalfDC E φ).val x₀) z :=
    ((hΘ_sm z hz).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  rw [coe_realIDelDelBar,
    ((realHalfDC E φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hz_int,
    extDeriv_apply_pair_of_differentiableAt hΘ_diff v w]
  have hd : DifferentiableAt ℝ (fderiv ℝ (inChart φ x₀)) z :=
    ((contDiffAt_inChart φ x₀ hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hder (u a : E) :
      fderiv ℝ (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).val x₀ y (fun _ ↦ u)) z a =
        -(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (inChart φ x₀)) z a (Complex.I • u) := by
    have heval : (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).val x₀ y (fun _ ↦ u)) =ᶠ[𝓝 z]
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

omit [FiniteDimensional ℂ E] in
private theorem hessian_of_ddc_eq_zero {φ : SmoothFun E M} (h : ddc φ = 0) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v v +
      fderiv ℝ (fderiv ℝ (inChart φ x₀)) z (Complex.I • v) (Complex.I • v) = 0 := by
  have h0 : realIDelDelBar E φ = 0 :=
    (smul_eq_zero.mp h).resolve_left (inv_ne_zero Real.pi_ne_zero)
  have h1 := realIDelDelBar_inChartAt φ x₀ hz v (Complex.I • v)
  have h2 : RoughForm.inChartAt (realIDelDelBar E φ).val x₀ z = 0 := by
    rw [h0]
    exact congrFun (RoughForm.inChartAt_zero (I := 𝓘(ℝ, E)) (F := ℝ) (k := 2) x₀) z
  rw [h2, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h1
  have h3 : (0 : ℝ) = 2⁻¹ * (fderiv ℝ (fderiv ℝ (inChart φ x₀)) z (Complex.I • v) (Complex.I • v) -
    -fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v v) := h1
  linarith

omit [FiniteDimensional ℂ E] in
/-- If `dd^c φ = 0`, then `φ` is harmonic on every complex line of a chart. -/
private theorem harmonic_line {φ : SmoothFun E M} (h : ddc φ = 0) (x₀ : M) {z v : E} {t : ℂ}
    (ht : z + t • v ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    InnerProductSpace.HarmonicAt (fun s : ℂ => inChart φ x₀ (z + s • v)) t := by
  let A : ℂ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  have hA : ∀ s : ℂ, HasFDerivAt (fun s : ℂ => z + s • v) A s := fun s =>
    ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const v).const_add z
  have hAv : ∀ s : ℂ, A s = s • v := fun s => rfl
  have hopen : IsOpen {s : ℂ | z + s • v ∈ (extChartAt 𝓘(ℝ, E) x₀).target} :=
    (isOpen_extChartAt_target x₀).preimage (by fun_prop)
  have hsm : ∀ s : ℂ, z + s • v ∈ (extChartAt 𝓘(ℝ, E) x₀).target →
      ContDiffAt ℝ 2 (fun s : ℂ => inChart φ x₀ (z + s • v)) s := fun s hs =>
    ContDiffAt.comp s (g := inChart φ x₀) (f := fun s : ℂ => z + s • v)
      ((contDiffAt_inChart φ x₀ hs).of_le (by simp)) (by fun_prop)
  refine ⟨hsm t ht, ?_⟩
  filter_upwards [hopen.mem_nhds ht] with s hs
  have hd1 : fderiv ℝ (fun s : ℂ => inChart φ x₀ (z + s • v)) =ᶠ[𝓝 s]
      fun s => (fderiv ℝ (inChart φ x₀) (z + s • v)).comp A := by
    filter_upwards [hopen.mem_nhds hs] with y hy
    exact (((contDiffAt_inChart φ x₀ hy).differentiableAt (by simp)).hasFDerivAt.comp y
      (hA y)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ (inChart φ x₀)) (z + s • v) :=
    ((contDiffAt_inChart φ x₀ hs).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd2 : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ (fun s : ℂ => inChart φ x₀ (z + s • v))) s a b =
      fderiv ℝ (fderiv ℝ (inChart φ x₀)) (z + s • v) (a • v) (b • v) := fun a b => by
    have h1 : HasFDerivAt (fun s : ℂ => fderiv ℝ (inChart φ x₀) (z + s • v))
        ((fderiv ℝ (fderiv ℝ (inChart φ x₀)) (z + s • v)).comp A) s :=
      hd.hasFDerivAt.comp s (hA s)
    rw [hd1.fderiv_eq, (h1.clm_comp (hasFDerivAt_const A s)).fderiv]
    simp [hAv]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, hd2]
  simpa using hessian_of_ddc_eq_zero h x₀ hs v

/-- A smooth function with `dd^c φ = 0` on a compact connected manifold is constant. -/
private theorem eq_const_of_ddc_eq_zero [CompactSpace M] [ConnectedSpace M] {φ : SmoothFun E M}
    (h : ddc φ = 0) : ∃ c : ℝ, ∀ x, φ x = c := by
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set M)) Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  have hmax : ∀ y, φ y ≤ φ m := fun y => hm (Set.mem_univ y)
  refine ⟨φ m, fun x => ?_⟩
  have hclosed : IsClosed {x | φ x = φ m} := isClosed_eq φ.contMDiff.continuous continuous_const
  have hopen : IsOpen {x | φ x = φ m} := by
    refine isOpen_iff_mem_nhds.mpr fun y (hy : φ y = φ m) => ?_
    let z := extChartAt 𝓘(ℝ, E) y y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) y) z
      (mem_extChartAt_target y)
    have hcenter : inChart φ y z = φ m := by
      change φ ((extChartAt 𝓘(ℝ, E) y).symm z) = φ m
      rw [extChartAt_to_inv, hy]
    have hz : ∀ w ∈ Metric.ball z ε, inChart φ y w = φ m := fun w hw => by
      have hv : ‖w - z‖ < ε := by rwa [← dist_eq_norm]
      obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ R * ‖w - z‖ < ε := by
        have hc : ContinuousAt (fun R : ℝ => R * ‖w - z‖) 1 := by fun_prop
        have h1 : ∀ᶠ R in 𝓝 (1 : ℝ), R * ‖w - z‖ < ε :=
          hc.eventually_lt continuousAt_const (by simpa using hv)
        obtain ⟨R, hR⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
        exact ⟨R, hR.2, hR.1⟩
      have hmem : ∀ s ∈ Metric.ball (0 : ℂ) R, z + s • (w - z) ∈ (extChartAt 𝓘(ℝ, E) y).target :=
        fun s hs => hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have h1 : ‖s‖ < R := by simpa using hs
          exact (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)).trans_lt hR)
      obtain ⟨F, hF, hFre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
        (f := fun s : ℂ => inChart φ y (z + s • (w - z))) (z := 0) (R := R)
        fun s hs => harmonic_line h y (hmem s hs)
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
      have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR1
      have hF0 : (F 0).re = φ m := by
        have h2 : (F 0).re = inChart φ y (z + (0 : ℂ) • (w - z)) := hFre h0
        rw [h2, zero_smul, add_zero, hcenter]
      have hexp := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (f := fun s => Complex.exp (F s))
        (convex_ball (0 : ℂ) R).isPreconnected Metric.isOpen_ball hF.differentiableOn.cexp h0
        fun s hs => by
          change ‖Complex.exp (F s)‖ ≤ ‖Complex.exp (F 0)‖
          have h2 : (F s).re = inChart φ y (z + s • (w - z)) := hFre hs
          rw [Complex.norm_exp, Complex.norm_exp, hF0, h2]
          exact Real.exp_le_exp.mpr (hmax _)
      have h2 : ‖Complex.exp (F 1)‖ = ‖Complex.exp (F 0)‖ := hexp h1
      have h3 : (F 1).re = inChart φ y (z + (1 : ℂ) • (w - z)) := hFre h1
      rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, hF0, h3, one_smul,
        add_sub_cancel] at h2
      exact h2
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, E) y) y := continuousAt_extChartAt y
    filter_upwards [hc.preimage_mem_nhds (Metric.ball_mem_nhds z hε),
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) y] with x hx hxs
    have h1 := hz _ hx
    change φ ((extChartAt 𝓘(ℝ, E) y).symm (extChartAt 𝓘(ℝ, E) y x)) = φ m at h1
    rwa [(extChartAt 𝓘(ℝ, E) y).left_inv hxs] at h1
  have huniv : {x | φ x = φ m} = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨m, rfl⟩
  exact (Set.eq_univ_iff_forall.mp huniv) x

end

/-! ### The generating fields and the moment map -/

section

omit [FiniteDimensional ℂ E] in
/-- The orbit map of the `i`-th complex circle. -/
private theorem contMDiff_line (T : TorusAction E M r) (i : Fin r) :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ∞
      fun p : ℂ × M => T.act (Pi.single i p.1) p.2 := by
  have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞ fun s : ℂ => (Pi.single i s : Fin r → ℂ) :=
    ((ContinuousLinearMap.single ℂ (fun _ : Fin r => ℂ) i).contDiff).contMDiff
  exact T.holomorphic.comp ((h1.comp contMDiff_fst).prodMk contMDiff_snd)

omit [FiniteDimensional ℂ E] in
private theorem real_single (T : TorusAction E M r) (i : Fin r) (a : ℝ) (x : M) :
    T.real (Pi.single i a) x = T.act (Pi.single i (a : ℂ)) x := by
  unfold TorusAction.real
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

omit [FiniteDimensional ℂ E] in
/-- The generating field is the complex velocity of the complex orbit. -/
private theorem field_eq (T : TorusAction E M r) (i : Fin r) (x : M) :
    T.field i x =
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun s : ℂ => T.act (Pi.single i s) x) 0 (1 : ℂ) := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ fun s : ℂ => T.act (Pi.single i s) x :=
    (contMDiff_line T i).comp (contMDiff_id.prodMk contMDiff_const)
  have hd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun s : ℂ => T.act (Pi.single i s) x) 0 :=
    hc.mdifferentiable (by simp) _
  have hdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun s : ℂ => T.act (Pi.single i s) x) 0 := by
    have h := hd.restrictScalars ℝ
    rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
  have hfun : (fun a : ℝ => T.real (Pi.single i a) x) =
      (fun s : ℂ => T.act (Pi.single i s) x) ∘ Complex.ofRealCLM := funext fun a =>
    real_single T i a x
  have h1 := mfderiv_comp_apply_of_eq (0 : ℝ) hdR
    (Complex.ofRealCLM.differentiableAt.mdifferentiableAt) (map_zero Complex.ofRealCLM) (1 : ℝ)
  have hone : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofRealCLM 0 (1 : ℝ) = (1 : ℂ) := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact Complex.ofReal_one
  unfold TorusAction.field
  rw [hfun]
  refine h1.trans (Eq.trans ?_ (hd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (1 : ℂ)))
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun s : ℂ => T.act (Pi.single i s) x) 0) hone

omit [FiniteDimensional ℂ E] in
/-- The generating fields of the torus are holomorphic. -/
private theorem contMDiff_field (T : TorusAction E M r) (i : Fin r) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun x => (⟨x, T.field i x⟩ : TangentBundle 𝓘(ℂ, E) M)) := by
  let σ : M → TangentBundle (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) (ℂ × M) :=
    fun y ↦ (equivTangentBundleProd 𝓘(ℂ, ℂ) ℂ 𝓘(ℂ, E) M).symm (⟨0, (1 : ℂ)⟩, ⟨y, (0 : E)⟩)
  have hσ : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)).tangent ∞ σ :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℂ (TangentSpace 𝓘(ℂ, E))))
  refine (((contMDiff_line T i).contMDiff_tangentMap (m := ∞) (by simp)).comp hσ).congr fun y ↦ ?_
  have hline : HasMFDerivAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) (fun s : ℂ ↦ (s, y)) 0
      (ContinuousLinearMap.inl ℂ ℂ E) :=
    (hasMFDerivAt_id 0).prodMk (hasMFDerivAt_const y 0)
  have hv := mfderiv_comp_apply_of_eq (0 : ℂ)
    (((contMDiff_line T i) (0, y)).mdifferentiableAt (by simp)) hline.mdifferentiableAt rfl
    (1 : ℂ)
  rw [hline.mfderiv] at hv
  have h0 : T.act (Pi.single i (0 : ℂ)) y = y := by rw [Pi.single_zero, T.act_zero]
  have h1 : T.field i y = (mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E)
      (fun p : ℂ × M => T.act (Pi.single i p.1) p.2) (0, y) ((1 : ℂ), (0 : E)) : E) :=
    (field_eq T i y).trans hv
  rw [h1]
  exact congrArg (fun q : M => (⟨q, (mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E)
      (fun p : ℂ × M => T.act (Pi.single i p.1) p.2) (0, y) ((1 : ℂ), (0 : E)) : E)⟩ :
        TangentBundle 𝓘(ℂ, E) M)) h0.symm

omit [FiniteDimensional ℂ E] in
/-- An invariant function has derivative zero along the generating fields. -/
private theorem mvfderiv_field_eq_zero {T : TorusAction E M r} {u : SmoothFun E M}
    (hu : ∀ a x, u (T.real a x) = u x) (i : Fin r) (x : M) :
    mvfderiv 𝓘(ℝ, E) u x (T.field i x) = 0 := by
  have h0 : T.real (Pi.single i 0) x = x := by
    rw [real_single, Complex.ofReal_zero, Pi.single_zero, T.act_zero]
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a : ℝ => T.real (Pi.single i a) x) 0 := by
    have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ fun s : ℂ => T.act (Pi.single i s) x :=
      (contMDiff_line T i).comp (contMDiff_id.prodMk contMDiff_const)
    have hdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun s : ℂ => T.act (Pi.single i s) x)
        (Complex.ofRealCLM 0) := by
      have h := (hc.mdifferentiable (by simp) (Complex.ofRealCLM 0)).restrictScalars ℝ
      rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
    have hfun : (fun a : ℝ => T.real (Pi.single i a) x) =
        (fun s : ℂ => T.act (Pi.single i s) x) ∘ Complex.ofRealCLM := funext fun a =>
      real_single T i a x
    rw [hfun]
    exact hdR.comp (0 : ℝ) Complex.ofRealCLM.differentiableAt.mdifferentiableAt
  have h1 := mvfderiv_comp_apply_of_eq (0 : ℝ) (u.contMDiff.mdifferentiable (by simp) x) hcurve h0
    (1 : ℝ)
  have h2 : (u ∘ fun a : ℝ => T.real (Pi.single i a) x) = fun _ => u x := funext fun a => hu _ x
  rw [h2] at h1
  have h3 : mvfderiv 𝓘(ℝ, ℝ) (fun _ : ℝ => u x) 0 (1 : ℝ) = 0 := by
    rw [mvfderiv_eq_fderiv, fderiv_fun_const]
    rfl
  exact h1.symm.trans h3

omit [FiniteDimensional ℂ E] in
/-- The real derivative of a function along a tangent vector, read in a chart. -/
private theorem mvfderiv_chart (u : SmoothFun E M) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    fderiv ℝ (inChart u x₀) z v = mvfderiv 𝓘(ℝ, E) u ((extChartAt 𝓘(ℝ, E) x₀).symm z)
      (mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (Set.range 𝓘(ℂ, E)) z v : E) := by
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hsymmC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x₀).mem_nhds hz)
  have h1 := mvfderiv_comp_apply z
    (u.contMDiff.mdifferentiable (by simp) ((extChartAt 𝓘(ℝ, E) x₀).symm z)) hsymm_mdiff v
  rw [mvfderiv_eq_fderiv] at h1
  refine h1.trans (congrArg (mvfderiv 𝓘(ℝ, E) u ((extChartAt 𝓘(ℝ, E) x₀).symm z)) ?_)
  have h2 : mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (Set.range 𝓘(ℂ, E)) z =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm z := by
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [h2]
  exact hsymmC.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v

/-- The generating field, read in the preferred chart at `x`. -/
private def chartField (T : TorusAction E M r) (i : Fin r) (x : M) : E → E :=
  VectorField.mpullbackWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x).symm (T.field i)
    (Set.range 𝓘(ℂ, E))

omit [FiniteDimensional ℂ E] in
private theorem chartField_self (T : TorusAction E M r) (i : Fin r) (x : M) :
    chartField T i x (extChartAt 𝓘(ℝ, E) x x) = T.field i x :=
  VectorField.mpullbackWithin_extChartAt_symm_self (I := 𝓘(ℂ, E)) (T.field i) x

omit [FiniteDimensional ℂ E] in
private theorem differentiableAt_chartField (T : TorusAction E M r) (i : Fin r) (x : M) :
    DifferentiableAt ℂ (chartField T i x) (extChartAt 𝓘(ℝ, E) x x) :=
  MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm
    ((contMDiff_field T i).mdifferentiable (by simp) x)

/-- The chart sends the field in the chart to the field. -/
private theorem mfderiv_chartField (T : TorusAction E M r) (i : Fin r) (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x).symm (Set.range 𝓘(ℂ, E)) y
      (chartField T i x y : E) : E) = T.field i ((extChartAt 𝓘(ℝ, E) x).symm y) :=
by
  have h : (mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x).symm
      (Set.range 𝓘(ℂ, E)) y).IsInvertible :=
    isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, E)) hy
  exact h.self_apply_inverse _

/-- The function `du (J ξ)` in a chart. -/
private theorem dc_field_chart (T : TorusAction E M r) (u : SmoothFun E M) (i : Fin r) (x : M) :
    (fun y => mvfderiv 𝓘(ℝ, E) u y (Complex.I • T.field i y : E)) ∘
      (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
        fun y => fderiv ℝ (inChart u x) y (Complex.I • chartField T i x y) := by
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_target x)]
    with y hy
  rw [mvfderiv_chart u x hy]
  refine congrArg (mvfderiv 𝓘(ℝ, E) u ((extChartAt 𝓘(ℝ, E) x).symm y)) ?_
  refine Eq.trans ?_ (map_smul (mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x).symm
    (Set.range 𝓘(ℂ, E)) y) Complex.I (chartField T i x y)).symm
  exact congrArg (fun v : E => Complex.I • v) (mfderiv_chartField T i x hy).symm

/-- The derivative of `du (J ξ)` in a chart. -/
private theorem hasFDerivAt_dc_field (T : TorusAction E M r) (u : SmoothFun E M) (i : Fin r)
    (x : M) :
    HasFDerivAt ((fun y => mvfderiv 𝓘(ℝ, E) u y (Complex.I • T.field i y : E)) ∘
      (extChartAt 𝓘(ℝ, E) x).symm)
      ((fderiv ℝ (inChart u x) (extChartAt 𝓘(ℝ, E) x x)).comp
          (Complex.I • (fderiv ℂ (chartField T i x) (extChartAt 𝓘(ℝ, E) x x)).restrictScalars ℝ) +
        (fderiv ℝ (fderiv ℝ (inChart u x)) (extChartAt 𝓘(ℝ, E) x x)).flip
          (Complex.I • T.field i x : E)) (extChartAt 𝓘(ℝ, E) x x) := by
  have hu2 := contDiffAt_inChart u x (mem_extChartAt_target x)
  have hd := ((hu2.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hξR := (differentiableAt_chartField T i x).hasFDerivAt.restrictScalars ℝ
  have h := (hd.clm_apply (hξR.const_smul Complex.I)).congr_of_eventuallyEq (dc_field_chart T u i x)
  have h2 : (Complex.I • chartField T i x) (extChartAt 𝓘(ℝ, E) x x) =
      (Complex.I • T.field i x : E) :=
    congrArg (fun v : E => Complex.I • v) (chartField_self T i x)
  rwa [h2] at h

private theorem mdifferentiable_dc_field (T : TorusAction E M r) (u : SmoothFun E M) (i : Fin r) :
    MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      fun y => mvfderiv 𝓘(ℝ, E) u y (Complex.I • T.field i y : E) := fun x =>
  mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
    (hasFDerivAt_dc_field T u i x).differentiableAt

/-- The derivative of `du (J ξ)` for an invariant function and a generating field `ξ`. -/
private theorem mvfderiv_dc_field {T : TorusAction E M r} {u : SmoothFun E M}
    (hu : ∀ a x, u (T.real a x) = u x) (i : Fin r) (x : M) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) u y (Complex.I • T.field i y : E)) x w =
      2 * (realIDelDelBar E u).eval₂ x (T.field i x) w := by
  let z := extChartAt 𝓘(ℝ, E) x x
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have h1 : (fun y => fderiv ℝ (inChart u x) y (chartField T i x y)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds hz] with y hy
    rw [mvfderiv_chart u x hy, mfderiv_chartField T i x hy]
    exact mvfderiv_field_eq_zero hu i _
  have hu2 : ContDiffAt ℝ ∞ (inChart u x) z := contDiffAt_inChart u x hz
  have hd : HasFDerivAt (fderiv ℝ (inChart u x)) (fderiv ℝ (fderiv ℝ (inChart u x)) z) z :=
    ((hu2.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hξR : HasFDerivAt (chartField T i x)
      ((fderiv ℂ (chartField T i x) z).restrictScalars ℝ) z :=
    (differentiableAt_chartField T i x).hasFDerivAt.restrictScalars ℝ
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ (inChart u x)) z a b =
      fderiv ℝ (fderiv ℝ (inChart u x)) z b a := fun a b =>
    (hu2.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp) a b
  have h3 : ∀ a, fderiv ℝ (fderiv ℝ (inChart u x)) z a (T.field i x) +
      fderiv ℝ (inChart u x) z (fderiv ℂ (chartField T i x) z a) = 0 := fun a => by
    have h4 := (hd.clm_apply hξR).fderiv
    rw [h1.fderiv_eq, fderiv_fun_const] at h4
    have h6 := congrArg (fun L : E →L[ℝ] ℝ => L a) h4
    simp only [Pi.zero_apply, zero_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply] at h6
    rw [chartField_self] at h6
    linarith
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm]
  refine (congrArg (fun L : E →L[ℝ] ℝ => L w) (hasFDerivAt_dc_field T u i x).fderiv).trans ?_
  have h8 := h3 (Complex.I • w)
  rw [(fderiv ℂ (chartField T i x) z).map_smul] at h8
  have h9 := realIDelDelBar_inChartAt u x hz (T.field i x) w
  rw [RoughForm.inChartAt_extChartAt_self] at h9
  refine Eq.trans ?_ (congrArg (2 * ·)
    ((SmoothBundleForm.eval₂_apply (realIDelDelBar E u) x (T.field i x) w).trans h9).symm)
  rw [hsymm (T.field i x) (Complex.I • w)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply]
  linarith

private theorem mvfderiv_mom' (u : D.Pot) (i : Fin r) (x : M) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y => D.mom u.1 y i) x w = -(D.form u.1).eval₂ x (D.T.field i x) w := by
  have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (D.m i) x :=
    (D.m i).contMDiff.mdifferentiable (by simp) x
  have hH := mdifferentiable_dc_field D.T u.1 i x
  have h1 : HasFDerivAt ((fun y => D.mom u.1 y i) ∘ (extChartAt 𝓘(ℝ, E) x).symm) _
      (extChartAt 𝓘(ℝ, E) x x) :=
    (mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mp hm).hasFDerivAt.add
      ((mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mp hH).hasFDerivAt.const_mul
        (-(2 * Real.pi)⁻¹))
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm, h1.fderiv,
    ← mvfderiv_eq_fderiv_comp_extChartAt_symm, ← mvfderiv_eq_fderiv_comp_extChartAt_symm]
  have h2 := D.moment i x w
  have h3 := mvfderiv_dc_field u.invariant i x w
  have h4 : (D.form u.1).eval₂ x (D.T.field i x) w = D.ω₀.eval₂ x (D.T.field i x) w +
      Real.pi⁻¹ * (realIDelDelBar E u.1).eval₂ x (D.T.field i x) w :=
    (SmoothBundleForm.eval₂_add _ _ x _ _).trans (congrArg (_ + ·)
      ((SmoothForm.eval₂_smul _ _ x _ _).trans (smul_eq_mul _ _)))
  rw [h4]
  change mvfderiv 𝓘(ℝ, E) (D.m i) x w + -(2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E) _ x w = _
  rw [h2, h3]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

end

/-! ### Pullback of potentials -/

section

omit [FiniteDimensional ℂ E] in
private theorem eval_ddc (u : SmoothFun E M) (x : M) (v w : E) :
    (ddc u).eval₂ x v w = Real.pi⁻¹ * (realIDelDelBar E u).eval₂ x v w := by
  exact (SmoothForm.eval₂_smul _ _ x v w).trans (smul_eq_mul _ _)

/-- A smooth function after a holomorphic map. -/
private def compHol (u : SmoothFun E M) {f : M → M} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) :
    SmoothFun E M :=
  u.comp ⟨f, by simpa using hf.restrictScalars ℝ⟩

omit [FiniteDimensional ℂ E] in
/-- Pullback along a holomorphic map commutes with `realHalfDC`, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger`. -/
private theorem mpullback_realHalfDC {f : M → M} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (φ : SmoothFun E M) :
    SmoothForm.mpullback f (by simpa using hf.restrictScalars ℝ) (realHalfDC E φ) =
      realHalfDC E (compHol φ hf) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by simpa using hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
  have hcomp_v : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (![v 0] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (v 0)] := funext fun i ↦ by fin_cases i; rfl
  rw [hcomp_v, realHalfDC_apply,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (v 0)]
  have hchain : mvfderiv 𝓘(ℝ, E) (compHol φ hf) x
      (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0)) =
      mvfderiv 𝓘(ℝ, E) φ (f x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
          (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0))) :=
    mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) _
  rw [hchain]

omit [FiniteDimensional ℂ E] in
/-- Pullback along a holomorphic map commutes with `dd^c`. -/
private theorem ddc_comp {f : M → M} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (φ : SmoothFun E M) (x : M) (v w : E) :
    (ddc (compHol φ hf)).eval₂ x v w =
      (ddc φ).eval₂ (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by simpa using hf.restrictScalars ℝ
  have h : SmoothForm.mpullback f hfR (realIDelDelBar E φ) = realIDelDelBar E (compHol φ hf) := by
    rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1,
      mpullback_realHalfDC hf φ, realIDelDelBar_def]
  refine (eval_ddc _ x v w).trans ((congrArg (Real.pi⁻¹ * ·) ?_).trans (eval_ddc φ (f x) _ _).symm)
  rw [← h]
  exact SmoothForm.eval₂_mpullback f hfR (realIDelDelBar E φ) x v w

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_real_action (T : TorusAction E M r) (a : Fin r → ℝ) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (T.real a) :=
  T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

private theorem form_eval (u : SmoothFun E M) (x : M) (v w : E) :
    (D.form u).eval₂ x v w = D.ω₀.eval₂ x v w + (ddc u).eval₂ x v w :=
  SmoothBundleForm.eval₂_add _ _ x v w

private theorem exists_pot_aux [CompactSpace M] [ConnectedSpace M] (hK : MaximalToriConjugate D)
    {u : SmoothFun E M} {r' : ℕ} {S : TorusAction E M r'}
    (hS : S.IsReduced) (hS' : S.IsMaximal) (hSu : S.Preserves (D.form u)) :
    ∃ (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (u' : SmoothFun E M), (∀ a x, u' (D.T.real a x) = u' x) ∧
      ∀ x (y z : E),
      (D.form u).eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) =
        (D.form u').eval₂ x y z := by
  obtain ⟨g, hg, h, hh⟩ := hK r' S hS hS'
  have hgC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g := g.contMDiff
  let u' : SmoothFun E M := h + compHol u hgC
  have hddc : ddc u' = ddc h + ddc (compHol u hgC) := by
    simp only [u', ddc, map_add, smul_add]
  have hform : ∀ x (y z : E),
      (D.form u).eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) =
        (D.form u').eval₂ x y z := fun x y z => by
    have h1 : (ddc u').eval₂ x y z = (ddc h).eval₂ x y z + (ddc (compHol u hgC)).eval₂ x y z := by
      rw [hddc]
      exact SmoothBundleForm.eval₂_add _ _ x _ _
    refine (form_eval u (g x) _ _).trans (Eq.trans ?_ (form_eval u' x y z).symm)
    refine (congrArg₂ (· + ·) (hh x y z) (ddc_comp hgC u x y z).symm).trans ?_
    refine (congrArg (· + _) (form_eval h x y z)).trans ?_
    exact (add_assoc _ _ _).trans (congrArg (D.ω₀.eval₂ x y z + ·) h1.symm)
  refine ⟨g, u', fun a => ?_, hform⟩
  -- the form of `u'` is invariant
  have hT := contMDiff_real_action D.T a
  have hTR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.T.real a) := by simpa using hT.restrictScalars ℝ
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g := by simpa using hgC.restrictScalars ℝ
  obtain ⟨b, hb⟩ := hg a
  have hSR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (S.real b) := by
    simpa using (contMDiff_real_action S b).restrictScalars ℝ
  have hcomp : ∀ x (v : E), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g (D.T.real a x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) x v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S.real b) (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v) := fun x v => by
    have h1 := mfderiv_comp_apply x (hgR.mdifferentiable (by simp) (D.T.real a x))
      (hTR.mdifferentiable (by simp) x) v
    have h2 := mfderiv_comp_apply x (hSR.mdifferentiable (by simp) (g x))
      (hgR.mdifferentiable (by simp) x) v
    have h3 : g ∘ D.T.real a = S.real b ∘ g := funext (hb ·)
    rw [h3] at h1
    exact h1.symm.trans h2
  have hinv : ∀ x (v w : E), (D.form u').eval₂ (D.T.real a x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) x w) =
        (D.form u').eval₂ x v w := fun x v w => by
    refine (hform (D.T.real a x) _ _).symm.trans (Eq.trans ?_ (hform x v w))
    refine Eq.trans ?_ (hSu b (g x) _ _)
    have h4 : ∀ {p q : M} (_ : p = q) (v v' w w' : E), v = v' → w = w' →
        (D.form u).eval₂ p v w = (D.form u).eval₂ q v' w' := by
      rintro p _ rfl v _ w _ rfl rfl; rfl
    exact h4 (hb x) _ _ _ _ (hcomp x v) (hcomp x w)
  let d : SmoothFun E M := compHol u' hT - u'
  have hd : ddc d = 0 := by
    have h1 : ddc d = ddc (compHol u' hT) - ddc u' := by
      simp only [d, ddc, map_sub, smul_sub]
    rw [h1, sub_eq_zero]
    refine SmoothBundleForm.ext_eval₂ fun x v w => ?_
    have h2 := (form_eval u' (D.T.real a x) _ _).symm.trans
      ((hinv x v w).trans (form_eval u' x v w))
    have h3 := D.preserves a x v w
    have h4 := ddc_comp hT u' x v w
    refine h4.trans ?_
    linarith
  obtain ⟨c, hc⟩ := eq_const_of_ddc_eq_zero hd
  have hc' : ∀ x, u' (D.T.real a x) = u' x + c := fun x => by
    have h1 : u' (D.T.real a x) - u' x = c := hc x
    linarith
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set M)) Set.univ_nonempty
    u'.contMDiff.continuous.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set M)) Set.univ_nonempty
    u'.contMDiff.continuous.continuousOn
  have h1 : u' (D.T.real a p) ≤ u' p := hp (Set.mem_univ _)
  have h2 : u' q ≤ u' (D.T.real a q) := hq (Set.mem_univ _)
  rw [hc'] at h1 h2
  have h3 : c = 0 := by linarith
  intro x
  rw [hc', h3, add_zero]

end

/-! ### Affine functions of the moment map -/

section

private theorem intPow_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

private theorem intPow_add [CompactSpace M] (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ}
    (hf : Continuous f) (hg : Continuous g) : intPow β
    (fun x => f x + g x) = intPow β f + intPow β g :=
  integralTopForm_add_smul_of_compactSpace _ (β.wedgePow _).isSmoothForm hf hg

/-- The integral of a continuous nonnegative function that is positive somewhere is positive. -/
private theorem intPow_pos [CompactSpace M] (hn : 0 < finrank ℂ E) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E) {f : M → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) {x₀ : M}
    (hx₀ : 0 < f x₀) : 0 < intPow β f := by
  have : NeZero (2 * finrank ℂ E) := ⟨by omega⟩
  have hnR : finrank ℝ E = 2 * finrank ℂ E := finrank_real_of_complex E
  have hw : ∀ x (b : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      b.orientation = (complexManifoldOrientation E M).orientationAt x →
        0 < (β.wedgePow (finrank ℂ E)).val x b := fun x b hb => by
    have ho := hβ.tames.volumeOrientation_eq_complexManifoldOrientation (n := finrank ℂ E) rfl
    rw [finCongr_refl, Manifold.Orientation.reindex_refl] at ho
    rw [← ho] at hb
    have h := (hβ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
    rw [SmoothTwoForm.volumeForm_apply, _root_.smul_apply, smul_eq_mul] at h
    rw [SmoothForm.wedgePow_apply]
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h
  let bE : Module.Basis (Fin (2 * finrank ℂ E)) ℝ E := Module.finBasisOfFinrankEq ℝ E hnR
  let b₀ : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x₀) :=
    bE.adjustToOrientation ((complexManifoldOrientation E M).orientationAt x₀)
  have hb₀ : b₀.orientation = (complexManifoldOrientation E M).orientationAt x₀ :=
    bE.orientation_adjustToOrientation _
  refine integralTopForm_pos _
    (((β.wedgePow (finrank ℂ E)).isSmoothForm.of_le bot_le).fun_smul_of_continuous hf)
    (isClosed_tsupport _).isCompact (fun x b hb => ?_) ⟨x₀, b₀, hb₀, ?_⟩
  · rw [_root_.smul_apply, smul_eq_mul]
    exact mul_nonneg (h0 x) (hw x b hb).le
  · rw [_root_.smul_apply, smul_eq_mul]
    exact mul_pos hx₀ (hw x₀ b₀ hb₀)

private theorem mom_zero (x : M) (i : Fin r) : D.mom 0 x i = D.m i x := by
  have h : mvfderiv 𝓘(ℝ, E) (0 : SmoothFun E M) x = 0 := by
    have h0 : ((0 : SmoothFun E M) : M → ℝ) = fun _ => 0 := rfl
    rw [h0]; simp [mvfderiv, mfderiv_const]
  rw [mom, dcAt, h]
  exact (congrArg (D.m i x + ·) (mul_zero _)).trans (add_zero _)

omit [FiniteDimensional ℂ E] in
/-- The velocity of a one-parameter group of the compact torus. -/
private theorem hasMFDerivAt_real (T : TorusAction E M r) (c : Fin r → ℝ) (y : M) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.real (s • c) y) 0 ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.real (s • c) y) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun z => T.act z y) 0 (fun i => (c i : ℂ)) := by
  let L : ℝ →L[ℝ] (Fin r → ℂ) := (ContinuousLinearMap.id ℝ ℝ).smulRight fun i => (c i : ℂ)
  have hL1 : L 1 = fun i => (c i : ℂ) := one_smul ℝ _
  have hc : ContMDiff 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, E) ∞ fun z => T.act z y :=
    T.holomorphic.comp (contMDiff_id.prodMk contMDiff_const)
  have hdR : MDifferentiableAt 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun z => T.act z y) 0 := by
    have h := (hc.mdifferentiable (by simp) 0).restrictScalars ℝ
    rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
  have hfun : (fun s : ℝ => T.real (s • c) y) = (fun z => T.act z y) ∘ L := funext fun s => by
    unfold TorusAction.real
    refine congrArg (fun z => T.act z y) (funext fun i => ?_)
    change ((s * c i : ℝ) : ℂ) = s • (c i : ℂ)
    rw [Complex.real_smul, Complex.ofReal_mul]
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin r → ℂ) L 0 :=
    L.differentiableAt.mdifferentiableAt
  rw [hfun]
  refine ⟨MDifferentiableAt.comp_of_eq (0 : ℝ) hdR hL (map_zero L), ?_⟩
  refine (mfderiv_comp_apply_of_eq (0 : ℝ) hdR hL (map_zero L) (1 : ℝ)).trans ?_
  refine congrArg (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun z => T.act z y) 0) ?_
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact hL1

omit [FiniteDimensional ℂ E] in
private theorem mfderiv_real_eq_sum (T : TorusAction E M r) (c : Fin r → ℝ) (y : M) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.real (s • c) y) 0 (1 : ℝ) =
      ∑ i, c i • T.field i y := by
  let A : (Fin r → ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun z => T.act z y) 0
  have hf : ∀ i, T.field i y = A (Pi.single i 1) := fun i => by
    have h1 := (hasMFDerivAt_real T (Pi.single i 1) y).2
    have h2 : (fun s : ℝ => T.real (s • (Pi.single i 1 : Fin r → ℝ)) y) =
        fun a : ℝ => T.real (Pi.single i a) y := funext fun s => by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2] at h1
    refine Eq.trans h1 (congrArg A (funext fun j => ?_))
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  have h3 : (fun i => (c i : ℂ)) = ∑ i, c i • (Pi.single i 1 : Fin r → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine (hasMFDerivAt_real T c y).2.trans ?_
  change A (fun i => (c i : ℂ)) = _
  rw [h3, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hf, map_smul]

/-- A combination of the generating fields that vanishes identically is trivial, because the torus
acts effectively. -/
private theorem eq_zero_of_sum_field_eq_zero (T : TorusAction E M r) {c : Fin r → ℝ}
    (h : ∀ x, ∑ i, c i • T.field i x = 0) : c = 0 := by
  have hconst : ∀ (x : M) (s : ℝ), T.real (s • c) x = x := fun x s => by
    have hshift : ∀ t : ℝ, (fun s : ℝ => T.real (s • c) x) =
        (fun s : ℝ => T.real (s • c) (T.real (t • c) x)) ∘ fun s => s - t := fun t =>
      funext fun s => by
        change T.act _ x = T.act _ (T.act _ x)
        rw [← T.act_add]
        refine congrArg (fun z => T.act z x) (funext fun i => ?_)
        change ((s * c i : ℝ) : ℂ) = (((s - t) * c i : ℝ) : ℂ) + ((t * c i : ℝ) : ℂ)
        push_cast; ring
    have hsub : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t := fun t =>
      (differentiableAt_id.sub_const t).mdifferentiableAt
    have hd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, E) fun s : ℝ => T.real (s • c) x := fun t => by
      rw [hshift t]
      exact MDifferentiableAt.comp_of_eq t (hasMFDerivAt_real T c _).1 (hsub t) (sub_self t)
    have hz : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.real (s • c) x) t = 0 := fun t => by
      have h1 : ∀ v : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.real (s • c) (T.real (t • c) x)) 0
          v = 0 := fun v => by
        have h2 : v = v • (1 : ℝ) := by simp
        have h3 := (mfderiv_real_eq_sum T c (T.real (t • c) x)).trans (h _)
        rw [h2]
        refine (map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
          (fun s : ℝ => T.real (s • c) (T.real (t • c) x)) 0) v (1 : ℝ)).trans ?_
        exact (congrArg (fun w : E => v • w) h3).trans (smul_zero v)
      rw [hshift t]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (mfderiv_comp_apply_of_eq t (hasMFDerivAt_real T c _).1 (hsub t) (sub_self t) v).trans
        (h1 _)
    have h0 : T.real ((0 : ℝ) • c) x = x := by
      rw [zero_smul]
      refine Eq.trans (congrArg (fun z => T.act z x) (funext fun i => ?_)) (T.act_zero x)
      exact Complex.ofReal_zero
    exact (hd.apply_eq_of_mfderiv_eq_zero hz s 0).trans h0
  funext i
  by_contra hi
  obtain ⟨k, hk⟩ := T.effective ((2 * c i)⁻¹ • c) fun x => hconst x _
  have h1 : (2 * c i)⁻¹ * c i = k i := hk i
  have hi' : c i ≠ 0 := hi
  have h2 : (2 : ℝ) * k i = 1 := by rw [← h1]; field_simp
  have h3 : (2 : ℤ) * k i = 1 := by exact_mod_cast h2
  omega

/-- An affine function of the moment map that vanishes on `M` is zero. -/
private theorem affine_eq_zero [T2Space M] [Nonempty M] {c₀ : ℝ} {c : Fin r → ℝ}
    (h : ∀ x, c₀ + ∑ i, c i * D.m i x = 0) : c₀ = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    refine eq_zero_of_sum_field_eq_zero D.T fun x => ?_
    by_contra hv
    set v : E := ∑ i, c i • D.T.field i x with hvdef
    have h1 : ∀ w : E, D.ω₀.eval₂ x v w = 0 := fun w => by
      have h2 : ∀ i ∈ Finset.univ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => c i * D.m i y) x :=
        fun i _ => (contMDiff_const.mul (D.m i).contMDiff).mdifferentiable (by simp) x
      have h3 : (fun y => ∑ i, c i * D.m i y) = fun _ => -c₀ := funext fun y => by linarith [h y]
      have h4 := mvfderiv_fun_sum h2
      rw [h3, mvfderiv_const] at h4
      have h5 : ∀ i, mvfderiv 𝓘(ℝ, E) (fun y => c i * D.m i y) x w =
          -(c i * D.ω₀.eval₂ x (D.T.field i x) w) := fun i => by
        have h6 := mvfderiv_const_smul ((D.m i).contMDiff.mdifferentiable (by simp) x) (c i)
        refine (congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ => L w) h6).trans ?_
        change c i * mvfderiv 𝓘(ℝ, E) (D.m i) x w = _
        rw [D.moment i x w]; ring
      have h7 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ => L w) h4
      have h8 : (0 : ℝ) = ∑ i, mvfderiv 𝓘(ℝ, E) (fun y => c i * D.m i y) x w :=
        (zero_apply w).symm.trans (h7.trans (map_sum (AddMonoidHom.mk'
          (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ => L w) fun _ _ => rfl) _ _))
      simp only [h5, Finset.sum_neg_distrib] at h8
      have h9 : D.ω₀.eval₂ x v w = ∑ i, c i * D.ω₀.eval₂ x (D.T.field i x) w := by
        let L : TangentSpace 𝓘(ℝ, E) x →+ ℝ := AddMonoidHom.mk' (fun a => D.ω₀.eval₂ x a w)
          fun a b => SmoothBundleForm.eval₂_add_left D.ω₀ x a b w
        have hL := map_sum L (fun i => (c i • D.T.field i x : E)) Finset.univ
        refine hL.trans (Finset.sum_congr rfl fun i _ => ?_)
        exact (SmoothBundleForm.eval₂_smul_left D.ω₀ x (c i) (D.T.field i x) w).trans
          (smul_eq_mul _ _)
      linarith
    exact (SmoothTwoForm.tames_iff.mp D.kahler.tames x v hv).ne' (h1 _)
  refine ⟨?_, hc⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  simpa [hc] using h x

end

/-! ### Moment equations -/

section

private theorem form_zero : D.form 0 = D.ω₀ := by
  simp [form, addDdc, ddc]

private theorem contMDiff_mom_zero : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℝ) ∞ (D.mom 0) := by
  have h : D.mom 0 = fun x i => D.m i x := funext fun x => funext fun i => mom_zero x i
  rw [h]
  exact contMDiff_pi_module_iff.mpr fun i => (D.m i).contMDiff

private theorem continuous_scal {β : SmoothTwoForm 𝓘(ℝ, E) M} [T2Space M] (hβ : β.IsKahlerForm E) :
    Continuous (scal β) := by
  have h : scal β = hβ.toContMDiffRiemannianMetric.scalarCurvature := funext fun x => by
    rw [scal, dite_eq_left hβ]
  rw [h]
  exact Bundle.ContMDiffRiemannianMetric.continuous_scalarCurvature _

open Bundle in
private theorem continuous_laplacian {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f) : Continuous (laplacian β f) := by
  let _ : Bundle.RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hβ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h : laplacian β f = fun x => 0 - TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) f x :=
    funext fun x => by unfold laplacian; rw [dite_eq_left hβ]
  rw [h]
  exact continuous_const.sub (TauCeti.Manifold.continuous_laplaceBeltrami hf)

/-- The weighted scalar curvature of the reference form is continuous. -/
private theorem continuous_scalPot [T2Space M] {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    Continuous (D.scalPot v 0) := by
  obtain ⟨O, hO, hPO, hvO⟩ := hv
  have hat : ∀ y, ContDiffAt ℝ ∞ v (D.mom 0 y) := fun y =>
    hvO.contDiffAt (hO.mem_nhds (hPO ⟨y, funext fun i => (mom_zero y i).symm⟩))
  have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun y => v (D.mom 0 y) := fun y =>
    ((hat y).contMDiffAt).comp y (contMDiff_mom_zero y)
  have hmom : Continuous (D.mom 0) := contMDiff_mom_zero.continuous
  have h2 : ∀ i j, Continuous fun x =>
      iteratedFDeriv ℝ 2 v (D.mom 0 x) ![Pi.single i 1, Pi.single j 1] := fun i j => by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h3 : ContinuousAt (iteratedFDeriv ℝ 2 v) (D.mom 0 x) :=
      ((hat x).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt
    have h4 : ContinuousAt (fun x => iteratedFDeriv ℝ 2 v (D.mom 0 x)) x :=
      ContinuousAt.comp (f := D.mom 0) h3 hmom.continuousAt
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin r → ℝ) ℝ
      ![Pi.single i 1, Pi.single j 1]).continuous.continuousAt).comp h4
  have h5 : ∀ i j, Continuous fun x =>
      D.ω₀.eval₂ x (D.T.field i x) (Complex.I • D.T.field j x : E) := fun i j => by
    have h6 : (fun x => D.ω₀.eval₂ x (D.T.field i x) (Complex.I • D.T.field j x : E)) =
        fun x => -mvfderiv 𝓘(ℝ, E) (D.m i) x (Complex.I • D.T.field j x : E) := funext fun x => by
      rw [D.moment i x]; ring
    rw [h6]
    exact (mdifferentiable_dc_field D.T (D.m i) j).continuous.neg
  unfold scalPot scalV
  rw [form_zero]
  refine ((hcomp.continuous.mul (continuous_scal D.kahler)).add
    (continuous_const.mul (continuous_laplacian D.kahler (hcomp.of_le (by simp))))).add ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h2 i j).mul (h5 i j)

variable (D) in
/-- The affine function with coefficients `a` of the moment map of the reference form. -/
private def aff (a : ℝ × (Fin r → ℝ)) (x : M) : ℝ := a.1 + ∑ i, a.2 i * D.mom 0 x i

private theorem continuous_aff (a : ℝ × (Fin r → ℝ)) : Continuous (aff D a) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp contMDiff_mom_zero.continuous))

private theorem aff_add (a b : ℝ × (Fin r → ℝ)) (x : M) :
    aff D (a + b) x = aff D a x + aff D b x := by
  simp only [aff, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem aff_smul (s : ℝ) (a : ℝ × (Fin r → ℝ)) (x : M) :
    aff D (s • a) x = s * aff D a x := by
  simp only [aff, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

private theorem intPow_eq_add [CompactSpace M] (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g h : M → ℝ}
    (hf : Continuous f) (hg : Continuous g) (H : ∀ x, h x = f x + g x) :
    intPow β h = intPow β f + intPow β g :=
  (congrArg _ (funext H)).trans (intPow_add β hf hg)

private theorem intPow_eq_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) {f h : M → ℝ} (s : ℝ)
    (H : ∀ x, h x = s * f x) : intPow β h = s * intPow β f :=
  (congrArg _ (funext H)).trans (intPow_const_mul β s f)

/-- A continuous function on `M` as a functional on affine functions. -/
private def affFunctional [CompactSpace M] {F : M → ℝ} (hF : Continuous F) :
    ℝ × (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun a := intPow D.ω₀ fun x => F x * aff D a x
  map_add' a b := intPow_eq_add D.ω₀ (hF.mul (continuous_aff a)) (hF.mul (continuous_aff b))
    fun x => by simp only [Pi.mul_apply, aff_add]; ring
  map_smul' s a := intPow_eq_mul D.ω₀ s fun x => by simp only [aff_smul]; ring

/-- Moment equations against all affine functions have exactly one affine solution. -/
private theorem existsUnique_moments [T2Space M] [CompactSpace M] [Nonempty M]
    (hn : 0 < finrank ℂ E)
    {F W : M → ℝ} (hF : Continuous F) (hW : Continuous W) (hW0 : ∀ x, 0 < W x) :
    ∃! a : ℝ × (Fin r → ℝ), ∀ b,
      intPow D.ω₀ (fun x => (F x - W x * aff D a x) * aff D b x) = 0 := by
  let G : ℝ × (Fin r → ℝ) →ₗ[ℝ] Module.Dual ℝ (ℝ × (Fin r → ℝ)) :=
    { toFun := fun a => affFunctional (D := D) (hW.mul (continuous_aff (D := D) a))
      map_add' := fun a b => LinearMap.ext fun c =>
        intPow_eq_add D.ω₀ ((hW.mul (continuous_aff a)).mul (continuous_aff c))
          ((hW.mul (continuous_aff b)).mul (continuous_aff c))
          fun x => by simp only [Pi.mul_apply, aff_add]; ring
      map_smul' := fun s a => LinearMap.ext fun c =>
        intPow_eq_mul D.ω₀ s fun x => by simp only [Pi.mul_apply, aff_smul]; ring }
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).mpr fun a ha => ?_
    by_contra hne
    have h1 : intPow D.ω₀ (fun x => W x * aff D a x * aff D a x) = 0 :=
      congrArg (fun L : Module.Dual ℝ (ℝ × (Fin r → ℝ)) => L a) ha
    have h2 : ∃ x, aff D a x ≠ 0 := by
      by_contra! h3
      have h4 := affine_eq_zero (D := D) (c₀ := a.1) (c := a.2) fun x => by
        have h5 := h3 x
        simpa only [aff, mom_zero] using h5
      exact hne (Prod.ext h4.1 h4.2)
    obtain ⟨x, hx⟩ := h2
    refine (intPow_pos hn D.kahler ((hW.mul (continuous_aff a)).mul (continuous_aff a))
      (fun y => ?_) (x₀ := x) ?_).ne' h1
    · rw [mul_assoc]; exact mul_nonneg (hW0 y).le (mul_self_nonneg _)
    · rw [mul_assoc]; exact mul_pos (hW0 x) (mul_self_pos.mpr hx)
  have hsurj : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := ℝ × (Fin r → ℝ))).symm).mp hinj
  have hiff : ∀ a, (∀ b, intPow D.ω₀ (fun x => (F x - W x * aff D a x) * aff D b x) = 0) ↔
      G a = affFunctional (D := D) hF := fun a => by
    refine Iff.trans (forall_congr' fun b => ?_) LinearMap.ext_iff.symm
    have h1 : intPow D.ω₀ (fun x => F x * aff D b x) =
        intPow D.ω₀ (fun x => (F x - W x * aff D a x) * aff D b x) +
          intPow D.ω₀ (fun x => W x * aff D a x * aff D b x) :=
      intPow_eq_add D.ω₀ ((hF.sub (hW.mul (continuous_aff a))).mul (continuous_aff b))
        ((hW.mul (continuous_aff a)).mul (continuous_aff b)) fun x => by ring
    change _ ↔ intPow D.ω₀ (fun x => W x * aff D a x * aff D b x) =
      intPow D.ω₀ (fun x => F x * aff D b x)
    rw [h1]
    constructor <;> intro h <;> linarith
  obtain ⟨a, ha⟩ := hsurj (affFunctional (D := D) hF)
  exact ⟨a, (hiff a).mpr ha, fun a' ha' => hinj (((hiff a').mp ha').trans ha.symm)⟩

private theorem affineBalanced_iff [T2Space M] {v w : (Fin r → ℝ) → ℝ} (a : ℝ × (Fin r → ℝ)) :
    (D.AffineBalanced v fun y => w y * (a.1 + ∑ i, a.2 i * y i)) ↔
      ∀ b, intPow D.ω₀ (fun x =>
        (D.scalPot v 0 x - w (D.mom 0 x) * aff D a x) * aff D b x) = 0 := by
  have hfac : ((finrank ℂ E).factorial : ℝ)⁻¹ ≠ 0 := by positivity
  unfold AffineBalanced intDiv
  constructor
  · intro h b
    exact (mul_eq_zero.mp (h b.1 b.2)).resolve_left hfac
  · intro h c₀ c
    exact mul_eq_zero.mpr (Or.inr (h (c₀, c)))

private theorem existsUnique_affine_aux [T2Space M] [CompactSpace M] [Nonempty M]
    (hn : 0 < finrank ℂ E) {v w : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hw : D.IsPosWeight w) :
    ∃! c : ℝ × (Fin r → ℝ), D.AffineBalanced v fun y => w y * (c.1 + ∑ i, c.2 i * y i) := by
  have hmem : ∀ x, D.mom 0 x ∈ D.polytope := fun x => ⟨x, funext fun i => (mom_zero x i).symm⟩
  obtain ⟨O, hO, hPO, hwO⟩ := hw.1
  have hW : Continuous fun x => w (D.mom 0 x) :=
    hwO.continuousOn.comp_continuous contMDiff_mom_zero.continuous fun x => hPO (hmem x)
  simp only [affineBalanced_iff]
  exact existsUnique_moments hn (continuous_scalPot hv.1) hW fun x => hw.2 _ (hmem x)

private theorem affine_unique_aux [T2Space M] [CompactSpace M] [Nonempty M] (hn : 0 < finrank ℂ E)
    {c₀ c₀' : ℝ} {c c' : Fin r → ℝ}
    (hb : D.AffineBalanced (fun _ => 1) fun y => c₀ + ∑ i, c i * y i)
    (hb' : D.AffineBalanced (fun _ => 1) fun y => c₀' + ∑ i, c' i * y i) : c₀ = c₀' ∧ c = c' := by
  have h1 := (existsUnique_affine_aux hn (isPosWeight_one D) (isPosWeight_one D)).unique
    (y₁ := (c₀, c)) (y₂ := (c₀', c')) (by simpa only [one_mul] using hb)
    (by simpa only [one_mul] using hb')
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

end

/-! ### Affine functions and their derivatives -/

section

/-- The derivative of an affine function of differentiable functions. -/
private theorem mvfderiv_affine {f : Fin r → M → ℝ} {x : M}
    (hf : ∀ i, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f i) x) (c₀ : ℝ) (c : Fin r → ℝ) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y => c₀ + ∑ i, c i * f i y) x w =
      ∑ i, c i * mvfderiv 𝓘(ℝ, E) (f i) x w := by
  have h0 : (fun y => c₀ + ∑ i, c i * f i y) = fun y => (∑ i, c i • f i y) + c₀ :=
    funext fun y => add_comm _ _
  have h1 : ∀ i ∈ Finset.univ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => c i • f i y) x :=
    fun i _ => mdifferentiableAt_const.mul (hf i)
  rw [h0, mvfderiv_add_const, mvfderiv_fun_sum h1]
  refine (map_sum (AddMonoidHom.mk' (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ => L w)
    fun _ _ => rfl) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ => L w) (mvfderiv_const_smul (hf i) (c i))

private theorem eval_sum_left (β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (c : Fin r → ℝ)
    (ξ : Fin r → E) (w : E) :
    β.eval₂ x (∑ i, (c i : ℂ) • ξ i) w = ∑ i, c i * β.eval₂ x (ξ i) w := by
  let L : TangentSpace 𝓘(ℝ, E) x →+ ℝ := AddMonoidHom.mk' (fun a => β.eval₂ x a w)
    fun a b => SmoothBundleForm.eval₂_add_left β x a b w
  refine (map_sum L (fun i => ((c i : ℂ) • ξ i : E)) Finset.univ).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  have h : ((c i : ℂ) • ξ i : E) = c i • ξ i := Complex.coe_smul _ _
  refine (congrArg L h).trans ?_
  exact (SmoothBundleForm.eval₂_smul_left β x (c i) (ξ i) w).trans (smul_eq_mul _ _)

private theorem mdifferentiable_mom (u : SmoothFun E M) (i : Fin r) :
    MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) fun y => D.mom u y i := fun x =>
  ((D.m i).contMDiff.mdifferentiable (by simp) x).add
    (mdifferentiableAt_const.mul (mdifferentiable_dc_field D.T u i x))

end

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The moment map `m_u` is a moment map of the form `ω_u`. -/
theorem mvfderiv_mom (u : D.Pot) (i : Fin r) (x : M) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y => D.mom u.1 y i) x w = -(D.form u.1).eval₂ x (D.T.field i x) w := by
  exact mvfderiv_mom' u i x w

/-- A form and its pullback under a biholomorphic map have the same scalar curvature. -/
theorem scal_pullback (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) {β β' : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E)
    (h : ∀ x (y z : E), β.eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) = β'.eval₂ x y z) (x : M) :
    scal β' x = scal β (g x) :=
  scal_pullback_aux g hβ h x

omit [ConnectedSpace M] in
/-- The pullback of an extremal form under a biholomorphic map is extremal. -/
theorem IsExtremal.pullback (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) {β β' : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E)
    (h : ∀ x (y z : E), β.eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) = β'.eval₂ x y z) (hE : IsExtremal β) : IsExtremal β' := by
  obtain ⟨ξ, hξ, hd⟩ := hE
  have hinv : ∀ x, (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) g x).IsInvertible := fun x =>
    g.isLocalDiffeomorph.isInvertible_mfderiv (by simp) x
  refine ⟨VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) g ξ,
    ContMDiff.mpullback_vectorField (m := ∞) (n := ∞) hξ g.contMDiff hinv (by simp), fun x w => ?_⟩
  have hs : scal β' = scal β ∘ g := funext fun y => scal_pullback_aux g hβ h y
  have hdg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) g ξ x : E) =
      ξ (g x) :=
    (mfderiv_real_apply g x _).trans ((hinv x).self_apply_inverse _)
  rw [hs]
  refine (mvfderiv_comp_apply x ((contMDiff_scal hβ).mdifferentiable (by simp) (g x))
    ((contMDiff_real g).mdifferentiable (by simp) x) w).trans ?_
  refine (hd (g x) _).trans (congrArg Neg.neg ?_)
  refine Eq.trans ?_ (h x _ w)
  exact congrArg (fun v => β.eval₂ (g x) v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x w)) hdg.symm

/-- A form in the class that is invariant under a maximal torus becomes, after pullback, the form of an
invariant potential. -/
theorem exists_pot_of_preserves (hn : 0 < finrank ℂ E) (hK : MaximalToriConjugate D)
    {u : SmoothFun E M} (hu : (D.form u).IsKahlerForm E) {r' : ℕ} {S : TorusAction E M r'}
    (hS : S.IsReduced) (hS' : S.IsMaximal) (hSu : S.Preserves (D.form u)) :
    ∃ (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (u' : D.Pot), ∀ x (y z : E),
      (D.form u).eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) =
        (D.form u'.1).eval₂ x y z := by
  obtain ⟨g, u', hinv, h⟩ := exists_pot_aux hK hS hS' hSu
  exact ⟨g, ⟨u', isKahlerForm_of_pullback g hu h, hinv⟩, h⟩

/-- For the weight `1` the weighted scalar curvature is the scalar curvature. -/
theorem scalPot_one (u : D.Pot) (x : M) : D.scalPot (fun _ => 1) u.1 x = scal (D.form u.1) x := by
  have h : iteratedFDeriv ℝ 2 (fun _ : Fin r → ℝ => (1 : ℝ)) = 0 :=
    iteratedFDeriv_const_of_ne two_ne_zero 1
  have hl : laplacian (D.form u.1) (fun _ => (1 : ℝ)) x = 0 := by
    unfold laplacian
    split_ifs with h
    · simp
    · rfl
  simp [scalPot, scalV, hl, h]

/-- An affine function of the moment map with the affine moments of the scalar curvature is the one of
the moment equations. -/
theorem affine_unique (hn : 0 < finrank ℂ E) {c₀ c₀' : ℝ} {c c' : Fin r → ℝ}
    (hb : D.AffineBalanced (fun _ => 1) fun y => c₀ + ∑ i, c i * y i)
    (hb' : D.AffineBalanced (fun _ => 1) fun y => c₀' + ∑ i, c' i * y i) : c₀ = c₀' ∧ c = c' := by
  exact affine_unique_aux hn hb hb'

/-- The affine function `ℓ` with `q = w ℓ` exists and is unique. -/
theorem existsUnique_affine (hn : 0 < finrank ℂ E) {v w : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v)
    (hw : D.IsPosWeight w) :
    ∃! c : ℝ × (Fin r → ℝ), D.AffineBalanced v fun y => w y * (c.1 + ∑ i, c.2 i * y i) := by
  exact existsUnique_affine_aux hn hv hw

private theorem isWeight_affine (c₀ : ℝ) (c : Fin r → ℝ) :
    D.IsWeight fun y => c₀ + ∑ i, c i * y i := by
  simpa only [one_mul] using (isPosWeight_one D).1.mul_affine c₀ c

/-- If the scalar curvature of an invariant metric is an affine function of the moment map, this
function satisfies the moment equations. -/
private theorem affineBalanced_of_isSolution (hF : FutakiIdentity D) {q : (Fin r → ℝ) → ℝ}
    (hq : D.IsWeight q) {u : D.Pot} (hu : D.IsSolution (fun _ => 1) q u) :
    D.AffineBalanced (fun _ => 1) q := fun c₀ c => by
  rw [← hF (fun _ => 1) q (isPosWeight_one D) hq c₀ c u]
  have h : (fun x => (D.scalPot (fun _ => 1) u.1 x - q (D.mom u.1 x)) *
      (c₀ + ∑ i, c i * D.mom u.1 x i)) = fun _ => 0 * 0 := funext fun x => by
    rw [hu x, sub_self, zero_mul, zero_mul]
  rw [h]
  unfold intDiv intPow
  rw [integralTopForm_mul_smul, zero_mul, mul_zero]

/-- An extremal metric in the class gives an invariant solution for some affine function. The
scalar curvatures correspond under a map of `M`. -/
private theorem exists_solution_of_isExtremal (hn : 0 < finrank ℂ E)
    (hC : CalabiSymmetry D) (hK : MaximalToriConjugate D) (hE : ExtremalAffine D)
    {u : SmoothFun E M} (hu : (D.form u).IsKahlerForm E) (hex : IsExtremal (D.form u)) :
    ∃ (g : M → M) (u' : D.Pot) (c₀ : ℝ) (c : Fin r → ℝ),
      (∀ x, scal (D.form u'.1) x = scal (D.form u) (g x)) ∧
      D.IsSolution (fun _ => 1) (fun y => c₀ + ∑ i, c i * y i) u' := by
  obtain ⟨r', S, hS, hS', hSu⟩ := hC u hu hex
  obtain ⟨g, u', hg⟩ := exists_pot_of_preserves hn hK hu hS hS' hSu
  obtain ⟨c₀, c, hc⟩ := hE u' (IsExtremal.pullback g hu hg hex)
  exact ⟨g, u', c₀, c, fun x => scal_pullback g hu hg x, fun x => (scalPot_one u' x).trans (hc x)⟩

private theorem isExtremal_of_isSolution {c₀ : ℝ} {c : Fin r → ℝ} {u : D.Pot}
    (hu : D.IsSolution (fun _ => 1) (fun y => c₀ + ∑ i, c i * y i) u) :
    IsExtremal (D.form u.1) := by
  have hs : scal (D.form u.1) = fun x => c₀ + ∑ i, c i * D.mom u.1 x i := funext fun x =>
    (scalPot_one u x).symm.trans (hu x)
  refine ⟨fun x => ∑ i, (c i : ℂ) • D.T.field i x, ?_, fun x w => ?_⟩
  · let ξ : Fin r → (x : M) → TangentSpace 𝓘(ℂ, E) x := fun i x => D.T.field i x
    have h1 : ∀ i, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
        (fun x => (⟨x, ξ i x⟩ : TangentBundle 𝓘(ℂ, E) M)) := fun i => contMDiff_field D.T i
    have h2 := ContMDiff.sum_section (s := Finset.univ) (t := fun i => (c i : ℂ) • ξ i)
      fun i _ => (h1 i).const_smul_section
    exact h2
  · rw [hs]
    refine (mvfderiv_affine (fun i => mdifferentiable_mom u.1 i x) c₀ c w).trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg (eval_sum_left (D.form u.1) x c _ w)).symm
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mvfderiv_mom u i x w]; ring

private theorem isExtremal_of_const {β : SmoothTwoForm 𝓘(ℝ, E) M} {k : ℝ} (h : ∀ x, scal β x = k) :
    IsExtremal β := by
  refine ⟨fun _ => 0, Bundle.contMDiff_zeroSection ℂ (TangentSpace 𝓘(ℂ, E)), fun x w => ?_⟩
  have h1 : scal β = fun _ => k := funext h
  rw [h1]
  refine Eq.trans ?_ (neg_eq_zero.mpr (SmoothBundleForm.eval₂_zero_left β x w)).symm
  rw [mvfderiv_const]; rfl

private theorem isWeight_const (k : ℝ) : D.IsWeight fun _ => k :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩

/-- An invariant solution with a constant right side has the average scalar curvature. -/
private theorem eq_scalAverage (hn : 0 < finrank ℂ E) (hF : FutakiIdentity D) {k : ℝ} {u : D.Pot}
    (hu : D.IsSolution (fun _ => 1) (fun _ => k) u) : k = D.scalAverage := by
  have hfac : ((finrank ℂ E).factorial : ℝ)⁻¹ ≠ 0 := by positivity
  let z : D.Pot := ⟨0, by
    have h : addDdc D.ω₀ 0 = D.ω₀ := form_zero
    rw [h]; exact D.kahler, fun _ _ => rfl⟩
  have hz : ∀ x, D.scalPot (fun _ => 1) 0 x = scal D.ω₀ x := fun x =>
    (scalPot_one z x).trans (congrArg (scal · x) form_zero)
  have h1 : intPow D.ω₀ (fun x => scal D.ω₀ x + -k) = 0 := by
    refine Eq.trans (congrArg _ (funext fun x => ?_)) ((mul_eq_zero.mp
      (affineBalanced_of_isSolution hF (isWeight_const k) hu 1 0)).resolve_left hfac)
    rw [hz]
    simp [sub_eq_add_neg]
  have hc := continuous_scal D.kahler
  have h2 : intPow D.ω₀ (scal D.ω₀) =
      intPow D.ω₀ (fun x => scal D.ω₀ x + -k) + intPow D.ω₀ fun _ => k :=
    intPow_eq_add D.ω₀ (hc.add continuous_const) continuous_const fun x => by ring
  have h3 : (intPow D.ω₀ fun _ => k) = k * D.vol :=
    intPow_eq_mul D.ω₀ k fun x => (mul_one k).symm
  have hV : 0 < D.vol := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    exact intPow_pos hn D.kahler continuous_const (fun _ => zero_le_one) (x₀ := x) one_pos
  rw [scalAverage, h2, h1, h3]
  field_simp
  ring

/-- A metric of constant scalar curvature in the class gives an invariant one. -/
private theorem exists_solution_of_const (hn : 0 < finrank ℂ E) (hF : FutakiIdentity D)
    (hC : CalabiSymmetry D) (hK : MaximalToriConjugate D) (hE : ExtremalAffine D)
    (h : ∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ ∃ k : ℝ, ∀ x, scal (D.form u) x = k) :
    ∃ u, D.IsSolution (fun _ => 1) (fun _ => D.scalAverage) u := by
  obtain ⟨u, hu, k, hk⟩ := h
  obtain ⟨g, u', -, -, hg, -⟩ :=
    exists_solution_of_isExtremal hn hC hK hE hu (isExtremal_of_const hk)
  have h1 : D.IsSolution (fun _ => 1) (fun _ => k) u' := fun x =>
    (scalPot_one u' x).trans ((hg x).trans (hk _))
  rw [← eq_scalAverage hn hF h1]
  exact ⟨u', h1⟩

/-- The passage from arbitrary to invariant extremal metrics. -/
theorem exists_isExtremal_iff_isSolution (hn : 0 < finrank ℂ E) (hF : FutakiIdentity D)
    (hC : CalabiSymmetry D) (hK : MaximalToriConjugate D) (hE : ExtremalAffine D) {c₀ : ℝ}
    {c : Fin r → ℝ} (hb : D.AffineBalanced (fun _ => 1) fun y => c₀ + ∑ i, c i * y i) :
    (∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ IsExtremal (D.form u)) ↔
      ∃ u, D.IsSolution (fun _ => 1) (fun y => c₀ + ∑ i, c i * y i) u := by
  constructor
  · rintro ⟨u, hu, hex⟩
    obtain ⟨-, u', b₀, b, -, hsol⟩ := exists_solution_of_isExtremal hn hC hK hE hu hex
    obtain ⟨rfl, rfl⟩ := affine_unique hn hb
      (affineBalanced_of_isSolution hF (isWeight_affine b₀ b) hsol)
    exact ⟨u', hsol⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.1, u.kahler, isExtremal_of_isSolution hu⟩

/-- The passage from arbitrary to invariant metrics of constant scalar curvature. -/
theorem exists_const_scal_iff_isSolution (hn : 0 < finrank ℂ E) (hF : FutakiIdentity D)
    (hC : CalabiSymmetry D) (hK : MaximalToriConjugate D) (hE : ExtremalAffine D) :
    (∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ ∃ k : ℝ, ∀ x, scal (D.form u) x = k) ↔
      ∃ u, D.IsSolution (fun _ => 1) (fun _ => D.scalAverage) u := by
  refine ⟨exists_solution_of_const hn hF hC hK hE, ?_⟩
  rintro ⟨u, hu⟩
  exact ⟨u.1, u.kahler, D.scalAverage, fun x => (scalPot_one u x).symm.trans (hu x)⟩

/-- A metric of constant scalar curvature forces all affine moment equations for the constant
`R`. -/
theorem affineBalanced_of_const_scal (hn : 0 < finrank ℂ E) (hF : FutakiIdentity D)
    (hC : CalabiSymmetry D) (hK : MaximalToriConjugate D) (hE : ExtremalAffine D)
    (h : ∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ ∃ k : ℝ, ∀ x, scal (D.form u) x = k) :
    D.AffineBalanced (fun _ => 1) fun _ => D.scalAverage := by
  obtain ⟨u, hu⟩ := exists_solution_of_const hn hF hC hK hE h
  exact affineBalanced_of_isSolution hF (isWeight_const _) hu

end KahlerTorus

/-- The normalized smooth ray of a test configuration is unique. -/
theorem Test.isNormalizedRay_unique [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hn : 0 < finrank ℂ E) (𝒳 : Test D) {P P' : ℝ → D.Pot} (hP : 𝒳.IsNormalizedRay P)
    (hP' : 𝒳.IsNormalizedRay P') (s : ℝ) (hs : 0 ≤ s) : P s = P' s := by
  obtain ⟨h0, c, hc⟩ := hP s hs
  obtain ⟨h0', c', hc'⟩ := hP' s hs
  have h1 := energy_add_const hn (P s) (P' s) (c - c') fun x => by rw [hc, hc']; ring
  rw [h0, h0'] at h1
  refine Pot.ext (ContMDiffMap.ext fun x => ?_)
  rw [hc, hc']
  linarith

end WeightedYTD
