/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
module

public import WeightedYTD.Proofs.FujitaIdeal
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Kähler classes on equivariant models

A Kähler class on a model to which the torus lifts contains an invariant Kähler form with a normalized
moment map, so it is the class of a test configuration.
-/

/-! The lemmas in this part are private to the module. -/

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### The operator `dd^c` in charts, under holomorphic maps and under integrals -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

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
private theorem eval_ddc (u : SmoothFun E M) (x : M) (v w : E) :
    (ddc u).eval₂ x v w = Real.pi⁻¹ * (realIDelDelBar E u).eval₂ x v w := by
  exact (SmoothForm.eval₂_smul _ _ x v w).trans (smul_eq_mul _ _)

/-- Pullback along a holomorphic map commutes with `i ∂∂bar`. The proof is the one of
`mpullback_realIDelDelBar` in PaperLib. -/
private theorem realIDelDelBar_comp {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (φ : SmoothFun E' N) :
    SmoothForm.mpullback f hfR (realIDelDelBar E' φ) = realIDelDelBar E (φ.comp ⟨f, hfR⟩) := by
  have h1 : SmoothForm.mpullback f hfR (realHalfDC E' φ) = realHalfDC E (φ.comp ⟨f, hfR⟩) := by
    ext x v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
    have h2 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := funext fun i => by fin_cases i; rfl
    rw [h2, realHalfDC_apply,
      ← (hf.mdifferentiableAt (by simp)).mfderiv_ofComplexManifold_apply (v 0)]
    congr 1
    exact (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) _).symm
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1, h1, realIDelDelBar_def]


omit [FiniteDimensional ℂ E] in
/-- The form `dd^c u` at the centre of a chart. -/
private theorem ddc_eval_chart (u : SmoothFun E M) (x : M) (v w : E) :
    (ddc u).eval₂ x v w = Real.pi⁻¹ * (2⁻¹ *
      (fderiv ℝ (fderiv ℝ (inChart u x)) (extChartAt 𝓘(ℝ, E) x x) w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ (inChart u x)) (extChartAt 𝓘(ℝ, E) x x) v (Complex.I • w))) := by
  have h := realIDelDelBar_inChartAt u x (mem_extChartAt_target x) v w
  rw [RoughForm.inChartAt_extChartAt_self] at h
  rw [eval_ddc]
  exact congrArg (Real.pi⁻¹ * ·) ((SmoothBundleForm.eval₂_apply (realIDelDelBar E u) x v w).trans h)

omit [FiniteDimensional ℂ E] in
/-- The form `dd^c u` at a point depends only on `u` near the point. -/
private theorem ddc_congr {u u' : SmoothFun E M} {x : M} (h : u =ᶠ[𝓝 x] u') (v w : E) :
    (ddc u).eval₂ x v w = (ddc u').eval₂ x v w := by
  have h1 : inChart u x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] inChart u' x := by
    have h2 : Tendsto (extChartAt 𝓘(ℝ, E) x).symm (𝓝 (extChartAt 𝓘(ℝ, E) x x)) (𝓝 x) := by
      have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x).tendsto
      rwa [extChartAt_to_inv] at h3
    exact h2.eventually h
  rw [ddc_eval_chart, ddc_eval_chart, h1.fderiv.fderiv_eq]

omit [FiniteDimensional ℂ E] in
private theorem ddc_sub_eval (u u' : SmoothFun E M) (x : M) (v w : E) :
    (ddc (u - u')).eval₂ x v w = (ddc u).eval₂ x v w - (ddc u').eval₂ x v w := by
  have h : ddc (u - u') = ddc u - ddc u' := by simp only [ddc, map_sub, smul_sub]
  rw [h]
  exact SmoothBundleForm.eval₂_sub _ _ _ _ _

omit [FiniteDimensional ℂ E] in
private theorem ddc_add_eval (u u' : SmoothFun E M) (x : M) (v w : E) :
    (ddc (u + u')).eval₂ x v w = (ddc u).eval₂ x v w + (ddc u').eval₂ x v w := by
  have h : ddc (u + u') = ddc u + ddc u' := by simp only [ddc, map_add, smul_add]
  rw [h]
  exact SmoothBundleForm.eval₂_add _ _ _ _ _

/-- Pullback along a holomorphic map commutes with `dd^c`. -/
private theorem ddc_comp_eval {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (u : SmoothFun E' N) (x : M) (v w : E) :
    (ddc (u.comp ⟨f, hfR⟩ : SmoothFun E M)).eval₂ x v w =
      (ddc u).eval₂ (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) := by
  refine (eval_ddc _ x v w).trans ((congrArg (Real.pi⁻¹ * ·) ?_).trans (eval_ddc u (f x) _ _).symm)
  rw [← realIDelDelBar_comp hf hfR u]
  exact SmoothForm.eval₂_mpullback f hfR (realIDelDelBar E' u) x v w

/-- The partial derivative of a smooth family is a smooth family. -/
private theorem contDiffOn_partial {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} (hU : IsOpen U) {h : V → ℝ → W}
    (hh : ContDiffOn ℝ ∞ (Function.uncurry h) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun q t => fderiv ℝ (fun q => h q t) q) (U ×ˢ Set.univ) := by
  have hopen : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fun p : V × ℝ => (fderiv ℝ (Function.uncurry h) p).comp
      (ContinuousLinearMap.inl ℝ V ℝ)) (U ×ˢ Set.univ) :=
    (hh.fderiv_of_isOpen hopen (by simp)).clm_comp contDiffOn_const
  refine h1.congr fun p hp => ?_
  have h2 : HasFDerivAt (Function.uncurry h) (fderiv ℝ (Function.uncurry h) p) (p.1, p.2) :=
    ((hh.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact (h2.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv

private theorem fderiv_integral {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} (hU : IsOpen U) {h : V → ℝ → W}
    (hh : ContDiffOn ℝ ∞ (Function.uncurry h) (U ×ˢ Set.univ)) {q : V} (hq : q ∈ U) :
    fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, h q t) q =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun q => h q t) q :=
  (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hq)
    ((hh.mono (Set.prod_mono subset_rfl (Set.subset_univ _))).of_le (by simp))).fderiv

private theorem continuous_family {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} {h : V → ℝ → W}
    (hh : ContDiffOn ℝ ∞ (Function.uncurry h) (U ×ˢ Set.univ)) {z : V} (hz : z ∈ U) :
    Continuous fun t => h z t :=
  continuousOn_univ.1 (hh.continuousOn.comp (f := fun t : ℝ => (z, t))
    (by fun_prop) fun t _ => ⟨hz, trivial⟩)

/-- The second derivative of a parametric integral. -/
private theorem fderiv_fderiv_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}
    (hU : IsOpen U) {f : V → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ Set.univ))
    {z : V} (hz : z ∈ U) (a b : V) :
    fderiv ℝ (fderiv ℝ fun q => ∫ t in (0 : ℝ)..1, f q t) z a b =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ fun q => f q t) z a b ∧
    Continuous fun t => fderiv ℝ (fderiv ℝ fun q => f q t) z a b := by
  have hf1 := contDiffOn_partial hU hf
  have hc2 : Continuous fun t => fderiv ℝ (fderiv ℝ fun q => f q t) z :=
    continuous_family (contDiffOn_partial hU hf1) hz
  have hca : Continuous fun t => fderiv ℝ (fderiv ℝ fun q => f q t) z a :=
    hc2.clm_apply continuous_const
  refine ⟨?_, hca.clm_apply continuous_const⟩
  have h1 : fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, f q t) =ᶠ[𝓝 z]
      fun q => ∫ t in (0 : ℝ)..1, fderiv ℝ (fun q => f q t) q := by
    filter_upwards [hU.mem_nhds hz] with q hq
    exact fderiv_integral hU hf hq
  rw [h1.fderiv_eq, fderiv_integral hU hf1 hz,
    ContinuousLinearMap.intervalIntegral_apply (hc2.intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply (hca.intervalIntegrable _ _)]

omit [FiniteDimensional ℂ E] in
/-- The mean `∫₀¹ g(t, x) dt` of a smooth family, and its form `dd^c`. -/
private theorem exists_mean {g : ℝ → SmoothFun E M}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => g p.1 p.2) :
    ∃ m : SmoothFun E M, (∀ x, m x = ∫ t in (0 : ℝ)..1, g t x) ∧ ∀ x (v w : E),
      (ddc m).eval₂ x v w = ∫ t in (0 : ℝ)..1, (ddc (g t)).eval₂ x v w ∧
        Continuous fun t => (ddc (g t)).eval₂ x v w := by
  have hflat : ∀ x₀ : M, ContDiffOn ℝ ∞
      (Function.uncurry fun (q : E) (t : ℝ) => g t ((extChartAt 𝓘(ℝ, E) x₀).symm q))
      ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ) := by
    intro x₀
    refine contMDiffOn_iff_contDiffOn.1 ?_
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : E × ℝ => q.2)
        ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ) := contDiff_snd.contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (fun q : E × ℝ => q.1)
        ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ) := contDiff_fst.contMDiff.contMDiffOn
    exact hg.comp_contMDiffOn
      (h1.prodMk ((contMDiffOn_extChartAt_symm x₀).comp h2 fun q hq => hq.1))
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x => ∫ t in (0 : ℝ)..1, g t x := by
    intro x₀
    have h1 := ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
      (f := fun (q : E) (t : ℝ) => g t ((extChartAt 𝓘(ℝ, E) x₀).symm q)) (a := 0) (b := 1)
      (isOpen_extChartAt_target x₀)
      ((hflat x₀).mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
    have h2 := (h1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).contMDiffAt.comp x₀
        (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hx]
  refine ⟨⟨_, hsm⟩, fun x => rfl, fun x v w => ?_⟩
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hU := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x
  obtain ⟨h1, h2⟩ := fderiv_fderiv_integral hU (hflat x) hz w (Complex.I • v)
  obtain ⟨h3, h4⟩ := fderiv_fderiv_integral hU (hflat x) hz v (Complex.I • w)
  have h5 : ∀ t, (ddc (g t)).eval₂ x v w = Real.pi⁻¹ * (2⁻¹ *
      (fderiv ℝ (fderiv ℝ fun q => g t ((extChartAt 𝓘(ℝ, E) x).symm q))
          (extChartAt 𝓘(ℝ, E) x x) w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ fun q => g t ((extChartAt 𝓘(ℝ, E) x).symm q))
          (extChartAt 𝓘(ℝ, E) x x) v (Complex.I • w))) := fun t => ddc_eval_chart (g t) x v w
  simp only [h5]
  refine ⟨?_, continuous_const.mul (continuous_const.mul (h2.sub h4))⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h2.intervalIntegrable _ _) (h4.intervalIntegrable _ _), ← h1, ← h3]
  exact ddc_eval_chart _ x v w

namespace Cylinder

/-- The point `(z, x)`. -/
private def pt (z : ℂ) (x : M) : Cylinder M := (z, x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem extChartAt_eq (z : ℂ) (x : M) :
    extChartAt 𝓘(ℝ, ℂ × E) (pt z x) =
      (PartialEquiv.refl ℂ).prod (extChartAt 𝓘(ℝ, E) x) := by
  rw [modelWithCornersSelf_prod]
  exact (extChartAt_prod (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) ((z, x) : ℂ × M)).trans
    (by rw [extChartAt_model_space_eq_id])

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The derivative of a map to `ℂ × M` is given by the derivatives of its components. -/
private theorem hasMFDerivAt_pt {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {f : N → ℂ} {g : N → M} {y : N} {f' : V →L[ℝ] ℂ}
    {g' : V →L[ℝ] E} (hf : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) f y f')
    (hg : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) g y g') :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ × E) (fun y => pt (f y) (g y)) y (f'.prod g') := by
  rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
  exact hf.prodMk hg

/-- The derivative of a map on `ℂ × M` along the first factor. -/
private theorem mfderiv_line {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {f : Cylinder M → N}
    (hf : ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) ∞ f) (z c : ℂ) (x : M) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t : ℝ => f (pt (z + t • c) x)) 0 (1 : ℝ) : V) =
      mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x) ((c, 0) : ℂ × E) := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add z
  have h2 := hasMFDerivAt_pt h1.hasFDerivAt.hasMFDerivAt
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) x (0 : ℝ))
  have h3 := mfderiv_comp_apply_of_eq (y := pt z x) (0 : ℝ) (hf.mdifferentiableAt (by simp))
    h2.mdifferentiableAt (by simp) (1 : ℝ)
  refine h3.trans (congrArg (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x)) ?_)
  rw [h2.mfderiv]
  exact Prod.ext (one_smul ℝ c) rfl

/-- The derivative of a map on `ℂ × M` along the slice `{z} × M`. -/
private theorem mfderiv_slice {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {f : Cylinder M → N}
    (hf : ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) ∞ f) (z : ℂ) (x : M) (w : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun y => f (pt z y)) x w : V) =
      mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x) ((0, w) : ℂ × E) := by
  have h2 := hasMFDerivAt_pt (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) z x)
    (hasMFDerivAt_id (I := 𝓘(ℝ, E)) x)
  have h3 := mfderiv_comp_apply x (g := f) (hf.mdifferentiableAt (by simp))
    h2.mdifferentiableAt w
  refine h3.trans (congrArg (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x)) ?_)
  rw [h2.mfderiv]
  rfl

end Cylinder

end

/-! ### The contraction of `dd^c` on `ℂ × M` with the real direction -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The contraction of `dd^c F` with `∂/∂s`, for a function `F` on `ℂ × M` that does not depend on the
real part `s` of the first variable, is the differential of the derivative of `F` in the imaginary
direction. -/
private theorem exists_ddc_ds (F : SmoothFun (ℂ × E) (Cylinder M))
    (hF : ∀ (s : ℝ) (c : ℂ) (x : M), F (Cylinder.pt (c + s) x) = F (Cylinder.pt c x)) :
    ∃ H : SmoothFun E M, (∀ x, H x = deriv (fun t : ℝ => F (Cylinder.pt (0 + t • Complex.I) x)) 0) ∧
      ∀ x (w : E), (ddc F).eval₂ (Cylinder.pt 0 x) ((1, 0) : ℂ × E) ((0, w) : ℂ × E) =
        (2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E) H x w := by
  let H : M → ℝ := fun x => deriv (fun t : ℝ => F (Cylinder.pt (0 + t • Complex.I) x)) 0
  -- the function in the chart
  have hFt : ∀ (x : M) (p : ℂ × E), inChart F (Cylinder.pt 0 x) p =
      F (Cylinder.pt p.1 ((extChartAt 𝓘(ℝ, E) x).symm p.2)) := fun x p => by
    change F ((extChartAt 𝓘(ℝ, ℂ × E) (Cylinder.pt 0 x)).symm p) = _
    rw [Cylinder.extChartAt_eq]
    rfl
  have hT : ∀ (x : M) (p : ℂ × E), p.2 ∈ (extChartAt 𝓘(ℝ, E) x).target →
      p ∈ (extChartAt 𝓘(ℝ, ℂ × E) (Cylinder.pt 0 x)).target := fun x p hp => by
    rw [Cylinder.extChartAt_eq]
    exact ⟨trivial, hp⟩
  have hsm : ∀ (x : M) (p : ℂ × E), p.2 ∈ (extChartAt 𝓘(ℝ, E) x).target →
      ContDiffAt ℝ ∞ (inChart F (Cylinder.pt 0 x)) p := fun x p hp =>
    contDiffAt_inChart F _ (hT x p hp)
  have hH : ∀ (x : M) (q : E), q ∈ (extChartAt 𝓘(ℝ, E) x).target →
      H ((extChartAt 𝓘(ℝ, E) x).symm q) =
        fderiv ℝ (inChart F (Cylinder.pt 0 x)) (0, q) (Complex.I, 0) := fun x q hq => by
    have h1 : HasDerivAt (fun t : ℝ => ((0 + t • Complex.I, q) : ℂ × E)) (Complex.I, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add 0
    have h2 : HasFDerivAt (inChart F (Cylinder.pt 0 x))
        (fderiv ℝ (inChart F (Cylinder.pt 0 x)) (0, q)) (0 + (0 : ℝ) • Complex.I, q) := by
      rw [zero_smul, add_zero]
      exact ((hsm x (0, q) hq).differentiableAt (by simp)).hasFDerivAt
    refine Eq.trans ?_ (h2.comp_hasDerivAt (0 : ℝ) h1).deriv
    refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => ?_)
    exact (hFt x (0 + t • Complex.I, q)).symm
  have hd1 : ∀ (x : M) (p : ℂ × E), p.2 ∈ (extChartAt 𝓘(ℝ, E) x).target →
      ContDiffAt ℝ ∞ (fderiv ℝ (inChart F (Cylinder.pt 0 x))) p := fun x p hp =>
    (hsm x p hp).fderiv_right (by simp)
  have hHs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H := fun x => by
    have h1 : ContDiffAt ℝ ∞ (fun q : E =>
        fderiv ℝ (inChart F (Cylinder.pt 0 x)) (0, q) (Complex.I, 0)) (extChartAt 𝓘(ℝ, E) x x) :=
      ((hd1 x (0, extChartAt 𝓘(ℝ, E) x x) (mem_extChartAt_target x)).comp _
        (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    refine (h1.contMDiffAt.comp x
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x))).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x] with y hy
    have h2 := hH x _ ((extChartAt 𝓘(ℝ, E) x).map_source hy)
    rw [(extChartAt 𝓘(ℝ, E) x).left_inv hy] at h2
    exact h2
  refine ⟨⟨H, hHs⟩, fun x => rfl, fun x w => ?_⟩
  let q₀ : E := extChartAt 𝓘(ℝ, E) x x
  have hq₀ : q₀ ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hz : extChartAt 𝓘(ℝ, ℂ × E) (Cylinder.pt 0 x) (Cylinder.pt 0 x) = ((0, q₀) : ℂ × E) := by
    rw [Cylinder.extChartAt_eq]
    rfl
  have hD : HasFDerivAt (fderiv ℝ (inChart F (Cylinder.pt 0 x)))
      (fderiv ℝ (fderiv ℝ (inChart F (Cylinder.pt 0 x))) (0, q₀)) (0, q₀) :=
    ((hd1 x (0, q₀) hq₀).differentiableAt (by simp)).hasFDerivAt
  -- the derivative does not change along `∂/∂s`
  have h1 : fderiv ℝ (fderiv ℝ (inChart F (Cylinder.pt 0 x))) (0, q₀) (1, 0) = 0 := by
    have hc : HasDerivAt (fun s : ℝ => ((0, q₀) : ℂ × E) + s • ((1, 0) : ℂ × E)) (1, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : ℂ × E)).const_add ((0, q₀) : ℂ × E)
    have h2 : HasFDerivAt (fderiv ℝ (inChart F (Cylinder.pt 0 x)))
        (fderiv ℝ (fderiv ℝ (inChart F (Cylinder.pt 0 x))) (0, q₀))
        (((0, q₀) : ℂ × E) + (0 : ℝ) • ((1, 0) : ℂ × E)) := by
      rw [zero_smul, add_zero]; exact hD
    have h3 := h2.comp_hasDerivAt (0 : ℝ) hc
    have h4 : (fderiv ℝ (inChart F (Cylinder.pt 0 x)) ∘ fun s : ℝ =>
        ((0, q₀) : ℂ × E) + s • ((1, 0) : ℂ × E)) =
          fun _ => fderiv ℝ (inChart F (Cylinder.pt 0 x)) (0, q₀) := by
      funext s
      rw [Function.comp_apply, ← fderiv_comp_add_right]
      refine congrArg (fun f => fderiv ℝ f ((0, q₀) : ℂ × E)) (funext fun p => ?_)
      rw [hFt, hFt]
      have h5 := hF s p.1 ((extChartAt 𝓘(ℝ, E) x).symm p.2)
      simpa using h5
    rw [h4] at h3
    exact h3.unique (hasDerivAt_const _ _)
  have h2 : fderiv ℝ (fderiv ℝ (inChart F (Cylinder.pt 0 x))) (0, q₀) (0, w) (Complex.I, 0) =
      mvfderiv 𝓘(ℝ, E) H x w := by
    have h3 : H ∘ (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 q₀]
        fun q => fderiv ℝ (inChart F (Cylinder.pt 0 x)) (0, q) (Complex.I, 0) := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds hq₀] with q hq
      exact hH x q hq
    have h4 : HasFDerivAt (fun q : E => ((0, q) : ℂ × E)) (ContinuousLinearMap.inr ℝ ℂ E) q₀ :=
      hasFDerivAt_prodMk_right 0 q₀
    have h5 := (hD.comp q₀ h4).clm_apply (hasFDerivAt_const ((Complex.I, 0) : ℂ × E) q₀)
    rw [mvfderiv_eq_fderiv_comp_extChartAt_symm]
    refine Eq.trans ?_ (congrArg (fun L : E →L[ℝ] ℝ => L w)
      ((h5.congr_of_eventuallyEq h3).fderiv)).symm
    simp
  have h3 := ddc_eval_chart F (Cylinder.pt 0 x) ((1, 0) : ℂ × E) ((0, w) : ℂ × E)
  rw [hz, h1] at h3
  have h4 : Complex.I • ((1, 0) : ℂ × E) = (Complex.I, 0) := by simp
  rw [h4, h2] at h3
  refine h3.trans ?_
  change Real.pi⁻¹ * (2⁻¹ * (mvfderiv 𝓘(ℝ, E) H x w - 0)) = _
  rw [mul_inv]
  change _ = 2⁻¹ * Real.pi⁻¹ * mvfderiv 𝓘(ℝ, E) H x w
  ring

end

/-! ### Holomorphic flows multiply the local equations by units -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

/-- Linearly independent functionals take arbitrary values. -/
private theorem exists_apply_eq {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite κ]
    {l : κ → V →L[ℂ] ℂ} (h : LinearIndependent ℂ l) (c : κ → ℂ) : ∃ v, ∀ k, l k v = c k := by
  classical
  have := Fintype.ofFinite κ
  let Φ : V →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun k => (l k : V →ₗ[ℂ] ℂ)
  suffices hs : LinearMap.range Φ = ⊤ by
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hs c
    exact ⟨v, fun k => congrFun hv k⟩
  by_contra hne
  obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hg
  have h0 : ∑ k, g (fun j => if k = j then 1 else 0) • l k = 0 := by
    ext v
    have h1 : g (Φ v) = 0 := hle ⟨v, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    simpa [Φ, mul_comm] using h1
  have h2 := Fintype.linearIndependent_iff.1 h _ h0
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ g x]
  simp [h2]

/-- A holomorphic function that vanishes on a hyperplane is divisible by the linear equation. -/
private theorem exists_division {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {P : V → ℂ} {l : V →L[ℂ] ℂ} {x₀ v₁ : V} (hv : l v₁ = 1) (hx : l x₀ = 0)
    (hP : AnalyticAt ℂ P x₀) (h0 : ∀ᶠ x in 𝓝 x₀, l x = 0 → P x = 0) :
    ∃ g : V → ℂ, AnalyticAt ℂ g x₀ ∧ ∀ᶠ x in 𝓝 x₀, P x = g x * l x := by
  classical
  let e : V ≃L[ℂ] (Fin (finrank ℂ V) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let c : V →L[ℂ] (Option (Fin (finrank ℂ V)) → ℂ) := ContinuousLinearMap.pi fun o =>
    o.elim l fun j => (ContinuousLinearMap.proj j).comp (e : V →L[ℂ] (Fin (finrank ℂ V) → ℂ))
  let a : (Option (Fin (finrank ℂ V)) → ℂ) →L[ℂ] V :=
    (e.symm : (Fin (finrank ℂ V) → ℂ) →L[ℂ] V).comp
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (some j))
  let b : (Option (Fin (finrank ℂ V)) → ℂ) →L[ℂ] V :=
    a - (l.comp a).smulRight v₁ + (ContinuousLinearMap.proj none).smulRight v₁
  have hac : ∀ x, a (c x) = x := fun x => by
    have h : (fun j => c x (some j)) = e x := by funext j; simp [c]
    change e.symm (fun j => c x (some j)) = x
    rw [h, e.symm_apply_apply]
  have hcn : ∀ x, c x none = l x := fun x => by simp [c]
  have hbc : ∀ x, b (c x) = x := fun x => by simp [b, hac, hcn]
  have hb0 : ∀ m, m none = 0 → l (b m) = 0 := fun m hm => by simp [b, hm, hv]
  have hF : AnalyticAt ℂ (P ∘ b) (c x₀) :=
    AnalyticAt.comp (by rw [hbc]; exact hP) (b.analyticAt _)
  have hzero : (fun m => (P ∘ b) (Function.update m none (c x₀ none))) =ᶠ[𝓝 (c x₀)] 0 := by
    have h1 : ContinuousAt (fun m => b (Function.update m none (c x₀ none))) (c x₀) :=
      b.continuous.continuousAt.comp (continuousAt_id.update none continuousAt_const)
    have h2 : Tendsto (fun m => b (Function.update m none (c x₀ none))) (𝓝 (c x₀)) (𝓝 x₀) := by
      have h3 := h1.tendsto
      rwa [Function.update_eq_self, hbc] at h3
    filter_upwards [h2.eventually h0] with m hm
    exact hm (hb0 _ (by simp [hcn, hx]))
  obtain ⟨g, hg, hfg⟩ := hF.exists_eventuallyEq_coord_sub_smul none hzero
  refine ⟨g ∘ c, hg.comp (c.analyticAt _), ?_⟩
  filter_upwards [c.continuous.continuousAt.eventually hfg] with x hx1
  simpa [hbc, hcn, hx, mul_comm] using hx1

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The point with the coordinates `v` in the chart centred at `y`. -/
private def pt (y : 𝒴.Y) (v : E × ℂ) : 𝒴.Y := (𝒴.chart y).symm (𝒴.chart y y + v)

private theorem pt_zero (y : 𝒴.Y) : 𝒴.pt y 0 = y := by
  simp [pt, (𝒴.chart y).left_inv (𝒴.chart_mem y).2]

private theorem eventually_target (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.chart y y + v ∈ (𝒴.chart y).target := by
  have h : ContinuousAt (fun v : E × ℂ => 𝒴.chart y y + v) 0 := by fun_prop
  refine h.eventually_mem ?_
  simpa using (𝒴.chart y).open_target.mem_nhds ((𝒴.chart y).map_source (𝒴.chart_mem y).2)

private theorem eventually_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.pt y v ∈ (𝒴.chart y).source ∧
      𝒴.chart y (𝒴.pt y v) - 𝒴.chart y y = v ∧
        ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.pt y) v := by
  filter_upwards [𝒴.eventually_target y] with v hv
  refine ⟨(𝒴.chart y).map_target hv, by simp [pt, (𝒴.chart y).right_inv hv], ?_⟩
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun v : E × ℂ => 𝒴.chart y y + v) v :=
    (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp v h1 h2

private theorem pt_continuousAt (y : 𝒴.Y) : ContinuousAt (𝒴.pt y) 0 :=
  (𝒴.eventually_pt y).self_of_nhds.2.2.continuousAt

private theorem pt_tendsto (y : 𝒴.Y) : Tendsto (𝒴.pt y) (𝓝 0) (𝓝 y) := by
  simpa [ContinuousAt, pt_zero] using 𝒴.pt_continuousAt y

private theorem line_tendsto (w : E × ℂ) : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℂ => t • w) 0 := by fun_prop
  simpa [ContinuousAt] using h

private theorem pt_chart (y : 𝒴.Y) {q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    𝒴.pt y (𝒴.chart y q - 𝒴.chart y y) = q := by
  simp [pt, (𝒴.chart y).left_inv hq]

private theorem localEqn_contMDiffAt (y : 𝒴.Y) (i : 𝒴.ι) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn y i) p := by
  by_cases hy : y ∈ 𝒴.comp i
  · have h : 𝒴.localEqn y i = (fun v => 𝒴.eqn y i (v - 𝒴.chart y y)) ∘ 𝒴.chart y := by
      funext q; simp [localEqn, hy]
    rw [h]
    have h2 : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ fun v => 𝒴.eqn y i (v - 𝒴.chart y y) :=
      ((𝒴.eqn y i).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    exact h2.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem y).1 hp)
  · have h : 𝒴.localEqn y i = fun _ => 1 := by funext q; simp [localEqn, hy]
    rw [h]
    exact contMDiffAt_const

private theorem localEqn_eq_zero_iff {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i := by
  rw [𝒴.mem_comp_iff y hy i p hp]
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem central_iff {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) :
    𝒴.Central p ↔ ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = 0 := by
  obtain ⟨h1, h2⟩ := 𝒴.fibre_eq y hy p hp
  have h3 : ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = coordZero (𝒴.base p) := by
    rw [h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]
  rw [h3, Central]
  generalize 𝒴.base p = b at h1
  induction b using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => simp [coordZero]

private theorem exists_dir {y : 𝒴.Y} (hy : 𝒴.Central y) (c : 𝒴.ι → ℂ) :
    ∃ w, ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = c k := by
  obtain ⟨w, hw⟩ := exists_apply_eq (𝒴.independent y hy) fun k => c k
  exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩

private theorem eventually_localEqn_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := by
  filter_upwards [𝒴.eventually_pt y] with v hv i hi
  simp [localEqn, hi, hv.2.1]

end SncModel

private theorem SncModel.eq_point (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ∃ x l, y = 𝒴.point x l :=
  ⟨_, _, (𝒴.point_eq y hy).symm⟩

/-- A holomorphic flow with complex time on the total space of a model that preserves the central
fibre. -/
private structure ModelFlow (𝒴 : SncModel E M) where
  /-- The map at the time `s`. -/
  toFun : ℂ → 𝒴.Y → 𝒴.Y
  holomorphic : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞
    fun p : ℂ × 𝒴.Y => toFun p.1 p.2
  zero : ∀ y, toFun 0 y = y
  add : ∀ s t y, toFun (s + t) y = toFun s (toFun t y)
  central_apply : ∀ {y}, 𝒴.Central y → ∀ s, 𝒴.Central (toFun s y)

namespace ModelFlow

variable {𝒴 : SncModel E M} (φ : ModelFlow 𝒴)

private theorem cont : Continuous fun p : ℂ × 𝒴.Y => φ.toFun p.1 p.2 := φ.holomorphic.continuous

private theorem cont_right (s : ℂ) : Continuous (φ.toFun s) :=
  φ.cont.comp (Continuous.prodMk_right s)

private theorem line_differentiableAt (y : 𝒴.Y) (i : 𝒴.ι) (q : 𝒴.Y) {s : ℂ}
    (hs : φ.toFun s q ∈ (𝒴.chart y).source) :
    DifferentiableAt ℂ (fun s : ℂ => 𝒴.localEqn y i (φ.toFun s q)) s := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞ (fun s : ℂ => (s, q)) s :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h2 := (𝒴.localEqn_contMDiffAt y i hs).comp s
    (ContMDiffAt.comp s (φ.holomorphic.contMDiffAt (x := (s, q))) h1)
  exact h2.contDiffAt.differentiableAt (by simp)

open SncModel in
/-- A point of a component stays in the component for small times. -/
private theorem eventually_mem_comp {i : 𝒴.ι} {y : 𝒴.Y} (hy : y ∈ 𝒴.comp i) :
    ∀ᶠ s : ℂ in 𝓝 0, φ.toFun s y ∈ 𝒴.comp i := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hcont : Tendsto (fun p : ℂ × (E × ℂ) => φ.toFun p.1 (𝒴.pt y p.2)) (𝓝 (0, 0)) (𝓝 y) := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => (p.1, 𝒴.pt y p.2)) (𝓝 (0, 0)) (𝓝 (0, y)) := by
      exact (continuous_fst.tendsto _).prodMk_nhds
        ((𝒴.pt_tendsto y).comp (continuous_snd.tendsto _))
    have h4 := (φ.cont.tendsto (0, y)).comp h1
    rw [φ.zero] at h4
    exact h4
  have hsrc : ∀ᶠ p : ℂ × (E × ℂ) in 𝓝 (0, 0),
      φ.toFun p.1 (𝒴.pt y p.2) ∈ (𝒴.chart y).source ∧ 𝒴.pt y p.2 ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y p.2) = 𝒴.eqn y i p.2 := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => p.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hcont.eventually ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2),
      h1.eventually (𝒴.eventually_pt y), h1.eventually (𝒴.eventually_localEqn_pt y)] with p h2 h3 h4
    exact ⟨h2, h3.1, h4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsrc
  have hball' : ∀ s ∈ Metric.ball (0 : ℂ) δ, ∀ v ∈ Metric.ball (0 : E × ℂ) δ,
      φ.toFun s (𝒴.pt y v) ∈ (𝒴.chart y).source ∧ 𝒴.pt y v ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := fun s hs v hv =>
    hball (s, v) (by rw [← ball_prod_same]; exact ⟨hs, hv⟩)
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun k => if k = i then 0 else 1
  have key : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ s ∈ Metric.ball (0 : ℂ) δ,
      𝒴.localEqn y i (φ.toFun s (𝒴.pt y (t • w))) = 0 := by
    have h1 := ((line_tendsto w).eventually (Metric.ball_mem_nhds 0 hδ)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    obtain ⟨-, hq, heq⟩ := hball' 0 (Metric.mem_ball_self hδ) _ ht
    set q := 𝒴.pt y (t • w) with hqdef
    have hqi : q ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_eq_zero_iff hc i hq, heq i hy, map_smul, hw i hy]
      simp
    have hqc : 𝒴.Central q := 𝒴.comp_subset i q hqi
    have hs1 : ∀ s ∈ Metric.ball (0 : ℂ) δ, φ.toFun s q ∈ (𝒴.chart y).source :=
      fun s hs => (hball' s hs _ ht).1
    have hne : ∀ᶠ s : ℂ in 𝓝 0, ∀ k, k ≠ i → 𝒴.localEqn y k (φ.toFun s q) ≠ 0 := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k = i
      · exact Eventually.of_forall fun s h => absurd hk h
      have h2 := (φ.line_differentiableAt y k q (hs1 0 (Metric.mem_ball_self hδ))).continuousAt
      have h3 : 𝒴.localEqn y k (φ.toFun (0 : ℂ) q) ≠ 0 := by
        rw [φ.zero]
        by_cases hyk : y ∈ 𝒴.comp k
        · rw [heq k hyk, map_smul, hw k hyk]
          simpa [hk] using ht0'
        · simp [SncModel.localEqn, hyk]
      exact (h2.eventually_ne h3).mono fun s hs _ => hs
    have hzero : (fun s : ℂ => 𝒴.localEqn y i (φ.toFun s q)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hne, Metric.ball_mem_nhds 0 hδ] with s h2 hs
      have h3 := (𝒴.central_iff hc (hs1 s hs)).1 (φ.central_apply hqc _)
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h3
      have h4 : 𝒴.localEqn y k (φ.toFun s q) = 0 := by
        by_contra h5
        exact pow_ne_zero _ h5 hk
      by_cases hki : k = i
      · subst hki; exact h4
      · exact absurd h4 (h2 k hki)
    have han : AnalyticOnNhd ℂ (fun s : ℂ => 𝒴.localEqn y i (φ.toFun s q))
        (Metric.ball 0 δ) :=
      DifferentiableOn.analyticOnNhd (fun s hs =>
        (φ.line_differentiableAt y i q (hs1 s hs)).differentiableWithinAt) Metric.isOpen_ball
    intro s hs
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ) hzero hs
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  have hs0 : φ.toFun s y ∈ (𝒴.chart y).source := by
    simpa [pt_zero] using (hball' s hs 0 (Metric.mem_ball_self hδ)).1
  rw [← 𝒴.localEqn_eq_zero_iff hc i hs0]
  have hlim : Tendsto (fun t : ℂ => 𝒴.localEqn y i (φ.toFun s (𝒴.pt y (t • w)))) (𝓝[≠] 0)
      (𝓝 (𝒴.localEqn y i (φ.toFun s y))) :=
    ((𝒴.localEqn_contMDiffAt y i hs0).continuousAt.tendsto.comp
      (((φ.cont_right s).tendsto y).comp
        ((𝒴.pt_tendsto y).comp (line_tendsto w)))).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (key.mono fun t ht => (ht s hs).symm))

/-- The flow preserves each component of the central fibre. -/
private theorem mem_comp (z : ℂ) {i : 𝒴.ι} {y : 𝒴.Y} (hy : y ∈ 𝒴.comp i) :
    φ.toFun z y ∈ 𝒴.comp i := by
  have hT : IsClopen {s : ℂ | φ.toFun s y ∈ 𝒴.comp i} := by
    have hline : Continuous fun s : ℂ => φ.toFun s y :=
      φ.cont.comp (continuous_id.prodMk continuous_const)
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      have hc := φ.central_apply (𝒴.comp_subset i y hy) s
      have h1 : ∀ᶠ s' in 𝓝 s, φ.toFun s' y ∈ (𝒴.chart (φ.toFun s y)).source :=
        hline.continuousAt.eventually_mem
          ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
      filter_upwards [h1] with s' hs' hmem
      exact hs ((𝒴.mem_comp_iff _ hc i _ hs').1 hmem).1
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      have h2 : Tendsto (fun s' : ℂ => s' - s) (𝓝 s) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (f := fun s' : ℂ => s' - s) s
      filter_upwards [h2.eventually (φ.eventually_mem_comp hs)] with s' hs'
      rwa [← φ.add, sub_add_cancel] at hs'
  have h1 : z ∈ {s : ℂ | φ.toFun s y ∈ 𝒴.comp i} := by
    rw [hT.eq_univ ⟨0, by simpa [φ.zero] using hy⟩]
    trivial
  exact h1

open SncModel in
/-- The flow multiplies the local equation of a component by a holomorphic function. -/
private theorem exists_factor (z : ℂ) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) :
    ∃ u : ℂ × 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 (z, y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ u p) ∧
        ∀ᶠ p in 𝓝 (z, y),
          𝒴.localEqn (φ.toFun z y) i (φ.toFun p.1 p.2) = u p * 𝒴.localEqn y i p.2 := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hc1 := φ.central_apply hc z
  let P : ℂ × (E × ℂ) → ℂ := fun a =>
    𝒴.localEqn (φ.toFun z y) i (φ.toFun a.1 (𝒴.pt y a.2))
  let l : ℂ × (E × ℂ) →L[ℂ] ℂ := (𝒴.eqn y i).comp (ContinuousLinearMap.snd ℂ _ _)
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have hsnd : Tendsto (fun a : ℂ × (E × ℂ) => a.2) (𝓝 (z, 0)) (𝓝 0) :=
    continuous_snd.tendsto _
  have ht : Tendsto (fun a : ℂ × (E × ℂ) => (a.1, 𝒴.pt y a.2)) (𝓝 (z, 0)) (𝓝 (z, y)) :=
    (continuous_fst.tendsto (z, (0 : E × ℂ))).prodMk_nhds ((𝒴.pt_tendsto y).comp hsnd)
  have hsrc : ∀ᶠ p : ℂ × 𝒴.Y in 𝓝 (z, y),
      φ.toFun p.1 p.2 ∈ (𝒴.chart (φ.toFun z y)).source :=
    (φ.cont.tendsto (z, y)).eventually
      ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
  have hP : ∀ᶠ a in 𝓝 (z, (0 : E × ℂ)), DifferentiableAt ℂ P a := by
    filter_upwards [ht.eventually hsrc, hsnd.eventually (𝒴.eventually_pt y)] with a h1 h2
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ × (E × ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞
        (fun a : ℂ × (E × ℂ) => (a.1, 𝒴.pt y a.2)) a :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (ContMDiffAt.comp (g := 𝒴.pt y) (f := Prod.snd) a h2.2.2 contDiff_snd.contMDiff.contMDiffAt)
    have h4 := ContMDiffAt.comp a (φ.holomorphic.contMDiffAt (x := (a.1, 𝒴.pt y a.2))) h3
    exact (ContMDiffAt.comp a (𝒴.localEqn_contMDiffAt (φ.toFun z y) i h1)
      h4).contDiffAt.differentiableAt (by simp)
  have hPa : AnalyticAt ℂ P (z, 0) := DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {a | DifferentiableAt ℂ P a}) (fun a ha => ha.differentiableWithinAt) hP
  have h0 : ∀ᶠ a in 𝓝 (z, (0 : E × ℂ)), l a = 0 → P a = 0 := by
    filter_upwards [ht.eventually hsrc, hsnd.eventually (𝒴.eventually_pt y),
      hsnd.eventually (𝒴.eventually_localEqn_pt y)] with a h1 h2 h3 h4
    have h5 : 𝒴.pt y a.2 ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_eq_zero_iff hc i h2.1, h3 i hy]
      exact h4
    exact (𝒴.localEqn_eq_zero_iff hc1 i h1).2 (φ.mem_comp _ h5)
  obtain ⟨g, hg, hfac⟩ := exists_division (l := l) (v₁ := (0, w)) (by simp [l, hw i hy])
    (by simp [l]) hPa h0
  let κ : ℂ × 𝒴.Y → ℂ × (E × ℂ) := fun p =>
    (p.1, 𝒴.chart y p.2 - 𝒴.chart y y)
  have hκ : ∀ᶠ p : ℂ × 𝒴.Y in 𝓝 (z, y), p.2 ∈ (𝒴.chart y).source :=
    (continuous_snd.tendsto (z, y)).eventually
      ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2)
  have hκs : ∀ p : ℂ × 𝒴.Y, p.2 ∈ (𝒴.chart y).source →
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ × (E × ℂ)) ∞ κ p := by
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun q => 𝒴.chart y q - 𝒴.chart y y) p.2 :=
      ContMDiffAt.comp p.2 (I' := 𝓘(ℂ, E × ℂ)) (g := fun v : E × ℂ => v - 𝒴.chart y y)
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
        (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem y).1 hp)
    exact contMDiffAt_fst.prodMk_space (ContMDiffAt.comp p h1 contMDiffAt_snd)
  have hκt : Tendsto κ (𝓝 (z, y)) (𝓝 (z, 0)) := by
    have h1 := (hκs (z, y) (𝒴.chart_mem y).2).continuousAt.tendsto
    simpa [κ] using h1
  refine ⟨g ∘ κ, ?_, ?_⟩
  · filter_upwards [hκ, hκt.eventually hg.eventually_analyticAt] with p h1 h2
    exact ContMDiffAt.comp p h2.contDiffAt.contMDiffAt (hκs p h1)
  · filter_upwards [hκ, hκt.eventually hfac] with p h1 h2
    have h3 : P (κ p) = 𝒴.localEqn (φ.toFun z y) i (φ.toFun p.1 p.2) := by
      simp only [P, κ]
      rw [𝒴.pt_chart y h1]
    rw [← h3, h2]
    simp [l, κ, SncModel.localEqn, hy]

/-- The flow multiplies the local equation of a component by a nonvanishing holomorphic function. -/
private theorem exists_unit_localEqn (z : ℂ) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) :
    ∃ u : ℂ × 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 (z, y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ u p) ∧ u (z, y) ≠ 0 ∧
        ∀ᶠ p in 𝓝 (z, y),
          𝒴.localEqn (φ.toFun z y) i (φ.toFun p.1 p.2) = u p * 𝒴.localEqn y i p.2 := by
  by_cases hyi : y ∈ 𝒴.comp i
  swap
  · have h1 : φ.toFun z y ∉ 𝒴.comp i := fun h => hyi (by
      simpa [← φ.add, φ.zero] using φ.mem_comp (-z) h)
    exact ⟨fun _ => 1, Eventually.of_forall fun p => contMDiffAt_const, one_ne_zero,
      Eventually.of_forall fun p => by simp [SncModel.localEqn, hyi, h1]⟩
  obtain ⟨u, hu, hfac⟩ := φ.exists_factor z hyi
  obtain ⟨v, hv, hvfac⟩ := φ.exists_factor (-z) (φ.mem_comp z hyi)
  have hback : φ.toFun (-z) (φ.toFun z y) = y := by simp [← φ.add, φ.zero]
  rw [hback] at hvfac
  refine ⟨u, hu, ?_, hfac⟩
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun _ => 1
  have hl : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 0) :=
    (SncModel.line_tendsto w).mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun t : ℂ => 𝒴.pt y (t • w)) (𝓝[≠] 0) (𝓝 y) := (𝒴.pt_tendsto y).comp hl
  have h1 : Tendsto (fun t : ℂ => (z, 𝒴.pt y (t • w))) (𝓝[≠] 0) (𝓝 (z, y)) :=
    tendsto_const_nhds.prodMk_nhds hq
  have h2 : Tendsto (fun t : ℂ => (-z, φ.toFun z (𝒴.pt y (t • w)))) (𝓝[≠] 0)
      (𝓝 (-z, φ.toFun z y)) :=
    tendsto_const_nhds.prodMk_nhds (((φ.cont_right z).tendsto y).comp hq)
  have h3 : Tendsto (fun t : ℂ => v (-z, φ.toFun z (𝒴.pt y (t • w))) * u (z, 𝒴.pt y (t • w)))
      (𝓝[≠] 0) (𝓝 (v (-z, φ.toFun z y) * u (z, y))) :=
    (hv.self_of_nhds.continuousAt.tendsto.comp h2).mul
      (hu.self_of_nhds.continuousAt.tendsto.comp h1)
  have h4 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      1 = v (-z, φ.toFun z (𝒴.pt y (t • w))) * u (z, 𝒴.pt y (t • w)) := by
    filter_upwards [h1.eventually hfac, h2.eventually hvfac,
      hl.eventually (𝒴.eventually_localEqn_pt y), self_mem_nhdsWithin] with t a1 a2 a3 a4
    have a5 : 𝒴.localEqn y i (𝒴.pt y (t • w)) = t := by
      rw [a3 i hyi, map_smul, hw i hyi]
      simp
    rw [← φ.add, neg_add_cancel, φ.zero, a5, a1, a5] at a2
    have a6 : t ≠ 0 := a4
    refine mul_right_cancel₀ a6 ?_
    rw [one_mul, mul_assoc]
    exact a2
  have h5 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' h4)
  intro h6
  rw [h6, mul_zero] at h5
  exact zero_ne_one h5

end ModelFlow

end

/-! ### The change of a potential under a flow is smooth across the central fibre -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

/-- A function on a dense set that agrees near each point with a smooth function extends to a smooth
function. -/
private theorem exists_smooth_extension {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] {A : Set N} (hA : Dense A) (f : N → ℝ)
    (h : ∀ x, ∃ L : N → ℝ, (∀ᶠ p in 𝓝 x, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ L p) ∧
      ∀ᶠ p in 𝓝 x, p ∈ A → f p = L p) :
    ∃ G : N → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ x ∈ A, G x = f x := by
  have key : ∀ x, ∀ L : N → ℝ, (∀ᶠ p in 𝓝 x, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ L p) →
      (∀ᶠ p in 𝓝 x, p ∈ A → f p = L p) → extendFrom A f =ᶠ[𝓝 x] L := by
    intro x L h1 h2
    filter_upwards [h1, h2.eventually_nhds] with p h3 h4
    refine extendFrom_eq (hA p) ?_
    refine ((h3.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := A))).congr' ?_
    filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h5 h6
    exact (h5 h6).symm
  refine ⟨extendFrom A f, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨L, h1, h2⟩ := h x
    exact h1.self_of_nhds.congr_of_eventuallyEq (key x L h1 h2)
  · obtain ⟨L, h1, h2⟩ := h x
    rw [(key x L h1 h2).self_of_nhds, h2.self_of_nhds hx]

/-- The logarithm of a vertical divisor in terms of the local equations. -/
private theorem SncModel.logDiv_eq (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [SncModel.localEqn, h]

namespace ModelFlow

variable {𝒴 : SncModel E M} (φ : ModelFlow 𝒴)

/-- The map `(s, y) ↦ φ_s(y)` on the product `ℂ × Y`. -/
private def total (p : Cylinder 𝒴.Y) : 𝒴.Y := φ.toFun p.1 p.2

private theorem contMDiff_total : ContMDiff 𝓘(ℂ, ℂ × (E × ℂ)) 𝓘(ℂ, E × ℂ) ∞ φ.total := by
  rw [modelWithCornersSelf_prod (E := ℂ) (F := E × ℂ)]
  exact φ.holomorphic

private theorem contMDiff_total_real : ContMDiff 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) ∞ φ.total := by
  simpa only [modelWithCornersSelf_restrictScalars] using φ.contMDiff_total.restrictScalars ℝ

private theorem central_iff (s : ℂ) (y : 𝒴.Y) : 𝒴.Central (φ.toFun s y) ↔ 𝒴.Central y := by
  refine ⟨fun h => ?_, fun h => φ.central_apply h s⟩
  have h1 := φ.central_apply h (-s)
  rwa [← φ.add, neg_add_cancel, φ.zero] at h1

private theorem dense_total : Dense {p : Cylinder 𝒴.Y | ¬𝒴.Central p.2} :=
  Dense.preimage (f := (Prod.snd : ℂ × 𝒴.Y → 𝒴.Y)) 𝒴.dense_not_central isOpenMap_snd

/-- The difference `g(φ_s(y)) - g(y)` of a potential extends to a smooth function on `ℂ × Y`. -/
private theorem exists_difference {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Θ g d) :
    ∃ F : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y), ∀ p : Cylinder 𝒴.Y, ¬𝒴.Central p.2 →
      F p = g (φ.total p) - g p.2 := by
  suffices hs : ∀ x : Cylinder 𝒴.Y, ∃ L : Cylinder 𝒴.Y → ℝ,
      (∀ᶠ p in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, ℝ) ∞ L p) ∧
        ∀ᶠ p in 𝓝 x, p ∈ {p : Cylinder 𝒴.Y | ¬𝒴.Central p.2} → g (φ.total p) - g p.2 = L p by
    obtain ⟨G, hG, hG'⟩ := exists_smooth_extension (dense_total (𝒴 := 𝒴))
      (fun p => g (φ.total p) - g p.2) hs
    exact ⟨⟨G, hG⟩, hG'⟩
  intro x
  have ht : Tendsto φ.total (𝓝 x) (𝓝 (φ.total x)) := φ.contMDiff_total.continuous.tendsto x
  have hs : Tendsto (fun p : Cylinder 𝒴.Y => p.2) (𝓝 x) (𝓝 x.2) :=
    (continuous_snd (X := ℂ) (Y := 𝒴.Y)).tendsto x
  have hsnd : ContMDiff 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) ∞ (fun p : Cylinder 𝒴.Y => p.2) :=
    Cylinder.contMDiff_snd
  by_cases hx : 𝒴.Central x.2
  swap
  · obtain ⟨G₁, h1, -⟩ := h.off_centre _ (fun h' => hx ((φ.central_iff x.1 x.2).1 h'))
    obtain ⟨G, h2, -⟩ := h.off_centre _ hx
    refine ⟨fun p => G₁ (φ.total p) - G p.2, Eventually.of_forall fun p => ?_, ?_⟩
    · exact ((G₁.contMDiff.comp φ.contMDiff_total_real).sub (G.contMDiff.comp hsnd)) p
    · filter_upwards [ht.eventually h1, hs.eventually h2] with p h3 h4 _
      rw [h3, h4]
  have hx1 : 𝒴.Central (φ.total x) := φ.central_apply hx _
  obtain ⟨G₁, h1⟩ := h.near_centre _ hx1
  obtain ⟨G, h2⟩ := h.near_centre _ hx
  choose u hu hu0 hfac using fun i => φ.exists_unit_localEqn x.1 hx i
  have hu' : ∀ i, ∀ᶠ p in 𝓝 x, ContMDiffAt (M := Cylinder 𝒴.Y) 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, ℂ) ∞ (u i) p := fun i => by
    have h3 : ∀ᶠ p in 𝓝 (x : ℂ × 𝒴.Y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ (u i) p := hu i
    refine Eventually.mono h3 fun p hp => ?_
    have h4 : ContMDiffAt (M := Cylinder 𝒴.Y) 𝓘(ℂ, ℂ × (E × ℂ)) 𝓘(ℂ, ℂ) ∞ (u i) p := by
      rw [modelWithCornersSelf_prod (E := ℂ) (F := E × ℂ)]
      exact hp
    simpa only [modelWithCornersSelf_restrictScalars] using h4.restrictScalars ℝ
  have hne : ∀ i, ∀ᶠ p in 𝓝 x, u i p ≠ 0 := fun i =>
    (hu' i).self_of_nhds.continuousAt.eventually_ne (hu0 i)
  refine ⟨fun p => G₁ (φ.total p) - G p.2 - ∑ i, d i * Real.log ‖u i p‖, ?_, ?_⟩
  · filter_upwards [eventually_all.2 hu', eventually_all.2 hne] with p h3 h4
    refine (((G₁.contMDiff.comp φ.contMDiff_total_real).sub
      (G.contMDiff.comp hsnd)) p).sub ?_
    refine ContMDiffAt.sum fun i _ => ?_
    have h5 : ContDiffAt ℝ ∞ (fun c : ℂ => d i * Real.log ‖c‖) (u i p) :=
      contDiffAt_const.mul ((contDiffAt_norm ℝ (h4 i)).log (norm_ne_zero_iff.2 (h4 i)))
    exact ContMDiffAt.comp (g := fun c : ℂ => d i * Real.log ‖c‖) p h5.contMDiffAt (h3 i)
  · have hfac' : ∀ i, ∀ᶠ p in 𝓝 x,
        𝒴.localEqn (φ.total x) i (φ.total p) = u i p * 𝒴.localEqn x.2 i p.2 := hfac
    filter_upwards [ht.eventually h1, hs.eventually h2, eventually_all.2 hfac',
      eventually_all.2 hne, hs.eventually ((𝒴.chart x.2).open_source.mem_nhds (𝒴.chart_mem x.2).2)]
      with p h3 h4 h5 h6 h7 hp
    have hp' : ¬𝒴.Central p.2 := hp
    rw [h3 fun h' => hp' ((φ.central_iff p.1 p.2).1 h'), h4 hp', 𝒴.logDiv_eq, 𝒴.logDiv_eq]
    have h8 : ∀ i, d i * Real.log ‖𝒴.localEqn (φ.total x) i (φ.total p)‖ =
        d i * Real.log ‖u i p‖ + d i * Real.log ‖𝒴.localEqn x.2 i p.2‖ := fun i => by
      have h9 : 𝒴.localEqn x.2 i p.2 ≠ 0 := fun h' =>
        hp' (𝒴.comp_subset i _ ((𝒴.localEqn_eq_zero_iff hx i h7).1 h'))
      rw [h5 i, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h6 i)) (norm_ne_zero_iff.2 h9), mul_add]
    simp only [h8, Finset.sum_add_distrib]
    ring

end ModelFlow

end

/-! ### The pullback of a form with a potential under a flow -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

/-- The central fibre is closed. -/
private theorem SncModel.eventually_not_central (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ∀ᶠ p in 𝓝 y, ¬𝒴.Central p :=
  ((isClosed_singleton (x := ((0 : ℂ) : OnePoint ℂ))).preimage
    𝒴.base_continuous).isOpen_compl.mem_nhds hy

/-- The pullback of the reference form to the total space. -/
private def SncModel.pullForm (𝒴 : SncModel E M) (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) :
    SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y := SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀

/-- The values of a form do not change if all arguments are replaced by equal ones. -/
private theorem eval₂_congr {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] (β : SmoothTwoForm 𝓘(ℝ, F) N)
    {p q : N} (h : p = q) {v v' w w' : F} (hv : v = v') (hw : w = w') :
    β.eval₂ p v w = β.eval₂ q v' w' := by
  subst h hv hw; rfl

private theorem mfderiv_cylinder_snd {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] (p : Cylinder N) (v : ℂ × F) :
    (mfderiv 𝓘(ℝ, ℂ × F) 𝓘(ℝ, F) (Cylinder.snd : Cylinder N → N) p v : F) = v.2 := by
  have h1 : mfderiv 𝓘(ℝ, ℂ × F) 𝓘(ℝ, F) (Cylinder.snd : Cylinder N → N) p =
      ContinuousLinearMap.snd ℝ ℂ F := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := F)]
    exact mfderiv_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, F)) (M := ℂ) (M' := N)
  exact DFunLike.congr_fun h1 v

private theorem contMDiff_cylinder_snd {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] :
    ContMDiff 𝓘(ℂ, ℂ × F) 𝓘(ℂ, F) ∞ (Cylinder.snd : Cylinder N → N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, F)) (M := ℂ) (N := N)

private theorem contMDiff_cylinder_pt {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] (c : ℂ) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, ℂ × F) ∞ (Cylinder.pt c : N → Cylinder N) := by
  rw [modelWithCornersSelf_prod (E := ℂ) (F := F)]
  exact contMDiff_const.prodMk contMDiff_id

private theorem contMDiff_cylinder_pt_real {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] (c : ℂ) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ × F) ∞ (Cylinder.pt c : N → Cylinder N) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_cylinder_pt (F := F) (N := N) c).restrictScalars ℝ

private theorem mfderiv_cylinder_pt {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] (c : ℂ) (x : N) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ × F) (Cylinder.pt c : N → Cylinder N) x v : ℂ × F) = (0, v) := by
  have h3 := Cylinder.hasMFDerivAt_pt (hasMFDerivAt_const (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℂ)) c x)
    (hasMFDerivAt_id (I := 𝓘(ℝ, F)) x)
  exact DFunLike.congr_fun h3.mfderiv v

/-- Two forms with the same values on a dense set are equal. -/
private theorem form_eq_of_dense {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
    {β β' : SmoothTwoForm 𝓘(ℝ, F) N} {A : Set N} (hA : Dense A)
    (h : ∀ x ∈ A, ∀ v w : F, β.eval₂ x v w = β'.eval₂ x v w) : β = β' := by
  refine SmoothBundleForm.eq_of_forall_mem_dense hA fun x hx => ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  exact (SmoothBundleForm.eval₂_apply β x _ _).symm.trans
    ((h x hx (v 0) (v 1)).trans (SmoothBundleForm.eval₂_apply β' x _ _))

namespace ModelFlow

variable {𝒴 : SncModel E M} (φ : ModelFlow 𝒴)

/-- The pullback of a form with a potential under the flow map `ℂ × Y → Y`. -/
private theorem eval_total {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Ω g d)
    {F : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y)}
    (hF : ∀ p : Cylinder 𝒴.Y, ¬𝒴.Central p.2 → F p = g (φ.total p) - g p.2)
    (p : Cylinder 𝒴.Y) (a b : ℂ × (E × ℂ)) :
    Ω.eval₂ (φ.total p) (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p a)
        (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p b) +
      (𝒴.pullForm ω₀).eval₂ p.2 a.2 b.2 =
    Ω.eval₂ p.2 a.2 b.2 +
      (𝒴.pullForm ω₀).eval₂ (φ.total p) (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p a)
        (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p b) + (ddc F).eval₂ p a b := by
  let W := 𝒴.pullForm ω₀
  have hs : ContMDiff 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) ∞ (Cylinder.snd : Cylinder 𝒴.Y → 𝒴.Y) :=
    Cylinder.contMDiff_snd
  let A : SmoothTwoForm 𝓘(ℝ, ℂ × (E × ℂ)) (Cylinder 𝒴.Y) :=
    SmoothForm.mpullback φ.total φ.contMDiff_total_real Ω + SmoothForm.mpullback Cylinder.snd hs W
  let B : SmoothTwoForm 𝓘(ℝ, ℂ × (E × ℂ)) (Cylinder 𝒴.Y) :=
    SmoothForm.mpullback Cylinder.snd hs Ω +
      SmoothForm.mpullback φ.total φ.contMDiff_total_real W + ddc F
  have hsnd : ∀ (β : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (p : Cylinder 𝒴.Y) (a b : ℂ × (E × ℂ)),
      (SmoothForm.mpullback Cylinder.snd hs β).eval₂ p a b = β.eval₂ p.2 a.2 b.2 := fun β p a b =>
    (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans
      (eval₂_congr β rfl (mfderiv_cylinder_snd p a) (mfderiv_cylinder_snd p b))
  have hA : ∀ (p : Cylinder 𝒴.Y) (a b : ℂ × (E × ℂ)), A.eval₂ p a b =
      Ω.eval₂ (φ.total p) (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p a)
        (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p b) + W.eval₂ p.2 a.2 b.2 := fun p a b =>
    (SmoothBundleForm.eval₂_add _ _ _ _ _).trans
      (congrArg₂ (· + ·) (SmoothForm.eval₂_mpullback _ _ _ _ _ _) (hsnd W p a b))
  have hB : ∀ (p : Cylinder 𝒴.Y) (a b : ℂ × (E × ℂ)), B.eval₂ p a b =
      Ω.eval₂ p.2 a.2 b.2 +
        W.eval₂ (φ.total p) (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p a)
          (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p b) + (ddc F).eval₂ p a b := fun p a b =>
    (SmoothBundleForm.eval₂_add _ _ _ _ _).trans (congrArg (· + (ddc F).eval₂ p a b)
      ((SmoothBundleForm.eval₂_add _ _ _ _ _).trans
        (congrArg₂ (· + ·) (hsnd Ω p a b) (SmoothForm.eval₂_mpullback _ _ _ _ _ _))))
  suffices hAB : A = B by
    rw [← hB p a b, ← hAB, hA p a b]
  refine form_eq_of_dense (dense_total (𝒴 := 𝒴)) fun p hp a b => ?_
  have hp1 : ¬𝒴.Central p.2 := hp
  have hp2 : ¬𝒴.Central (φ.total p) := fun h' => hp1 ((φ.central_iff p.1 p.2).1 h')
  obtain ⟨G₁, h1, h1'⟩ := h.off_centre _ hp2
  obtain ⟨G, h2, h2'⟩ := h.off_centre _ hp1
  have ht : Tendsto φ.total (𝓝 p) (𝓝 (φ.total p)) := φ.contMDiff_total.continuous.tendsto p
  have hs' : Tendsto (fun p : Cylinder 𝒴.Y => p.2) (𝓝 p) (𝓝 p.2) :=
    (continuous_snd (X := ℂ) (Y := 𝒴.Y)).tendsto p
  let U₁ : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y) := G₁.comp ⟨φ.total, φ.contMDiff_total_real⟩
  let U : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y) := G.comp ⟨Cylinder.snd, hs⟩
  have h3 : F =ᶠ[𝓝 p] (U₁ - U : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y)) := by
    filter_upwards [ht.eventually h1, hs'.eventually h2,
      hs'.eventually (𝒴.eventually_not_central hp1)] with q h4 h5 h6
    rw [hF q h6, h4, h5]
    rfl
  have e1 := (h1' (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p a)
    (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total p b)).trans
      (SmoothBundleForm.eval₂_add _ _ _ _ _)
  have e2 := (h2' a.2 b.2).trans (SmoothBundleForm.eval₂_add _ _ _ _ _)
  have e3 := (ddc_congr h3 a b).trans (ddc_sub_eval U₁ U p a b)
  have e4 := ddc_comp_eval φ.contMDiff_total φ.contMDiff_total_real G₁ p a b
  have e5 := (ddc_comp_eval contMDiff_cylinder_snd hs G p a b).trans
    (eval₂_congr (ddc G) rfl (mfderiv_cylinder_snd p a) (mfderiv_cylinder_snd p b))
  refine (hA p a b).trans (Eq.trans ?_ (hB p a b).symm)
  have key : ∀ A₁ W₁ d₁ A₂ W₂ d₂ dF d₁' d₂' : ℝ, A₁ = W₁ + d₁ → A₂ = W₂ + d₂ → dF = d₁' - d₂' →
      d₁' = d₁ → d₂' = d₂ → A₁ + W₂ = A₂ + W₁ + dF := by
    intro A₁ W₁ d₁ A₂ W₂ d₂ dF d₁' d₂' k1 k2 k3 k4 k5
    rw [k1, k2, k3, k4, k5]; ring
  exact key _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5

/-- The map of the flow at the time `c`. -/
private theorem contMDiff_at (c : ℂ) : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (φ.toFun c) :=
  φ.contMDiff_total.comp (contMDiff_cylinder_pt c)

private theorem contMDiff_at_real (c : ℂ) : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ (φ.toFun c) := by
  simpa only [modelWithCornersSelf_restrictScalars] using (φ.contMDiff_at c).restrictScalars ℝ

/-- The function `F(c, ·)`. -/
private def slice (F : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y)) (c : ℂ) : SmoothFun (E × ℂ) 𝒴.Y :=
  F.comp ⟨Cylinder.pt c, contMDiff_cylinder_pt_real c⟩

/-- The pullback of a form with a potential under a map of the flow. -/
private theorem eval_slice {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Ω g d)
    {F : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y)}
    (hF : ∀ p : Cylinder 𝒴.Y, ¬𝒴.Central p.2 → F p = g (φ.total p) - g p.2) {c : ℂ}
    (hW : ∀ y (v w : E × ℂ), (𝒴.pullForm ω₀).eval₂ (φ.toFun c y)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y v)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y w) = (𝒴.pullForm ω₀).eval₂ y v w)
    (y : 𝒴.Y) (v w : E × ℂ) :
    Ω.eval₂ (φ.toFun c y) (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y v)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y w) =
        Ω.eval₂ y v w + (ddc (slice F c)).eval₂ y v w := by
  have h1 := φ.eval_total h hF (Cylinder.pt c y) ((0, v) : ℂ × (E × ℂ)) ((0, w) : ℂ × (E × ℂ))
  have hd : ∀ v : E × ℂ, (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total (Cylinder.pt c y)
      ((0, v) : ℂ × (E × ℂ)) : E × ℂ) = mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y v := fun v =>
    (Cylinder.mfderiv_slice φ.contMDiff_total_real c y v).symm
  have h2 := eval₂_congr Ω (rfl : φ.total (Cylinder.pt c y) = φ.toFun c y) (hd v) (hd w)
  have h3 := (eval₂_congr (𝒴.pullForm ω₀) (rfl : φ.total (Cylinder.pt c y) = φ.toFun c y)
    (hd v) (hd w)).trans (hW y v w)
  have h4 := (ddc_comp_eval (contMDiff_cylinder_pt c) (contMDiff_cylinder_pt_real c) F y v w).trans
    (eval₂_congr (ddc F) rfl (mfderiv_cylinder_pt c y v) (mfderiv_cylinder_pt c y w))
  have key : ∀ A A' W W' W₂ O dF dF' : ℝ, A + W₂ = O + W + dF → A = A' → W = W₂ → dF' = dF →
      A' = O + dF' := by
    intro A A' W W' W₂ O dF dF' k1 k2 k3 k4
    rw [← k2, k4]; linarith
  exact key _ _ _ 0 _ _ _ _ h1 h2 h3 h4

end ModelFlow

end

/-! ### The mean over a circle -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

namespace ModelFlow

variable {𝒴 : SncModel E M} (φ : ModelFlow 𝒴)

/-- The derivative of a map of the flow is injective. -/
private theorem mfderiv_ne_zero (c : ℂ) (y : 𝒴.Y) {v : E × ℂ} (hv : v ≠ 0) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y v : E × ℂ) ≠ 0 := by
  intro h0
  have h1 : φ.toFun (-c) ∘ φ.toFun c = id := by
    funext y
    rw [Function.comp_apply, ← φ.add, neg_add_cancel, φ.zero, id]
  have h2 := mfderiv_comp_apply y ((φ.contMDiff_at_real (-c)).mdifferentiableAt (by simp))
    ((φ.contMDiff_at_real c).mdifferentiableAt (by simp)) v
  rw [h1, mfderiv_id] at h2
  refine hv (h2.trans ?_)
  exact (congrArg (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun (-c)) (φ.toFun c y)) h0).trans
    (map_zero _)

/-- The derivative of a map of the flow is complex linear. -/
private theorem mfderiv_smul_I (c : ℂ) (y : 𝒴.Y) (v : E × ℂ) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y (Complex.I • v : E × ℂ) : E × ℂ) =
      Complex.I • (id (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun c) y v) : E × ℂ) :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
    ((φ.contMDiff_at c).mdifferentiableAt (by simp)) Complex.I v

/-- The mean of a Kähler form over a flow with real time that preserves the reference form. -/
private theorem exists_average {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Ω g d) (hΩ : Ω.IsKahlerForm (E × ℂ))
    (hW : ∀ (t : ℝ) y (v w : E × ℂ), (𝒴.pullForm ω₀).eval₂ (φ.toFun t y)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun t) y v)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun t) y w) = (𝒴.pullForm ω₀).eval₂ y v w) :
    ∃ (Ω' : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g' : 𝒴.Y → ℝ), Ω'.IsKahlerForm (E × ℂ) ∧
      𝒴.IsPotential ω₀ Ω' g' d ∧
        ∀ y, ¬𝒴.Central y → g' y = ∫ t in (0 : ℝ)..1, g (φ.toFun (t : ℂ) y) := by
  obtain ⟨F, hF⟩ := φ.exists_difference h
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × 𝒴.Y => slice F (p.1 : ℂ) p.2 := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, ℂ × (E × ℂ)) ∞
        fun p : ℝ × 𝒴.Y => Cylinder.pt (p.1 : ℂ) p.2 := by
      rw [modelWithCornersSelf_prod (E := ℂ) (F := E × ℂ)]
      exact (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact F.contMDiff.comp hincl
  obtain ⟨m, hm, hdm⟩ := exists_mean (g := fun t : ℝ => slice F (t : ℂ)) hsm
  refine ⟨Ω + ddc m, fun y => g y + m y, ?_, ⟨fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
  · refine SmoothTwoForm.isKahlerForm_iff.2 ⟨hΩ.isClosed.add ((isClosed_realIDelDelBar m).smul _),
      ⟨hΩ.invariant.add ((invariant_realIDelDelBar m).smul _), ?_⟩⟩
    refine SmoothTwoForm.tames_iff.2 fun y (v : E × ℂ) hv => ?_
    let w : E × ℂ := Complex.I • v
    have hJ : ∀ (y : 𝒴.Y) (v : E × ℂ),
        (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y y v : E × ℂ) = Complex.I • v :=
      fun y v => SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E × ℂ) y v
    obtain ⟨h1, h2⟩ := hdm y v w
    have h3 : ∀ t : ℝ, 0 < Ω.eval₂ y v w + (ddc (slice F (t : ℂ))).eval₂ y v w := fun t => by
      rw [← φ.eval_slice h hF (hW t) y v w]
      have h4 := SmoothTwoForm.tames_iff.1 hΩ.tames (φ.toFun (t : ℂ) y)
        (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (φ.toFun (t : ℂ)) y v) (φ.mfderiv_ne_zero _ y hv)
      refine h4.trans_eq (eval₂_congr Ω rfl rfl ?_)
      exact (hJ _ _).trans (φ.mfderiv_smul_I (t : ℂ) y v).symm
    have h5 : 0 < ∫ t in (0 : ℝ)..1, (Ω.eval₂ y v w + (ddc (slice F (t : ℂ))).eval₂ y v w) :=
      intervalIntegral.intervalIntegral_pos_of_pos
        ((continuous_const.add h2).intervalIntegrable _ _) h3 one_pos
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (h2.intervalIntegrable _ _), intervalIntegral.integral_const, ← h1] at h5
    have h6 : (Ω + ddc m).eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y y v) =
        Ω.eval₂ y v w + (ddc m).eval₂ y v w :=
      (eval₂_congr (Ω + ddc m) rfl rfl (hJ y v)).trans (SmoothBundleForm.eval₂_add _ _ _ _ _)
    rw [h6]
    simpa using h5
  · obtain ⟨G, h1, h2⟩ := h.off_centre y hy
    refine ⟨G + m, ?_, fun a b => ?_⟩
    · filter_upwards [h1] with p hp
      rw [hp]
      rfl
    · have e1 := (SmoothBundleForm.eval₂_add Ω (ddc m) y a b)
      have e2 := (h2 a b).trans (SmoothBundleForm.eval₂_add _ _ _ _ _)
      have e3 := ddc_add_eval G m y a b
      refine e1.trans (Eq.trans ?_ (SmoothBundleForm.eval₂_add _ _ _ _ _).symm)
      rw [e2, e3, add_assoc]
  · obtain ⟨G, h1⟩ := h.near_centre y hy
    refine ⟨G + m, ?_⟩
    filter_upwards [h1] with p hp hpc
    rw [hp hpc]
    change _ = G p + m p - _
    ring
  · have h1 : ∀ t : ℝ, g (φ.toFun (t : ℂ) y) = slice F (t : ℂ) y + g y := fun t => by
      have h2 : slice F (t : ℂ) y = g (φ.toFun (t : ℂ) y) - g y := hF (Cylinder.pt (t : ℂ) y) hy
      rw [h2, sub_add_cancel]
    have h2 : Continuous fun t : ℝ => slice F (t : ℂ) y :=
      hsm.continuous.comp (continuous_id.prodMk continuous_const)
    simp only [h1]
    rw [intervalIntegral.integral_add (h2.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, hm y]
    simp [add_comm]

end ModelFlow

end

/-! ### The vertical part of the moment map -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

namespace ModelFlow

variable {𝒴 : SncModel E M} (φ : ModelFlow 𝒴)

/-- The velocity of the flow at the time `0`. -/
private def vel (y : 𝒴.Y) : E × ℂ :=
  (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) (fun a : ℝ => φ.toFun (a : ℂ) y) 0 (1 : ℝ) : E × ℂ)

private theorem total_zero (y : 𝒴.Y) : φ.total (Cylinder.pt 0 y) = y := φ.zero y

private theorem mfderiv_total_one (y : 𝒴.Y) :
    (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total (Cylinder.pt 0 y) ((1, 0) : ℂ × (E × ℂ)) :
      E × ℂ) = φ.vel y := by
  refine (Cylinder.mfderiv_line φ.contMDiff_total_real 0 1 y).symm.trans ?_
  have h1 : (fun t : ℝ => φ.total (Cylinder.pt (0 + t • (1 : ℂ)) y)) =
      fun a : ℝ => φ.toFun (a : ℂ) y := by
    funext t
    change φ.toFun (0 + t • (1 : ℂ)) y = _
    simp
  rw [h1]
  rfl

private theorem mfderiv_total_I (y : 𝒴.Y) :
    (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total (Cylinder.pt 0 y)
      ((Complex.I, 0) : ℂ × (E × ℂ)) : E × ℂ) = Complex.I • φ.vel y := by
  have h1 : ((Complex.I, 0) : ℂ × (E × ℂ)) = Complex.I • ((1, 0) : ℂ × (E × ℂ)) := by simp
  rw [h1, ← mfderiv_total_one]
  exact MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
    (φ.contMDiff_total.mdifferentiableAt (by simp)) Complex.I _

private theorem mfderiv_total_right (y : 𝒴.Y) (v : E × ℂ) :
    (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total (Cylinder.pt 0 y) ((0, v) : ℂ × (E × ℂ)) :
      E × ℂ) = v := by
  refine (Cylinder.mfderiv_slice φ.contMDiff_total_real 0 y v).symm.trans ?_
  have h1 : (fun y => φ.total (Cylinder.pt 0 y)) = id := funext φ.zero
  rw [h1, mfderiv_id]
  rfl

/-- The potential of an invariant form is differentiated along the flow with imaginary time. This gives
the vertical part of the moment map. -/
private theorem exists_moment {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Ω g d)
    (hinv : ∀ (t : ℝ) y, ¬𝒴.Central y → g (φ.toFun (t : ℂ) y) = g y) :
    ∃ H : SmoothFun (E × ℂ) 𝒴.Y,
      (∀ y, ¬𝒴.Central y → ∀ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G →
        -(2 * Real.pi)⁻¹ * H y = dcAt G y (φ.vel y)) ∧
      ∀ y (p : E × ℂ), Ω.eval₂ y (φ.vel y) p =
        (𝒴.pullForm ω₀).eval₂ y (φ.vel y) p + (2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E × ℂ) H y p := by
  obtain ⟨F, hF⟩ := φ.exists_difference h
  have hFinv : ∀ (s : ℝ) (c : ℂ) (y : 𝒴.Y), F (Cylinder.pt (c + s) y) = F (Cylinder.pt c y) := by
    intro s c y
    refine congrFun (Continuous.ext_on 𝒴.dense_not_central
      (F.contMDiff.continuous.comp (contMDiff_cylinder_pt (F := E × ℂ) (N := 𝒴.Y) (c + s)).continuous)
      (F.contMDiff.continuous.comp (contMDiff_cylinder_pt (F := E × ℂ) (N := 𝒴.Y) c).continuous)
      fun y hy => ?_) y
    have h1 := hF (Cylinder.pt (c + s) y) hy
    have h2 := hF (Cylinder.pt c y) hy
    refine h1.trans (Eq.trans ?_ h2.symm)
    change g (φ.toFun (c + s) y) - g y = g (φ.toFun c y) - g y
    rw [add_comm c, φ.add, hinv s _ fun h' => hy ((φ.central_iff c y).1 h')]
  obtain ⟨H, hH, hH'⟩ := exists_ddc_ds F hFinv
  refine ⟨H, fun y hy G hG => ?_, fun y p => ?_⟩
  · let U : SmoothFun (ℂ × (E × ℂ)) (Cylinder 𝒴.Y) := G.comp ⟨φ.total, φ.contMDiff_total_real⟩
    have hcurve : Continuous fun t : ℝ => φ.total (Cylinder.pt (0 + t • Complex.I) y) :=
      φ.cont.comp ((by fun_prop : Continuous fun t : ℝ => (0 + t • Complex.I : ℂ)).prodMk
        continuous_const)
    have h1 : (fun t : ℝ => F (Cylinder.pt (0 + t • Complex.I) y)) =ᶠ[𝓝 0]
        fun t : ℝ => U (Cylinder.pt (0 + t • Complex.I) y) - g y := by
      have h2 : Tendsto (fun t : ℝ => φ.total (Cylinder.pt (0 + t • Complex.I) y)) (𝓝 0) (𝓝 y) := by
        have h3 := hcurve.tendsto 0
        rw [zero_smul, add_zero, total_zero] at h3
        exact h3
      filter_upwards [h2.eventually hG] with t ht
      have h3 := hF (Cylinder.pt (0 + t • Complex.I) y) hy
      rw [ht] at h3
      exact h3
    have h2 : deriv (fun t : ℝ => U (Cylinder.pt (0 + t • Complex.I) y)) 0 =
        mvfderiv 𝓘(ℝ, E × ℂ) G y (Complex.I • φ.vel y : E × ℂ) := by
      have h3 : mvfderiv 𝓘(ℝ, ℂ × (E × ℂ)) U (Cylinder.pt 0 y) ((Complex.I, 0) : ℂ × (E × ℂ)) =
          deriv (fun t : ℝ => U (Cylinder.pt (0 + t • Complex.I) y)) 0 := by
        refine (Cylinder.mfderiv_line U.contMDiff 0 Complex.I y).symm.trans ?_
        rw [mfderiv_eq_fderiv]
        rfl
      rw [← h3]
      have h4 := mvfderiv_comp_apply (Cylinder.pt 0 y)
        (G.contMDiff.mdifferentiableAt (x := φ.total (Cylinder.pt 0 y)) (by simp))
        (φ.contMDiff_total_real.mdifferentiableAt (by simp)) ((Complex.I, 0) : ℂ × (E × ℂ))
      refine h4.trans ?_
      have h5 : ∀ {q : 𝒴.Y} {v w : E × ℂ}, q = y → v = w →
          mvfderiv 𝓘(ℝ, E × ℂ) G q v = mvfderiv 𝓘(ℝ, E × ℂ) G y w := by
        rintro q v w rfl rfl; rfl
      exact h5 (φ.total_zero y) (φ.mfderiv_total_I y)
    have h3 : H y = mvfderiv 𝓘(ℝ, E × ℂ) G y (Complex.I • φ.vel y : E × ℂ) := by
      rw [hH y, h1.deriv_eq, deriv_sub_const, h2]
    rw [h3]
    rfl
  · have h1 := φ.eval_total h hF (Cylinder.pt 0 y) ((1, 0) : ℂ × (E × ℂ)) ((0, p) : ℂ × (E × ℂ))
    have h2 := hH' y p
    have h3 : ∀ β : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y, β.eval₂ (φ.total (Cylinder.pt 0 y))
        (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total (Cylinder.pt 0 y) ((1, 0) : ℂ × (E × ℂ)))
        (mfderiv 𝓘(ℝ, ℂ × (E × ℂ)) 𝓘(ℝ, E × ℂ) φ.total (Cylinder.pt 0 y) ((0, p) : ℂ × (E × ℂ))) =
          β.eval₂ y (φ.vel y) p := fun β =>
      eval₂_congr β (φ.total_zero y) (φ.mfderiv_total_one y) (φ.mfderiv_total_right y p)
    have h4 : ∀ β : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y, β.eval₂ y (0 : E × ℂ) p = 0 := fun β =>
      SmoothBundleForm.eval₂_zero_left _ _ _
    have key : ∀ A A' W W' z₁ z₂ dF K : ℝ, A + z₁ = z₂ + W + dF → A = A' → W = W' → z₁ = 0 → z₂ = 0 →
        dF = K → A' = W' + K := by
      intro A A' W W' z₁ z₂ dF K k1 k2 k3 k4 k5 k6
      rw [← k2, ← k3, ← k6]; linarith
    exact key _ _ _ _ _ _ _ _ h1 (h3 Ω) (h3 _) (h4 _) (h4 _) h2

end ModelFlow

end

/-! ### The compact group of a model -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

namespace Model

variable (𝒴 : Model D)

/-! ### The flows of the complex group -/

private theorem lift_continuous (z : Fin r → ℂ) (s : ℂ) : Continuous (𝒴.lift z s) :=
  𝒴.lift_holomorphic.continuous.comp (Continuous.prodMk_right (z, s))

private theorem lift_zero (y : 𝒴.Y) : 𝒴.lift 0 0 y = y := by
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central (𝒴.lift_continuous 0 0)
    continuous_id fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  simp [𝒴.lift_point, D.T.act_zero]

private theorem lift_add (z z' : Fin r → ℂ) (s s' : ℂ) (y : 𝒴.Y) :
    𝒴.lift (z + z') (s + s') y = 𝒴.lift z s (𝒴.lift z' s' y) := by
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central (𝒴.lift_continuous _ _)
    ((𝒴.lift_continuous z s).comp (𝒴.lift_continuous z' s')) fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  simp only [Function.comp_apply, 𝒴.lift_point, D.T.act_add]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring_nf

private theorem lift_comm (z z' : Fin r → ℂ) (s s' : ℂ) (y : 𝒴.Y) :
    𝒴.lift z s (𝒴.lift z' s' y) = 𝒴.lift z' s' (𝒴.lift z s y) := by
  rw [← lift_add, ← lift_add, add_comm z, add_comm s]

private theorem not_central_point (x : M) (l : ℂ) : ¬𝒴.Central (𝒴.point x l) := by
  by_cases hl : l = 0 <;> simp [SncModel.Central, 𝒴.base_point, hl]

private theorem central_lift {y : 𝒴.Y} (hy : 𝒴.Central y) (z : Fin r → ℂ) (s : ℂ) :
    𝒴.Central (𝒴.lift z s y) := by
  by_contra h
  obtain ⟨x, l, e⟩ := 𝒴.eq_point h
  have h1 : 𝒴.lift (-z) (-s) (𝒴.lift z s y) = y := by
    rw [← lift_add, neg_add_cancel, neg_add_cancel, lift_zero]
  rw [e, 𝒴.lift_point] at h1
  exact 𝒴.not_central_point _ _ (h1.symm ▸ hy)

/-- The flow in the direction `(z, s)` of the complex group. -/
private def flow (z : Fin r → ℂ) (s : ℂ) : ModelFlow 𝒴.toSncModel where
  toFun c y := 𝒴.lift (c • z) (c • s) y
  holomorphic := by
    have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞ fun c : ℂ => c • z :=
      (contDiff_id.smul contDiff_const).contMDiff
    have h2 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ fun c : ℂ => c • s :=
      (contDiff_id.smul contDiff_const).contMDiff
    exact 𝒴.lift_holomorphic.comp
      (((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_fst)).prodMk contMDiff_snd)
  zero y := by rw [zero_smul, zero_smul, 𝒴.lift_zero]
  add c c' y := by rw [add_smul, add_smul, 𝒴.lift_add]
  central_apply hy c := 𝒴.central_lift hy _ _

private theorem flow_one (z : Fin r → ℂ) (s : ℂ) : (𝒴.flow z s).toFun 1 = 𝒴.lift z s := by
  funext y
  change 𝒴.lift ((1 : ℂ) • z) ((1 : ℂ) • s) y = _
  rw [one_smul, one_smul]

variable [T2Space M]

private theorem toM_lift (z : Fin r → ℂ) (s : ℂ) (y : 𝒴.Y) :
    𝒴.toM (𝒴.lift z s y) = D.T.act z (𝒴.toM y) := by
  have h1 : Continuous (D.T.act z) := D.T.holomorphic.continuous.comp (Continuous.prodMk_right z)
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central
    (𝒴.toM_holomorphic.continuous.comp (𝒴.lift_continuous z s))
    (h1.comp 𝒴.toM_holomorphic.continuous) fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  simp only [Function.comp_apply, 𝒴.lift_point, 𝒴.toM_point]

omit [T2Space M] in
private theorem pullForm_eval (y : 𝒴.Y) (v w : E × ℂ) : (𝒴.pullForm D.ω₀).eval₂ y v w =
    D.ω₀.eval₂ (𝒴.toM y) (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y v)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y w) :=
  SmoothForm.eval₂_mpullback 𝒴.toM 𝒴.toM_contMDiff_real D.ω₀ y v w

/-- The compact torus and all of `ℂ^*` preserve the pullback of the reference form. -/
private theorem pullForm_lift (a : Fin r → ℝ) (s : ℂ) (y : 𝒴.Y) (v w : E × ℂ) :
    (𝒴.pullForm D.ω₀).eval₂ (𝒴.lift (fun i => (a i : ℂ)) s y)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (𝒴.lift (fun i => (a i : ℂ)) s) y v)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (𝒴.lift (fun i => (a i : ℂ)) s) y w) =
        (𝒴.pullForm D.ω₀).eval₂ y v w := by
  have hf : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ (𝒴.lift (fun i => (a i : ℂ)) s) := by
    rw [← flow_one]
    exact (𝒴.flow _ _).contMDiff_at_real 1
  have hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.T.real a) := by
    have h1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (D.T.real a) :=
      D.T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
    simpa only [modelWithCornersSelf_restrictScalars] using h1.restrictScalars ℝ
  have hπ := 𝒴.toM_contMDiff_real
  have hcomp : 𝒴.toM ∘ 𝒴.lift (fun i => (a i : ℂ)) s = D.T.real a ∘ 𝒴.toM :=
    funext fun y => 𝒴.toM_lift _ s y
  have hd : ∀ v : E × ℂ, (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM (𝒴.lift (fun i => (a i : ℂ)) s y)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (𝒴.lift (fun i => (a i : ℂ)) s) y v) : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) (𝒴.toM y)
          (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y v) := fun v => by
    have h1 := mfderiv_comp_apply y (hπ.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply y (hT.mdifferentiableAt (by simp))
      (hπ.mdifferentiableAt (by simp)) v
    rw [hcomp] at h1
    exact h1.symm.trans h2
  refine (𝒴.pullForm_eval _ _ _).trans (Eq.trans ?_ (𝒴.pullForm_eval y v w).symm)
  exact (eval₂_congr D.ω₀ (𝒴.toM_lift _ s y) (hd v) (hd w)).trans (D.preserves a _ _ _)

/-- The direction of the circle `j` in the torus. -/
private def dirTorus (j : Option (Fin r)) : Fin r → ℝ := j.elim 0 fun i => Pi.single i 1

/-- The direction of the circle `j` in `ℂ^*`. -/
private def dirScale (j : Option (Fin r)) : ℂ := j.elim (2 * Real.pi * Complex.I) fun _ => 0

/-- The flow of the circle `j` of the compact group. -/
private def circle (j : Option (Fin r)) : ModelFlow 𝒴.toSncModel :=
  𝒴.flow (fun k => (dirTorus j k : ℂ)) (dirScale j)

private theorem circle_real (j : Option (Fin r)) (t : ℝ) : (𝒴.circle j).toFun (t : ℂ) =
    𝒴.lift (fun k => ((t • dirTorus j) k : ℂ)) ((t : ℂ) • dirScale j) := by
  funext y
  change 𝒴.lift ((t : ℂ) • fun k => (dirTorus j k : ℂ)) ((t : ℂ) • dirScale j) y = _
  congr 1
  funext k
  simp

private theorem circle_some (i : Fin r) (t : ℝ) (y : 𝒴.Y) :
    (𝒴.circle (some i)).toFun (t : ℂ) y = 𝒴.lift (Pi.single i (t : ℂ)) 0 y := by
  rw [circle_real]
  congr 1
  · funext k
    by_cases hk : k = i
    · subst hk; simp [dirTorus]
    · simp [dirTorus, hk]
  · simp [dirScale]

private theorem circle_none (b : ℝ) (y : 𝒴.Y) :
    (𝒴.circle none).toFun ((b / (2 * Real.pi) : ℝ) : ℂ) y = 𝒴.lift 0 (Complex.I * b) y := by
  rw [circle_real]
  congr 1
  · funext k
    simp [dirTorus]
  · have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [dirScale, Option.elim_none, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp

/-- The time `1` of a circle is the identity. -/
private theorem circle_one (j : Option (Fin r)) (y : 𝒴.Y) : (𝒴.circle j).toFun 1 y = y := by
  rw [circle, flow_one]
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central (𝒴.lift_continuous _ _)
    continuous_id fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  rw [𝒴.lift_point, id]
  cases j with
  | none =>
    have h1 : (fun k => (dirTorus (none : Option (Fin r)) k : ℂ)) = 0 := by
      funext k; simp [dirTorus]
    have h2 : Complex.exp (-dirScale (none : Option (Fin r))) = 1 := by
      rw [dirScale, Option.elim_none, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [h1, D.T.act_zero, h2, one_mul]
  | some i =>
    have h1 : (fun k => (dirTorus (some i) k : ℂ)) =
        fun k => ((Pi.single i 1 : Fin r → ℤ) k : ℂ) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [dirTorus]
      · simp [dirTorus, hk]
    have h2 : Complex.exp (-dirScale (some i)) = 1 := by simp [dirScale]
    rw [h1, D.T.periodic, h2, one_mul]

/-- A Kähler class contains a Kähler form with a potential that is invariant under each circle of the
compact group. -/
private theorem exists_circle_invariant {d : 𝒴.ι → ℝ} (h : 𝒴.IsKahlerClass D.ω₀ d)
    (S : Finset (Option (Fin r))) :
    ∃ (Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g : 𝒴.Y → ℝ), Ω.IsKahlerForm (E × ℂ) ∧
      𝒴.IsPotential D.ω₀ Ω g d ∧
        ∀ j ∈ S, ∀ (t : ℝ) y, ¬𝒴.Central y → g ((𝒴.circle j).toFun (t : ℂ) y) = g y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨Ω, g, h1, h2⟩ := h
    exact ⟨Ω, g, h1, h2, by simp⟩
  | insert j S _ ih =>
    obtain ⟨Ω, g, h1, h2, h3⟩ := ih
    obtain ⟨Ω', g', h1', h2', h3'⟩ := (𝒴.circle j).exists_average h2 h1 fun t y v w => by
      rw [circle_real]
      exact 𝒴.pullForm_lift _ _ y v w
    refine ⟨Ω', g', h1', h2', fun k hk t y hy => ?_⟩
    have hy' : ¬𝒴.Central ((𝒴.circle k).toFun (t : ℂ) y) := fun h' =>
      hy (((𝒴.circle k).central_iff _ y).1 h')
    rw [h3' _ hy', h3' _ hy]
    rcases Finset.mem_insert.1 hk with rfl | hk
    · -- a translation of the circle
      let f : ℝ → ℝ := fun τ => g ((𝒴.circle k).toFun (τ : ℂ) y)
      have hf : Function.Periodic f 1 := fun τ => by
        change g ((𝒴.circle k).toFun ((τ + 1 : ℝ) : ℂ) y) = _
        rw [Complex.ofReal_add, Complex.ofReal_one, (𝒴.circle k).add, circle_one]
      have h4 : ∀ τ : ℝ, g ((𝒴.circle k).toFun (τ : ℂ) ((𝒴.circle k).toFun (t : ℂ) y)) =
          f (τ + t) := fun τ => by
        rw [← (𝒴.circle k).add, ← Complex.ofReal_add]
      simp only [h4]
      rw [intervalIntegral.integral_comp_add_right f t, zero_add, add_comm (1 : ℝ) t,
        hf.intervalIntegral_add_eq t 0, zero_add]
    · refine intervalIntegral.integral_congr fun τ _ => ?_
      have h4 : (𝒴.circle j).toFun (τ : ℂ) ((𝒴.circle k).toFun (t : ℂ) y) =
          (𝒴.circle k).toFun (t : ℂ) ((𝒴.circle j).toFun (τ : ℂ) y) := 𝒴.lift_comm _ _ _ _ y
      change g _ = g _
      rw [h4]
      exact h3 k hk t _ fun h' => hy (((𝒴.circle j).central_iff _ y).1 h')

/-- A function that is invariant under each circle is invariant under the compact group. -/
private theorem invariant_of_circles {g : 𝒴.Y → ℝ}
    (h : ∀ (j : Option (Fin r)) (t : ℝ) y, ¬𝒴.Central y → g ((𝒴.circle j).toFun (t : ℂ) y) = g y)
    (a : Fin r → ℝ) (b : ℝ) (y : 𝒴.Y) (hy : ¬𝒴.Central y) :
    g (𝒴.lift (fun i => (a i : ℂ)) (Complex.I * b) y) = g y := by
  have hc : ∀ z s y, ¬𝒴.Central y → ¬𝒴.Central (𝒴.lift z s y) := fun z s y hy h' => by
    have h1 := 𝒴.central_lift h' (-z) (-s)
    rw [← lift_add, neg_add_cancel, neg_add_cancel, lift_zero] at h1
    exact hy h1
  have h1 : ∀ y, ¬𝒴.Central y → g (𝒴.lift (∑ i, Pi.single i (a i : ℂ)) 0 y) = g y := by
    refine Finset.sum_induction (fun i => (Pi.single i (a i : ℂ) : Fin r → ℂ))
      (fun z => ∀ y, ¬𝒴.Central y → g (𝒴.lift z 0 y) = g y) (fun z z' hz hz' y hy => ?_)
      (fun y _ => by rw [lift_zero]) fun i _ y hy => ?_
    · have h2 := 𝒴.lift_add z z' 0 0 y
      rw [add_zero] at h2
      rw [h2, hz _ (hc _ _ y hy), hz' y hy]
    · rw [← circle_some]
      exact h _ _ y hy
  rw [Finset.univ_sum_single] at h1
  have h2 := 𝒴.lift_add (fun i => (a i : ℂ)) 0 0 (Complex.I * b) y
  rw [add_zero, zero_add] at h2
  rw [h2, h1 _ (hc _ _ y hy), ← circle_none]
  exact h _ _ y hy

/-- A form with an invariant potential is invariant. -/
private theorem invariant_form {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (h : 𝒴.IsPotential D.ω₀ Ω g d) (a : Fin r → ℝ) (s : ℂ)
    (hg : ∀ y, ¬𝒴.Central y → g (𝒴.lift (fun i => (a i : ℂ)) s y) = g y) (y : 𝒴.Y) (v w : E × ℂ) :
    Ω.eval₂ (𝒴.lift (fun i => (a i : ℂ)) s y)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (𝒴.lift (fun i => (a i : ℂ)) s) y v)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (𝒴.lift (fun i => (a i : ℂ)) s) y w) = Ω.eval₂ y v w := by
  let φ := 𝒴.flow (fun i => (a i : ℂ)) s
  have h1 : φ.toFun 1 = 𝒴.lift (fun i => (a i : ℂ)) s := 𝒴.flow_one _ _
  obtain ⟨F, hF⟩ := φ.exists_difference h
  have h2 : ModelFlow.slice F 1 = 0 := by
    refine DFunLike.coe_injective (Continuous.ext_on 𝒴.dense_not_central
      (ModelFlow.slice F 1).contMDiff.continuous continuous_const fun y hy => ?_)
    refine (hF (Cylinder.pt 1 y) hy).trans ?_
    change g (φ.toFun 1 y) - g y = 0
    rw [h1, hg y hy, sub_self]
  have h3 := φ.eval_slice h hF (c := 1) (fun y v w => by rw [h1]; exact 𝒴.pullForm_lift a s y v w) y v w
  have h4 : (ddc (0 : SmoothFun (E × ℂ) 𝒴.Y)).eval₂ y v w = 0 := by
    have h5 := ddc_add_eval (0 : SmoothFun (E × ℂ) 𝒴.Y) 0 y v w
    rw [add_zero] at h5
    linarith
  rw [h2, h4, add_zero, h1] at h3
  exact h3

private theorem vel_circle (i : Fin r) (y : 𝒴.Y) : (𝒴.circle (some i)).vel y = 𝒴.field i y := by
  have h1 : (fun a : ℝ => (𝒴.circle (some i)).toFun (a : ℂ) y) =
      fun a : ℝ => 𝒴.lift (Pi.single i (a : ℂ)) 0 y := funext fun a => 𝒴.circle_some i a y
  unfold ModelFlow.vel field
  rw [h1]
  rfl

/-- The projection to `M` maps the generating fields to the generating fields. -/
private theorem mfderiv_toM_field (i : Fin r) (y : 𝒴.Y) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y (𝒴.field i y) : E) = D.T.field i (𝒴.toM y) := by
  let φ := 𝒴.circle (some i)
  have hπ := 𝒴.toM_contMDiff_real
  have h1 := mfderiv_comp_apply_of_eq (y := y) (Cylinder.pt 0 y)
    (hπ.mdifferentiableAt (by simp)) (φ.contMDiff_total_real.mdifferentiableAt (by simp))
    (φ.total_zero y) ((1, 0) : ℂ × (E × ℂ))
  have h2 := Cylinder.mfderiv_line (hπ.comp φ.contMDiff_total_real) 0 1 y
  have h3 : (fun t : ℝ => (𝒴.toM ∘ φ.total) (Cylinder.pt (0 + t • (1 : ℂ)) y)) =
      fun a : ℝ => D.T.real (Pi.single i a) (𝒴.toM y) := by
    funext t
    have h4 : φ.total (Cylinder.pt (0 + t • (1 : ℂ)) y) = 𝒴.lift (Pi.single i (t : ℂ)) 0 y := by
      rw [← circle_some]
      change φ.toFun (0 + t • (1 : ℂ)) y = φ.toFun (t : ℂ) y
      simp
    rw [Function.comp_apply, h4, 𝒴.toM_lift, TorusAction.real]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [h3] at h2
  have h5 := (φ.mfderiv_total_one y).trans (𝒴.vel_circle i y)
  refine Eq.trans ?_ h2.symm
  refine Eq.trans ?_ h1.symm
  exact (congrArg (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y) h5).symm

end Model

end

end WeightedYTD

end

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- A Kähler class `α + ∑ d_i E_i` on a model to which the torus lifts is the class of a test
configuration. -/
theorem Model.exists_test (𝒴 : Model D) {d : 𝒴.ι → ℝ} (h : 𝒴.IsKahlerClass D.ω₀ d) :
    ∃ 𝒳 : Test D, ∃ e : 𝒳.toModel = 𝒴, e ▸ 𝒳.div = d := by
  obtain ⟨Ω, g, hK, hP, hinv⟩ := 𝒴.exists_circle_invariant h Finset.univ
  have hinv' := fun j => hinv j (Finset.mem_univ j)
  choose H hH hH' using fun i : Fin r => (𝒴.circle (some i)).exists_moment hP (hinv' (some i))
  let mm : Fin r → SmoothFun (E × ℂ) 𝒴.Y := fun i =>
    (D.m i).comp ⟨𝒴.toM, 𝒴.toM_contMDiff_real⟩ + (-(2 * Real.pi)⁻¹) • H i
  have hmom : ∀ i y (p : E × ℂ),
      mvfderiv 𝓘(ℝ, E × ℂ) (mm i) y p = -Ω.eval₂ y (𝒴.field i y) p := fun i y p => by
    let m₁ : SmoothFun (E × ℂ) 𝒴.Y := (D.m i).comp ⟨𝒴.toM, 𝒴.toM_contMDiff_real⟩
    have hd : ∀ f : SmoothFun (E × ℂ) 𝒴.Y, MDifferentiableAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) f y := fun f =>
      f.contMDiff.mdifferentiableAt (by simp)
    have h1 : mvfderiv 𝓘(ℝ, E × ℂ) (mm i) y p = mvfderiv 𝓘(ℝ, E × ℂ) m₁ y p +
        -(2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E × ℂ) (H i) y p :=
      (DFunLike.congr_fun (mvfderiv_add (hd m₁) (hd ((-(2 * Real.pi)⁻¹) • H i))) p).trans
        (congrArg (mvfderiv 𝓘(ℝ, E × ℂ) m₁ y p + ·) (DFunLike.congr_fun
          (mvfderiv_const_smul (I := 𝓘(ℝ, E × ℂ)) (-(2 * Real.pi)⁻¹) (f := H i)) p))
    have h2 : mvfderiv 𝓘(ℝ, E × ℂ) m₁ y p = mvfderiv 𝓘(ℝ, E) (D.m i) (𝒴.toM y)
        (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y p) :=
      mvfderiv_comp_apply y ((D.m i).contMDiff.mdifferentiableAt (by simp))
        (𝒴.toM_contMDiff_real.mdifferentiableAt (by simp)) p
    have h3 := D.moment i (𝒴.toM y) (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y p)
    have h4 : (𝒴.pullForm D.ω₀).eval₂ y (𝒴.field i y) p = D.ω₀.eval₂ (𝒴.toM y)
        (D.T.field i (𝒴.toM y)) (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒴.toM y p) :=
      (𝒴.pullForm_eval _ _ _).trans
        (eval₂_congr D.ω₀ rfl (𝒴.mfderiv_toM_field i y) rfl)
    have h5 := hH' i y p
    rw [𝒴.vel_circle] at h5
    rw [h1, h2, h5, h4]
    refine (congrArg (· + _) h3).trans ?_
    ring
  let 𝒳 : Test D :=
    { toModel := 𝒴
      Ω := Ω
      kahler := hK
      invariant := fun a b y p q => 𝒴.invariant_form hP a (Complex.I * b)
        (fun y hy => 𝒴.invariant_of_circles hinv' a b y hy) y p q
      pot := g
      div := d
      isPotential := hP
      mom := mm
      moment := hmom
      mom_normalized := fun i y hy G hG => by
        have h1 := hH i y hy G hG
        rw [𝒴.vel_circle] at h1
        exact congrArg (D.m i (𝒴.toM y) + ·) h1 }
  exact ⟨𝒳, rfl, rfl⟩

end WeightedYTD
