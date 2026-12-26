/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Inputs.Symmetry
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree


/-!
# Tools for the weighted energy on curves, part 1

Radial functions, forms in charts, holomorphic fields, the smooth ray and its moment map. Copied from the proof of the slope formula.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published


/-! ### Radial functions on the plane -/

theorem hasFDerivAt_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun z : ℂ => f (Real.log ‖z‖))
      ((deriv f (Real.log ‖z‖) * (‖z‖ ^ 2)⁻¹) • innerSL ℝ z) z := by
  have h0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := (h1.log h0).const_mul (2⁻¹ : ℝ)
  have h3 : (fun z : ℂ => (2⁻¹ : ℝ) * Real.log (‖z‖ ^ 2)) = fun z : ℂ => Real.log ‖z‖ := by
    funext w; rw [Real.log_pow]; push_cast; ring
  rw [h3] at h2
  have h4 := ((hf.differentiable (by simp)) (Real.log ‖z‖)).hasDerivAt.comp_hasFDerivAt z h2
  refine h4.congr_fderiv ?_
  ext w
  simp
  ring

theorem second_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    iteratedFDeriv ℝ 2 (fun z : ℂ => f (Real.log ‖z‖)) z ![v, v] =
      deriv (deriv f) (Real.log ‖z‖) * ((‖z‖ ^ 2)⁻¹ * inner ℝ z v) ^ 2 +
        deriv f (Real.log ‖z‖) *
          ((‖z‖ ^ 2)⁻¹ * inner ℝ v v - 2 * ((‖z‖ ^ 2)⁻¹ * inner ℝ z v) ^ 2) := by
  have h0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hev : fderiv ℝ (fun z : ℂ => f (Real.log ‖z‖)) =ᶠ[𝓝 z]
      fun z => (deriv f (Real.log ‖z‖) * (‖z‖ ^ 2)⁻¹) • innerSL ℝ z := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (hasFDerivAt_radial hf hw).fderiv
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := (hasFDerivAt_radial hf' hz).mul ((hasDerivAt_inv h0).comp_hasFDerivAt z h1)
  have h3 : HasFDerivAt (fun z : ℂ => (deriv f (Real.log ‖z‖) * (‖z‖ ^ 2)⁻¹) • innerSL ℝ z) _ z :=
    h2.smul (innerSL ℝ (E := ℂ)).hasFDerivAt
  have h5 : (innerSL ℝ v) v = ‖v‖ ^ 2 := by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [iteratedFDeriv_two_apply, hev.fderiv_eq, h3.fderiv]
  simp
  rw [h5]
  field_simp
  ring

theorem laplacian_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : z ≠ 0) :
    iteratedFDeriv ℝ 2 (fun z : ℂ => f (Real.log ‖z‖)) z ![1, 1] +
      iteratedFDeriv ℝ 2 (fun z : ℂ => f (Real.log ‖z‖)) z ![Complex.I, Complex.I] =
        deriv (deriv f) (Real.log ‖z‖) * (‖z‖ ^ 2)⁻¹ := by
  have h0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [second_radial hf hz, second_radial hf hz]
  have h2 : inner ℝ z (1 : ℂ) = z.re := by simp [Complex.inner]
  have h3 : inner ℝ z Complex.I = z.im := by simp [Complex.inner]
  have h4 : inner ℝ (1 : ℂ) (1 : ℂ) = 1 := by simp
  have h5 : inner ℝ Complex.I Complex.I = 1 := by simp
  rw [h2, h3, h4, h5]
  rw [h1] at h0 ⊢
  field_simp
  ring

theorem integral_radial (g : ℝ → ℝ) :
    ∫ l : ℂ, g (Real.log ‖l‖) * (‖l‖ ^ 2)⁻¹ = 2 * Real.pi * ∫ s : ℝ, g s := by
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun y : ℝ => g (Real.log y) * (y ^ 2)⁻¹)
  have h2 : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have h3 : ∫ y in Set.Ioi (0 : ℝ), y ^ (finrank ℝ ℂ - 1) • (g (Real.log y) * (y ^ 2)⁻¹) =
      ∫ s : ℝ, g s := by
    have h4 := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) (f := Real.exp)
      (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      Real.exp_injective.injOn
      (fun y : ℝ => y ^ (finrank ℝ ℂ - 1) • (g (Real.log y) * (y ^ 2)⁻¹))
    rw [Set.image_univ, Real.range_exp] at h4
    rw [h4, Measure.restrict_univ]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have h5 : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    simp only [Complex.finrank_real_complex, Real.log_exp, smul_eq_mul, abs_of_pos (Real.exp_pos s)]
    field_simp
    simp
  rw [h1, h2, h3, Complex.finrank_real_complex]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The pairing of a radial function with the Laplacian of a radial test function. -/
theorem integral_laplacian_radial (A : ℝ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∫ l : ℂ, A (Real.log ‖l‖) *
        (iteratedFDeriv ℝ 2 (fun z : ℂ => f (Real.log ‖z‖)) l ![1, 1] +
          iteratedFDeriv ℝ 2 (fun z : ℂ => f (Real.log ‖z‖)) l ![Complex.I, Complex.I]) =
      2 * Real.pi * ∫ s : ℝ, A s * deriv (deriv f) s := by
  rw [← integral_radial]
  refine integral_congr_ae ?_
  have h : ∀ᵐ l : ℂ, l ≠ 0 := by
    simp [ae_iff]
  filter_upwards [h] with l hl
  rw [laplacian_radial hf hl]
  ring

theorem contDiff_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : ∀ s ≤ 1, f s = f 1) :
    ContDiff ℝ ∞ fun z : ℂ => f (Real.log ‖z‖) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h : (fun z : ℂ => f (Real.log ‖z‖)) =ᶠ[𝓝 0] fun _ => f 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
      refine hc _ ?_
      have h1 : ‖w‖ < 1 := by simpa using hw
      exact (Real.log_nonpos (norm_nonneg w) h1.le).trans zero_le_one
    exact contDiffAt_const.congr_of_eventuallyEq h
  · exact hf.contDiffAt.comp z ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz))

theorem hasCompactSupport_radial {f : ℝ → ℝ} {K : ℝ} (h0 : ∀ s, K ≤ s → f s = 0) :
    HasCompactSupport fun z : ℂ => f (Real.log ‖z‖) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (max 1 (Real.exp K))) fun z hz => ?_
  by_contra hn
  have h1 : max 1 (Real.exp K) < ‖z‖ := by simpa using hn
  have h2 : 0 < ‖z‖ := lt_trans one_pos (lt_of_le_of_lt (le_max_left _ _) h1)
  exact hz (h0 _ ((Real.le_log_iff_exp_le h2).2 ((le_max_right _ _).trans h1.le)))

/-! ### The cut-off functions -/

/-- A smooth probability density near `c`. -/
def dens (c δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  (⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩ : ContDiffBump c).normed volume

section Forms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-! ### Functions with `dd^c φ = 0` -/


/-- A smooth function in the preferred chart at `x₀`. -/
abbrev inChart (u : SmoothFun F N) (x₀ : N) : F → ℝ := u ∘ (extChartAt 𝓘(ℝ, F) x₀).symm

theorem contDiffOn_inChart (u : SmoothFun F N) (x₀ : N) :
    ContDiffOn ℝ ∞ (inChart u x₀) (extChartAt 𝓘(ℝ, F) x₀).target :=
  contMDiffOn_iff_contDiffOn.mp (u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

theorem contDiffAt_inChart (u : SmoothFun F N) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) : ContDiffAt ℝ ∞ (inChart u x₀) z :=
  (contDiffOn_inChart u x₀ z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)

/-- The form `realHalfDC u` in a chart, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential`. -/
theorem realHalfDC_inChartAt (φ : SmoothFun F N) (x₀ : N) {z : F}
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
theorem realIDelDelBar_inChartAt (φ : SmoothFun F N) (x₀ : N) {z : F}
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

theorem hessian_of_ddc_eq_zero {φ : SmoothFun F N} (h : ddc φ = 0) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v v +
      fderiv ℝ (fderiv ℝ (inChart φ x₀)) z (Complex.I • v) (Complex.I • v) = 0 := by
  have h0 : realIDelDelBar F φ = 0 :=
    (smul_eq_zero.mp h).resolve_left (inv_ne_zero Real.pi_ne_zero)
  have h1 := realIDelDelBar_inChartAt φ x₀ hz v (Complex.I • v)
  have h2 : RoughForm.inChartAt (realIDelDelBar F φ).val x₀ z = 0 := by
    rw [h0]
    exact congrFun (RoughForm.inChartAt_zero (I := 𝓘(ℝ, F)) (F := ℝ) (k := 2) x₀) z
  rw [h2, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h1
  have h3 : (0 : ℝ) = 2⁻¹ * (fderiv ℝ (fderiv ℝ (inChart φ x₀)) z (Complex.I • v) (Complex.I • v) -
    -fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v v) := h1
  linarith

/-- If `dd^c φ = 0`, then `φ` is harmonic on every complex line of a chart. -/
theorem harmonic_line {φ : SmoothFun F N} (h : ddc φ = 0) (x₀ : N) {z v : F} {t : ℂ}
    (ht : z + t • v ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    InnerProductSpace.HarmonicAt (fun s : ℂ => inChart φ x₀ (z + s • v)) t := by
  let A : ℂ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  have hA : ∀ s : ℂ, HasFDerivAt (fun s : ℂ => z + s • v) A s := fun s =>
    ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const v).const_add z
  have hAv : ∀ s : ℂ, A s = s • v := fun s => rfl
  have hopen : IsOpen {s : ℂ | z + s • v ∈ (extChartAt 𝓘(ℝ, F) x₀).target} :=
    (isOpen_extChartAt_target x₀).preimage (by fun_prop)
  have hsm : ∀ s : ℂ, z + s • v ∈ (extChartAt 𝓘(ℝ, F) x₀).target →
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
theorem eq_const_of_ddc_eq_zero [CompactSpace N] [ConnectedSpace N] {φ : SmoothFun F N}
    (h : ddc φ = 0) : ∃ c : ℝ, ∀ x, φ x = c := by
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set N)) Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  have hmax : ∀ y, φ y ≤ φ m := fun y => hm (Set.mem_univ y)
  refine ⟨φ m, fun x => ?_⟩
  have hclosed : IsClosed {x | φ x = φ m} := isClosed_eq φ.contMDiff.continuous continuous_const
  have hopen : IsOpen {x | φ x = φ m} := by
    refine isOpen_iff_mem_nhds.mpr fun y (hy : φ y = φ m) => ?_
    let z := extChartAt 𝓘(ℝ, F) y y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓘(ℝ, F)) y) z
      (mem_extChartAt_target y)
    have hcenter : inChart φ y z = φ m := by
      change φ ((extChartAt 𝓘(ℝ, F) y).symm z) = φ m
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
      have hmem : ∀ s ∈ Metric.ball (0 : ℂ) R, z + s • (w - z) ∈ (extChartAt 𝓘(ℝ, F) y).target :=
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
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, F) y) y := continuousAt_extChartAt y
    filter_upwards [hc.preimage_mem_nhds (Metric.ball_mem_nhds z hε),
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, F)) y] with x hx hxs
    have h1 := hz _ hx
    change φ ((extChartAt 𝓘(ℝ, F) y).symm (extChartAt 𝓘(ℝ, F) y x)) = φ m at h1
    rwa [(extChartAt 𝓘(ℝ, F) y).left_inv hxs] at h1
  have huniv : {x | φ x = φ m} = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨m, rfl⟩
  exact (Set.eq_univ_iff_forall.mp huniv) x

/-- Pullback along a holomorphic map commutes with `i ∂∂bar`. The proof is the one of
`mpullback_realIDelDelBar` in PaperLib. -/
theorem realIDelDelBar_comp {F' N' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℂ, F') ∞ N'] {f : N → N'}
    (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f) (hfR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f)
    (φ : SmoothFun F' N') :
    SmoothForm.mpullback f hfR (realIDelDelBar F' φ) = realIDelDelBar F (φ.comp ⟨f, hfR⟩) := by
  have h1 : SmoothForm.mpullback f hfR (realHalfDC F' φ) = realHalfDC F (φ.comp ⟨f, hfR⟩) := by
    ext x v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
    have h2 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x (![v 0] i)) =
        ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x (v 0)] := funext fun i => by fin_cases i; rfl
    rw [h2, realHalfDC_apply,
      ← (hf.mdifferentiableAt (by simp)).mfderiv_ofComplexManifold_apply (v 0)]
    congr 1
    exact (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) _).symm
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1, h1, realIDelDelBar_def]

end Forms

section Forms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℂ, F') ∞ N']

theorem ddc_eval (u : SmoothFun F N) (x : N) (v w : F) :
    (ddc u).eval₂ x v w = Real.pi⁻¹ * (realIDelDelBar F u).eval₂ x v w :=
  (SmoothForm.eval₂_smul _ _ x v w).trans (smul_eq_mul _ _)

/-- `dd^c u` depends only on the germ of `u`. -/
theorem ddc_congr {u w : SmoothFun F N} {x : N} (h : (u : N → ℝ) =ᶠ[𝓝 x] w) (a b : F) :
    (ddc u).eval₂ x a b = (ddc w).eval₂ x a b := by
  have h1 : ∀ᶠ y in 𝓝 x, (realHalfDC F u).val y = (realHalfDC F w).val y := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u y = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) w y := hy.mfderiv_eq
    rw [hv, realHalfDC_apply, realHalfDC_apply]
    congr 1
    exact DFunLike.congr_fun h2 _
  have h3 : (realIDelDelBar F u).val x = (realIDelDelBar F w).val x := by
    rw [coe_realIDelDelBar, coe_realIDelDelBar]
    exact mextDeriv_congr_of_eventuallyEq h1
  rw [ddc_eval, ddc_eval]
  congr 1
  refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans (Eq.trans ?_
    (SmoothBundleForm.eval₂_apply _ _ _ _).symm)
  exact DFunLike.congr_fun h3 _

/-- `dd^c` commutes with the pullback under a holomorphic map. -/
theorem ddc_comp {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f) (φ : SmoothFun F' N') (x : N) (v w : F) :
    (ddc (φ.comp ⟨f, hfR⟩)).eval₂ x v w =
      (ddc φ).eval₂ (f x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x w) := by
  rw [ddc_eval, ← realIDelDelBar_comp hf hfR φ]
  refine (congrArg (Real.pi⁻¹ * ·) ?_).trans (ddc_eval φ (f x) _ _).symm
  exact SmoothForm.eval₂_mpullback f hfR (realIDelDelBar F' φ) x v w

omit [IsManifold 𝓘(ℂ, F) ∞ N] in
theorem dcAt_congr {u w : SmoothFun F N} {x : N} (h : (u : N → ℝ) =ᶠ[𝓝 x] w) (v : F) :
    dcAt u x v = dcAt w x v := by
  have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u x = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) w x := h.mfderiv_eq
  unfold dcAt
  congr 1
  exact DFunLike.congr_fun h2 _

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
/-- The real derivative of a holomorphic map is complex linear. -/
theorem mfderiv_smul_I {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f) (x : N) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x (Complex.I • v : F) : F') =
      Complex.I • (show F' from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x v) :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ (hf.mdifferentiableAt (by simp)) _ _

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
theorem dcAt_comp {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f) (φ : SmoothFun F' N') (x : N) (v : F) :
    dcAt (φ.comp ⟨f, hfR⟩) x v = dcAt φ (f x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x v) := by
  unfold dcAt
  congr 1
  refine (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
    (hfR.mdifferentiableAt (by simp)) (Complex.I • v : F)).trans ?_
  exact congrArg (mvfderiv 𝓘(ℝ, F') φ (f x)) (mfderiv_smul_I hf x v)

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
theorem contMDiff_real_of_complex {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f := by
  simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ

/-- A closed invariant positive form is a Kähler form. -/
theorem isKahlerForm_of_eval [FiniteDimensional ℂ F] {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hc : β.IsClosed) (hi : ∀ x (v w : F), β.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = β.eval₂ x v w)
    (hp : ∀ x (v : F), v ≠ 0 → 0 < β.eval₂ x v (Complex.I • v : F)) : β.IsKahlerForm F := by
  have hJ : ∀ (x : N) (v : F), (SmoothAlmostComplexStructure.ofComplexManifold F N x v : F) =
      Complex.I • v := fun x v => SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) x v
  refine SmoothTwoForm.isKahlerForm_iff.mpr ⟨hc, ⟨?_, ?_⟩⟩
  · rw [SmoothTwoForm.invariant_iff]
    intro x v w
    exact (congrArg₂ (fun s t : F => β.eval₂ x s t) (hJ x v) (hJ x w)).trans (hi x v w)
  · rw [SmoothTwoForm.tames_iff]
    intro x v hv
    exact (hp x v hv).trans_eq (congrArg (fun t : F => β.eval₂ x v t) (hJ x v)).symm

theorem kahler_I_I {β : SmoothTwoForm 𝓘(ℝ, F) N} [FiniteDimensional ℂ F]
    (hβ : β.IsKahlerForm F) (x : N) (v w : F) :
    β.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = β.eval₂ x v w := by
  have hJ : ∀ v : F, (SmoothAlmostComplexStructure.ofComplexManifold F N x v : F) =
      Complex.I • v := fun v => SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) x v
  exact (congrArg₂ (fun s t : F => β.eval₂ x s t) (hJ v) (hJ w)).symm.trans
    (SmoothTwoForm.invariant_iff.1 hβ.invariant x v w)

theorem kahler_pos_push {β : SmoothTwoForm 𝓘(ℝ, F) N} [FiniteDimensional ℂ F]
    (hβ : β.IsKahlerForm F) (x : N) {v : F} (hv : v ≠ 0) : 0 < β.eval₂ x v (Complex.I • v : F) := by
  have hJ : (SmoothAlmostComplexStructure.ofComplexManifold F N x v : F) =
      Complex.I • v := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) x v
  exact (SmoothTwoForm.tames_iff.1 hβ.tames x v hv).trans_eq
    (congrArg (fun t : F => β.eval₂ x v t) hJ)

end Forms

/-! ### Holomorphic vector fields -/

section Fields

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The real derivative of a function along a tangent vector, read in a chart. -/
theorem mvfderiv_chart (u : SmoothFun F N) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    fderiv ℝ (inChart u x₀) z v = mvfderiv 𝓘(ℝ, F) u ((extChartAt 𝓘(ℝ, F) x₀).symm z)
      (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x₀).symm (Set.range 𝓘(ℂ, F)) z v : F) := by
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, F)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hsymmC : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, F)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, F)) x₀).mem_nhds hz)
  have h1 := mvfderiv_comp_apply z
    (u.contMDiff.mdifferentiable (by simp) ((extChartAt 𝓘(ℝ, F) x₀).symm z)) hsymm_mdiff v
  rw [mvfderiv_eq_fderiv] at h1
  refine h1.trans (congrArg (mvfderiv 𝓘(ℝ, F) u ((extChartAt 𝓘(ℝ, F) x₀).symm z)) ?_)
  have h2 : mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x₀).symm (Set.range 𝓘(ℂ, F)) z =
      mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x₀).symm z := by
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [h2]
  exact hsymmC.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v

/-- The generating field, read in the preferred chart at `x`. -/
def chartField (ξ : N → F) (x : N) : F → F :=
  VectorField.mpullbackWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x).symm (ξ)
    (Set.range 𝓘(ℂ, F))

theorem chartField_self (ξ : N → F) (x : N) :
    chartField ξ x (extChartAt 𝓘(ℝ, F) x x) = ξ x :=
  VectorField.mpullbackWithin_extChartAt_symm_self (I := 𝓘(ℂ, F)) (ξ) x

theorem differentiableAt_chartField {ξ : N → F}
    (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N)) (x : N) :
    DifferentiableAt ℂ (chartField ξ x) (extChartAt 𝓘(ℝ, F) x x) :=
  MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm
    (hξ.mdifferentiable (by simp) x)

/-- The chart sends the field in the chart to the field. -/
theorem mfderiv_chartField (ξ : N → F) (x : N) {y : F}
    (hy : y ∈ (extChartAt 𝓘(ℝ, F) x).target) :
    (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x).symm (Set.range 𝓘(ℂ, F)) y
      (chartField ξ x y : F) : F) = ξ ((extChartAt 𝓘(ℝ, F) x).symm y) :=
by
  have h : (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x).symm
      (Set.range 𝓘(ℂ, F)) y).IsInvertible :=
    isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, F)) hy
  exact h.self_apply_inverse _

/-- The function `du (J ξ)` in a chart. -/
theorem dc_field_chart (ξ : N → F) (u : SmoothFun F N) (x : N) :
    (fun y => mvfderiv 𝓘(ℝ, F) u y (Complex.I • ξ y : F)) ∘
      (extChartAt 𝓘(ℝ, F) x).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, F) x x)]
        fun y => fderiv ℝ (inChart u x) y (Complex.I • chartField ξ x y) := by
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x).mem_nhds (mem_extChartAt_target x)]
    with y hy
  rw [mvfderiv_chart u x hy]
  refine congrArg (mvfderiv 𝓘(ℝ, F) u ((extChartAt 𝓘(ℝ, F) x).symm y)) ?_
  refine Eq.trans ?_ (map_smul (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x).symm
    (Set.range 𝓘(ℂ, F)) y) Complex.I (chartField ξ x y)).symm
  exact congrArg (fun v : F => Complex.I • v) (mfderiv_chartField ξ x hy).symm

/-- The derivative of `du (J ξ)` in a chart. -/
theorem hasFDerivAt_dc_field {ξ : N → F}
    (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N))
    (u : SmoothFun F N) (x : N) :
    HasFDerivAt ((fun y => mvfderiv 𝓘(ℝ, F) u y (Complex.I • ξ y : F)) ∘
      (extChartAt 𝓘(ℝ, F) x).symm)
      ((fderiv ℝ (inChart u x) (extChartAt 𝓘(ℝ, F) x x)).comp
          (Complex.I • (fderiv ℂ (chartField ξ x) (extChartAt 𝓘(ℝ, F) x x)).restrictScalars ℝ) +
        (fderiv ℝ (fderiv ℝ (inChart u x)) (extChartAt 𝓘(ℝ, F) x x)).flip
          (Complex.I • ξ x : F)) (extChartAt 𝓘(ℝ, F) x x) := by
  have hu2 := contDiffAt_inChart u x (mem_extChartAt_target x)
  have hd := ((hu2.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hξR := (differentiableAt_chartField hξ x).hasFDerivAt.restrictScalars ℝ
  have h := (hd.clm_apply (hξR.const_smul Complex.I)).congr_of_eventuallyEq (dc_field_chart ξ u x)
  have h2 : (Complex.I • chartField ξ x) (extChartAt 𝓘(ℝ, F) x x) =
      (Complex.I • ξ x : F) :=
    congrArg (fun v : F => Complex.I • v) (chartField_self ξ x)
  rwa [h2] at h

theorem mdifferentiable_dc_field {ξ : N → F}
    (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N))
    (u : SmoothFun F N) :
    MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, ℝ)
      fun y => mvfderiv 𝓘(ℝ, F) u y (Complex.I • ξ y : F) := fun x =>
  mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
    (hasFDerivAt_dc_field hξ u x).differentiableAt

/-- The generator of a holomorphic flow is a holomorphic field. -/
theorem contMDiff_flow_field {A : ℂ → N → N}
    (hA : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞ fun p : ℂ × N => A p.1 p.2)
    (h0 : ∀ y, A 0 y = y) {ξ : N → F}
    (hξ : ∀ y, ξ y = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun a : ℝ => A (a : ℂ) y) 0 (1 : ℝ)) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N) := by
  have hc : ∀ y, ξ y = mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, F) (fun s : ℂ => A s y) 0 (1 : ℂ) := fun x => by
    have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ∞ fun s : ℂ => A s x :=
      hA.comp (contMDiff_id.prodMk contMDiff_const)
    have hd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) (fun s : ℂ => A s x) 0 :=
      hc.mdifferentiable (by simp) _
    have hdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (fun s : ℂ => A s x) 0 :=
      (contMDiff_real_of_complex hc).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply_of_eq (0 : ℝ) hdR
      (Complex.ofRealCLM.differentiableAt.mdifferentiableAt) (map_zero Complex.ofRealCLM) (1 : ℝ)
    have hone : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofRealCLM 0 (1 : ℝ) = (1 : ℂ) := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      exact Complex.ofReal_one
    refine (hξ x).trans (h1.trans (Eq.trans ?_
      (hd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (1 : ℂ))))
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (fun s : ℂ => A s x) 0) hone
  let σ : N → TangentBundle (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) (ℂ × N) :=
    fun y ↦ (equivTangentBundleProd 𝓘(ℂ, ℂ) ℂ 𝓘(ℂ, F) N).symm (⟨0, (1 : ℂ)⟩, ⟨y, (0 : F)⟩)
  have hσ : ContMDiff 𝓘(ℂ, F) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)).tangent ∞ σ :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℂ (TangentSpace 𝓘(ℂ, F))))
  refine ((hA.contMDiff_tangentMap (m := ∞) (by simp)).comp hσ).congr fun y ↦ ?_
  have hline : HasMFDerivAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) (fun s : ℂ ↦ (s, y)) 0
      (ContinuousLinearMap.inl ℂ ℂ F) :=
    (hasMFDerivAt_id 0).prodMk (hasMFDerivAt_const y 0)
  have hv := mfderiv_comp_apply_of_eq (0 : ℂ)
    ((hA (0, y)).mdifferentiableAt (by simp)) hline.mdifferentiableAt rfl (1 : ℂ)
  rw [hline.mfderiv] at hv
  have h1 : ξ y = (mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F)
      (fun p : ℂ × N => A p.1 p.2) (0, y) ((1 : ℂ), (0 : F)) : F) := (hc y).trans hv
  rw [h1]
  exact congrArg (fun q : N => (⟨q, (mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F)
      (fun p : ℂ × N => A p.1 p.2) (0, y) ((1 : ℂ), (0 : F)) : F)⟩ :
        TangentBundle 𝓘(ℂ, F) N)) (h0 y).symm

end Fields

/-! ### Charts at the central fibre -/

/-- Linearly independent functionals take arbitrary values. -/
theorem exists_apply_eq {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite κ]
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
theorem exists_division {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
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

open scoped Classical in
/-- The local equation of the component `i` in the chart at `y`, and `1` if `y` is not in it. -/
def localEqn_push (y : 𝒴.Y) (i : 𝒴.ι) (p : 𝒴.Y) : ℂ :=
  if y ∈ 𝒴.comp i then 𝒴.eqn y i (𝒴.chart y p - 𝒴.chart y y) else 1

/-- The point with the coordinates `v` in the chart centred at `y`. -/
def pt (y : 𝒴.Y) (v : E × ℂ) : 𝒴.Y := (𝒴.chart y).symm (𝒴.chart y y + v)

omit [T2Space M] [CompactSpace M] in
theorem pt_zero (y : 𝒴.Y) : 𝒴.pt y 0 = y := by
  simp [pt, (𝒴.chart y).left_inv (𝒴.chart_mem y).2]

omit [T2Space M] [CompactSpace M] in
theorem eventually_target (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.chart y y + v ∈ (𝒴.chart y).target := by
  have h : ContinuousAt (fun v : E × ℂ => 𝒴.chart y y + v) 0 := by fun_prop
  refine h.eventually_mem ?_
  simpa using (𝒴.chart y).open_target.mem_nhds ((𝒴.chart y).map_source (𝒴.chart_mem y).2)

omit [T2Space M] [CompactSpace M] in
theorem eventually_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.pt y v ∈ (𝒴.chart y).source ∧
      𝒴.chart y (𝒴.pt y v) - 𝒴.chart y y = v ∧
        ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.pt y) v := by
  filter_upwards [𝒴.eventually_target y] with v hv
  refine ⟨(𝒴.chart y).map_target hv, by simp [pt, (𝒴.chart y).right_inv hv], ?_⟩
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun v : E × ℂ => 𝒴.chart y y + v) v :=
    (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp v h1 h2

omit [T2Space M] [CompactSpace M] in
theorem pt_continuousAt (y : 𝒴.Y) : ContinuousAt (𝒴.pt y) 0 :=
  (𝒴.eventually_pt y).self_of_nhds.2.2.continuousAt

omit [T2Space M] [CompactSpace M] in
theorem pt_tendsto (y : 𝒴.Y) : Tendsto (𝒴.pt y) (𝓝 0) (𝓝 y) := by
  simpa [ContinuousAt, pt_zero] using 𝒴.pt_continuousAt y

omit [T2Space M] [CompactSpace M] in
theorem line_tendsto (w : E × ℂ) : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℂ => t • w) 0 := by fun_prop
  simpa [ContinuousAt] using h

omit [T2Space M] [CompactSpace M] in
theorem localEqn_contMDiffAt (y : 𝒴.Y) (i : 𝒴.ι) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn_push y i) p := by
  by_cases hy : y ∈ 𝒴.comp i
  · have h : 𝒴.localEqn_push y i = (fun v => 𝒴.eqn y i (v - 𝒴.chart y y)) ∘ 𝒴.chart y := by
      funext q; simp [localEqn_push, hy]
    rw [h]
    have h2 : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ fun v => 𝒴.eqn y i (v - 𝒴.chart y y) :=
      ((𝒴.eqn y i).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    exact h2.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem y).1 hp)
  · have h : 𝒴.localEqn_push y i = fun _ => 1 := by funext q; simp [localEqn_push, hy]
    rw [h]
    exact contMDiffAt_const

omit [T2Space M] [CompactSpace M] in
theorem localEqn_eq_zero_iff {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn_push y i p = 0 ↔ p ∈ 𝒴.comp i := by
  rw [𝒴.mem_comp_iff y hy i p hp]
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn_push, h]

omit [T2Space M] [CompactSpace M] in
theorem central_iff {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) :
    𝒴.Central p ↔ ∏ i, 𝒴.localEqn_push y i p ^ 𝒴.mult i = 0 := by
  obtain ⟨h1, h2⟩ := 𝒴.fibre_eq y hy p hp
  have h3 : ∏ i, 𝒴.localEqn_push y i p ^ 𝒴.mult i = coordZero (𝒴.base p) := by
    rw [h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn_push, h]
  rw [h3, Central]
  generalize 𝒴.base p = b at h1
  induction b using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => simp [coordZero]

omit [T2Space M] [CompactSpace M] in
theorem exists_dir {y : 𝒴.Y} (hy : 𝒴.Central y) (c : 𝒴.ι → ℂ) :
    ∃ w, ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = c k := by
  obtain ⟨w, hw⟩ := exists_apply_eq (𝒴.independent y hy) fun k => c k
  exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩

omit [T2Space M] [CompactSpace M] in
theorem eventually_localEqn_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn_push y i (𝒴.pt y v) = 𝒴.eqn y i v := by
  filter_upwards [𝒴.eventually_pt y] with v hv i hi
  simp [localEqn_push, hi, hv.2.1]

end SncModel

omit [T2Space M] [CompactSpace M] in
/-- The complement of the central fibre is dense. -/
theorem SncModel.dense_not_central_push (𝒴 : SncModel E M) : Dense {y | ¬𝒴.Central y} := by
  intro y
  by_cases hy : 𝒴.Central y
  swap
  · exact subset_closure hy
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun _ => 1
  have ht : Tendsto (fun t : ℂ => 𝒴.pt y (t • w)) (𝓝[≠] 0) (𝓝 y) :=
    ((𝒴.pt_tendsto y).comp (SncModel.line_tendsto w)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have h1 := ((SncModel.line_tendsto w).eventually
    ((𝒴.eventually_pt y).and (𝒴.eventually_localEqn_pt y))).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  rw [𝒴.central_iff hy ht.1.1, Finset.prod_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  have h0 : 𝒴.localEqn_push y i (𝒴.pt y (t • w)) = 0 := by
    by_contra hne
    exact pow_ne_zero _ hne hi
  by_cases hyi : y ∈ 𝒴.comp i
  · rw [ht.2 i hyi, map_smul, hw i hyi] at h0
    simp at h0
    exact ht0 h0
  · simp [localEqn_push, hyi] at h0

omit [T2Space M] [CompactSpace M] in
theorem SncModel.eq_point (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ∃ x l, y = 𝒴.point x l :=
  ⟨_, _, (𝒴.point_eq y hy).symm⟩

/-! ### The smooth ray -/

namespace KahlerTorus

omit [T2Space M] [CompactSpace M] in
theorem form_eval (u : SmoothFun E M) (x : M) (v w : E) :
    (D.form u).eval₂ x v w = D.ω₀.eval₂ x v w + (ddc u).eval₂ x v w :=
  SmoothBundleForm.eval₂_add _ _ x v w

omit [T2Space M] [CompactSpace M] in
theorem form_closed (u : SmoothFun E M) : (D.form u).IsClosed :=
  D.kahler.isClosed.add ((isClosed_realIDelDelBar u).smul _)

omit [T2Space M] [CompactSpace M] in
theorem contMDiff_real_action (a : Fin r → ℝ) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (D.T.real a) :=
  D.T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space M] in
/-- A smooth function whose form is invariant is invariant. -/
theorem invariant_of_form {u : SmoothFun E M} (a : Fin r → ℝ)
    (h : ∀ x (v w : E), (D.form u).eval₂ (D.T.real a x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) x w) = (D.form u).eval₂ x v w) (x : M) :
    u (D.T.real a x) = u x := by
  have := D.connected
  have hT := D.contMDiff_real_action a
  have hTR := contMDiff_real_of_complex hT
  let d : SmoothFun E M := u.comp ⟨D.T.real a, hTR⟩ - u
  have hd : ddc d = 0 := by
    have h1 : ddc d = ddc (u.comp ⟨D.T.real a, hTR⟩) - ddc u := by
      simp only [d, ddc, map_sub, smul_sub]
    rw [h1, sub_eq_zero]
    refine SmoothBundleForm.ext_eval₂ fun x v w => ?_
    have h2 := (form_eval u (D.T.real a x) _ _).symm.trans ((h x v w).trans (form_eval u x v w))
    have h3 := D.preserves a x v w
    refine (ddc_comp hT hTR u x v w).trans ?_
    linarith
  obtain ⟨c, hc⟩ := eq_const_of_ddc_eq_zero hd
  have hc' : ∀ x, u (D.T.real a x) = u x + c := fun x => by
    have h1 : u (D.T.real a x) - u x = c := hc x
    linarith
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set M)) Set.univ_nonempty
    u.contMDiff.continuous.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set M)) Set.univ_nonempty
    u.contMDiff.continuous.continuousOn
  have h1 : u (D.T.real a p) ≤ u p := hp (Set.mem_univ _)
  have h2 : u q ≤ u (D.T.real a q) := hq (Set.mem_univ _)
  rw [hc'] at h1 h2
  rw [hc', (by linarith : c = 0), add_zero]

end KahlerTorus

namespace Test

variable (𝒳 : Test D)

section Point

omit [T2Space M] [CompactSpace M] in
theorem not_central_point (x : M) (l : ℂ) : ¬𝒳.Central (𝒳.point x l) := by
  unfold SncModel.Central
  rw [𝒳.base_point]
  split_ifs with h
  · exact OnePoint.infty_ne_coe _
  · exact fun h1 => inv_ne_zero h (OnePoint.coe_injective h1)

omit [T2Space M] [CompactSpace M] in
theorem contMDiff_point (l : ℂ) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × ℂ) ∞ fun x => 𝒳.point x l :=
  𝒳.point_holomorphic.comp (contMDiff_id.prodMk contMDiff_const)

omit [T2Space M] [CompactSpace M] in
theorem contMDiff_point_real (l : ℂ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) ∞ fun x => 𝒳.point x l :=
  contMDiff_real_of_complex (𝒳.contMDiff_point l)

omit [T2Space M] [CompactSpace M] in
/-- The map `(s, x) ↦ point x e^s`. -/
theorem contMDiff_point_exp :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℂ) ∞
      fun p : ℝ × M => 𝒳.point p.2 (Real.exp p.1 : ℂ) := by
  have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E × ℂ) ∞
      fun p : M × ℂ => 𝒳.point p.1 p.2 := by
    have h := 𝒳.point_holomorphic
    rw [← modelWithCornersSelf_prod] at h ⊢
    simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars ℝ
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun s : ℝ => (Real.exp s : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).contMDiff
  exact h1.comp (contMDiff_snd.prodMk (h2.comp contMDiff_fst))

omit [T2Space M] [CompactSpace M] in
theorem mfderiv_toM_point (l : ℂ) (x : M) (v : E) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (𝒳.point x l)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) x v) : E) = v := by
  have h1 := mfderiv_comp_apply x (𝒳.toM_contMDiff_real.mdifferentiableAt (by simp))
    ((𝒳.contMDiff_point_real l).mdifferentiableAt (by simp)) v
  have h2 : (𝒳.toM ∘ fun x => 𝒳.point x l) = id := funext fun x => 𝒳.toM_point x l
  rw [h2, mfderiv_id] at h1
  exact h1.symm

end Point

omit [T2Space M] [CompactSpace M] in
/-- The potential is smooth along the embedding `(s, x) ↦ point x e^s`. -/
theorem contMDiff_ray :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 𝒳.ray p.1 p.2 := by
  intro p
  obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point p.2 (Real.exp p.1 : ℂ))
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => G (𝒳.point p.2 (Real.exp p.1 : ℂ))) p :=
    (G.contMDiff.comp 𝒳.contMDiff_point_exp) p
  refine h1.congr_of_eventuallyEq ?_
  exact (𝒳.contMDiff_point_exp.continuous.tendsto p).eventually hG

/-- The potential on the slice `M × {l}` as a smooth function on `M`. -/
def slice (l : ℂ) : SmoothFun E M :=
  ⟨fun x => 𝒳.pot (𝒳.point x l), fun x => by
    obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point x l)
    exact ((G.contMDiff.comp (𝒳.contMDiff_point_real l)) x).congr_of_eventuallyEq
      (((𝒳.contMDiff_point_real l).continuous.tendsto x).eventually hG)⟩

omit [T2Space M] [CompactSpace M] in
theorem slice_eventuallyEq {l : ℂ} {x : M} {G : SmoothFun (E × ℂ) 𝒳.Y}
    (hG : 𝒳.pot =ᶠ[𝓝 (𝒳.point x l)] G) :
    (𝒳.slice l : M → ℝ) =ᶠ[𝓝 x] G.comp ⟨_, 𝒳.contMDiff_point_real l⟩ :=
  ((𝒳.contMDiff_point_real l).continuous.tendsto x).eventually hG

omit [T2Space M] [CompactSpace M] in
/-- The form of a slice is the pullback of `Ω`. -/
theorem form_slice (l : ℂ) (x : M) (v w : E) : (D.form (𝒳.slice l)).eval₂ x v w =
    𝒳.Ω.eval₂ (𝒳.point x l)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) x w) := by
  obtain ⟨G, hG, hΩ⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point x l)
  refine Eq.trans ?_ (hΩ _ _).symm
  refine (KahlerTorus.form_eval _ x v w).trans (Eq.trans ?_ (SmoothBundleForm.eval₂_add
    (SmoothForm.mpullback 𝒳.toM 𝒳.toM_contMDiff_real D.ω₀) (ddc G) _ _ _).symm)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
    have h1 := 𝒳.mfderiv_toM_point l x v
    have h2 := 𝒳.mfderiv_toM_point l x w
    refine Eq.trans ?_ (congrArg₂ (fun a b : E => D.ω₀.eval₂
      (𝒳.toM (𝒳.point x l)) a b) h1 h2).symm
    exact (SmoothForm.eval₂_congr_basePoint D.ω₀ (𝒳.toM_point x _) v w).symm
  · refine (ddc_congr (𝒳.slice_eventuallyEq hG) v w).trans ?_
    exact ddc_comp (𝒳.contMDiff_point _) (𝒳.contMDiff_point_real _) G x v w

omit [T2Space M] [CompactSpace M] in
theorem isKahlerForm_slice (l : ℂ) : (D.form (𝒳.slice l)).IsKahlerForm E := by
  have hI := mfderiv_smul_I (𝒳.contMDiff_point l)
  refine isKahlerForm_of_eval (KahlerTorus.form_closed _) (fun x v w => ?_) fun x v hv => ?_
  · refine (𝒳.form_slice l x _ _).trans (Eq.trans ?_ (𝒳.form_slice l x v w).symm)
    refine (congrArg₂ (fun a b : E × ℂ => 𝒳.Ω.eval₂ (𝒳.point x l) a b)
      (hI x v) (hI x w)).trans ?_
    exact kahler_I_I 𝒳.kahler _ _ _
  · refine lt_of_lt_of_eq ?_ (𝒳.form_slice l x v _).symm
    refine (kahler_pos_push 𝒳.kahler (𝒳.point x l) (v := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ)
      (fun x => 𝒳.point x l) x v : E × ℂ)) fun h0 => hv ?_).trans_eq
      (congrArg (fun b : E × ℂ => 𝒳.Ω.eval₂ (𝒳.point x l) _ b) (hI x v)).symm
    have h1 := 𝒳.mfderiv_toM_point l x v
    rw [← h1]
    exact (congrArg (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (𝒳.point x l)) h0).trans
      (map_zero _)

omit [T2Space M] in
theorem slice_invariant (l : ℂ) (a : Fin r → ℝ) (x : M) :
    𝒳.slice l (D.T.real a x) = 𝒳.slice l x := by
  refine KahlerTorus.invariant_of_form a (fun x v w => ?_) x
  refine (𝒳.form_slice l _ _ _).trans (Eq.trans ?_ (𝒳.form_slice l x v w).symm)
  let g : 𝒳.Y → 𝒳.Y := 𝒳.lift (fun i => a i) (Complex.I * (0 : ℝ))
  have hg : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ g :=
    contMDiff_real_of_complex (𝒳.lift_holomorphic.comp
      (f := fun y => (((fun i => (a i : ℂ)), Complex.I * ((0 : ℝ) : ℂ)), y))
      (contMDiff_const.prodMk contMDiff_id))
  have hcomm : ((fun x => 𝒳.point x l) ∘ D.T.real a) = g ∘ fun x => 𝒳.point x l := by
    funext x
    simp only [Function.comp_apply, g]
    rw [𝒳.lift_point]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
    rfl
  have hT := contMDiff_real_of_complex (D.contMDiff_real_action a)
  have hd : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) (D.T.real a x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) x v) : E × ℂ) =
        mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) g (𝒳.point x l)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) x v) := fun v => by
    have h1 := mfderiv_comp_apply x ((𝒳.contMDiff_point_real l).mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
      ((𝒳.contMDiff_point_real l).mdifferentiableAt (by simp)) v
    rw [hcomm] at h1
    exact h1.symm.trans h2
  have hpt : 𝒳.point (D.T.real a x) l = g (𝒳.point x l) := congrFun hcomm x
  refine (congrArg₂ (fun a' b : E × ℂ => 𝒳.Ω.eval₂ (𝒳.point (D.T.real a x) l) a' b)
    (hd v) (hd w)).trans ?_
  refine (SmoothForm.eval₂_congr_basePoint 𝒳.Ω hpt _ _).trans ?_
  exact 𝒳.invariant a 0 (𝒳.point x l) _ _

/-- A slice as an invariant Kähler potential. -/
def slicePot (l : ℂ) : D.Pot := ⟨𝒳.slice l, 𝒳.isKahlerForm_slice l, 𝒳.slice_invariant l⟩

variable {𝒳} in
omit [T2Space M] [CompactSpace M] in
theorem IsSmoothRay.val_eq {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) (s : ℝ) :
    (P s).1 = 𝒳.slice (Real.exp s : ℂ) := ContMDiffMap.ext fun x => hP s x

end Test

/-! ### The moment map along the slices -/

namespace TorusAction

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
theorem real_single (T : TorusAction E M r) (i : Fin r) (a : ℝ) (x : M) :
    T.real (Pi.single i a) x = T.act (Pi.single i (a : ℂ)) x := by
  unfold TorusAction.real
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
theorem contMDiff_line (T : TorusAction E M r) (i : Fin r) :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ∞
      fun p : ℂ × M => T.act (Pi.single i p.1) p.2 := by
  have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞ fun s : ℂ => (Pi.single i s : Fin r → ℂ) :=
    ((ContinuousLinearMap.single ℂ (fun _ : Fin r => ℂ) i).contDiff).contMDiff
  exact T.holomorphic.comp ((h1.comp contMDiff_fst).prodMk contMDiff_snd)

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
theorem mdifferentiableAt_curve (T : TorusAction E M r) (i : Fin r) (x : M) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a : ℝ => T.real (Pi.single i a) x) 0 := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ fun s : ℂ => T.act (Pi.single i s) x :=
    (T.contMDiff_line i).comp (contMDiff_id.prodMk contMDiff_const)
  have hdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun s : ℂ => T.act (Pi.single i s) x)
      (Complex.ofRealCLM 0) := (contMDiff_real_of_complex hc).mdifferentiableAt (by simp)
  have hfun : (fun a : ℝ => T.real (Pi.single i a) x) =
      (fun s : ℂ => T.act (Pi.single i s) x) ∘ Complex.ofRealCLM := funext fun a =>
    T.real_single i a x
  rw [hfun]
  exact hdR.comp (0 : ℝ) Complex.ofRealCLM.differentiableAt.mdifferentiableAt

end TorusAction

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
theorem mfderiv_point_field (l : ℂ) (i : Fin r) (x : M) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) x (D.T.field i x) : E × ℂ) =
      𝒳.field i (𝒳.point x l) := by
  have h0 : D.T.real (Pi.single i 0) x = x := by
    rw [D.T.real_single, Complex.ofReal_zero, Pi.single_zero, D.T.act_zero]
  have h1 := mfderiv_comp_apply_of_eq (0 : ℝ) ((𝒳.contMDiff_point_real l).mdifferentiableAt
    (x := x) (by simp)) (D.T.mdifferentiableAt_curve i x) h0 (1 : ℝ)
  have h2 : ((fun x => 𝒳.point x l) ∘ fun a : ℝ => D.T.real (Pi.single i a) x) =
      fun a : ℝ => 𝒳.lift (Pi.single i (a : ℂ)) 0 (𝒳.point x l) := funext fun a => by
    rw [𝒳.lift_point, Function.comp_apply, D.T.real_single, neg_zero, Complex.exp_zero, one_mul]
  rw [h2] at h1
  exact h1.symm

omit [T2Space M] [CompactSpace M] in
/-- The moment map of a slice is the restriction of the moment map of `Ω`. -/
theorem mom_slice (l : ℂ) (x : M) (i : Fin r) :
    D.mom (𝒳.slice l) x i = 𝒳.mom i (𝒳.point x l) := by
  obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point x l)
  rw [𝒳.mom_normalized i _ (𝒳.not_central_point x l) G hG, 𝒳.toM_point, KahlerTorus.mom,
    dcAt_congr (𝒳.slice_eventuallyEq hG), dcAt_comp (𝒳.contMDiff_point l), 𝒳.mfderiv_point_field]

variable {𝒳} in
omit [T2Space M] [CompactSpace M] in
theorem IsSmoothRay.mom_eq {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) (s : ℝ) (x : M) :
    D.mom (P s).1 x = fun i => 𝒳.mom i (𝒳.point x (Real.exp s : ℂ)) := by
  rw [hP.val_eq]
  exact funext fun i => 𝒳.mom_slice _ x i

end Test

/-! ### The moment map stays in the polytope -/

namespace TorusAction

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
theorem field_holomorphic (T : TorusAction E M r) (i : Fin r) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      fun x => (⟨x, T.field i x⟩ : TangentBundle 𝓘(ℂ, E) M) := by
  refine contMDiff_flow_field (A := fun s x => T.act (Pi.single i s) x) (T.contMDiff_line i)
    (fun y => by simp only [Pi.single_zero, T.act_zero]) fun y => ?_
  unfold TorusAction.field
  congr 2
  exact funext fun a => T.real_single i a y

end TorusAction

end WeightedYTD
