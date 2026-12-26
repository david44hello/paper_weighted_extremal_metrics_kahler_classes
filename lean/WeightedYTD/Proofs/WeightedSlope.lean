/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Paper.OwnSteps
public import WeightedYTD.Proofs.Constants
import WeightedYTD.Proofs.LaplacianIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Constancy
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The slope of the weighted energy along the smooth ray

Proposition 2.2 for the smooth ray of a test configuration with reduced central fibre. The
formula for `dd^c` on the base gives the slope of the modified energy, with the factor `2π` from the
angle. For `v = 1` the slope of the energy itself is known, so the difference of the two energies has
slope zero for `v = 1`. The logarithm in this difference is bounded above, so the slope is zero for every
weight.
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

private theorem hasFDerivAt_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : z ≠ 0) :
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

private theorem second_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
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

private theorem laplacian_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : z ≠ 0) :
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

private theorem integral_radial (g : ℝ → ℝ) :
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
private theorem integral_laplacian_radial (A : ℝ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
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

private theorem contDiff_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : ∀ s ≤ 1, f s = f 1) :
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

private theorem hasCompactSupport_radial {f : ℝ → ℝ} {K : ℝ} (h0 : ∀ s, K ≤ s → f s = 0) :
    HasCompactSupport fun z : ℂ => f (Real.log ‖z‖) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (max 1 (Real.exp K))) fun z hz => ?_
  by_contra hn
  have h1 : max 1 (Real.exp K) < ‖z‖ := by simpa using hn
  have h2 : 0 < ‖z‖ := lt_trans one_pos (lt_of_le_of_lt (le_max_left _ _) h1)
  exact hz (h0 _ ((Real.le_log_iff_exp_le h2).2 ((le_max_right _ _).trans h1.le)))

/-! ### The cut-off functions -/

/-- A smooth probability density near `c`. -/
private def dens (c δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  (⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩ : ContDiffBump c).normed volume

section dens

variable (c δ : ℝ) (hδ : 0 < δ)

private theorem dens_smooth : ContDiff ℝ ∞ (dens c δ hδ) := ContDiffBump.contDiff_normed _

private theorem dens_nonneg (t : ℝ) : 0 ≤ dens c δ hδ t := ContDiffBump.nonneg_normed _ _

private theorem dens_integral : ∫ t, dens c δ hδ t = 1 := ContDiffBump.integral_normed _

private theorem dens_eq_zero {t : ℝ} (ht : δ ≤ |t - c|) : dens c δ hδ t = 0 := by
  by_contra h
  have h1 : t ∈ Function.support (dens c δ hδ) := h
  unfold dens at h1
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq] at h1
  exact absurd h1 (not_lt.2 ht)

private theorem dens_integrable : Integrable (dens c δ hδ) := by
  by_contra h
  have h1 := dens_integral c δ hδ
  rw [integral_undef h] at h1
  exact zero_ne_one h1

/-- The distribution function of the density. -/
private def cdf (s : ℝ) : ℝ := ∫ t in (c - δ)..s, dens c δ hδ t

private theorem hasDerivAt_cdf (s : ℝ) : HasDerivAt (cdf c δ hδ) (dens c δ hδ s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((dens_smooth c δ hδ).continuous.intervalIntegrable _ _)
    ((dens_smooth c δ hδ).continuous.stronglyMeasurableAtFilter _ _)
    (dens_smooth c δ hδ).continuous.continuousAt

private theorem cdf_eq_zero {s : ℝ} (hs : s ≤ c - δ) : cdf c δ hδ s = 0 := by
  unfold cdf
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le hs] at ht
  refine dens_eq_zero c δ hδ ?_
  rw [abs_sub_comm]
  exact (by linarith [ht.2] : δ ≤ c - t).trans (le_abs_self _)

private theorem cdf_eq_one {s : ℝ} (hs : c + δ ≤ s) : cdf c δ hδ s = 1 := by
  unfold cdf
  rw [← dens_integral c δ hδ]
  refine intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_
  by_contra hn
  refine ht (dens_eq_zero c δ hδ ?_)
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · rw [abs_sub_comm]; exact (by linarith : δ ≤ c - t).trans (le_abs_self _)
  · exact (by linarith : δ ≤ t - c).trans (le_abs_self _)

private theorem cdf_monotone : Monotone (cdf c δ hδ) :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_cdf c δ hδ s).differentiableAt) fun s => by
    rw [(hasDerivAt_cdf c δ hδ s).deriv]; exact dens_nonneg c δ hδ s

private theorem cdf_nonneg (s : ℝ) : 0 ≤ cdf c δ hδ s := by
  rw [← cdf_eq_zero c δ hδ (min_le_right s (c - δ))]
  exact cdf_monotone c δ hδ (min_le_left _ _)

private theorem cdf_le_one (s : ℝ) : cdf c δ hδ s ≤ 1 := by
  rw [← cdf_eq_one c δ hδ (le_max_right s (c + δ))]
  exact cdf_monotone c δ hδ (le_max_left _ _)

private theorem integral_mul_dens {A : ℝ → ℝ} (hA : Continuous A) {ε : ℝ}
    (h : ∀ t, |t - c| < δ → |A t - A c| ≤ ε) : |(∫ t, A t * dens c δ hδ t) - A c| ≤ ε := by
  have hcs : HasCompactSupport (dens c δ hδ) := ContDiffBump.hasCompactSupport_normed _
  have hi : Integrable fun t => A t * dens c δ hδ t :=
    (hA.mul (dens_smooth c δ hδ).continuous).integrable_of_hasCompactSupport hcs.mul_left
  have h1 : (∫ t, A t * dens c δ hδ t) - A c = ∫ t, (A t - A c) * dens c δ hδ t := by
    simp only [sub_mul]
    rw [integral_sub hi ((dens_integrable c δ hδ).const_mul _), integral_const_mul,
      dens_integral, mul_one]
  rw [h1, ← mul_one ε, ← dens_integral c δ hδ, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((dens_integrable c δ hδ).const_mul _)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (dens_nonneg c δ hδ t)]
  by_cases ht : |t - c| < δ
  · exact mul_le_mul_of_nonneg_right (h t ht) (dens_nonneg c δ hδ t)
  · rw [dens_eq_zero c δ hδ (not_lt.1 ht), mul_zero, mul_zero]

end dens

/-- The cut-off function that is `S - s` for `3 ≤ s ≤ S - 1`, up to a constant. -/
private theorem exists_cutoff {A : ℝ → ℝ} (hA : Continuous A) {S : ℝ} (hS : 4 ≤ S) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s ≤ 1, f s = f 1) ∧ (∀ s, S + 1 ≤ s → f s = 0) ∧
      (∀ s, |f s| ≤ S) ∧ (∀ s m, s ≤ m → 3 ≤ m → S - 1 - m ≤ f s) ∧
      |(∫ s, A s * deriv (deriv f) s) - (A S - ∫ s, A s * dens 2 1 one_pos s)| ≤ 1 := by
  obtain ⟨δ', hδ', hAδ⟩ := Metric.continuousAt_iff.1 (hA.continuousAt (x := S)) 1 one_pos
  set δ := min δ' 1
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let P : ℝ → ℝ := fun s => cdf 2 1 one_pos s - cdf S δ hδ s
  have hPd : ∀ s, HasDerivAt P (dens 2 1 one_pos s - dens S δ hδ s) s := fun s =>
    (hasDerivAt_cdf 2 1 one_pos s).sub (hasDerivAt_cdf S δ hδ s)
  have hPs : ContDiff ℝ ∞ P := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hPd s).differentiableAt, ?_⟩
    rw [show deriv P = fun s => dens 2 1 one_pos s - dens S δ hδ s from
      funext fun s => (hPd s).deriv]
    exact (dens_smooth 2 1 one_pos).sub (dens_smooth S δ hδ)
  have hP0 : ∀ s, 0 ≤ P s := fun s => by
    by_cases h : s ≤ 3
    · have h1 : cdf S δ hδ s = 0 := cdf_eq_zero S δ hδ (by linarith)
      simp only [P, h1, sub_zero]; exact cdf_nonneg _ _ _ _
    · have h1 : cdf 2 1 one_pos s = 1 := cdf_eq_one 2 1 one_pos (by linarith)
      simp only [P, h1]; linarith [cdf_le_one S δ hδ s]
  have hP1 : ∀ s, P s ≤ 1 := fun s => by
    simp only [P]; linarith [cdf_le_one 2 1 one_pos s, cdf_nonneg S δ hδ s]
  have hPl : ∀ s ≤ 1, P s = 0 := fun s hs => by
    simp only [P]
    rw [cdf_eq_zero S δ hδ (by linarith), cdf_eq_zero 2 1 one_pos (by linarith), sub_zero]
  have hPr : ∀ s, S + 1 ≤ s → P s = 0 := fun s hs => by
    simp only [P]
    rw [cdf_eq_one S δ hδ (by linarith), cdf_eq_one 2 1 one_pos (by linarith), sub_self]
  have hPm : ∀ s, 3 ≤ s → s ≤ S - 1 → P s = 1 := fun s h1 h2 => by
    simp only [P]
    rw [cdf_eq_zero S δ hδ (by linarith), cdf_eq_one 2 1 one_pos (by linarith), sub_zero]
  let f : ℝ → ℝ := fun s => ∫ t in s..(S + 1), P t
  have hint : ∀ a b, IntervalIntegrable P volume a b := fun a b =>
    hPs.continuous.intervalIntegrable a b
  have hfd : ∀ s, HasDerivAt f (-P s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_left (hint _ _)
      (hPs.continuous.stronglyMeasurableAtFilter _ _) hPs.continuous.continuousAt
  have hf' : deriv f = fun s => -P s := funext fun s => (hfd s).deriv
  have hf'' : deriv (deriv f) = fun s => dens S δ hδ s - dens 2 1 one_pos s := by
    rw [hf']; funext s; exact (hPd s).neg.deriv.trans (by ring)
  have hfs : ContDiff ℝ ∞ f := by
    rw [contDiff_infty_iff_deriv, hf']
    exact ⟨fun s => (hfd s).differentiableAt, hPs.neg⟩
  have hanti : Antitone f := antitone_of_deriv_nonpos (fun s => (hfd s).differentiableAt)
    fun s => by rw [hf']; exact neg_nonpos.2 (hP0 s)
  have hfl : ∀ s ≤ 1, f s = f 1 := fun s hs => by
    have h1 : f s = (∫ t in s..1, P t) + f 1 :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have h2 : ∫ t in s..1, P t = 0 :=
      (intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hs] at ht; exact hPl t ht.2).trans intervalIntegral.integral_zero
    rw [h1, h2, zero_add]
  have hfr : ∀ s, S + 1 ≤ s → f s = 0 := fun s hs => by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_ge hs] at ht; exact hPr t ht.1
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    rw [← hfr _ (le_max_right s (S + 1))]; exact hanti (le_max_left _ _)
  have hf1 : f 1 ≤ S := by
    have h1 : f 1 ≤ ∫ _t in (1 : ℝ)..(S + 1), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
        fun t _ => hP1 t
    simpa using h1
  refine ⟨f, hfs, hfl, hfr, fun s => ?_, fun s m hsm hm => ?_, ?_⟩
  · rw [abs_of_nonneg (hf0 s)]
    rcases le_total s 1 with h | h
    · rw [hfl s h]; exact hf1
    · exact (hanti h).trans hf1
  · refine le_trans ?_ (hanti hsm)
    rcases le_total (S - 1) m with h | h
    · exact (by linarith : S - 1 - m ≤ 0).trans (hf0 m)
    · have h1 : f m = (∫ t in m..(S - 1), P t) + f (S - 1) :=
        (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
      have h2 : ∫ t in m..(S - 1), P t = S - 1 - m := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
          rw [Set.uIcc_of_le h] at ht; exact hPm t (hm.trans ht.1) ht.2]
        simp
      rw [h1, h2]; linarith [hf0 (S - 1)]
  · have hi : ∀ c δ' (h : 0 < δ'), Integrable fun t => A t * dens c δ' h t := fun c δ' h =>
      (hA.mul (dens_smooth c δ' h).continuous).integrable_of_hasCompactSupport
        (ContDiffBump.hasCompactSupport_normed _ : HasCompactSupport (dens c δ' h)).mul_left
    have h1 : ∫ s, A s * deriv (deriv f) s =
        (∫ s, A s * dens S δ hδ s) - ∫ s, A s * dens 2 1 one_pos s := by
      rw [hf'', ← integral_sub (hi _ _ _) (hi _ _ _)]
      simp only [mul_sub]
    rw [h1]
    have h2 := integral_mul_dens S δ hδ hA (ε := 1) fun t ht =>
      (hAδ (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))).le
    calc _ = |(∫ s, A s * dens S δ hδ s) - A S| := by ring_nf
      _ ≤ 1 := h2

/-- The slope from the Laplacian, without the bound for the functional, which is not needed. -/
private theorem tendsto_div_of_laplacian_aux {A : ℝ → ℝ} (hA : Continuous A) {Λ : (ℂ → ℝ) → ℝ} {L : ℝ}
    (hlim : ∀ F : ℕ → ℂ → ℝ, (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j)) →
      (∀ j l, |F j l| ≤ 1) → (∀ l, Tendsto (fun j => F j l) atTop (𝓝 1)) →
        Tendsto (fun j => Λ (F j)) atTop (𝓝 L))
    (hΛ : ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∫ l : ℂ, A (Real.log ‖l‖) *
        (iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]) = Λ F) :
    Tendsto (fun s : ℝ => A s / s) atTop (𝓝 ((2 * Real.pi)⁻¹ * L)) := by
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  let S : ℕ → ℝ := fun j => max (x j) 4
  have hS4 : ∀ j, 4 ≤ S j := fun j => le_max_right _ _
  have hS : Tendsto S atTop atTop := tendsto_atTop_mono (fun j => le_max_left _ _) hx
  have hSpos : ∀ j, 0 < S j := fun j => by linarith [hS4 j]
  choose f hfs hfl hfr hfb hfm hfA using fun j => exists_cutoff hA (hS4 j)
  set a₀ := ∫ s, A s * dens 2 1 one_pos s
  let F : ℕ → ℂ → ℝ := fun j z => (S j)⁻¹ * f j (Real.log ‖z‖)
  have hinv : Tendsto (fun j => (S j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hS
  have hFl := hlim F (fun j => ⟨contDiff_const.mul (contDiff_radial (hfs j) (hfl j)),
      (hasCompactSupport_radial (hfr j)).mul_left⟩)
    (fun j l => by
      simp only [F]
      rw [abs_mul, abs_of_pos (inv_pos.2 (hSpos j)), inv_mul_le_iff₀ (hSpos j), mul_one]
      exact hfb j _)
    (fun l => by
      set m := max (Real.log ‖l‖) 3
      have h1 : Tendsto (fun j => 1 - (S j)⁻¹ * (1 + m)) atTop (𝓝 1) := by
        simpa using (hinv.mul_const (1 + m)).const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
        (fun j => ?_) fun j => ?_
      · have h2 := hfm j (Real.log ‖l‖) m (le_max_left _ _) (le_max_right _ _)
        have h3 : (S j)⁻¹ * (S j - 1 - m) = 1 - (S j)⁻¹ * (1 + m) := by
          have := (hSpos j).ne'; field_simp; ring
        change 1 - (S j)⁻¹ * (1 + m) ≤ (S j)⁻¹ * f j (Real.log ‖l‖)
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 (hSpos j)).le
      · change (S j)⁻¹ * f j (Real.log ‖l‖) ≤ 1
        rw [inv_mul_le_iff₀ (hSpos j), mul_one]
        exact (le_abs_self _).trans (hfb j _))
  have hval : ∀ j, Λ (F j) = 2 * Real.pi * ((S j)⁻¹ * ∫ s, A s * deriv (deriv (f j)) s) :=
    fun j => by
      have hg : ContDiff ℝ ∞ fun s => (S j)⁻¹ * f j s := contDiff_const.mul (hfs j)
      rw [← hΛ (F j) (contDiff_const.mul (contDiff_radial (hfs j) (hfl j)))
        (hasCompactSupport_radial (hfr j)).mul_left]
      refine (integral_laplacian_radial A hg).trans ?_
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have h1 : deriv (fun s => (S j)⁻¹ * f j s) = fun s => (S j)⁻¹ * deriv (f j) s :=
        funext fun s => deriv_const_mul _ ((hfs j).differentiable (by simp) s)
      have h2 : deriv (fun s => (S j)⁻¹ * deriv (f j) s) s = (S j)⁻¹ * deriv (deriv (f j)) s :=
        deriv_const_mul _
          (((contDiff_infty_iff_deriv.1 (hfs j)).2).differentiable (by simp) s)
      simp only [h1, h2]
      ring
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hmain : Tendsto (fun j => A (S j) / S j) atTop (𝓝 ((2 * Real.pi)⁻¹ * L)) := by
    have h1 : Tendsto (fun j => (2 * Real.pi)⁻¹ * Λ (F j)) atTop (𝓝 ((2 * Real.pi)⁻¹ * L)) :=
      hFl.const_mul _
    have h2 : Tendsto (fun j => A (S j) / S j - (2 * Real.pi)⁻¹ * Λ (F j)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun j => (S j)⁻¹ * (|a₀| + 1)) atTop (𝓝 0) := by
        simpa using hinv.mul_const (|a₀| + 1)
      refine squeeze_zero_norm (fun j => ?_) h3
      rw [hval, inv_mul_cancel_left₀ hπ, div_eq_inv_mul, ← mul_sub, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hSpos j))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (hSpos j)).le
      have h4 := hfA j
      have h5 : A (S j) - ∫ s, A s * deriv (deriv (f j)) s =
          a₀ - ((∫ s, A s * deriv (deriv (f j)) s) - (A (S j) - a₀)) := by ring
      rw [h5]
      exact (abs_sub _ _).trans (by linarith)
    simpa using h2.add h1
  refine hmain.congr' ?_
  filter_upwards [hx.eventually_ge_atTop 4] with j hj
  simp only [S, Function.comp_apply, max_eq_left hj]

/-- A continuous function `A` of `s = log |l|` whose Laplacian on the plane is a finite measure in the
sense of distributions has slope `(2π)⁻¹` times the total mass. The functional `Λ` is the measure, tested
on radial functions. -/
theorem tendsto_div_of_laplacian {A : ℝ → ℝ} (hA : Continuous A) {Λ : (ℂ → ℝ) → ℝ} {B L : ℝ}
    (hbound : ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F → ∀ C : ℝ, (∀ l, |F l| ≤ C) →
      |Λ F| ≤ B * C)
    (hlim : ∀ F : ℕ → ℂ → ℝ, (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j)) →
      (∀ j l, |F j l| ≤ 1) → (∀ l, Tendsto (fun j => F j l) atTop (𝓝 1)) →
        Tendsto (fun j => Λ (F j)) atTop (𝓝 L))
    (hΛ : ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∫ l : ℂ, A (Real.log ‖l‖) *
        (iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]) = Λ F) :
    Tendsto (fun s : ℝ => A s / s) atTop (𝓝 ((2 * Real.pi)⁻¹ * L)) :=
  have _ := hbound
  tendsto_div_of_laplacian_aux hA hlim hΛ

/-! ### Forms on complex manifolds -/

section Forms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-! ### Functions with `dd^c φ = 0` -/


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

private theorem hessian_of_ddc_eq_zero {φ : SmoothFun F N} (h : ddc φ = 0) (x₀ : N) {z : F}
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
private theorem harmonic_line {φ : SmoothFun F N} (h : ddc φ = 0) (x₀ : N) {z v : F} {t : ℂ}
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
private theorem eq_const_of_ddc_eq_zero [CompactSpace N] [ConnectedSpace N] {φ : SmoothFun F N}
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
private theorem realIDelDelBar_comp {F' N' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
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

private theorem ddc_eval (u : SmoothFun F N) (x : N) (v w : F) :
    (ddc u).eval₂ x v w = Real.pi⁻¹ * (realIDelDelBar F u).eval₂ x v w :=
  (SmoothForm.eval₂_smul _ _ x v w).trans (smul_eq_mul _ _)

/-- `dd^c u` depends only on the germ of `u`. -/
private theorem ddc_congr {u w : SmoothFun F N} {x : N} (h : (u : N → ℝ) =ᶠ[𝓝 x] w) (a b : F) :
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
private theorem ddc_comp {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f) (φ : SmoothFun F' N') (x : N) (v w : F) :
    (ddc (φ.comp ⟨f, hfR⟩)).eval₂ x v w =
      (ddc φ).eval₂ (f x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x w) := by
  rw [ddc_eval, ← realIDelDelBar_comp hf hfR φ]
  refine (congrArg (Real.pi⁻¹ * ·) ?_).trans (ddc_eval φ (f x) _ _).symm
  exact SmoothForm.eval₂_mpullback f hfR (realIDelDelBar F' φ) x v w

omit [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem dcAt_congr {u w : SmoothFun F N} {x : N} (h : (u : N → ℝ) =ᶠ[𝓝 x] w) (v : F) :
    dcAt u x v = dcAt w x v := by
  have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u x = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) w x := h.mfderiv_eq
  unfold dcAt
  congr 1
  exact DFunLike.congr_fun h2 _

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
/-- The real derivative of a holomorphic map is complex linear. -/
private theorem mfderiv_smul_I {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f) (x : N) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x (Complex.I • v : F) : F') =
      Complex.I • (show F' from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x v) :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ (hf.mdifferentiableAt (by simp)) _ _

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
private theorem dcAt_comp {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f) (φ : SmoothFun F' N') (x : N) (v : F) :
    dcAt (φ.comp ⟨f, hfR⟩) x v = dcAt φ (f x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x v) := by
  unfold dcAt
  congr 1
  refine (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
    (hfR.mdifferentiableAt (by simp)) (Complex.I • v : F)).trans ?_
  exact congrArg (mvfderiv 𝓘(ℝ, F') φ (f x)) (mfderiv_smul_I hf x v)

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
private theorem contMDiff_real_of_complex {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f := by
  simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ

/-- A closed invariant positive form is a Kähler form. -/
private theorem isKahlerForm_of_eval [FiniteDimensional ℂ F] {β : SmoothTwoForm 𝓘(ℝ, F) N}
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

private theorem kahler_I_I {β : SmoothTwoForm 𝓘(ℝ, F) N} [FiniteDimensional ℂ F]
    (hβ : β.IsKahlerForm F) (x : N) (v w : F) :
    β.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = β.eval₂ x v w := by
  have hJ : ∀ v : F, (SmoothAlmostComplexStructure.ofComplexManifold F N x v : F) =
      Complex.I • v := fun v => SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) x v
  exact (congrArg₂ (fun s t : F => β.eval₂ x s t) (hJ v) (hJ w)).symm.trans
    (SmoothTwoForm.invariant_iff.1 hβ.invariant x v w)

private theorem kahler_pos {β : SmoothTwoForm 𝓘(ℝ, F) N} [FiniteDimensional ℂ F]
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
private theorem mvfderiv_chart (u : SmoothFun F N) (x₀ : N) {z : F}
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
private def chartField (ξ : N → F) (x : N) : F → F :=
  VectorField.mpullbackWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x).symm (ξ)
    (Set.range 𝓘(ℂ, F))

private theorem chartField_self (ξ : N → F) (x : N) :
    chartField ξ x (extChartAt 𝓘(ℝ, F) x x) = ξ x :=
  VectorField.mpullbackWithin_extChartAt_symm_self (I := 𝓘(ℂ, F)) (ξ) x

private theorem differentiableAt_chartField {ξ : N → F}
    (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N)) (x : N) :
    DifferentiableAt ℂ (chartField ξ x) (extChartAt 𝓘(ℝ, F) x x) :=
  MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm
    (hξ.mdifferentiable (by simp) x)

/-- The chart sends the field in the chart to the field. -/
private theorem mfderiv_chartField (ξ : N → F) (x : N) {y : F}
    (hy : y ∈ (extChartAt 𝓘(ℝ, F) x).target) :
    (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x).symm (Set.range 𝓘(ℂ, F)) y
      (chartField ξ x y : F) : F) = ξ ((extChartAt 𝓘(ℝ, F) x).symm y) :=
by
  have h : (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x).symm
      (Set.range 𝓘(ℂ, F)) y).IsInvertible :=
    isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, F)) hy
  exact h.self_apply_inverse _

/-- The function `du (J ξ)` in a chart. -/
private theorem dc_field_chart (ξ : N → F) (u : SmoothFun F N) (x : N) :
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
private theorem hasFDerivAt_dc_field {ξ : N → F}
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

private theorem mdifferentiable_dc_field {ξ : N → F}
    (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N))
    (u : SmoothFun F N) :
    MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, ℝ)
      fun y => mvfderiv 𝓘(ℝ, F) u y (Complex.I • ξ y : F) := fun x =>
  mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
    (hasFDerivAt_dc_field hξ u x).differentiableAt

/-- The generator of a holomorphic flow is a holomorphic field. -/
private theorem contMDiff_flow_field {A : ℂ → N → N}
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

open scoped Classical in
/-- The local equation of the component `i` in the chart at `y`, and `1` if `y` is not in it. -/
private def localEqn (y : 𝒴.Y) (i : 𝒴.ι) (p : 𝒴.Y) : ℂ :=
  if y ∈ 𝒴.comp i then 𝒴.eqn y i (𝒴.chart y p - 𝒴.chart y y) else 1

/-- The point with the coordinates `v` in the chart centred at `y`. -/
private def pt (y : 𝒴.Y) (v : E × ℂ) : 𝒴.Y := (𝒴.chart y).symm (𝒴.chart y y + v)

omit [T2Space M] [CompactSpace M] in
private theorem pt_zero (y : 𝒴.Y) : 𝒴.pt y 0 = y := by
  simp [pt, (𝒴.chart y).left_inv (𝒴.chart_mem y).2]

omit [T2Space M] [CompactSpace M] in
private theorem eventually_target (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.chart y y + v ∈ (𝒴.chart y).target := by
  have h : ContinuousAt (fun v : E × ℂ => 𝒴.chart y y + v) 0 := by fun_prop
  refine h.eventually_mem ?_
  simpa using (𝒴.chart y).open_target.mem_nhds ((𝒴.chart y).map_source (𝒴.chart_mem y).2)

omit [T2Space M] [CompactSpace M] in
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

omit [T2Space M] [CompactSpace M] in
private theorem pt_continuousAt (y : 𝒴.Y) : ContinuousAt (𝒴.pt y) 0 :=
  (𝒴.eventually_pt y).self_of_nhds.2.2.continuousAt

omit [T2Space M] [CompactSpace M] in
private theorem pt_tendsto (y : 𝒴.Y) : Tendsto (𝒴.pt y) (𝓝 0) (𝓝 y) := by
  simpa [ContinuousAt, pt_zero] using 𝒴.pt_continuousAt y

omit [T2Space M] [CompactSpace M] in
private theorem line_tendsto (w : E × ℂ) : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℂ => t • w) 0 := by fun_prop
  simpa [ContinuousAt] using h

omit [T2Space M] [CompactSpace M] in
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

omit [T2Space M] [CompactSpace M] in
private theorem localEqn_eq_zero_iff {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i := by
  rw [𝒴.mem_comp_iff y hy i p hp]
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

omit [T2Space M] [CompactSpace M] in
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

omit [T2Space M] [CompactSpace M] in
private theorem exists_dir {y : 𝒴.Y} (hy : 𝒴.Central y) (c : 𝒴.ι → ℂ) :
    ∃ w, ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = c k := by
  obtain ⟨w, hw⟩ := exists_apply_eq (𝒴.independent y hy) fun k => c k
  exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩

omit [T2Space M] [CompactSpace M] in
private theorem eventually_localEqn_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := by
  filter_upwards [𝒴.eventually_pt y] with v hv i hi
  simp [localEqn, hi, hv.2.1]

end SncModel

omit [T2Space M] [CompactSpace M] in
/-- The complement of the central fibre is dense. -/
private theorem SncModel.dense_not_central (𝒴 : SncModel E M) : Dense {y | ¬𝒴.Central y} := by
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
  have h0 : 𝒴.localEqn y i (𝒴.pt y (t • w)) = 0 := by
    by_contra hne
    exact pow_ne_zero _ hne hi
  by_cases hyi : y ∈ 𝒴.comp i
  · rw [ht.2 i hyi, map_smul, hw i hyi] at h0
    simp at h0
    exact ht0 h0
  · simp [localEqn, hyi] at h0

omit [T2Space M] [CompactSpace M] in
private theorem SncModel.eq_point (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ∃ x l, y = 𝒴.point x l :=
  ⟨_, _, (𝒴.point_eq y hy).symm⟩

/-! ### The smooth ray -/

namespace KahlerTorus

omit [T2Space M] [CompactSpace M] in
private theorem form_eval (u : SmoothFun E M) (x : M) (v w : E) :
    (D.form u).eval₂ x v w = D.ω₀.eval₂ x v w + (ddc u).eval₂ x v w :=
  SmoothBundleForm.eval₂_add _ _ x v w

omit [T2Space M] [CompactSpace M] in
private theorem form_closed (u : SmoothFun E M) : (D.form u).IsClosed :=
  D.kahler.isClosed.add ((isClosed_realIDelDelBar u).smul _)

omit [T2Space M] [CompactSpace M] in
private theorem contMDiff_real_action (a : Fin r → ℝ) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (D.T.real a) :=
  D.T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space M] in
/-- A smooth function whose form is invariant is invariant. -/
private theorem invariant_of_form {u : SmoothFun E M} (a : Fin r → ℝ)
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
private theorem not_central_point (x : M) (l : ℂ) : ¬𝒳.Central (𝒳.point x l) := by
  unfold SncModel.Central
  rw [𝒳.base_point]
  split_ifs with h
  · exact OnePoint.infty_ne_coe _
  · exact fun h1 => inv_ne_zero h (OnePoint.coe_injective h1)

omit [T2Space M] [CompactSpace M] in
private theorem contMDiff_point (l : ℂ) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × ℂ) ∞ fun x => 𝒳.point x l :=
  𝒳.point_holomorphic.comp (contMDiff_id.prodMk contMDiff_const)

omit [T2Space M] [CompactSpace M] in
private theorem contMDiff_point_real (l : ℂ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) ∞ fun x => 𝒳.point x l :=
  contMDiff_real_of_complex (𝒳.contMDiff_point l)

omit [T2Space M] [CompactSpace M] in
/-- The map `(s, x) ↦ point x e^s`. -/
private theorem contMDiff_point_exp :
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
private theorem mfderiv_toM_point (l : ℂ) (x : M) (v : E) :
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
private theorem contMDiff_ray :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 𝒳.ray p.1 p.2 := by
  intro p
  obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point p.2 (Real.exp p.1 : ℂ))
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => G (𝒳.point p.2 (Real.exp p.1 : ℂ))) p :=
    (G.contMDiff.comp 𝒳.contMDiff_point_exp) p
  refine h1.congr_of_eventuallyEq ?_
  exact (𝒳.contMDiff_point_exp.continuous.tendsto p).eventually hG

/-- The potential on the slice `M × {l}` as a smooth function on `M`. -/
private def slice (l : ℂ) : SmoothFun E M :=
  ⟨fun x => 𝒳.pot (𝒳.point x l), fun x => by
    obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point x l)
    exact ((G.contMDiff.comp (𝒳.contMDiff_point_real l)) x).congr_of_eventuallyEq
      (((𝒳.contMDiff_point_real l).continuous.tendsto x).eventually hG)⟩

omit [T2Space M] [CompactSpace M] in
private theorem slice_eventuallyEq {l : ℂ} {x : M} {G : SmoothFun (E × ℂ) 𝒳.Y}
    (hG : 𝒳.pot =ᶠ[𝓝 (𝒳.point x l)] G) :
    (𝒳.slice l : M → ℝ) =ᶠ[𝓝 x] G.comp ⟨_, 𝒳.contMDiff_point_real l⟩ :=
  ((𝒳.contMDiff_point_real l).continuous.tendsto x).eventually hG

omit [T2Space M] [CompactSpace M] in
/-- The form of a slice is the pullback of `Ω`. -/
private theorem form_slice (l : ℂ) (x : M) (v w : E) : (D.form (𝒳.slice l)).eval₂ x v w =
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
private theorem isKahlerForm_slice (l : ℂ) : (D.form (𝒳.slice l)).IsKahlerForm E := by
  have hI := mfderiv_smul_I (𝒳.contMDiff_point l)
  refine isKahlerForm_of_eval (KahlerTorus.form_closed _) (fun x v w => ?_) fun x v hv => ?_
  · refine (𝒳.form_slice l x _ _).trans (Eq.trans ?_ (𝒳.form_slice l x v w).symm)
    refine (congrArg₂ (fun a b : E × ℂ => 𝒳.Ω.eval₂ (𝒳.point x l) a b)
      (hI x v) (hI x w)).trans ?_
    exact kahler_I_I 𝒳.kahler _ _ _
  · refine lt_of_lt_of_eq ?_ (𝒳.form_slice l x v _).symm
    refine (kahler_pos 𝒳.kahler (𝒳.point x l) (v := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ)
      (fun x => 𝒳.point x l) x v : E × ℂ)) fun h0 => hv ?_).trans_eq
      (congrArg (fun b : E × ℂ => 𝒳.Ω.eval₂ (𝒳.point x l) _ b) (hI x v)).symm
    have h1 := 𝒳.mfderiv_toM_point l x v
    rw [← h1]
    exact (congrArg (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (𝒳.point x l)) h0).trans
      (map_zero _)

omit [T2Space M] in
private theorem slice_invariant (l : ℂ) (a : Fin r → ℝ) (x : M) :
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
private def slicePot (l : ℂ) : D.Pot := ⟨𝒳.slice l, 𝒳.isKahlerForm_slice l, 𝒳.slice_invariant l⟩

variable {𝒳} in
omit [T2Space M] [CompactSpace M] in
private theorem IsSmoothRay.val_eq {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) (s : ℝ) :
    (P s).1 = 𝒳.slice (Real.exp s : ℂ) := ContMDiffMap.ext fun x => hP s x

end Test

/-! ### The moment map along the slices -/

namespace TorusAction

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem real_single (T : TorusAction E M r) (i : Fin r) (a : ℝ) (x : M) :
    T.real (Pi.single i a) x = T.act (Pi.single i (a : ℂ)) x := by
  unfold TorusAction.real
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem contMDiff_line (T : TorusAction E M r) (i : Fin r) :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ∞
      fun p : ℂ × M => T.act (Pi.single i p.1) p.2 := by
  have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞ fun s : ℂ => (Pi.single i s : Fin r → ℂ) :=
    ((ContinuousLinearMap.single ℂ (fun _ : Fin r => ℂ) i).contDiff).contMDiff
  exact T.holomorphic.comp ((h1.comp contMDiff_fst).prodMk contMDiff_snd)

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem mdifferentiableAt_curve (T : TorusAction E M r) (i : Fin r) (x : M) :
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
private theorem mfderiv_point_field (l : ℂ) (i : Fin r) (x : M) :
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
private theorem mom_slice (l : ℂ) (x : M) (i : Fin r) :
    D.mom (𝒳.slice l) x i = 𝒳.mom i (𝒳.point x l) := by
  obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point x l)
  rw [𝒳.mom_normalized i _ (𝒳.not_central_point x l) G hG, 𝒳.toM_point, KahlerTorus.mom,
    dcAt_congr (𝒳.slice_eventuallyEq hG), dcAt_comp (𝒳.contMDiff_point l), 𝒳.mfderiv_point_field]

variable {𝒳} in
omit [T2Space M] [CompactSpace M] in
private theorem IsSmoothRay.mom_eq {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) (s : ℝ) (x : M) :
    D.mom (P s).1 x = fun i => 𝒳.mom i (𝒳.point x (Real.exp s : ℂ)) := by
  rw [hP.val_eq]
  exact funext fun i => 𝒳.mom_slice _ x i

end Test

/-! ### The moment map stays in the polytope -/

namespace TorusAction

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem field_holomorphic (T : TorusAction E M r) (i : Fin r) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      fun x => (⟨x, T.field i x⟩ : TangentBundle 𝓘(ℂ, E) M) := by
  refine contMDiff_flow_field (A := fun s x => T.act (Pi.single i s) x) (T.contMDiff_line i)
    (fun y => by simp only [Pi.single_zero, T.act_zero]) fun y => ?_
  unfold TorusAction.field
  congr 2
  exact funext fun a => T.real_single i a y

end TorusAction

namespace KahlerTorus

omit [T2Space M] [CompactSpace M] in
private theorem continuous_mom (u : SmoothFun E M) : Continuous (D.mom u) := by
  refine continuous_pi fun i => ?_
  have h := (mdifferentiable_dc_field (D.T.field_holomorphic i) u).continuous
  exact (D.m i).contMDiff.continuous.add (continuous_const.mul h)

omit [T2Space M] in
private theorem isCompact_polytope : IsCompact D.polytope :=
  isCompact_range (continuous_pi fun i => (D.m i).contMDiff.continuous)

omit [T2Space M] [CompactSpace M] in
private theorem mom_zero_mem (x : M) : D.mom 0 x ∈ D.polytope := by
  refine ⟨x, funext fun i => ?_⟩
  have h : mvfderiv 𝓘(ℝ, E) (0 : SmoothFun E M) x = 0 := by
    have h0 : ((0 : SmoothFun E M) : M → ℝ) = fun _ => 0 := rfl
    rw [h0]; simp [mvfderiv, mfderiv_const]
  rw [mom, dcAt, h]
  exact ((congrArg (D.m i x + ·) (mul_zero _)).trans (add_zero _)).symm

omit [T2Space M] [CompactSpace M] in
private theorem ddc_add_const (u : SmoothFun E M) (c : ℝ) :
    ddc (u + ContMDiffMap.const c) = ddc u := by
  have h1 : ddc (ContMDiffMap.const c : SmoothFun E M) = 0 := by
    rw [ddc, realIDelDelBar_const, smul_zero]
  have h : ddc (u + ContMDiffMap.const c) = ddc u + ddc (ContMDiffMap.const c) := by
    simp only [ddc, map_add, smul_add]
  rw [h, h1, add_zero]

omit [T2Space M] [CompactSpace M] in
private theorem form_add_const (u : SmoothFun E M) (c : ℝ) :
    D.form (u + ContMDiffMap.const c) = D.form u := by
  rw [form, form, addDdc, addDdc, ddc_add_const]

omit [T2Space M] [CompactSpace M] in
private theorem mom_add_const (u : SmoothFun E M) (c : ℝ) :
    D.mom (u + ContMDiffMap.const c) = D.mom u := by
  funext x i
  have h1 : mvfderiv 𝓘(ℝ, E) (u + ContMDiffMap.const c : SmoothFun E M) x =
      mvfderiv 𝓘(ℝ, E) u x := by
    have h2 := mvfderiv_add (u.contMDiff.mdifferentiableAt (x := x) (by simp))
      (mdifferentiableAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (c := c))
    rw [mvfderiv_const, add_zero] at h2
    exact h2
  rw [mom, mom, dcAt, dcAt, h1]

omit [T2Space M] [CompactSpace M] in
private theorem form_smul (u : SmoothFun E M) (t : ℝ) :
    D.form (t • u) = (1 - t) • D.ω₀ + t • D.form u := by
  simp only [form, addDdc, ddc, map_smul]
  module

omit [T2Space M] [CompactSpace M] in
private theorem isKahlerForm_smul (u : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (D.form (t • u.1)).IsKahlerForm E := by
  rw [form_smul]
  exact SmoothTwoForm.IsKahler.convex_combination (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t) D.kahler u.kahler

/-- The potential `t u + a`. -/
private def segPot (u : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) : D.Pot :=
  ⟨t • u.1 + ContMDiffMap.const a, by
    have h := form_add_const (D := D) (t • u.1) a
    unfold form at h
    rw [h]; exact isKahlerForm_smul u ht, fun b x => by
    change t * u.1 (D.T.real b x) + a = t * u.1 x + a
    rw [u.invariant]⟩

/-- The path `t ↦ t u + a`. -/
private def segPath (u : D.Pot) (a : ℝ) : D.SmoothPath (segPot u (Set.left_mem_Icc.2 zero_le_one) a)
    (segPot u (Set.right_mem_Icc.2 zero_le_one) a) where
  toFun t := t • u.1 + ContMDiffMap.const a
  smooth := (contMDiff_fst.mul (u.1.contMDiff.comp contMDiff_snd)).add contMDiff_const
  mem _ ht := ⟨(segPot u ht a).kahler, (segPot u ht a).invariant⟩
  source := rfl
  target := rfl

/-- The path `s ↦ t u + s`. -/
private def constPath (u : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    D.SmoothPath (segPot u ht 0) (segPot u ht 1) where
  toFun s := t • u.1 + ContMDiffMap.const s
  smooth := (contMDiff_const.mul (u.1.contMDiff.comp contMDiff_snd)).add contMDiff_fst
  mem s _ := ⟨(segPot u ht s).kahler, (segPot u ht s).invariant⟩
  source := rfl
  target := rfl

omit [CompactSpace M] in
private theorem continuous_scal' {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) :
    Continuous (scal β) := by
  have h : scal β = hβ.toContMDiffRiemannianMetric.scalarCurvature := funext fun x => by
    rw [scal, dite_eq_left hβ]
  rw [h]
  exact Bundle.ContMDiffRiemannianMetric.continuous_scalarCurvature _

omit [CompactSpace M] in
/-- The weighted scalar curvature for the weight `1`. -/
private theorem scalV_one (β : SmoothTwoForm 𝓘(ℝ, E) M) (ξ : Fin r → M → E) (m : M → Fin r → ℝ)
    (x : M) : scalV β ξ m (fun _ => 1) x = scal β x := by
  have h : iteratedFDeriv ℝ 2 (fun _ : Fin r → ℝ => (1 : ℝ)) = 0 :=
    iteratedFDeriv_const_of_ne two_ne_zero 1
  have h2 : laplacian β (fun _ => (1 : ℝ)) x = 0 := by
    unfold laplacian
    split_ifs with h
    · simp
    · rfl
  simp [scalV, h, h2]

omit [T2Space M] in
private theorem intDiv_sub (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) : intDiv β f - intDiv β g = intDiv β fun x => f x - g x := by
  have h := integralTopForm_add_smul_of_compactSpace (complexManifoldOrientation E M)
    (β.wedgePow (finrank ℂ E)).isSmoothForm (hf.sub hg) hg
  simp only [Pi.sub_apply, sub_add_cancel] at h
  unfold intDiv intPow
  rw [h]; ring

omit [T2Space M] in
/-- The integral of a continuous nonnegative function that is positive somewhere is positive. -/
private theorem intPow_pos (hn : 0 < finrank ℂ E) {β : SmoothTwoForm 𝓘(ℝ, E) M}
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

variable (D) in
omit [T2Space M] [CompactSpace M] in
private theorem isPosWeight_one' : D.IsPosWeight fun _ => 1 :=
  ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩, fun _ _ => one_pos⟩

/-- The first variation gives a primitive of `u̇ ↦ ∫ u̇ f(m_u) ω_u^{[n]}` for every weight `f` that is
continuous everywhere. -/
private theorem hasDerivWithinAt_weight (hV : FirstVariation D) {f : (Fin r → ℝ) → ℝ}
    (hf : D.IsWeight f) (hfc : Continuous f) {u w : D.Pot} (γ : D.SmoothPath u w) {g : M → ℝ}
    (hg : Continuous g) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ x, deriv (fun s => γ.toFun s x) t = g x) :
    HasDerivWithinAt (fun s => D.mabuchi (fun _ => 1) f (γ.toFun s) -
        D.mabuchi (fun _ => 1) (fun _ => 0) (γ.toFun s))
      (intDiv (D.form (γ.toFun t)) fun x => g x * f (D.mom (γ.toFun t) x)) (Set.Icc 0 1) t := by
  have h0 : D.IsWeight fun _ => (0 : ℝ) :=
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩
  have h1 := (hV _ f (isPosWeight_one' D) hf u w γ t ht).sub
    (hV _ (fun _ => 0) (isPosWeight_one' D) h0 u w γ t ht)
  have hs : Continuous (scal (D.form (γ.toFun t))) := continuous_scal' (γ.mem t ht).1
  have hm : Continuous fun x => f (D.mom (γ.toFun t) x) := hfc.comp (continuous_mom _)
  simp only [scalPot, scalV_one, hd] at h1
  refine h1.congr_deriv ((intDiv_sub (D.form (γ.toFun t))
    (f := fun x => g x * (f (D.mom (γ.toFun t) x) - scal (D.form (γ.toFun t)) x))
    (g := fun x => g x * (0 - scal (D.form (γ.toFun t)) x))
    (hg.mul (hm.sub hs)) (hg.mul (continuous_const.sub hs))).trans
      (congrArg _ (funext fun x => ?_)))
  ring

/-- The first variation forces the moment map of every potential into the polytope. The integral of a
weight that vanishes near the polytope does not change along `t u`, since the variation of the energy in
the direction of the constants does not depend on the path. -/
private theorem mom_mem_polytope (hV : FirstVariation D) (u : D.Pot) (x : M) :
    D.mom u.1 x ∈ D.polytope := by
  by_contra hx
  have hne : D.polytope.Nonempty := ⟨_, mom_zero_mem x⟩
  set y₀ := D.mom u.1 x
  set d := Metric.infDist y₀ D.polytope
  have hd : 0 < d := (isCompact_polytope.isClosed.notMem_iff_infDist_pos hne).1 hx
  let f : (Fin r → ℝ) → ℝ := fun y => max 0 (d / 2 - dist y y₀)
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ y ∈ Metric.thickening (d / 2) D.polytope, f y = 0 := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
    have h1 : d ≤ dist y₀ z := Metric.infDist_le_dist_of_mem hz
    have h2 := dist_triangle y₀ y z
    rw [dist_comm y₀ y] at h2
    exact max_eq_left (by linarith)
  have hsub : D.polytope ⊆ Metric.thickening (d / 2) D.polytope :=
    Metric.self_subset_thickening (half_pos hd) _
  have hf : D.IsWeight f := ⟨_, Metric.isOpen_thickening, hsub, contDiffOn_const.congr hf0⟩
  let K : SmoothFun E M → ℝ := fun w =>
    D.mabuchi (fun _ => 1) f w - D.mabuchi (fun _ => 1) (fun _ => 0) w
  let I : ℝ → ℝ := fun t => intDiv (D.form (t • u.1)) fun x => 1 * f (D.mom (t • u.1) x)
  -- along the constants the primitive grows with the constant slope `I t`
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, K (t • u.1 + ContMDiffMap.const 1) -
      K (t • u.1 + ContMDiffMap.const 0) = I t := fun t ht => by
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s =>
        K (t • u.1 + ContMDiffMap.const s) - s * I t) 0 (Set.Icc 0 1) s := fun s hs => by
      have h2 := hasDerivWithinAt_weight hV hf hfc (constPath u ht) (g := fun _ => 1)
        continuous_const hs fun x => by
          have h3 : HasDerivAt (fun s : ℝ => t * u.1 x + s) 1 s := (hasDerivAt_id s).const_add _
          exact h3.deriv
      have h4 : (intDiv (D.form ((constPath u ht).toFun s)) fun x =>
          1 * f (D.mom ((constPath u ht).toFun s) x)) = I t := by
        change (intDiv (D.form (t • u.1 + ContMDiffMap.const s)) fun x =>
          1 * f (D.mom (t • u.1 + ContMDiffMap.const s) x)) = I t
        rw [form_add_const, mom_add_const]
      rw [h4] at h2
      exact (h2.sub ((hasDerivWithinAt_id s _).mul_const (I t))).congr_deriv (by ring)
    have h2 := constant_of_derivWithin_zero (fun s hs => (h1 s hs).differentiableWithinAt)
      (fun s hs => (h1 s (Set.Ico_subset_Icc_self hs)).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) s (Set.Ico_subset_Icc_self hs))) 1
      (Set.right_mem_Icc.2 zero_le_one)
    simp only [one_mul, zero_mul, sub_zero] at h2
    linarith
  -- along `t u + a` the slope does not depend on `a`
  have hB : K ((1 : ℝ) • u.1 + ContMDiffMap.const 1) - K ((1 : ℝ) • u.1 + ContMDiffMap.const 0) =
      K ((0 : ℝ) • u.1 + ContMDiffMap.const 1) - K ((0 : ℝ) • u.1 + ContMDiffMap.const 0) := by
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s =>
        K (s • u.1 + ContMDiffMap.const 1) - K (s • u.1 + ContMDiffMap.const 0)) 0
          (Set.Icc 0 1) s := fun s hs => by
      have h2 : ∀ a : ℝ, HasDerivWithinAt (fun s => K (s • u.1 + ContMDiffMap.const a))
          (intDiv (D.form (s • u.1)) fun x => u.1 x * f (D.mom (s • u.1) x))
            (Set.Icc 0 1) s := fun a => by
        have h3 := hasDerivWithinAt_weight hV hf hfc (segPath u a) (g := u.1)
          u.1.contMDiff.continuous hs fun x => by
            have h3 : HasDerivAt (fun s : ℝ => s * u.1 x + a) (u.1 x) s := by
              simpa using ((hasDerivAt_id s).mul_const (u.1 x)).add_const a
            exact h3.deriv
        have h4 : (intDiv (D.form ((segPath u a).toFun s)) fun x =>
            u.1 x * f (D.mom ((segPath u a).toFun s) x)) =
              intDiv (D.form (s • u.1)) fun x => u.1 x * f (D.mom (s • u.1) x) := by
          change (intDiv (D.form (s • u.1 + ContMDiffMap.const a)) fun x =>
            u.1 x * f (D.mom (s • u.1 + ContMDiffMap.const a) x)) = _
          rw [form_add_const, mom_add_const]
        rw [h4] at h3
        exact h3
      exact ((h2 1).sub (h2 0)).congr_deriv (sub_self _)
    exact constant_of_derivWithin_zero (fun s hs => (h1 s hs).differentiableWithinAt)
      (fun s hs => (h1 s (Set.Ico_subset_Icc_self hs)).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) s (Set.Ico_subset_Icc_self hs))) 1
      (Set.right_mem_Icc.2 zero_le_one)
  rw [hA 1 (Set.right_mem_Icc.2 zero_le_one), hA 0 (Set.left_mem_Icc.2 zero_le_one)] at hB
  have h0 : I 0 = 0 := by
    simp only [I, zero_smul]
    have h1 : (fun x => 1 * f (D.mom 0 x)) = fun _ : M => (0 : ℝ) * 0 := funext fun x => by
      rw [hf0 _ (hsub (mom_zero_mem x))]; ring
    rw [h1, intDiv, intPow]
    have h2 := integralTopForm_mul_smul (complexManifoldOrientation E M) 0 (fun _ : M => (0 : ℝ))
      (D.ω₀.wedgePow (finrank ℂ E)).val
    have h3 : D.form 0 = D.ω₀ := by simp [form, addDdc, ddc]
    rw [h3, h2, zero_mul, mul_zero]
  rw [h0] at hB
  have h1 : 0 < I 1 := by
    simp only [I, one_smul, one_mul]
    refine mul_pos (by positivity) (intPow_pos D.dim_pos u.kahler
      (hfc.comp (continuous_mom _)) (fun x => le_max_left _ _) (x₀ := x) ?_)
    change 0 < max 0 (d / 2 - dist y₀ y₀)
    rw [dist_self, sub_zero]
    exact lt_max_of_lt_right (half_pos hd)
  exact h1.ne' hB

end KahlerTorus

/-! ### Integrals of families of functions -/

section Integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

private theorem intPow_smul_const (β : SmoothTwoForm 𝓘(ℝ, F) N) (c : ℝ) (f : N → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

/-- A function that vanishes off a null set has integral zero. -/
private theorem intPow_eq_zero_of_null [CompactSpace N] [MeasurableSpace F] [BorelSpace F]
    (β : SmoothTwoForm 𝓘(ℝ, F) N) {Z : Set N} (hZ : IsNullSet 𝓘(ℝ, F) Z) {f : N → ℝ}
    (hf : ∀ x ∉ Z, f x = 0) : intPow β f = 0 := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  unfold intPow
  by_cases hi : IntegrableTopForm (I := 𝓘(ℝ, F)) fun x => f x • (β.wedgePow (finrank ℂ F)).val x
  swap
  · exact integralTopForm_eq_zero_of_not_integrable _ _ hi
  obtain ⟨l, hl⟩ := (complexManifoldOrientation F N).exists_lift
  let b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F :=
    Module.finBasisOfFinrankEq ℝ F (finrank_real_of_complex F)
  obtain ⟨m, α, s, hsm, hsub, -, -, hform⟩ := exists_chart_partition_integralTopForm l b
  rw [← hl, hform _ hi, Finset.sum_eq_zero, mul_zero]
  intro i _
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ᵐ y ∂b.addHaar, y ∉ extChartAt 𝓘(ℝ, F) (α i) '' (Z ∩ (extChartAt 𝓘(ℝ, F) (α i)).source) :=
    measure_eq_zero_iff_ae_notMem.1 (hZ.chartwise (α i) b.addHaar)
  refine (ae_restrict_iff' ((hsm i).image_extChartAt (α i) (hsub i))).2 ?_
  filter_upwards [h0] with y hy hys
  obtain ⟨x, hx, rfl⟩ := hys
  have hxZ : x ∉ Z := fun h => hy ⟨x, ⟨h, hsub i hx⟩, rfl⟩
  rw [RoughForm.signedInChartAt_fun_smul, (extChartAt 𝓘(ℝ, F) (α i)).left_inv (hsub i hx), hf x hxZ,
    zero_mul]
  rfl

/-- Dominated convergence for the integrals against the top power of a form. -/
private theorem tendsto_intPow [CompactSpace N] [MeasurableSpace F] [BorelSpace F]
    (β : SmoothTwoForm 𝓘(ℝ, F) N) {f : ℕ → N → ℝ} {g : N → ℝ} (hf : ∀ j, Continuous (f j))
    (hg : Continuous g) {C : ℝ} (hb : ∀ j x, |f j x| ≤ C) {Z : Set N} (hZ : IsNullSet 𝓘(ℝ, F) Z)
    (hlim : ∀ x ∉ Z, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Tendsto (fun j => intPow β (f j)) atTop (𝓝 (intPow β g)) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  obtain ⟨l, hl⟩ := (complexManifoldOrientation F N).exists_lift
  let b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F :=
    Module.finBasisOfFinrankEq ℝ F (finrank_real_of_complex F)
  obtain ⟨m, α, s, hsm, hsub, -, -, hform⟩ := exists_chart_partition_integralTopForm l b
  let φ : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) := (β.wedgePow (finrank ℂ F)).val
  have hφ : IsSmoothForm 𝓘(ℝ, F) ∞ φ := (β.wedgePow _).isSmoothForm
  have hi : ∀ {h : N → ℝ}, Continuous h → IntegrableTopForm (I := 𝓘(ℝ, F)) fun x => h x • φ x :=
    fun hh => (hφ.fun_smul_of_continuous hh).integrableTopForm (isClosed_tsupport _).isCompact b
  let σ : Fin m → F → ℝ := fun i => φ.signedInChartAt b (α i) fun x => l.signAt (α i) x
  have hσ : ∀ i, Integrable (σ i) b.addHaar := fun i =>
    signed_coefficient_integrable l (hφ.integrableTopForm (isClosed_tsupport _).isCompact b) b _
  have hval : ∀ {h : N → ℝ}, Continuous h → intPow β h =
      (Orientation.signBasis l.modelOrientation b : ℝ) * ∑ i,
        ∫ y in extChartAt 𝓘(ℝ, F) (α i) '' s i,
          h ((extChartAt 𝓘(ℝ, F) (α i)).symm y) * σ i y ∂b.addHaar := fun {h} hh => by
    unfold intPow
    rw [← hl, hform _ (hi hh)]
    simp only [RoughForm.signedInChartAt_fun_smul]
    rfl
  simp only [hval (hf _), hval hg]
  refine (tendsto_finsetSum _ fun i _ => ?_).const_mul _
  refine tendsto_integral_of_dominated_convergence (fun y => C * |σ i y|) (fun j => ?_)
    ((hσ i).abs.const_mul C).integrableOn (fun j => ?_) ?_
  · have h1 := signed_coefficient_integrable l (hi (hf j)) b (α i)
    have h2 : (RoughForm.signedInChartAt (I := 𝓘(ℝ, F)) (fun x => f j x • φ x) b (α i)
        fun x => l.signAt (α i) x) = fun y => f j ((extChartAt 𝓘(ℝ, F) (α i)).symm y) * σ i y :=
      funext fun y => RoughForm.signedInChartAt_fun_smul _ _ _ _ _ _
    rw [h2] at h1
    exact h1.integrableOn.aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb j _) (abs_nonneg _)
  · have h0 : ∀ᵐ y ∂b.addHaar,
        y ∉ extChartAt 𝓘(ℝ, F) (α i) '' (Z ∩ (extChartAt 𝓘(ℝ, F) (α i)).source) :=
      measure_eq_zero_iff_ae_notMem.1 (hZ.chartwise (α i) b.addHaar)
    refine (ae_restrict_iff' ((hsm i).image_extChartAt (α i) (hsub i))).2 ?_
    filter_upwards [h0] with y hy hys
    obtain ⟨x, hx, rfl⟩ := hys
    have hxZ : x ∉ Z := fun h => hy ⟨x, ⟨h, hsub i hx⟩, rfl⟩
    rw [(extChartAt 𝓘(ℝ, F) (α i)).left_inv (hsub i hx)]
    exact (hlim x hxZ).mul_const _

private theorem isNullSet_empty' [MeasurableSpace F] [BorelSpace F] :
    IsNullSet 𝓘(ℝ, F) (∅ : Set N) := by
  rw [isNullSet_iff]
  intro x μ _
  simp

/-- The integrals of a jointly continuous family of functions against a fixed form depend
continuously on the parameter. -/
private theorem continuous_intPow_param [CompactSpace N] (β : SmoothTwoForm 𝓘(ℝ, F) N)
    {h : ℝ → N → ℝ} (hh : Continuous fun p : ℝ × N => h p.1 p.2) :
    Continuous fun s => intPow β (h s) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  refine continuous_iff_seqContinuous.2 fun x a hx => ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto x hx).exists_norm_le
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := N))).exists_bound_of_continuousOn hh.continuousOn
  refine tendsto_intPow β (C := C) (fun j => hh.comp (Continuous.prodMk_right (x j)))
    (hh.comp (Continuous.prodMk_right a)) (fun j y => ?_) isNullSet_empty' fun y _ => ?_
  · refine hC (x j, y) ⟨?_, trivial⟩
    exact abs_le.1 (hR _ ⟨j, rfl⟩)
  · exact ((hh.comp (Continuous.prodMk_left y)).tendsto a).comp hx

/-- Two top forms on a vector space are proportional. -/
private theorem top_form_eq_smul {k : ℕ} (A B : F [⋀^Fin k]→L[ℝ] ℝ) (b : Module.Basis (Fin k) ℝ F)
    (hB : B b ≠ 0) : A = (A b / B b) • B := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective (b.ext_alternating fun v hv => ?_)
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin k), ∀ i, e i = v i :=
    ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv), fun i => rfl⟩
  have h2 : (fun i => b (v i)) = b ∘ e := funext fun i => by rw [Function.comp_apply, he]
  rw [h2, AlternatingMap.map_perm, AlternatingMap.map_perm]
  congr 1
  exact ((div_mul_cancel₀ (A b) hB).symm : A b = A b / B b * B b)

/-- The top power of a Kähler form does not vanish on a basis. -/
private theorem wedgePow_basis_ne_zero {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N)
    (b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F) :
    ((β.wedgePow (finrank ℂ F)).val x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b ≠ 0 := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have hnR : finrank ℝ F = 2 * finrank ℂ F := finrank_real_of_complex F
  have h0 : ((β.wedgePow (finrank ℂ F)).val x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) ≠ 0 := by
    have h := hβ.isNondegenerate.volumeForm_apply_ne_zero hnR x
    intro h0
    apply h
    rw [SmoothTwoForm.volumeForm_apply]
    rw [SmoothForm.wedgePow_apply] at h0
    exact (congrArg _ h0).trans (smul_zero _)
  exact (ContinuousAlternatingMap.map_basis_ne_zero_iff _ b).2 h0

private theorem inChartAt_basis_ne_zero {k : ℕ} (φ : RoughForm 𝓘(ℝ, F) N ℝ k) {α x : N}
    (hx : x ∈ (extChartAt 𝓘(ℝ, F) α).source) (b : Module.Basis (Fin k) ℝ F)
    (h : (φ x : F [⋀^Fin k]→L[ℝ] ℝ) ≠ 0) :
    φ.inChartAt α (extChartAt 𝓘(ℝ, F) α x) b ≠ 0 := by
  refine (ContinuousAlternatingMap.map_basis_ne_zero_iff _ b).2 fun h0 => h ?_
  have h1 : (0 : RoughForm 𝓘(ℝ, F) N ℝ k).inChartAt α (extChartAt 𝓘(ℝ, F) α x) = 0 :=
    congrFun (RoughForm.inChartAt_zero (I := 𝓘(ℝ, F)) (F := ℝ) (k := k) α) _
  exact (RoughForm.inChartAt_chart_eq_iff hx).1 (h0.trans h1.symm)

/-- The integral of a jointly continuous family of functions against a jointly continuous family of top
forms depends continuously on the parameter. -/
private theorem continuous_integralTopForm_family [CompactSpace N] {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) {Θ : ℝ → RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F)}
    (hΘ : ∀ p : ℝ × N, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (𝓘(ℝ, F).prod 𝓘(ℝ, F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ)) 0
      (fun q : ℝ × N => Bundle.TotalSpace.mk' (F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ)
        (E := fun y : N => TangentSpace 𝓘(ℝ, F) y [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] Bundle.Trivial N ℝ y)
        q.2 (Θ q.1 q.2)) p)
    {g : ℝ → N → ℝ} (hg : Continuous fun p : ℝ × N => g p.1 p.2) :
    Continuous fun s => integralTopForm (complexManifoldOrientation F N) fun x => g s x • Θ s x := by
  have hnR : finrank ℝ F = 2 * finrank ℂ F := finrank_real_of_complex F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  let b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F := Module.finBasisOfFinrankEq ℝ F hnR
  let τ : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) := (β.wedgePow (finrank ℂ F)).val
  have hτ : IsSmoothForm 𝓘(ℝ, F) ∞ τ := (β.wedgePow _).isSmoothForm
  let ρ : ℝ → N → ℝ := fun s x => (Θ s x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b /
    (τ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b
  have hprop : ∀ s x, (Θ s x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) =
      ρ s x • (τ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) := fun s x =>
    top_form_eq_smul _ _ b (wedgePow_basis_ne_zero hβ x b)
  have hρ : Continuous fun p : ℝ × N => ρ p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    let e := extChartAt 𝓘(ℝ, F) p.2
    have hne : ∀ x ∈ e.source, τ.inChartAt p.2 (e x) b ≠ 0 := fun x hx =>
      inChartAt_basis_ne_zero τ hx b fun h0 => wedgePow_basis_ne_zero hβ x b (by
        change (τ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b = 0
        rw [h0]; rfl)
    have hrat : (fun q : ℝ × N => ρ q.1 q.2) =ᶠ[𝓝 p] fun q =>
        (Θ q.1).inChartAt p.2 (e q.2) b / τ.inChartAt p.2 (e q.2) b := by
      have h1 : ∀ᶠ q : ℝ × N in 𝓝 p, q.2 ∈ e.source :=
        continuous_snd.continuousAt.eventually_mem (extChartAt_source_mem_nhds p.2)
      filter_upwards [h1] with q hq
      rw [eq_div_iff (hne _ hq), RoughForm.inChartAt_apply, RoughForm.inChartAt_apply,
        e.left_inv hq]
      exact (DFunLike.congr_fun (hprop q.1 q.2) _).symm
    refine ContinuousAt.congr ?_ hrat.symm
    have hchart : ContinuousAt (fun q : ℝ × N => e q.2) p :=
      (continuousAt_extChartAt p.2).comp continuous_snd.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × N => (Θ q.1).inChartAt p.2 (e q.2)) p := by
      have h3 := ((hΘ (p.1, p.2)).contMDiffAt_inChartAt_family (n := 0)).continuousAt
      exact ContinuousAt.comp (f := fun q : ℝ × N => (e q.2, q.1)) (x := p) h3
        (hchart.prodMk continuous_fst.continuousAt)
    have h4 : ContinuousAt (fun q : ℝ × N => τ.inChartAt p.2 (e q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × N => e q.2) (x := p)
        ((hτ.continuousOn_inChartAt p.2).continuousAt
          ((isOpen_extChartAt_target p.2).mem_nhds (mem_extChartAt_target p.2))) hchart
    have hev : Continuous fun A : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ => A b :=
      continuous_eval_const (b : Fin (2 * finrank ℂ F) → F)
    exact (hev.continuousAt.comp h2).div (hev.continuousAt.comp h4)
      (hne _ (mem_extChartAt_source p.2))
  have hval : ∀ s, (integralTopForm (complexManifoldOrientation F N) fun x => g s x • Θ s x) =
      intPow β fun x => g s x * ρ s x := fun s => by
    unfold intPow
    refine congrArg _ (funext fun x => ?_)
    exact (congrArg (g s x • ·) (hprop s x)).trans (smul_smul _ _ _)
  simp only [hval]
  exact continuous_intPow_param β (hg.mul hρ)

end Integral

/-! ### The central fibre is a null set -/

namespace SncModel

variable (𝒴 : SncModel E M)

omit [T2Space M] [CompactSpace M] in
private theorem isClosed_central : IsClosed {y | 𝒴.Central y} :=
  isClosed_singleton.preimage 𝒴.base_continuous

omit [T2Space M] [CompactSpace M] in
/-- In the chart at a central point the central fibre lies in a null set. -/
private theorem measure_central_chart [MeasurableSpace (E × ℂ)] [BorelSpace (E × ℂ)]
    (μ : Measure (E × ℂ)) [μ.IsAddHaarMeasure] {y : 𝒴.Y} (hy : 𝒴.Central y) :
    μ (𝒴.chart y '' ({p | 𝒴.Central p} ∩ (𝒴.chart y).source)) = 0 := by
  have h1 : 𝒴.chart y '' ({p | 𝒴.Central p} ∩ (𝒴.chart y).source) ⊆
      ⋃ i : {i | y ∈ 𝒴.comp i}, (fun v => v - 𝒴.chart y y) ⁻¹'
        (LinearMap.ker ((𝒴.eqn y i : E × ℂ →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ) :
          Set (E × ℂ)) := by
    rintro _ ⟨p, ⟨hp, hps⟩, rfl⟩
    have h2 := (𝒴.central_iff hy hps).1 hp
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h2
    have h3 : 𝒴.localEqn y i p = 0 := by
      by_contra hne
      exact pow_ne_zero _ hne hi
    have hyi : y ∈ 𝒴.comp i := by
      by_contra hn
      simp [localEqn, hn] at h3
    refine Set.mem_iUnion.2 ⟨⟨i, hyi⟩, ?_⟩
    simpa [localEqn, hyi] using h3
  refine measure_mono_null h1 (measure_iUnion_null fun i => ?_)
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  refine Measure.addHaar_submodule μ _ fun htop => ?_
  have h4 := (𝒴.independent y hy).ne_zero i
  refine h4 (ContinuousLinearMap.ext fun v => ?_)
  have h5 : v ∈ LinearMap.ker ((𝒴.eqn y i : E × ℂ →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ) := by
    rw [htop]; trivial
  exact h5

omit [T2Space M] [CompactSpace M] in
private theorem isNullSet_central [MeasurableSpace (E × ℂ)] [BorelSpace (E × ℂ)] :
    IsNullSet 𝓘(ℝ, E × ℂ) {y | 𝒴.Central y} := by
  rw [isNullSet_iff]
  intro x μ _
  obtain ⟨t, ht⟩ := 𝒴.isClosed_central.isCompact.elim_nhds_subcover
    (fun y => (𝒴.chart y).source) fun y _ => (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2
  let e := extChartAt 𝓘(ℝ, E × ℂ) x
  have h1 : e '' ({y | 𝒴.Central y} ∩ e.source) ⊆ ⋃ y ∈ t,
      (e ∘ (𝒴.chart y).symm) '' (𝒴.chart y '' ({p | 𝒴.Central p} ∩ (𝒴.chart y).source) ∩
        ((𝒴.chart y).target ∩ (𝒴.chart y).symm ⁻¹' e.source)) := by
    rintro _ ⟨p, ⟨hp, hps⟩, rfl⟩
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (ht.2 hp)
    refine Set.mem_iUnion₂.2 ⟨y, hyt, 𝒴.chart y p, ⟨⟨p, ⟨hp, hy⟩, rfl⟩,
      (𝒴.chart y).map_source hy, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (𝒴.chart y).left_inv hy]; exact hps
    · rw [Function.comp_apply, (𝒴.chart y).left_inv hy]
  refine measure_mono_null h1 ((measure_biUnion_null_iff t.countable_toSet).2 fun y hyt => ?_)
  have hy : 𝒴.Central y := ht.1 y hyt
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (fun v hv => ?_)
    (measure_mono_null Set.inter_subset_left (𝒴.measure_central_chart μ hy))
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.chart y).symm v :=
    contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv.2.1
  have h3 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (extChartAt 𝓘(ℂ, E × ℂ) x)
      ((𝒴.chart y).symm v) := contMDiffAt_extChartAt' (by simpa [e] using hv.2.2)
  exact (((h3.comp v h2).contDiffAt.differentiableAt (by simp)).restrictScalars ℝ).differentiableWithinAt

end SncModel

/-! ### The trace of the round form -/

section Trace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- The square of the norm of a linear form with respect to a quadratic form is a maximum over the unit
sphere. -/
private theorem sSup_norm_sq_eq [Nontrivial F] [FiniteDimensional ℂ F] {Q : F → ℝ} (hQc : Continuous Q)
    (hQ : ∀ (c : ℝ) v, Q (c • v) = c ^ 2 * Q v) (hpos : ∀ v, v ≠ 0 → 0 < Q v) (L : F →L[ℂ] ℂ) :
    sSup {a : ℝ | ∃ w, Q w ≤ 1 ∧ a = ‖L w‖ ^ 2} =
      sSup ((fun v => ‖L v‖ ^ 2 / Q v) '' Metric.sphere (0 : F) 1) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have hne : ∀ v ∈ Metric.sphere (0 : F) 1, v ≠ 0 := fun v hv h => by simp [h] at hv
  have hc : ContinuousOn (fun v => ‖L v‖ ^ 2 / Q v) (Metric.sphere (0 : F) 1) :=
    ((L.continuous.norm.pow 2).continuousOn).div hQc.continuousOn fun v hv => (hpos v (hne v hv)).ne'
  have hbdd := ((isCompact_sphere (0 : F) 1).image_of_continuousOn hc).bddAbove
  have hnn : ((fun v => ‖L v‖ ^ 2 / Q v) '' Metric.sphere (0 : F) 1).Nonempty :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).image _
  have hsc : ∀ (c : ℝ) v, ‖L (c • v)‖ ^ 2 = c ^ 2 * ‖L v‖ ^ 2 := fun c v => by
    have h : L (c • v) = c • L v := (L.restrictScalars ℝ).map_smul c v
    rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hle : ∀ a ∈ {a : ℝ | ∃ w, Q w ≤ 1 ∧ a = ‖L w‖ ^ 2},
      a ≤ sSup ((fun v => ‖L v‖ ^ 2 / Q v) '' Metric.sphere (0 : F) 1) := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases h0 : w = 0
    · obtain ⟨v, hv⟩ : (Metric.sphere (0 : F) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
      refine le_trans ?_ (le_csSup hbdd ⟨v, hv, rfl⟩)
      rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]
      exact div_nonneg (sq_nonneg _) (hpos v (hne v hv)).le
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hv : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : F) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      refine le_trans ?_ (le_csSup hbdd ⟨_, hv, rfl⟩)
      change _ ≤ ‖L (‖w‖⁻¹ • w)‖ ^ 2 / Q (‖w‖⁻¹ • w)
      rw [hsc, hQ, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hn)), le_div_iff₀ (hpos w h0)]
      exact mul_le_of_le_one_right (sq_nonneg _) hw
  refine le_antisymm (csSup_le ⟨_, 0, ?_, rfl⟩ hle) (csSup_le hnn ?_)
  · have h := hQ 0 0
    rw [zero_smul] at h
    rw [h]; simp
  · rintro _ ⟨v, hv, rfl⟩
    have hq := hpos v (hne v hv)
    refine le_csSup ⟨_, hle⟩ ⟨(Real.sqrt (Q v))⁻¹ • v, ?_, ?_⟩
    · rw [hQ, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
    · change ‖L v‖ ^ 2 / Q v = _
      rw [hsc, inv_pow, Real.sq_sqrt hq.le, div_eq_inv_mul]

/-- The complex differential of a function as a linear form on the model space. -/
private def cderiv (f : N → ℂ) (x : N) : F →L[ℂ] ℂ := mfderiv 𝓘(ℂ, F) 𝓘(ℂ, ℂ) f x

variable [IsManifold 𝓘(ℂ, F) ∞ N]

private theorem eval₂_real_smul (β : SmoothTwoForm 𝓘(ℝ, F) N) (x : N) (c : ℝ) (w : F) :
    β.eval₂ x (c • w : F) (Complex.I • (c • w) : F) = c ^ 2 * β.eval₂ x w (Complex.I • w : F) := by
  have h1 : Complex.I • (c • w) = c • (Complex.I • w) := smul_comm _ _ _
  rw [h1]
  refine (SmoothBundleForm.eval₂_smul_left β x c _ _).trans ?_
  refine (congrArg (c • ·) (SmoothBundleForm.eval₂_smul_right β x c _ _)).trans ?_
  change c * (c * _) = _
  ring

/-- The square of the norm of the differential of a holomorphic function is continuous. -/
private theorem continuousAt_norm_sq_mfderiv [Nontrivial F] [FiniteDimensional ℂ F]
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) {f : N → ℂ} {x₀ : N}
    (hf : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ f x₀) :
    ContinuousAt (fun x => sSup {a : ℝ | ∃ w : F, β.eval₂ x w (Complex.I • w : F) ≤ 1 ∧
      a = ‖cderiv f x w‖ ^ 2}) x₀ := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  let e := extChartAt 𝓘(ℂ, F) x₀
  let f' : F → ℂ := f ∘ e.symm
  -- the set where everything is regular
  have hfe : ContDiffAt ℂ ∞ f' (e x₀) := by
    have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ e.symm (e x₀) :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    exact (ContMDiffAt.comp (e x₀) (by rw [extChartAt_to_inv]; exact hf) h1).contDiffAt
  obtain ⟨U, hU, hfU⟩ := hfe.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem
    (by simpa using hU : U ∈ 𝓝 (e x₀))
    ((isOpen_extChartAt_target (I := 𝓘(ℂ, F)) x₀).mem_nhds (mem_extChartAt_target x₀)))
  have hfV : ContDiffOn ℂ 1 f' V := hfU.mono fun z hz => (hVU hz).1
  let B : F → F [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt (I := 𝓘(ℝ, F)) (F := ℝ) (k := 2) β.val x₀
  have hB : ContinuousOn B V :=
    ((β.isSmoothForm.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).continuousOn_inChartAt x₀).mono
      fun z hz => (hVU hz).2
  have hL : ContinuousOn (fderiv ℂ f') V := hfV.continuousOn_fderiv_of_isOpen hVo le_rfl
  -- the formula in the chart
  have hkey : ∀ z ∈ V, sSup {a : ℝ | ∃ w : F, β.eval₂ (e.symm z) w (Complex.I • w : F) ≤ 1 ∧
      a = ‖cderiv f (e.symm z) w‖ ^ 2} =
        sSup ((fun v => ‖fderiv ℂ f' z v‖ ^ 2 / B z ![v, Complex.I • v]) ''
          Metric.sphere (0 : F) 1) ∧ ∀ v, v ≠ 0 → 0 < B z ![v, Complex.I • v] := fun z hz => by
    have hzt : z ∈ e.target := (hVU hz).2
    let A : F → F := fun v => (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm (Set.range 𝓘(ℂ, F)) z v : F)
    have hinv : (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm (Set.range 𝓘(ℂ, F)) z).IsInvertible :=
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, F)) hzt
    have hAs : Function.Surjective A := hinv.surjective
    have hAi : ∀ v, v ≠ 0 → A v ≠ 0 := fun v hv h0 =>
      hv ((injective_iff_map_eq_zero _).1 hinv.injective v h0)
    have hAI : ∀ v, A (Complex.I • v) = Complex.I • A v := fun v =>
      map_smul (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm (Set.range 𝓘(ℂ, F)) z) Complex.I v
    have hd : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm z :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, F)) (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ, F)) x₀).mem_nhds hzt)).mdifferentiableAt (by simp)
    have hAR : ∀ v, (mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm
        (Set.range 𝓘(ℝ, F)) z v : F) = A v := fun v => by
      simp only [A]
      rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ,
        mfderivWithin_univ]
      exact hd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v
    have hBA : ∀ v, B z ![v, Complex.I • v] = β.eval₂ (e.symm z) (A v) (Complex.I • A v : F) :=
      fun v => by
        refine (RoughForm.inChartAt_apply _ _ _ _).trans (Eq.trans ?_
          (SmoothBundleForm.eval₂_apply β _ _ _).symm)
        refine congrArg _ (funext fun i => ?_)
        fin_cases i
        · exact hAR v
        · exact (hAR _).trans (hAI v)
    have hfd : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) f (e.symm z) := by
      have h1 : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) f' (e (e.symm z)) := by
        rw [e.right_inv hzt]
        exact ((hfV.contDiffAt (hVo.mem_nhds hz)).differentiableAt one_ne_zero).mdifferentiableAt
      have h2 := h1.comp (e.symm z) (mdifferentiableAt_extChartAt (I := 𝓘(ℂ, F))
        (by simpa [e] using e.map_target hzt))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ, F)) x₀).mem_nhds (e.map_target hzt)]
        with y hy
      simp only [f', Function.comp_apply]
      rw [e.left_inv hy]
    have hLA : ∀ v, fderiv ℂ f' z v = cderiv f (e.symm z) (A v) := fun v => by
      have h1 := mfderiv_comp_apply z hfd hd v
      have h2 : A v = mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm z v := by
        simp only [A]
        rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
      exact (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℂ) (f := f') (x := z)) v).symm.trans
        (h1.trans (congrArg (cderiv (F := F) f (e.symm z)) h2.symm))
    have hBp : ∀ v, v ≠ 0 → 0 < B z ![v, Complex.I • v] := fun v hv => by
      rw [hBA]
      exact kahler_pos hβ _ (hAi v hv)
    refine ⟨?_, hBp⟩
    rw [← sSup_norm_sq_eq (Q := fun v => B z ![v, Complex.I • v])]
    · congr 1
      ext a
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨v, rfl⟩ := hAs w
        exact ⟨v, by rw [hBA]; exact hw, by rw [hLA]⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨A v, by rw [← hBA]; exact hv, by rw [hLA]⟩
    · exact (B z).cont.comp (by fun_prop)
    · intro c v
      have h1 : A (c • v) = c • A v := by
        refine (hAR _).symm.trans (Eq.trans ?_ (congrArg (c • ·) (hAR v)))
        exact map_smul (mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm
          (Set.range 𝓘(ℝ, F)) z) c v
      simp only [hBA]
      rw [h1]
      exact eval₂_real_smul β _ c _
    · exact hBp
  -- the maximum over the sphere is continuous
  have hcont : Continuous fun z : V => sSup ((fun v => ‖fderiv ℂ f' z v‖ ^ 2 /
      B z ![v, Complex.I • v]) '' Metric.sphere (0 : F) 1) := by
    let g : V → Metric.sphere (0 : F) 1 → ℝ := fun z v =>
      ‖fderiv ℂ f' z (v : F)‖ ^ 2 / B z ![(v : F), Complex.I • (v : F)]
    have h1 : Continuous fun p : V × Metric.sphere (0 : F) 1 => g p.1 p.2 := by
      have h2 : Continuous fun p : V × Metric.sphere (0 : F) 1 => fderiv ℂ f' p.1 (p.2 : F) :=
        ((continuousOn_iff_continuous_domRestrict.1 hL).comp continuous_fst).clm_apply
          (continuous_subtypeVal.comp continuous_snd)
      have h3 : Continuous fun p : V × Metric.sphere (0 : F) 1 =>
          B p.1 ![(p.2 : F), Complex.I • (p.2 : F)] := by
        have h4 : Continuous fun p : V × Metric.sphere (0 : F) 1 => B p.1 :=
          (continuousOn_iff_continuous_domRestrict.1 hB).comp continuous_fst
        have h5 : Continuous fun p : V × Metric.sphere (0 : F) 1 =>
            (![(p.2 : F), Complex.I • (p.2 : F)] : Fin 2 → F) := by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact continuous_subtypeVal.comp continuous_snd
          · exact (continuous_subtypeVal.comp continuous_snd).const_smul Complex.I
        exact h4.eval h5
      refine (h2.norm.pow 2).div h3 fun p => ((hkey p.1 p.1.2).2 _ fun h0 => ?_).ne'
      have h6 : ‖(p.2 : F)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
      rw [h0, norm_zero] at h6
      exact zero_ne_one h6
    have h2 := (isCompact_univ (X := Metric.sphere (0 : F) 1)).continuous_sSup (f := g) h1
    refine h2.congr fun z => ?_
    congr 1
    ext a
    simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, g]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h⟩⟩
  have h1 : ContinuousAt (fun x => sSup ((fun v => ‖fderiv ℂ f' (e x) v‖ ^ 2 /
      B (e x) ![v, Complex.I • v]) '' Metric.sphere (0 : F) 1)) x₀ := by
    have h2 : ContinuousOn (fun z => sSup ((fun v => ‖fderiv ℂ f' z v‖ ^ 2 /
        B z ![v, Complex.I • v]) '' Metric.sphere (0 : F) 1)) V :=
      continuousOn_iff_continuous_domRestrict.2 hcont
    exact ContinuousAt.comp (f := e) (x := x₀) (h2.continuousAt (hVo.mem_nhds hxV))
      (continuousAt_extChartAt x₀)
  refine h1.congr ?_
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℂ, F)) x₀).eventually_mem (hVo.mem_nhds hxV),
    extChartAt_source_mem_nhds (I := 𝓘(ℂ, F)) x₀] with x hx hxs
  rw [← (hkey _ hx).1, e.left_inv hxs]

end Trace

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
private theorem isOpen_base_ne : IsOpen {y | 𝒳.base y ≠ OnePoint.infty} :=
  (isClosed_singleton.preimage 𝒳.base_continuous).isOpen_compl

omit [T2Space M] [CompactSpace M] in
private theorem contMDiffAt_tau {y : 𝒳.Y} (hy : 𝒳.base y ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun y => coordZero (𝒳.base y)) y :=
  𝒳.base_holomorphic.contMDiffAt (𝒳.isOpen_base_ne.mem_nhds hy)

omit [T2Space M] [CompactSpace M] in
private theorem continuousAt_baseTrace {y : 𝒳.Y} (hy : 𝒳.base y ≠ OnePoint.infty) :
    ContinuousAt 𝒳.baseTrace y := by
  have : Nontrivial (E × ℂ) := inferInstance
  have h1 := (𝒳.contMDiffAt_tau hy).continuousAt
  have h2 := continuousAt_norm_sq_mfderiv 𝒳.kahler (𝒳.contMDiffAt_tau hy)
  exact (continuousAt_const.div ((continuousAt_const.add (h1.norm.pow 2)).pow 2)
    (by positivity : (0 : ℝ) < (1 + ‖coordZero (𝒳.base y)‖ ^ 2) ^ 2).ne').mul h2

omit [T2Space M] [CompactSpace M] in
private theorem base_point_ne {l : ℂ} (hl : l ≠ 0) (x : M) : 𝒳.base (𝒳.point x l) ≠ OnePoint.infty := by
  rw [𝒳.base_point, ite_eq_right hl]
  exact OnePoint.coe_ne_infty _

omit [T2Space M] [CompactSpace M] in
private theorem coordZero_point {l : ℂ} (hl : l ≠ 0) (x : M) :
    coordZero (𝒳.base (𝒳.point x l)) = l⁻¹ := by
  rw [𝒳.base_point, ite_eq_right hl]
  rfl

omit [T2Space M] [CompactSpace M] in
private theorem baseDeriv_ne_zero {l : ℂ} (hl : l ≠ 0) (x : M) :
    ∃ w : E × ℂ, 𝒳.baseDeriv (𝒳.point x l) w ≠ 0 := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ fun l => 𝒳.point x l :=
    𝒳.point_holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 := mfderiv_comp_apply l
    ((𝒳.contMDiffAt_tau (𝒳.base_point_ne hl x)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (x := l) (by simp)) (1 : ℂ)
  have h2 : ((fun y => coordZero (𝒳.base y)) ∘ fun l => 𝒳.point x l) =ᶠ[𝓝 l] fun l => l⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hl] with l' hl'
    exact 𝒳.coordZero_point hl' x
  have h3 : (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ((fun y => coordZero (𝒳.base y)) ∘ fun l => 𝒳.point x l) l
      (1 : ℂ) : ℂ) = -(l ^ 2)⁻¹ := by
    rw [h2.mfderiv_eq]
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℂ) (f := fun l : ℂ => l⁻¹) (x := l))
      (1 : ℂ)).trans (hasDerivAt_inv hl).deriv
  refine ⟨mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) (fun l => 𝒳.point x l) l (1 : ℂ), fun h0 => ?_⟩
  have h4 : -(l ^ 2)⁻¹ = (0 : ℂ) := h3.symm.trans (h1.trans h0)
  exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hl)) h4

omit [T2Space M] [CompactSpace M] in
private theorem baseTrace_pos {l : ℂ} (hl : l ≠ 0) (x : M) : 0 < 𝒳.baseTrace (𝒳.point x l) := by
  have : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
  have : ProperSpace (E × ℂ) := FiniteDimensional.proper ℝ (E × ℂ)
  set y := 𝒳.point x l
  let Q : E × ℂ → ℝ := fun w => 𝒳.Ω.eval₂ y w (Complex.I • w : E × ℂ)
  have hQs : ∀ (c : ℝ) w, Q (c • w) = c ^ 2 * Q w := fun c w => eval₂_real_smul 𝒳.Ω y c w
  have hQp : ∀ w, w ≠ 0 → 0 < Q w := fun w hw => kahler_pos 𝒳.kahler y hw
  have hQc : Continuous Q := by
    have h : Q = fun w : E × ℂ => (𝒳.Ω.val y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) ![w, Complex.I • w] :=
      funext fun w => SmoothBundleForm.eval₂_apply 𝒳.Ω y _ _
    rw [h]
    exact ((𝒳.Ω.val y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ).cont).comp (by fun_prop)
  obtain ⟨w, hw⟩ := 𝒳.baseDeriv_ne_zero hl x
  have hw0 : w ≠ 0 := fun h => hw (by rw [h, map_zero])
  refine mul_pos (by positivity) ?_
  have hne : ∀ v ∈ Metric.sphere (0 : E × ℂ) 1, v ≠ 0 := fun v hv h => by simp [h] at hv
  have hc : ContinuousOn (fun v => ‖𝒳.baseDeriv y v‖ ^ 2 / Q v) (Metric.sphere (0 : E × ℂ) 1) :=
    (((𝒳.baseDeriv y).continuous.norm.pow 2).continuousOn).div hQc.continuousOn
      fun v hv => (hQp v (hne v hv)).ne'
  have hbdd := ((isCompact_sphere (0 : E × ℂ) 1).image_of_continuousOn hc).bddAbove
  have h1 := sSup_norm_sq_eq hQc hQs hQp (𝒳.baseDeriv y)
  refine lt_of_lt_of_eq ?_ h1.symm
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hv : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E × ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  refine lt_of_lt_of_le ?_ (le_csSup hbdd ⟨_, hv, rfl⟩)
  refine div_pos (pow_pos (norm_pos_iff.2 fun h0 => hw ?_) 2) (hQp _ (hne _ hv))
  have h2 : 𝒳.baseDeriv y (‖w‖⁻¹ • w) = ‖w‖⁻¹ • 𝒳.baseDeriv y w :=
    ((𝒳.baseDeriv y).restrictScalars ℝ).map_smul _ _
  rw [h2] at h0
  exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero hn)

omit [T2Space M] [CompactSpace M] in
/-- The logarithm of the trace is continuous along the smooth ray. -/
private theorem continuous_log_baseTrace : Continuous fun p : ℝ × M =>
    Real.log (𝒳.baseTrace (𝒳.point p.2 (Real.exp p.1 : ℂ))) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h0 : (Real.exp p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ContinuousAt.log ?_ (𝒳.baseTrace_pos h0 p.2).ne'
  exact ContinuousAt.comp (f := fun p : ℝ × M => 𝒳.point p.2 (Real.exp p.1 : ℂ)) (x := p)
    (𝒳.continuousAt_baseTrace (𝒳.base_point_ne h0 p.2)) 𝒳.contMDiff_point_exp.continuous.continuousAt

omit [T2Space M] [CompactSpace M] in
private theorem baseTrace_bounds' : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ x : M,
    0 < 𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)) ∧ 𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)) ≤ C := by
  let K : Set 𝒳.Y := 𝒳.base ⁻¹' ((fun z : ℂ => (z : OnePoint ℂ)) '' Metric.closedBall 0 1)
  have hK : IsCompact K := (((isCompact_closedBall (0 : ℂ) 1).image
    OnePoint.continuous_coe).isClosed.preimage 𝒳.base_continuous).isCompact
  have hcont : ContinuousOn 𝒳.baseTrace K := fun y hy => by
    obtain ⟨z, -, hz⟩ := hy
    exact (𝒳.continuousAt_baseTrace (by rw [← hz]; exact OnePoint.coe_ne_infty z)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs x => ?_⟩
  have h0 : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ⟨𝒳.baseTrace_pos h0 x, (le_abs_self _).trans (hC _ ⟨(Real.exp s : ℂ)⁻¹, ?_, ?_⟩)⟩
  · rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos s)]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp hs)
  · rw [𝒳.base_point, ite_eq_right h0]

end Test

/-! ### Continuity of the modified energy -/

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
private theorem slice_val (l : ℂ) (x : M) :
    ((D.form (𝒳.slice l)).val x : E [⋀^Fin 2]→L[ℝ] ℝ) =
      (𝒳.Ω.val (𝒳.point x l) : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) x) := by
  ext v
  have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  have h := 𝒳.form_slice l x (v 0) (v 1)
  refine Eq.trans ?_ (((SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans h).trans
    ((SmoothBundleForm.eval₂_apply 𝒳.Ω _ _ _).trans ?_))
  · exact congrArg _ hv
  · refine congrArg (𝒳.Ω.val (𝒳.point x l)) (funext fun i => ?_)
    fin_cases i <;> rfl

omit [T2Space M] [CompactSpace M] in
/-- The powers of the forms along the smooth ray are pullbacks of one form. -/
private theorem wedgePow_slice (l : ℂ) (k : ℕ) (x : M) :
    ((D.form (𝒳.slice l)).wedgePow k).val x =
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) (𝒳.Ω.wedgePow k).val x := by
  have h1 : ((D.form (𝒳.slice l)).wedgePow k).val x =
      ContinuousAlternatingMap.wedgePow
        ((D.form (𝒳.slice l)).val x : E [⋀^Fin 2]→L[ℝ] ℝ) k := SmoothForm.wedgePow_apply _ _ _
  have h2 : ((𝒳.Ω.wedgePow k).val (𝒳.point x l) : (E × ℂ) [⋀^Fin (2 * k)]→L[ℝ] ℝ) =
      ContinuousAlternatingMap.wedgePow
        (𝒳.Ω.val (𝒳.point x l) : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) k := SmoothForm.wedgePow_apply _ _ _
  rw [h1, slice_val, ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, ← h2]
  ext v
  exact (mpullback_apply (fun x => 𝒳.point x l) (𝒳.Ω.wedgePow k).val x v).symm

omit [T2Space M] in
/-- Integrals of continuous families along the smooth ray are continuous. -/
private theorem continuous_intDiv_slice {g : ℝ → M → ℝ}
    (hg : Continuous fun p : ℝ × M => g p.1 p.2) :
    Continuous fun s : ℝ => intDiv (D.form (𝒳.slice (Real.exp s : ℂ))) (g s) := by
  refine continuous_const.mul ?_
  refine continuous_integralTopForm_family D.kahler (Θ := fun s =>
    ((D.form (𝒳.slice (Real.exp s : ℂ))).wedgePow (finrank ℂ E)).val) (fun p => ?_) hg
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)) 0
      (fun q : ℝ × M => Bundle.TotalSpace.mk' (E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
        (E := fun y : M => TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] Bundle.Trivial M ℝ y)
        q.2 (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x (Real.exp q.1 : ℂ))
          (𝒳.Ω.wedgePow (finrank ℂ E)).val q.2)) p := by
    refine ContMDiffAt.mpullback_form_family (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (n := 1)
      (f := fun (q : ℝ × M) x => 𝒳.point x (Real.exp q.1 : ℂ)) (g := Prod.snd) (p₀ := p)
      (((𝒳.Ω.wedgePow (finrank ℂ E)).isSmoothForm.of_le (by simp)).contMDiff _) ?_
      contMDiffAt_snd (by simp)
    have h2 : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℂ) ∞
        fun q : (ℝ × M) × M => 𝒳.point q.2 (Real.exp q.1.1 : ℂ) :=
      𝒳.contMDiff_point_exp.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
    exact (h2.of_le (by simp)) _
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact congrArg (Bundle.TotalSpace.mk' (E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
    (E := fun y : M => TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] Bundle.Trivial M ℝ y)
    q.2) (𝒳.wedgePow_slice _ _ q.2)

private theorem mom_point_mem (hV : FirstVariation D) (l : ℂ) (x : M) :
    (fun i => 𝒳.mom i (𝒳.point x l)) ∈ D.polytope := by
  have h := KahlerTorus.mom_mem_polytope hV (𝒳.slicePot l) x
  have h1 : D.mom (𝒳.slice l) x = fun i => 𝒳.mom i (𝒳.point x l) :=
    funext fun i => 𝒳.mom_slice l x i
  rwa [show (𝒳.slicePot l).1 = 𝒳.slice l from rfl, h1] at h

private theorem mom_mem (hV : FirstVariation D) (y : 𝒳.Y) : (fun i => 𝒳.mom i y) ∈ D.polytope := by
  have hc : IsClosed {y | (fun i => 𝒳.mom i y) ∈ D.polytope} :=
    KahlerTorus.isCompact_polytope.isClosed.preimage
      (continuous_pi fun i => (𝒳.mom i).contMDiff.continuous)
  have h : Set.univ ⊆ {y | (fun i => 𝒳.mom i y) ∈ D.polytope} := by
    rw [← 𝒳.dense_not_central.closure_eq]
    refine closure_minimal (fun y hy => ?_) hc
    obtain ⟨x, l, rfl⟩ := 𝒳.eq_point hy
    exact 𝒳.mom_point_mem hV l x
  exact h trivial

/-- A weight of the moment map is continuous on the total space. -/
private theorem continuous_weight (hV : FirstVariation D) {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    Continuous fun y => v fun i => 𝒳.mom i y := by
  obtain ⟨O, -, hsub, hvO⟩ := hv
  exact hvO.continuousOn.comp_continuous
    (continuous_pi fun i => (𝒳.mom i).contMDiff.continuous) fun y => hsub (𝒳.mom_mem hV y)

private theorem continuous_mabuchi (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    Continuous fun s => D.mabuchi v q (P s).1 := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  let γ : D.SmoothPath (P (s₀ - 1)) (P (s₀ + 1)) :=
    { toFun := fun t => (P (s₀ - 1 + 2 * t)).1
      smooth := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
            fun p : ℝ × M => (s₀ - 1 + 2 * p.1, p.2) :=
          (contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd
        exact (𝒳.contMDiff_ray.comp h1).congr fun p => hP _ _
      mem := fun t _ => ⟨(P _).kahler, (P _).invariant⟩
      source := by simp
      target := by congr 2; ring }
  have h1 := (hV v q hv hq _ _ γ (1 / 2) ⟨by norm_num, by norm_num⟩).continuousWithinAt
  have h2 : ContinuousAt (fun t : ℝ => D.mabuchi v q (P (s₀ - 1 + 2 * t)).1) (1 / 2) :=
    h1.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have h3 : ContinuousAt (fun s : ℝ => (s - (s₀ - 1)) / 2) s₀ := by fun_prop
  have h4 : (s₀ - (s₀ - 1)) / 2 = 1 / 2 := by ring
  have h5 := ContinuousAt.comp (f := fun s : ℝ => (s - (s₀ - 1)) / 2) (x := s₀)
    (by rw [h4]; exact h2) h3
  refine h5.congr (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  congr 3
  ring

private theorem continuous_modifiedMabuchi' (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    Continuous (𝒳.modifiedMabuchi v q P) := by
  have h1 : 𝒳.modifiedMabuchi v q P = fun s => (2 * Real.pi)⁻¹ * D.mabuchi v q (P s).1 -
      intDiv (D.form (𝒳.slice (Real.exp s : ℂ))) fun x =>
        Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ))) *
          v fun i => 𝒳.mom i (𝒳.point x (Real.exp s : ℂ)) := funext fun s => by
    unfold modifiedMabuchi
    simp only [hP.mom_eq]
    rw [hP.val_eq]
  rw [h1]
  refine (continuous_const.mul (𝒳.continuous_mabuchi hV hv hq hP)).sub
    (𝒳.continuous_intDiv_slice (𝒳.continuous_log_baseTrace.mul ?_))
  exact (𝒳.continuous_weight hV hv.1).comp 𝒳.contMDiff_point_exp.continuous

end Test

/-! ### The slope of the modified energy -/

section Round

/-- The round form has area `4π`. -/
private theorem integral_round : ∫ l : ℂ, (4 : ℝ) / (1 + ‖l‖ ^ 2) ^ 2 = 4 * Real.pi := by
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => (4 : ℝ) / (1 + y ^ 2) ^ 2)
  have h2 : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 : ℝ) / (1 + y ^ 2))
      (y ^ (finrank ℝ ℂ - 1) • ((4 : ℝ) / (1 + y ^ 2) ^ 2)) y := fun y _ => by
    have h0 : (1 + y ^ 2) ≠ 0 := by positivity
    have h3 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    refine ((hasDerivAt_const y (-(2 : ℝ))).div h3 h0).congr_deriv ?_
    rw [Complex.finrank_real_complex, smul_eq_mul]
    field_simp
    ring
  have ht : Tendsto (fun y : ℝ => -(2 : ℝ) / (1 + y ^ 2)) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h4 := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y hy => by
    have : (0 : ℝ) < y := hy
    rw [smul_eq_mul]; positivity) ht
  rw [h1, h2, h4, Complex.finrank_real_complex]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

private theorem integrable_round : Integrable fun l : ℂ => (4 : ℝ) / (1 + ‖l‖ ^ 2) ^ 2 := by
  by_contra h
  have h1 := integral_round
  rw [integral_undef h] at h1
  exact absurd h1.symm (by positivity)

private theorem continuousAt_coordInfty {p : OnePoint ℂ} (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContinuousAt coordInfty p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_inv₀ fun h => hp (by rw [h])

end Round

section Laplacian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]

omit [T2Space N] in
open Bundle in
private theorem continuous_laplacian {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    {f : N → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 2 f) : Continuous (laplacian β f) := by
  let _ : Bundle.RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    ⟨hβ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h : laplacian β f = fun x => 0 - TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, F) f x :=
    funext fun x => by unfold laplacian; rw [dite_eq_left hβ]
  rw [h]
  exact continuous_const.sub (TauCeti.Manifold.continuous_laplaceBeltrami hf)

end Laplacian

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
private theorem lift_zero (y : 𝒳.Y) : 𝒳.lift 0 0 y = y := by
  have hc : Continuous fun y => 𝒳.lift 0 0 y :=
    𝒳.lift_holomorphic.continuous.comp (f := fun y => (((0 : Fin r → ℂ), (0 : ℂ)), y))
      (continuous_const.prodMk continuous_id)
  refine congrFun (Continuous.ext_on 𝒳.dense_not_central hc continuous_id fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒳.eq_point hy
  simp [𝒳.lift_point, D.T.act_zero]

omit [T2Space M] [CompactSpace M] in
private theorem field_holomorphic (i : Fin r) : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ).tangent ∞
    fun y => (⟨y, 𝒳.field i y⟩ : TangentBundle 𝓘(ℂ, E × ℂ) 𝒳.Y) := by
  refine contMDiff_flow_field (A := fun s y => 𝒳.lift (Pi.single i s) 0 y) ?_
    (fun y => by rw [Pi.single_zero]; exact 𝒳.lift_zero y) fun y => rfl
  have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞ fun s : ℂ => (Pi.single i s : Fin r → ℂ) :=
    ((ContinuousLinearMap.single ℂ (fun _ : Fin r => ℂ) i).contDiff).contMDiff
  exact 𝒳.lift_holomorphic.comp (((h1.comp contMDiff_fst).prodMk contMDiff_const).prodMk contMDiff_snd)

/-- A weight of the moment map as a smooth function on the total space. -/
private theorem contMDiff_weight (hV : FirstVariation D) {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ fun y => v fun i => 𝒳.mom i y := by
  obtain ⟨O, hO, hsub, hvO⟩ := hv
  have hm : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, Fin r → ℝ) ∞ fun y i => 𝒳.mom i y :=
    contMDiff_pi_module_iff.mpr fun i => (𝒳.mom i).contMDiff
  exact fun y => ((hvO.contDiffAt (hO.mem_nhds (hsub (𝒳.mom_mem hV y)))).contMDiffAt).comp y (hm y)

/-- The weighted scalar curvature of the total space is continuous. -/
private theorem continuous_scalV (hV : FirstVariation D) {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    Continuous (scalV 𝒳.Ω 𝒳.field (fun y i => 𝒳.mom i y) v) := by
  have hs := 𝒳.contMDiff_weight hV hv
  obtain ⟨O, hO, hsub, hvO⟩ := hv
  have hmom : Continuous fun y i => 𝒳.mom i y :=
    continuous_pi fun i => (𝒳.mom i).contMDiff.continuous
  have h2 : ∀ i j, Continuous fun y =>
      iteratedFDeriv ℝ 2 v (fun i => 𝒳.mom i y) ![Pi.single i 1, Pi.single j 1] := fun i j => by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have h3 : ContinuousAt (iteratedFDeriv ℝ 2 v) (fun i => 𝒳.mom i y) :=
      ((hvO.contDiffAt (hO.mem_nhds (hsub (𝒳.mom_mem hV y)))).iteratedFDeriv_right (m := 0) (i := 2)
        (by simp)).continuousAt
    have h4 : ContinuousAt (fun y => iteratedFDeriv ℝ 2 v fun i => 𝒳.mom i y) y :=
      ContinuousAt.comp (f := fun y i => 𝒳.mom i y) h3 hmom.continuousAt
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin r → ℝ) ℝ
      ![Pi.single i 1, Pi.single j 1]).continuous.continuousAt).comp h4
  have h5 : ∀ i j, Continuous fun y =>
      𝒳.Ω.eval₂ y (𝒳.field i y) (Complex.I • 𝒳.field j y : E × ℂ) := fun i j => by
    have h6 : (fun y => 𝒳.Ω.eval₂ y (𝒳.field i y) (Complex.I • 𝒳.field j y : E × ℂ)) =
        fun y => -mvfderiv 𝓘(ℝ, E × ℂ) (𝒳.mom i) y (Complex.I • 𝒳.field j y : E × ℂ) :=
      funext fun y => by rw [𝒳.moment i y]; ring
    rw [h6]
    exact (mdifferentiable_dc_field (𝒳.field_holomorphic j) (𝒳.mom i)).continuous.neg
  refine ((hs.continuous.mul (KahlerTorus.continuous_scal' 𝒳.kahler)).add
    (continuous_const.mul (continuous_laplacian 𝒳.kahler (hs.of_le (by simp))))).add ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h2 i j).mul (h5 i j)

open scoped Classical in
/-- A test function on the plane as a function on the total space. -/
private def pull (F : ℂ → ℝ) (y : 𝒳.Y) : ℝ := if 𝒳.Central y then 0 else F (coordInfty (𝒳.base y))

omit [T2Space M] [CompactSpace M] in
private theorem continuous_pull {F : ℂ → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Continuous (𝒳.pull F) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : 𝒳.Central y
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    set ε : ℝ := (max R 0 + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hU : IsOpen ((fun z : ℂ => (z : OnePoint ℂ)) '' Metric.ball 0 ε) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have h1 : ∀ᶠ p in 𝓝 y, 𝒳.base p ∈ (fun z : ℂ => (z : OnePoint ℂ)) '' Metric.ball 0 ε :=
      𝒳.base_continuous.continuousAt.eventually_mem (hU.mem_nhds
        (by rw [show 𝒳.base y = ((0 : ℂ) : OnePoint ℂ) from hy]
            exact ⟨0, Metric.mem_ball_self hε, rfl⟩))
    have h2 : 𝒳.pull F =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h1] with p hp
      unfold pull
      split_ifs with hpc
      · rfl
      obtain ⟨z, hz, hzp⟩ := hp
      have hz0 : z ≠ 0 := fun h =>
        hpc (hzp.symm.trans (congrArg (fun z : ℂ => (z : OnePoint ℂ)) h))
      rw [← hzp]
      change F z⁻¹ = 0
      by_contra hne
      have h3 := hR (subset_tsupport F hne)
      rw [mem_closedBall_zero_iff, norm_inv] at h3
      rw [mem_ball_zero_iff] at hz
      have h4 : max R 0 + 1 < ‖z‖⁻¹ := by
        rw [← inv_inv (max R 0 + 1)]
        exact inv_strictAnti₀ (norm_pos_iff.2 hz0) hz
      linarith [le_max_left R 0]
    exact continuousAt_const.congr h2.symm
  · have h1 : ∀ᶠ p in 𝓝 y, ¬𝒳.Central p := 𝒳.isClosed_central.isOpen_compl.mem_nhds hy
    have h2 : 𝒳.pull F =ᶠ[𝓝 y] fun p => F (coordInfty (𝒳.base p)) := by
      filter_upwards [h1] with p hp
      simp [pull, hp]
    refine ContinuousAt.congr ?_ h2.symm
    exact hF.continuousAt.comp ((continuousAt_coordInfty hy).comp 𝒳.base_continuous.continuousAt)

private theorem tendsto_modifiedMabuchi' (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P)
    (hL : ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∫ l : ℂ, 𝒳.modifiedMabuchi v q P (Real.log ‖l‖) *
          (iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]) =
        intDiv 𝒳.Ω (fun y => (open scoped Classical in
            if 𝒳.Central y then 0 else F (coordInfty (𝒳.base y))) *
          (q (fun i => 𝒳.mom i y) - scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y +
            laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y)) +
        2 * intDiv D.ω₀ (fun x => v fun i => D.m i x) * ∫ l : ℂ, F l * (4 / (1 + ‖l‖ ^ 2) ^ 2)) :
    Tendsto (fun s : ℝ => 𝒳.modifiedMabuchi v q P s / s) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * 𝒳.futaki v q)) := by
  let _ : MeasurableSpace (E × ℂ) := borel (E × ℂ)
  have : BorelSpace (E × ℂ) := ⟨rfl⟩
  have hpos : 0 < finrank ℂ (E × ℂ) := by
    rw [Module.finrank_prod]; have := D.dim_pos; omega
  let S : 𝒳.Y → ℝ := scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v
  let Q : 𝒳.Y → ℝ := fun y => q fun i => 𝒳.mom i y
  let W : SmoothFun (E × ℂ) 𝒳.Y := ⟨fun y => v fun i => 𝒳.mom i y, 𝒳.contMDiff_weight hV hv.1⟩
  let Ψ : 𝒳.Y → ℝ := fun y => Q y - S y + laplacian 𝒳.Ω W y
  have hS : Continuous S := 𝒳.continuous_scalV hV hv.1
  have hQ : Continuous Q := 𝒳.continuous_weight hV hq
  have hW : Continuous (laplacian 𝒳.Ω W) :=
    continuous_laplacian 𝒳.kahler (W.contMDiff.of_le (by simp))
  have hΨ : Continuous Ψ := (hQ.sub hS).add hW
  let V := intDiv D.ω₀ fun x => v fun i => D.m i x
  let Λ : (ℂ → ℝ) → ℝ := fun F => intDiv 𝒳.Ω (fun y => 𝒳.pull F y * Ψ y) +
    2 * V * ∫ l : ℂ, F l * (4 / (1 + ‖l‖ ^ 2) ^ 2)
  have hfut : 𝒳.futaki v q = intDiv 𝒳.Ω Ψ + 2 * V * (4 * Real.pi) := by
    have h1 : intDiv 𝒳.Ω Ψ = -intDiv 𝒳.Ω fun y => S y - Q y := by
      have h2 := KahlerTorus.intDiv_sub 𝒳.Ω (f := fun _ => 0 * (0 : ℝ)) (g := fun y => S y - Q y)
        continuous_const (hS.sub hQ)
      have h3 := KahlerTorus.intDiv_sub 𝒳.Ω (f := Ψ) (g := laplacian 𝒳.Ω W) hΨ hW
      have h4 : (intDiv 𝒳.Ω fun _ => 0 * (0 : ℝ)) = 0 := by
        rw [intDiv, intPow_smul_const, zero_mul, mul_zero]
      rw [intDiv_laplacian hpos 𝒳.kahler W, sub_zero] at h3
      rw [h4, zero_sub] at h2
      rw [h3, h2]
      refine congrArg _ (funext fun y => ?_)
      simp only [Ψ]; ring
    rw [h1, futaki]
    change -intDiv 𝒳.Ω (fun y => S y - Q y) + 8 * Real.pi * V = _
    ring
  rw [hfut]
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ.continuousOn
  refine tendsto_div_of_laplacian_aux (𝒳.continuous_modifiedMabuchi' hV hv hq hP) (Λ := Λ)
    (fun F hF hb hl => ?_) fun F h1 h2 => ?_
  · refine Tendsto.add ?_ ?_
    · refine (tendsto_intPow 𝒳.Ω (C := K)
        (fun j => (𝒳.continuous_pull (hF j).1.continuous (hF j).2).mul hΨ) hΨ (fun j y => ?_)
        𝒳.isNullSet_central fun y hy => ?_).const_mul _
      · change |𝒳.pull (F j) y * Ψ y| ≤ K
        rw [abs_mul]
        have h1 : |𝒳.pull (F j) y| ≤ 1 := by
          unfold pull
          split_ifs
          · simp
          · exact hb j _
        exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hK y trivial)
      · have h1 : Tendsto (fun j => 𝒳.pull (F j) y) atTop (𝓝 1) := by
          have h2 : ∀ j, 𝒳.pull (F j) y = F j (coordInfty (𝒳.base y)) := fun j =>
            ite_eq_right hy
          simp only [h2]
          exact hl _
        simpa using h1.mul_const (Ψ y)
    · refine Tendsto.const_mul _ ?_
      rw [← integral_round]
      refine tendsto_integral_of_dominated_convergence (fun l : ℂ => (4 : ℝ) / (1 + ‖l‖ ^ 2) ^ 2)
        (fun j => ?_) integrable_round (fun j => Eventually.of_forall fun l => ?_)
        (Eventually.of_forall fun l => ?_)
      · exact ((hF j).1.continuous.aestronglyMeasurable).mul integrable_round.aestronglyMeasurable
      · have h1 : (0 : ℝ) ≤ 4 / (1 + ‖l‖ ^ 2) ^ 2 := by positivity
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
        exact mul_le_of_le_one_left h1 (hb j l)
      · simpa using (hl l).mul_const (4 / (1 + ‖l‖ ^ 2) ^ 2)
  · exact hL F h1 h2

end Test

/-! ### The correction term -/

namespace KahlerTorus

omit [T2Space M] in
private theorem intDiv_mono {β : SmoothTwoForm 𝓘(ℝ, E) M} (hn : 0 < finrank ℂ E)
    (hβ : β.IsKahlerForm E) {f g : M → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : intDiv β f ≤ intDiv β g := by
  rcases em (∃ x, f x ≠ g x) with ⟨x, hx⟩ | hne
  · have h1 := intPow_pos hn hβ (hg.sub hf) (fun x => sub_nonneg.2 (h x)) (x₀ := x)
      (sub_pos.2 (lt_of_le_of_ne (h x) hx))
    have h2 := intDiv_sub β hg hf
    have h3 : 0 < intDiv β fun x => g x - f x := mul_pos (by positivity) h1
    linarith
  · push Not at hne
    rw [funext hne]

omit [T2Space M] [CompactSpace M] in
private theorem intDiv_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intDiv β (fun x => c * f x) = c * intDiv β f := by
  rw [intDiv, intPow_smul_const, intDiv]; ring

/-- The total volume does not depend on the potential. -/
private theorem intDiv_form_one (u : SmoothFun E M) :
    (intDiv (D.form u) fun _ => 1) = intDiv D.ω₀ fun _ => 1 := by
  have h1 : D.form u = D.ω₀.perturbedForm ((Real.pi)⁻¹ • u) := by
    rw [form, addDdc, ddc, SmoothTwoForm.perturbedForm_def, map_smul]
  have h := integralTopForm_perturbedForm_wedgePow_eq (n := finrank ℂ E) rfl D.dim_pos D.kahler
    ((Real.pi)⁻¹ • u)
  rw [finCongr_refl, Manifold.Orientation.reindex_refl, ← h1] at h
  unfold intDiv intPow
  simp only [one_smul]
  exact congrArg _ h

/-- A potential plus a constant. -/
private def addPot (u : D.Pot) (c : ℝ) : D.Pot :=
  ⟨u.1 + ContMDiffMap.const c, by
    have h := form_add_const (D := D) u.1 c
    unfold form at h
    rw [h]; exact u.kahler, fun b x => by
    change u.1 (D.T.real b x) + c = u.1 x + c
    rw [u.invariant]⟩

end KahlerTorus

namespace Test

variable (𝒳 : Test D)

/-- The smooth ray, normalized to energy zero. -/
private def normPot (P : ℝ → D.Pot) (s : ℝ) : D.Pot := KahlerTorus.addPot (P s) (-D.energy (P s).1)

private theorem isNormalizedRay_normPot {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    𝒳.IsNormalizedRay (normPot P) := fun s _ => by
  have := D.connected
  refine ⟨?_, D.energy (P s).1, fun x => ?_⟩
  · rw [KahlerTorus.energy_add_const D.dim_pos (P s) (normPot P s) (-D.energy (P s).1)
      fun x => rfl, add_neg_cancel]
  · change (P s).1 x + -D.energy (P s).1 = _
    rw [hP s x, sub_eq_add_neg]

omit [CompactSpace M] in
private theorem mabuchiNA_zero' (h𝒳 : 𝒳.IsReduced) :
    𝒳.IsDivisorForm 0 (fun i => 1 - (𝒳.mult i : ℝ)) ∧
      𝒳.mabuchiNA 0 = 𝒳.futaki (fun _ => 1) fun _ => D.scalAverage := by
  have h1 : ∀ i, 1 - (𝒳.mult i : ℝ) = 0 := fun i => by rw [h𝒳 i]; simp
  refine ⟨⟨fun _ => 0, fun y _ => ⟨0, Eventually.of_forall fun p => rfl, fun a b => ?_⟩,
    fun y _ => ⟨0, Eventually.of_forall fun p _ => ?_⟩⟩, ?_⟩
  · have h : ddc (0 : SmoothFun (E × ℂ) 𝒳.Y) = 0 := by rw [ddc, map_zero, smul_zero]
    rw [h]
  · have h : 𝒳.logDiv (fun i => 1 - (𝒳.mult i : ℝ)) y p = 0 := by
      unfold SncModel.logDiv
      simp only [h1, zero_mul, ite_self, Finset.sum_const_zero]
    rw [h]
    exact (sub_zero _).symm
  · have h2 : intMixed 𝒳.Ω 0 = 0 := by unfold intMixed; simp
    have h3 := KahlerTorus.intDiv_sub 𝒳.Ω (KahlerTorus.continuous_scal' 𝒳.kahler)
      (g := fun _ => D.scalAverage * 1) continuous_const
    rw [KahlerTorus.intDiv_const_mul] at h3
    rw [mabuchiNA, futaki, h2]
    simp only [KahlerTorus.scalV_one]
    have h4 : (fun x => scal 𝒳.Ω x - D.scalAverage * 1) = fun y => scal 𝒳.Ω y - D.scalAverage :=
      funext fun y => by rw [mul_one]
    rw [h4] at h3
    linarith

/-- The correction term for the weight `v`. -/
private def corr (v : (Fin r → ℝ) → ℝ) (P : ℝ → D.Pot) (s : ℝ) : ℝ :=
  intDiv (D.form (P s).1) fun x =>
    Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ))) * v (D.mom (P s).1 x)

private theorem isWeight_const (c : ℝ) : D.IsWeight fun _ => c :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩

/-- For the weight `1` the slope of the ordinary energy is known, so the correction has slope zero. -/
private theorem tendsto_corr_one (hS : SjostromDyrefelt D) (hM : ApostolovJubertLahdili D)
    (h𝒳 : 𝒳.IsReduced) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P)
    (hslope : Tendsto (fun s : ℝ =>
      𝒳.modifiedMabuchi (fun _ => 1) (fun _ => D.scalAverage) P s / s) atTop
        (𝓝 ((2 * Real.pi)⁻¹ * 𝒳.futaki (fun _ => 1) fun _ => D.scalAverage))) :
    Tendsto (fun s : ℝ => 𝒳.corr (fun _ => 1) P s / s) atTop (𝓝 0) := by
  have := D.connected
  obtain ⟨h1, h2⟩ := 𝒳.mabuchiNA_zero' h𝒳
  have h3 := (hS 𝒳 0 h1).2 _ (𝒳.isNormalizedRay_normPot hP)
  rw [h2] at h3
  have h4 : ∀ s, D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (normPot P s).1 =
      D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (P s).1 := fun s =>
    hM.add_const _ _ (KahlerTorus.isPosWeight_one' D) (isWeight_const _)
      (KahlerTorus.balanced_one D.dim_pos) (P s) (normPot P s) (-D.energy (P s).1) fun x => rfl
  simp only [h4] at h3
  have h5 := (h3.const_mul (2 * Real.pi)⁻¹).sub hslope
  rw [sub_self] at h5
  refine h5.congr fun s => ?_
  rw [modifiedMabuchi, corr]
  ring

private theorem tendsto_correction' (hV : FirstVariation D) {P : ℝ → D.Pot}
    (h1 : Tendsto (fun s : ℝ => 𝒳.corr (fun _ => 1) P s / s) atTop (𝓝 0))
    {v : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) :
    Tendsto (fun s : ℝ => 𝒳.corr v P s / s) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := 𝒳.baseTrace_bounds'
  obtain ⟨⟨O, hO, hsub, hvO⟩, hvp⟩ := hv
  have hvc : ContinuousOn v D.polytope := hvO.continuousOn.mono hsub
  obtain ⟨K₀, hK₀⟩ := KahlerTorus.isCompact_polytope.exists_bound_of_continuousOn hvc
  let K : ℝ := max K₀ 0
  let C' : ℝ := max (Real.log C) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hC0 : 0 ≤ C' := le_max_right _ _
  let V := intDiv D.ω₀ fun _ => 1
  have hbounds : ∀ s : ℝ, 0 ≤ s → K * 𝒳.corr (fun _ => 1) P s - K * C' * V ≤ 𝒳.corr v P s ∧
      𝒳.corr v P s ≤ C' * K * V := fun s hs => by
    let g : M → ℝ := fun x => Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)))
    let w : M → ℝ := fun x => v (D.mom (P s).1 x)
    have hg : Continuous g := 𝒳.continuous_log_baseTrace.comp
      (f := fun x : M => (s, x)) (Continuous.prodMk_right s)
    have hmem : ∀ x, D.mom (P s).1 x ∈ D.polytope := KahlerTorus.mom_mem_polytope hV (P s)
    have hw : Continuous w := hvc.comp_continuous (KahlerTorus.continuous_mom (P s).1) hmem
    have hw0 : ∀ x, 0 ≤ w x := fun x => (hvp _ (hmem x)).le
    have hwK : ∀ x, w x ≤ K := fun x =>
      ((le_abs_self _).trans (hK₀ _ (hmem x))).trans (le_max_left _ _)
    have hgC : ∀ x, g x ≤ C' := fun x =>
      (Real.log_le_log (hC s hs x).1 (hC s hs x).2).trans (le_max_left _ _)
    have hk := (P s).kahler
    have hone : (intDiv (D.form (P s).1) fun _ => 1) = V := KahlerTorus.intDiv_form_one _
    have hcorr1 : 𝒳.corr (fun _ => 1) P s = intDiv (D.form (P s).1) g := by
      unfold corr
      simp only [mul_one]
      rfl
    constructor
    · have h2 := KahlerTorus.intDiv_sub (D.form (P s).1) (f := fun x => K * g x)
        (g := fun _ => K * C' * 1) (continuous_const.mul hg) continuous_const
      rw [KahlerTorus.intDiv_const_mul, KahlerTorus.intDiv_const_mul, hone, ← hcorr1] at h2
      rw [h2]
      refine KahlerTorus.intDiv_mono D.dim_pos hk ((continuous_const.mul hg).sub continuous_const)
        (hg.mul hw) fun x => ?_
      change K * g x - K * C' * 1 ≤ g x * w x
      have h3 : (C' - g x) * w x ≤ (C' - g x) * K :=
        mul_le_mul_of_nonneg_left (hwK x) (sub_nonneg.2 (hgC x))
      have h4 : 0 ≤ C' * w x := mul_nonneg hC0 (hw0 x)
      nlinarith
    · rw [← hone, ← KahlerTorus.intDiv_const_mul]
      refine KahlerTorus.intDiv_mono D.dim_pos hk (hg.mul hw) continuous_const fun x => ?_
      change g x * w x ≤ C' * K * 1
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_right (hgC x) (hw0 x)).trans (mul_le_mul_of_nonneg_left (hwK x) hC0)
  have hlow : Tendsto (fun s : ℝ => K * (𝒳.corr (fun _ => 1) P s / s) - K * C' * V / s) atTop
      (𝓝 0) := by
    simpa using (h1.const_mul K).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hup : Tendsto (fun s : ℝ => C' * K * V / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (hbounds s hs.le).1 hs.le
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_le_div_of_nonneg_right (hbounds s hs.le).2 hs.le

end Test

/-! ### Closed forms in the class of a vertical divisor -/

section Pluriharmonic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- A function that is smooth near a point agrees there with a smooth function on the manifold. -/
private theorem exists_smoothFun_eq [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N] {f : N → ℝ}
    {x : N} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f y) :
    ∃ G : SmoothFun F N, f =ᶠ[𝓝 x] G := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  obtain ⟨t, ht, htc, htf⟩ := exists_mem_nhds_isClosed_subset hf
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, F)
    (isClosed_singleton (x := x)) (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 ht))
  refine ⟨⟨fun y => χ y * f y, fun y => ?_⟩, ?_⟩
  · by_cases hy : y ∈ t
    · exact (χ.contMDiff y).mul (htf hy)
    · have h1 : (fun y => χ y * f y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [htc.isOpen_compl.mem_nhds hy] with z hz
        rw [hχ0 z hz, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h1
  · rw [nhdsSet_singleton] at hχ1
    filter_upwards [hχ1] with y hy
    change f y = χ y * f y
    rw [hy, one_mul]

/-- Near `x` the function is smooth, and `dd^c` of it is zero at `x`. -/
private def IsPluriharmonicAt (f : N → ℝ) (x : N) : Prop :=
  ∃ L : SmoothFun F N, f =ᶠ[𝓝 x] L ∧ ∀ a b : F, (ddc L).eval₂ x a b = 0

private theorem ddc_add_eval (u w : SmoothFun F N) (x : N) (a b : F) :
    (ddc (u + w)).eval₂ x a b = (ddc u).eval₂ x a b + (ddc w).eval₂ x a b := by
  have h : ddc (u + w) = ddc u + ddc w := by simp only [ddc, map_add, smul_add]
  rw [h]
  exact SmoothBundleForm.eval₂_add _ _ x a b

private theorem ddc_smul_eval (c : ℝ) (u : SmoothFun F N) (x : N) (a b : F) :
    (ddc (c • u)).eval₂ x a b = c * (ddc u).eval₂ x a b := by
  have h : ddc (c • u) = c • ddc u := by simp only [ddc, map_smul]; rw [smul_comm]
  rw [h]
  exact SmoothForm.eval₂_smul c (ddc u) x a b

private theorem ddc_zero_eval (x : N) (a b : F) : (ddc (0 : SmoothFun F N)).eval₂ x a b = 0 := by
  have h := ddc_smul_eval 0 (0 : SmoothFun F N) x a b
  rwa [zero_smul, zero_mul] at h

private theorem IsPluriharmonicAt.sum {ι : Type*} (s : Finset ι) {f : ι → N → ℝ} {x : N}
    (h : ∀ i, IsPluriharmonicAt (F := F) (f i) x) (d : ι → ℝ) :
    IsPluriharmonicAt (F := F) (fun y => ∑ i ∈ s, d i * f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, Eventually.of_forall fun y => by simp, fun a b => ddc_zero_eval x a b⟩
  | insert i s hi ih =>
    obtain ⟨L, hL, hL0⟩ := ih
    obtain ⟨K, hK, hK0⟩ := h i
    refine ⟨d i • K + L, ?_, fun a b => ?_⟩
    · filter_upwards [hL, hK] with y h1 h2
      rw [Finset.sum_insert hi, h1, h2]
      rfl
    · rw [ddc_add_eval, ddc_smul_eval, hK0, hL0, mul_zero, add_zero]

/-- The real part of a holomorphic function is pluriharmonic. -/
private theorem isPluriharmonicAt_re [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N] {W : N → ℂ}
    {x : N} (hW : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ W y) :
    IsPluriharmonicAt (F := F) (fun y => (W y).re) x := by
  have hWR : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ W y := by
    filter_upwards [hW] with y hy
    simpa only [modelWithCornersSelf_restrictScalars] using hy.restrictScalars ℝ
  obtain ⟨L, hL⟩ := exists_smoothFun_eq (f := fun y => (W y).re) (x := x) (by
    filter_upwards [hWR] with y hy
    exact (Complex.reCLM.contDiff.contMDiff.contMDiffAt).comp y hy)
  obtain ⟨K, hK⟩ := exists_smoothFun_eq (f := fun y => (W y).im) (x := x) (by
    filter_upwards [hWR] with y hy
    exact (Complex.imCLM.contDiff.contMDiff.contMDiffAt).comp y hy)
  refine ⟨L, hL, fun a b => ?_⟩
  -- near `x` the form `-dL ∘ J / 2` is `dK / 2`
  let β : SmoothForm 𝓘(ℝ, F) N ℝ 1 := mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction ((2⁻¹ : ℝ) • K))
  have h1 : ∀ᶠ y in 𝓝 x, (realHalfDC F L).val y = β.val y := by
    filter_upwards [hL.eventuallyEq_nhds, hK.eventuallyEq_nhds, hW, hWR] with y hLy hKy hWy hWRy
    ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) W y := hWRy.mdifferentiableAt (by simp)
    let dW : F → ℂ := fun w => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) W y w
    let v₀ : F := v 0
    have hre : ∀ w : F, (mvfderiv 𝓘(ℝ, F) L y w : ℝ) = (dW w).re := fun w => by
      have h2 := Complex.reCLM.mvfderiv_comp_apply hd w
      refine Eq.trans ?_ h2
      exact DFunLike.congr_fun (hLy.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℝ))).symm w
    have him : ∀ w : F, (mvfderiv 𝓘(ℝ, F) K y w : ℝ) = (dW w).im := fun w => by
      have h2 := Complex.imCLM.mvfderiv_comp_apply hd w
      refine Eq.trans ?_ h2
      exact DFunLike.congr_fun (hKy.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℝ))).symm w
    have hI : dW (Complex.I • v₀) = Complex.I * dW v₀ :=
      MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ (hWy.mdifferentiableAt (by simp)) _ _
    have hβ : β.val y ![v 0] = 2⁻¹ * (mvfderiv 𝓘(ℝ, F) K y v₀ : ℝ) := by
      refine (mextDerivₗ_zero_apply _ y (v 0)).trans ?_
      have h5 : (fun z => (SmoothForm.ofFunction ((2⁻¹ : ℝ) • K)).val z 0) =
          (2⁻¹ : ℝ) • (K : N → ℝ) := SmoothForm.ofFunction_apply_zero _
      rw [h5, _root_.mvfderiv_const_smul]
      rfl
    have hJ : (SmoothAlmostComplexStructure.ofComplexManifold F N y (v 0) : F) = Complex.I • v₀ :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) y (v 0)
    rw [hv, realHalfDC_apply]
    refine Eq.trans ?_ hβ.symm
    refine (congrArg (fun w : F => -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, F) L y w) hJ).trans ?_
    refine (congrArg (-(2⁻¹ : ℝ) * ·) (hre _)).trans
      (Eq.trans ?_ (congrArg ((2⁻¹ : ℝ) * ·) (him v₀)).symm)
    simp only [hI]
    simp
  have h3 : (realIDelDelBar F L).val x = 0 := by
    rw [coe_realIDelDelBar, mextDeriv_congr_of_eventuallyEq h1]
    have h4 := (SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_mextDerivₗ (I := 𝓘(ℝ, F))
      (SmoothForm.ofFunction ((2⁻¹ : ℝ) • K)))
    exact congrFun h4 x
  rw [ddc_eval]
  refine mul_eq_zero_of_right _ ((SmoothBundleForm.eval₂_apply _ _ _ _).trans ?_)
  rw [h3]
  rfl

/-- The logarithm of the absolute value of a holomorphic function without zeros is pluriharmonic. -/
private theorem isPluriharmonicAt_log_norm [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N]
    {u : N → ℂ} {x : N} (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ u y) (h0 : u x ≠ 0) :
    IsPluriharmonicAt (F := F) (fun y => Real.log ‖u y‖) x := by
  let W : N → ℂ := fun y => Complex.log (u y * (u x)⁻¹) + (Real.log ‖u x‖ : ℂ)
  have hc : ContinuousAt u x := hu.self_of_nhds.continuousAt
  have hslit : ∀ᶠ y in 𝓝 x, u y * (u x)⁻¹ ∈ Complex.slitPlane := by
    refine (hc.mul_const (u x)⁻¹).eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [mul_inv_cancel₀ h0]
    exact Complex.one_mem_slitPlane
  have hne : ∀ᶠ y in 𝓝 x, u y ≠ 0 := hc.eventually_ne h0
  have hW : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ W y := by
    filter_upwards [hu, hslit] with y h1 h2
    have h3 : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.log (z * (u x)⁻¹) + (Real.log ‖u x‖ : ℂ)) (u y) :=
      (ContDiffAt.comp (u y) (Complex.contDiffAt_log h2)
        (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
    exact h3.contMDiffAt.comp y h1
  obtain ⟨L, hL, hL0⟩ := isPluriharmonicAt_re hW
  refine ⟨L, ?_, hL0⟩
  filter_upwards [hL, hne] with y h1 h2
  rw [← h1]
  simp only [W, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_mul, norm_inv]
  rw [Real.log_mul (norm_ne_zero_iff.2 h2) (inv_ne_zero (norm_ne_zero_iff.2 h0)), Real.log_inv]
  ring

end Pluriharmonic

namespace SncModel

variable (𝒴 : SncModel E M)

omit [T2Space M] [CompactSpace M] in
private theorem logDiv_eq (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := by
  unfold logDiv
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

omit [T2Space M] [CompactSpace M] in
private theorem eventually_holomorphic (a : 𝒴.Y) (i : 𝒴.ι) {y : 𝒴.Y} (hy : y ∈ (𝒴.chart a).source) :
    ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn a i) p := by
  filter_upwards [(𝒴.chart a).open_source.mem_nhds hy] with p hp using 𝒴.localEqn_contMDiffAt a i hp

omit [T2Space M] [CompactSpace M] in
/-- A holomorphic function that vanishes on a component is divisible by each local equation of it. -/
private theorem exists_quotient {a y : 𝒴.Y} (ha : 𝒴.Central a) (hya : y ∈ (𝒴.chart a).source) {i : 𝒴.ι}
    (hy : y ∈ 𝒴.comp i) {f : 𝒴.Y → ℂ} (hf : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ f p)
    (h0 : ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p = 0) :
    ∃ g : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ g p) ∧
      ∀ᶠ p in 𝓝 y, f p = g p * 𝒴.localEqn a i p := by
  obtain ⟨hai, hy0⟩ := (𝒴.mem_comp_iff a ha i y hya).1 hy
  let e := 𝒴.chart a
  let l : E × ℂ →L[ℂ] ℂ := 𝒴.eqn a i
  have hl : ∀ p, 𝒴.localEqn a i p = l (e p - e y) := fun p => by
    have h1 : l (e p - e a) = l (e p - e y) + l (e y - e a) := by
      rw [← map_add]; congr 1; abel
    have h2 : 𝒴.localEqn a i p = l (e p - e a) := by simp [localEqn, hai, l, e]
    rw [h2, h1, show l (e y - e a) = 0 from hy0, add_zero]
  obtain ⟨w, hw⟩ := 𝒴.exists_dir ha fun _ => 1
  -- the function in the chart centred at `y`
  let κ : E × ℂ → 𝒴.Y := fun v => e.symm (e y + v)
  have hyt : e y ∈ e.target := e.map_source hya
  have hκt : ∀ᶠ v in 𝓝 (0 : E × ℂ), e y + v ∈ e.target := by
    have h : ContinuousAt (fun v : E × ℂ => e y + v) 0 := by fun_prop
    exact h.eventually_mem (by simpa using e.open_target.mem_nhds hyt)
  have hκs : ∀ v, e y + v ∈ e.target → ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ κ v := fun v hv =>
    ContMDiffAt.comp v (contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem a).1 hv)
      (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  have hκ0 : κ 0 = y := by simp only [κ, add_zero]; exact e.left_inv hya
  have hκc : Tendsto κ (𝓝 0) (𝓝 y) := by
    have h := (hκs 0 (by simpa using hyt)).continuousAt.tendsto
    rwa [hκ0] at h
  have hP : ∀ᶠ v in 𝓝 (0 : E × ℂ), DifferentiableAt ℂ (f ∘ κ) v := by
    filter_upwards [hκt, hκc.eventually hf] with v h1 h2
    exact (h2.comp v (hκs v h1)).contDiffAt.differentiableAt (by simp)
  have hPa : AnalyticAt ℂ (f ∘ κ) 0 := DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {v | DifferentiableAt ℂ (f ∘ κ) v}) (fun v hv => hv.differentiableWithinAt) hP
  have hzero : ∀ᶠ v in 𝓝 (0 : E × ℂ), l v = 0 → (f ∘ κ) v = 0 := by
    filter_upwards [hκt, hκc.eventually h0] with v h1 h2 h3
    refine h2 ?_
    have h4 : κ v ∈ e.source := e.map_target h1
    rw [← 𝒴.localEqn_eq_zero_iff ha i h4, hl]
    have h5 : e (κ v) = e y + v := e.right_inv h1
    rw [h5, add_sub_cancel_left, h3]
  obtain ⟨g, hg, hfac⟩ := exists_division (hw i hai) (map_zero l) hPa hzero
  have hes : ∀ p ∈ e.source, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun p => e p - e y) p :=
    fun p hp => ContMDiffAt.comp p (g := fun v : E × ℂ => v - e y)
      (contDiff_id.sub contDiff_const).contDiffAt.contMDiffAt
      (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem a).1 hp)
  have hec : Tendsto (fun p => e p - e y) (𝓝 y) (𝓝 0) := by
    have h := (hes y hya).continuousAt.tendsto
    rwa [sub_self] at h
  have hsrc := e.open_source.mem_nhds hya
  refine ⟨fun p => g (e p - e y), ?_, ?_⟩
  · filter_upwards [hsrc, hec.eventually hg.eventually_analyticAt] with p h1 h2
    exact ContMDiffAt.comp p h2.contDiffAt.contMDiffAt (hes p h1)
  · filter_upwards [hsrc, hec.eventually hfac] with p h1 h2
    have h3 : (f ∘ κ) (e p - e y) = f p := by
      simp only [κ, Function.comp_apply, add_sub_cancel]
      rw [e.left_inv h1]
    rw [← h3, h2, hl]

omit [T2Space M] [CompactSpace M] in
/-- Two local equations of a component differ by a holomorphic function without zeros. -/
private theorem exists_unit {a y : 𝒴.Y} (ha : 𝒴.Central a) (hy : 𝒴.Central y)
    (hya : y ∈ (𝒴.chart a).source) (i : 𝒴.ι) :
    ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
      ∀ᶠ p in 𝓝 y, 𝒴.localEqn a i p = u p * 𝒴.localEqn y i p := by
  have hyy := (𝒴.chart_mem y).2
  by_cases hyi : y ∈ 𝒴.comp i
  swap
  · refine ⟨𝒴.localEqn a i, 𝒴.eventually_holomorphic a i hya, fun h =>
      hyi ((𝒴.localEqn_eq_zero_iff ha i hya).1 h), Eventually.of_forall fun p => ?_⟩
    have h1 : 𝒴.localEqn y i p = 1 := by simp [localEqn, hyi]
    rw [h1, mul_one]
  have hz : ∀ {b : 𝒴.Y}, 𝒴.Central b → y ∈ (𝒴.chart b).source →
      ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → 𝒴.localEqn b i p = 0 := fun {b} hb hyb => by
    filter_upwards [(𝒴.chart b).open_source.mem_nhds hyb] with p hp hpi
    exact (𝒴.localEqn_eq_zero_iff hb i hp).2 hpi
  obtain ⟨u, hu, huf⟩ := 𝒴.exists_quotient hy hyy hyi (𝒴.eventually_holomorphic a i hya) (hz ha hya)
  obtain ⟨w, hw, hwf⟩ := 𝒴.exists_quotient ha hya hyi (𝒴.eventually_holomorphic y i hyy) (hz hy hyy)
  refine ⟨u, hu, fun h0 => ?_, huf⟩
  -- off the component the product of the two quotients is one
  have h1 : ∀ᶠ p in 𝓝[{p | ¬𝒴.Central p}] y, w p * u p = 1 := by
    filter_upwards [nhdsWithin_le_nhds huf, nhdsWithin_le_nhds hwf, self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((𝒴.chart y).open_source.mem_nhds hyy)] with p h2 h3 h4 h5
    have h6 : 𝒴.localEqn y i p ≠ 0 := fun h => h4 (𝒴.comp_subset i p
      ((𝒴.localEqn_eq_zero_iff hy i h5).1 h))
    rw [h2, ← mul_assoc] at h3
    exact mul_right_cancel₀ h6 (by rw [one_mul]; exact h3.symm)
  have : (𝓝[{p | ¬𝒴.Central p}] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (𝒴.dense_not_central y)
  have h2 : Tendsto (fun p => w p * u p) (𝓝[{p | ¬𝒴.Central p}] y) (𝓝 (w y * u y)) :=
    ((hw.self_of_nhds.continuousAt.mul hu.self_of_nhds.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (h1.mono fun p hp => hp.symm))
  rw [h0, mul_zero] at h3
  exact zero_ne_one h3

omit [T2Space M] [CompactSpace M] in
private theorem logDiv_change (d : 𝒴.ι → ℝ) {a y : 𝒴.Y} (ha : 𝒴.Central a) (hy : 𝒴.Central y)
    (hya : y ∈ (𝒴.chart a).source) :
    ∃ h : 𝒴.Y → ℝ, IsPluriharmonicAt (F := E × ℂ) h y ∧
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → 𝒴.logDiv d a p = h p + 𝒴.logDiv d y p := by
  choose u hu hu0 huf using 𝒴.exists_unit ha hy hya
  refine ⟨fun p => ∑ i, d i * Real.log ‖u i p‖, IsPluriharmonicAt.sum _
    (fun i => isPluriharmonicAt_log_norm (hu i) (hu0 i)) d, ?_⟩
  have hne : ∀ᶠ p in 𝓝 y, ∀ i, u i p ≠ 0 :=
    eventually_all.2 fun i => (hu i).self_of_nhds.continuousAt.eventually_ne (hu0 i)
  filter_upwards [eventually_all.2 huf, hne,
    (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2] with p h1 h2 h3 h4
  rw [logDiv_eq, logDiv_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 : 𝒴.localEqn y i p ≠ 0 := fun h => h4 (𝒴.comp_subset i p
    ((𝒴.localEqn_eq_zero_iff hy i h3).1 h))
  rw [h1 i, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h2 i)) (norm_ne_zero_iff.2 h5), mul_add]

omit [T2Space M] [CompactSpace M] in
private theorem logDiv_pluriharmonic (d : 𝒴.ι → ℝ) {a y : 𝒴.Y} (ha : 𝒴.Central a)
    (hy : ¬𝒴.Central y) (hya : y ∈ (𝒴.chart a).source) :
    IsPluriharmonicAt (F := E × ℂ) (𝒴.logDiv d a) y := by
  have h1 : 𝒴.logDiv d a = fun p => ∑ i, d i * Real.log ‖𝒴.localEqn a i p‖ :=
    funext fun p => 𝒴.logDiv_eq d a p
  rw [h1]
  exact IsPluriharmonicAt.sum _ (fun i => isPluriharmonicAt_log_norm
    (𝒴.eventually_holomorphic a i hya) fun h => hy (𝒴.comp_subset i y
      ((𝒴.localEqn_eq_zero_iff ha i hya).1 h))) d

omit [T2Space M] [CompactSpace M] in
/-- Continuous functions that agree off the central fibre near a point agree near the point. -/
private theorem eventuallyEq_of_not_central {f g : 𝒴.Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    {y : 𝒴.Y} (h : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → f p = g p) : f =ᶠ[𝓝 y] g := by
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.1 h
  filter_upwards [hUo.mem_nhds hyU] with p hp
  have h1 : p ∈ closure (U ∩ {p | ¬𝒴.Central p}) :=
    𝒴.dense_not_central.open_subset_closure_inter hUo hp
  exact (closure_minimal (fun q (hq : q ∈ U ∩ {p | ¬𝒴.Central p}) => hU hq.1 hq.2) (isClosed_eq hf hg)) h1

omit [T2Space M] [CompactSpace M] in
/-- A function with the logarithmic singularity of the divisor. -/
private theorem exists_log_potential (d : 𝒴.ι → ℝ) : ∃ g : 𝒴.Y → ℝ,
    (∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G) ∧
    ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p := by
  classical
  have : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
  obtain ⟨t, ht, htK⟩ := 𝒴.isClosed_central.isCompact.elim_nhds_subcover
    (fun y => (𝒴.chart y).source) fun y _ => (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2
  let U : Option t → Set 𝒴.Y := fun o => o.elim {y | ¬𝒴.Central y} fun a => (𝒴.chart a).source
  have hUo : ∀ o, IsOpen (U o) := fun o => by
    cases o with
    | none => exact 𝒴.isClosed_central.isOpen_compl
    | some a => exact (𝒴.chart a).open_source
  have hUc : Set.univ ⊆ ⋃ o, U o := fun y _ => by
    by_cases hy : 𝒴.Central y
    · obtain ⟨a, hat, hya⟩ := Set.mem_iUnion₂.1 (htK hy)
      exact Set.mem_iUnion.2 ⟨some ⟨a, hat⟩, hya⟩
    · exact Set.mem_iUnion.2 ⟨none, hy⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E × ℂ) isClosed_univ U hUo hUc
  have hχ0 : ∀ o y, y ∉ U o → (χ o : 𝒴.Y → ℝ) =ᶠ[𝓝 y] fun _ => 0 := fun o y hy =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχ o h)
  have hsum : ∀ y, 𝒴.Central y → ∀ᶠ p in 𝓝 y, ∑ a : t, χ (some a) p = 1 := fun y hy => by
    filter_upwards [hχ0 none y fun h => h hy] with p hp
    have h1 := χ.sum_eq_one (Set.mem_univ p)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option, hp, zero_add] at h1
    exact h1
  let g : 𝒴.Y → ℝ := fun p => -∑ a : t, χ (some a) p * 𝒴.logDiv d a p
  refine ⟨g, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : ∀ a : t, ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
        (fun p => χ (some a) p * 𝒴.logDiv d a p) =ᶠ[𝓝 y] G := fun a => by
      by_cases hya : y ∈ (𝒴.chart a).source
      · obtain ⟨L, hL, -⟩ := 𝒴.logDiv_pluriharmonic d (ht a a.2) hy hya
        refine ⟨χ (some a) * L, ?_⟩
        filter_upwards [hL] with p hp
        rw [hp]; rfl
      · refine ⟨0, ?_⟩
        filter_upwards [hχ0 (some a) y hya] with p hp
        rw [hp, zero_mul]; rfl
    choose G hG using h1
    refine ⟨-∑ a, G a, ?_⟩
    filter_upwards [eventually_all.2 hG] with p hp
    simp only [g, hp]
    simp
  · have h1 : ∀ a : t, ∃ G : SmoothFun (E × ℂ) 𝒴.Y, ∀ᶠ p in 𝓝 y, ¬𝒴.Central p →
        χ (some a) p * 𝒴.logDiv d a p = G p + χ (some a) p * 𝒴.logDiv d y p := fun a => by
      by_cases hya : y ∈ (𝒴.chart a).source
      · obtain ⟨h, ⟨L, hL, -⟩, hh⟩ := 𝒴.logDiv_change d (ht a a.2) hy hya
        refine ⟨χ (some a) * L, ?_⟩
        filter_upwards [hL, hh] with p h2 h3 h4
        rw [h3 h4, h2, mul_add]; rfl
      · refine ⟨0, ?_⟩
        filter_upwards [hχ0 (some a) y hya] with p hp _
        rw [hp, zero_mul, zero_mul, add_zero]; rfl
    choose G hG using h1
    refine ⟨-∑ a, G a, ?_⟩
    filter_upwards [eventually_all.2 hG, hsum y hy] with p h2 h3 h4
    have h5 : ∑ a : t, χ (some a) p * 𝒴.logDiv d a p =
        ∑ a : t, G a p + (∑ a : t, χ (some a) p) * 𝒴.logDiv d y p := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => h2 a h4
    simp only [g, h5, h3]
    simp
    ring

omit [T2Space M] [CompactSpace M] in
private theorem exists_isDivisorForm' (d : 𝒴.ι → ℝ) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y, 𝒴.IsDivisorForm θ d := by
  obtain ⟨g, hg1, hg2⟩ := 𝒴.exists_log_potential d
  have hG : ∀ y, ∃ G : SmoothFun (E × ℂ) 𝒴.Y, (¬𝒴.Central y → g =ᶠ[𝓝 y] G) ∧
      (𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p) := fun y => by
    by_cases hy : 𝒴.Central y
    · obtain ⟨G, hG⟩ := hg2 y hy
      exact ⟨G, fun h => absurd hy h, fun _ => hG⟩
    · obtain ⟨G, hG⟩ := hg1 y hy
      exact ⟨G, fun _ => hG, fun h => absurd h hy⟩
  choose G hGn hGc using hG
  have hopen : ∀ {y}, ¬𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p := fun {y} hy =>
    𝒴.isClosed_central.isOpen_compl.mem_nhds hy
  -- the local forms agree
  have key : ∀ y₀, ∀ᶠ p in 𝓝 y₀, ∀ a b : E × ℂ,
      (ddc (G p)).eval₂ p a b = (ddc (G y₀)).eval₂ p a b := fun y₀ => by
    have hsub : ∀ {p : 𝒴.Y} {L : SmoothFun (E × ℂ) 𝒴.Y},
        (∀ a b : E × ℂ, (ddc L).eval₂ p a b = 0) → (G p : 𝒴.Y → ℝ) =ᶠ[𝓝 p] (G y₀ + (-1 : ℝ) • L :
          SmoothFun (E × ℂ) 𝒴.Y) → ∀ a b : E × ℂ, (ddc (G p)).eval₂ p a b =
            (ddc (G y₀)).eval₂ p a b := fun {p L} hL0 h a b => by
      rw [ddc_congr h, ddc_add_eval, ddc_smul_eval, hL0, mul_zero, add_zero]
    by_cases hy : 𝒴.Central y₀
    · filter_upwards [(hGc y₀ hy).eventually_nhds,
        (𝒴.chart y₀).open_source.mem_nhds (𝒴.chart_mem y₀).2] with p h1 h2
      by_cases hp : 𝒴.Central p
      · obtain ⟨h, ⟨L, hL, hL0⟩, hh⟩ := 𝒴.logDiv_change d hy hp h2
        refine hsub hL0 (𝒴.eventuallyEq_of_not_central (G p).contMDiff.continuous
          (G y₀ + (-1 : ℝ) • L).contMDiff.continuous ?_)
        filter_upwards [h1, hGc p hp, hL, hh] with q h3 h4 h5 h6 h7
        have h8 := h4 h7
        rw [h3 h7, h6 h7, h5] at h8
        change G p q = G y₀ q + (-1 : ℝ) * L q
        linarith
      · obtain ⟨L, hL, hL0⟩ := 𝒴.logDiv_pluriharmonic d hy hp h2
        refine hsub hL0 ?_
        filter_upwards [h1, hGn p hp, hL, hopen hp] with q h3 h4 h5 h6
        have h8 := h3 h6
        rw [h4, h5] at h8
        change G p q = G y₀ q + (-1 : ℝ) * L q
        linarith
    · filter_upwards [(hGn y₀ hy).eventuallyEq_nhds, hopen hy] with p h1 h2 a b
      exact ddc_congr ((hGn p h2).symm.trans h1) a b
  let Θ : RoughForm 𝓘(ℝ, E × ℂ) 𝒴.Y ℝ 2 := fun y => (ddc (G y)).val y
  have hΘ : ∀ y₀, ∀ᶠ p in 𝓝 y₀, Θ p = (ddc (G y₀)).val p := fun y₀ => by
    filter_upwards [key y₀] with p hp
    exact SmoothBundleForm.apply_eq_of_eval₂_eq hp
  have hsm : IsSmoothForm 𝓘(ℝ, E × ℂ) ∞ Θ := by
    rw [isSmoothForm_def]
    intro y₀
    refine ((ddc (G y₀)).isSmoothForm.contMDiff y₀).congr_of_eventuallyEq ?_
    filter_upwards [hΘ y₀] with p hp
    rw [hp]
  refine ⟨⟨Θ, hsm.mem_smoothBundleForms⟩, g, fun y hy => ⟨G y, hGn y hy, fun a b => ?_⟩,
    fun y hy => ⟨G y, hGc y hy⟩⟩
  exact (SmoothBundleForm.eval₂_apply _ _ _ _).trans
    (SmoothBundleForm.eval₂_apply (ddc (G y)) y a b).symm

end SncModel

namespace Test

variable (𝒳 : Test D)

/-- The smooth ray consists of invariant Kähler potentials. -/
theorem exists_isSmoothRay : ∃ P : ℝ → D.Pot, 𝒳.IsSmoothRay P := by
  exact ⟨fun s => 𝒳.slicePot (Real.exp s : ℂ), fun _ _ => rfl⟩

/-- The smooth ray can be normalized to energy zero. -/
theorem exists_isNormalizedRay : ∃ P : ℝ → D.Pot, 𝒳.IsNormalizedRay P := by
  obtain ⟨P, hP⟩ := 𝒳.exists_isSmoothRay
  exact ⟨normPot P, 𝒳.isNormalizedRay_normPot hP⟩

/-- The central fibre has measure zero for `Ω^{n+1}`. -/
theorem intDiv_central (f : 𝒳.Y → ℝ) (hf : ∀ y, ¬𝒳.Central y → f y = 0) : intDiv 𝒳.Ω f = 0 := by
  let _ : MeasurableSpace (E × ℂ) := borel (E × ℂ)
  have : BorelSpace (E × ℂ) := ⟨rfl⟩
  rw [intDiv, intPow_eq_zero_of_null 𝒳.Ω 𝒳.isNullSet_central hf, mul_zero]

/-- The trace of the round form is positive away from the central fibre and bounded near it. -/
theorem baseTrace_bounds : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ x : M,
    0 < 𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)) ∧ 𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)) ≤ C :=
  𝒳.baseTrace_bounds'

/-- The modified energy is continuous along the smooth ray. -/
theorem continuous_modifiedMabuchi (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    Continuous (𝒳.modifiedMabuchi v q P) :=
  𝒳.continuous_modifiedMabuchi' hV hv hq hP

/-- The slope of the modified energy. -/
theorem tendsto_modifiedMabuchi (h𝒳 : 𝒳.IsReduced) (hV : FirstVariation D) (hL : LahdiliPush D)
    {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot}
    (hP : 𝒳.IsSmoothRay P) :
    Tendsto (fun s : ℝ => 𝒳.modifiedMabuchi v q P s / s) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * 𝒳.futaki v q)) :=
  𝒳.tendsto_modifiedMabuchi' hV hv hq hP (hL 𝒳 v q h𝒳 hv hq P hP)

/-- For a reduced central fibre the value `M^NA` is the invariant `F_{1, R}`. -/
theorem mabuchiNA_zero (h𝒳 : 𝒳.IsReduced) :
    𝒳.IsDivisorForm 0 (fun i => 1 - (𝒳.mult i : ℝ)) ∧
      𝒳.mabuchiNA 0 = 𝒳.futaki (fun _ => 1) fun _ => D.scalAverage :=
  𝒳.mabuchiNA_zero' h𝒳

/-- For a reduced central fibre the correction term has slope zero for every weight. -/
theorem tendsto_correction (hV : FirstVariation D) (hL : LahdiliPush D) (hS : SjostromDyrefelt D)
    (hM : ApostolovJubertLahdili D) (h𝒳 : 𝒳.IsReduced) {v : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v)
    {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    Tendsto (fun s : ℝ => (intDiv (D.form (P s).1) fun x =>
      Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ))) * v (D.mom (P s).1 x)) / s) atTop (𝓝 0) :=
  𝒳.tendsto_correction' hV (𝒳.tendsto_corr_one hS hM h𝒳 hP
    (𝒳.tendsto_modifiedMabuchi h𝒳 hV hL (KahlerTorus.isPosWeight_one' D) (isWeight_const _) hP)) hv

/-- The class of every vertical divisor is represented by a closed form. -/
theorem exists_isDivisorForm (d : 𝒳.ι → ℝ) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒳.Y, 𝒳.IsDivisorForm θ d :=
  𝒳.exists_isDivisorForm' d

end Test

namespace KahlerTorus

/-- **Proposition 2.1** in the form that the later steps use. -/
theorem ordinarySlopes (hS : SjostromDyrefelt D) : D.OrdinarySlopes := by
  intro 𝒳 U P hU hP
  obtain ⟨θ, hθ⟩ := 𝒳.exists_isDivisorForm fun i => 1 - (𝒳.mult i : ℝ)
  exact ⟨𝒳.mabuchiNA θ, (hS 𝒳 θ hθ).1 U hU, (hS 𝒳 θ hθ).2 P hP⟩

/-- **Proposition 2.2 for the smooth ray.** -/
theorem weightedSlopeSmooth (hV : FirstVariation D) (hL : LahdiliPush D) (hS : SjostromDyrefelt D)
    (hM : ApostolovJubertLahdili D) : D.WeightedSlopeSmooth := by
  intro 𝒳 h𝒳 v q hv hq hb P hP
  obtain ⟨P₀, hP₀⟩ := 𝒳.exists_isSmoothRay
  have h1 := ((𝒳.tendsto_modifiedMabuchi h𝒳 hV hL hv hq hP₀).add
    (𝒳.tendsto_correction hV hL hS hM h𝒳 hv hP₀)).const_mul (2 * Real.pi)
  rw [add_zero, mul_inv_cancel_left₀ (by positivity)] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  obtain ⟨-, c, hc⟩ := hP s hs
  have h2 : D.mabuchi v q (P s).1 = D.mabuchi v q (P₀ s).1 :=
    hM.add_const v q hv hq hb (P₀ s) (P s) (-c) fun x => by
      rw [hc x, hP₀ s x, sub_eq_add_neg]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [h2, Test.modifiedMabuchi, ← add_div, sub_add_cancel, ← mul_div_assoc,
    mul_inv_cancel_left₀ hπ]

end KahlerTorus

end WeightedYTD
