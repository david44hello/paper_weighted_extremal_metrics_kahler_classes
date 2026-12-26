/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
-- Shortened copy of the module PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax of https://github.com/google-deepmind/formal-papers at commit da9b15ab8c97: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.PaperLib.Geometry.Complex.KahlerPotential
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Demailly's Smooth Regularized Maximum, Convex `i∂∂̄` Composition, and Logarithmic Bump Bounds

This module constructs Demailly's smooth convex regularization of `t ↦ max t 0` and develops the
analytic and exterior-algebraic tools for plurisubharmonic regularization and Lelong–Poincaré local
estimates:

1. **Demailly's smooth regularized maximum**: constructs a smooth, symmetric, unit-integral bump
   kernel `TauCeti.regKernel`, its smooth cumulative distribution `TauCeti.regStep`, and the
   smooth convex regularized maximum `TauCeti.regMax` together with its two-argument version
   `TauCeti.regMax₂` (exact outside `[-ε, ε]`, derivative bounds in `[0, 1]`, convexity
   `0 ≤ deriv (deriv (regMax ε)) t`, and two-sided error bounds `≤ ε`).
2. **Manifold `i∂∂̄` chain rule and convex composition**: proves the pointwise identity
   `TauCeti.realIDelDelBar_comp_eval₂_J` for `realIDelDelBar E (f ∘ g)` on any complex manifold
   `M` modelled on `𝓘(ℂ, E)`, deduces positivity preservation under convex real compositions
   `TauCeti.realIDelDelBar_comp_ge_of_convex`, and proves lower-bound preservation under
   regularized maximum `TauCeti.perturbedForm_regMax_ge`.
3. **Logarithmic quadratic bump on `ℂ × ℂ`**: defines `TauCeti.logQuadBump` and its bundled smooth
   map `TauCeti.logQuadBumpMap`, proves smoothness, exact evaluation at the origin (`c₀ = 2`),
   global positive semidefiniteness via the complex Lagrange identity, uniform `O(ε / r^2)` decay
   away from `0`, and the signature-`(1, 1)` witness `TauCeti.logQuadBump_neg_add_std_signature`.
4. **Rank-1 `(1, 1)`-forms, radial Lelong–Poincaré integrals, and `[Nontrivial]` witnesses**:
   defines `TauCeti.rankOneForm` for `L : E →L[ℂ] ℂ`, proves `J`-invariance, nonnegativity, and
   exterior square nilpotency `TauCeti.rankOneForm_wedge_self`, evaluates the radial improper
   integrals `TauCeti.integral_radial_lelong_one` and `TauCeti.integral_radial_lelong_half`, and
   supplies nontrivial witnesses (`TauCeti.exists_nontrivial_regMax_and_logQuadBump_witnesses`).

## Main declarations

* `TauCeti.regKernel`, `TauCeti.regStep`, `TauCeti.regMax`, `TauCeti.regMax₂`: smooth bump
  kernel, step transition, and regularized maximum functions.
* `TauCeti.contDiff_regMax`, `TauCeti.regMax_eq_zero_of_le_neg`, `TauCeti.regMax_eq_id_of_ge`,
  `TauCeti.deriv_regMax_mem_Icc`, `TauCeti.deriv_deriv_regMax_nonneg`,
  `TauCeti.max_zero_le_regMax`, `TauCeti.regMax_le_max_zero_add`,
  `TauCeti.regMax₂_eq_right_of_le`, `TauCeti.regMax₂_eq_left_of_ge`, `TauCeti.max_le_regMax₂`,
  `TauCeti.regMax₂_le_max_add`.
* `TauCeti.realIDelDelBar_comp_eval₂_J`, `TauCeti.realIDelDelBar_comp_ge_of_convex`,
  `TauCeti.perturbedForm_regMax_ge`: manifold `i∂∂̄` chain rule and convex/regularized-max
  comparison theorems.
* `TauCeti.logQuadBump`, `TauCeti.logQuadBumpMap`, `TauCeti.contDiff_logQuadBump`,
  `TauCeti.realIDelDelBar_logQuadBump_zero`, `TauCeti.realIDelDelBar_logQuadBump_nonneg`,
  `TauCeti.realIDelDelBar_logQuadBump_le_off_zero`, `TauCeti.prodStdKahlerForm`,
  `TauCeti.isKahler_prodStdKahlerForm`, `TauCeti.logQuadBump_neg_add_std_signature`.
* `TauCeti.rankOneForm`, `TauCeti.rankOneForm_invariant`, `TauCeti.rankOneForm_nonneg`,
  `TauCeti.rankOneForm_wedge_self`, `TauCeti.integral_radial_lelong_one`,
  `TauCeti.integral_radial_lelong_half`,
  `TauCeti.exists_nontrivial_regMax_and_logQuadBump_witnesses`.
* `PaperLib.Geometry.ComplexGeometricAnalysis.contDiff_regMax₂_right`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.perturbedForm_regMax₂_const_ge`: smoothness and
  constant-floor regularized-maximum cutoff on complex manifolds.
-/

public section
noncomputable section

open Bundle Filter _root_.MeasureTheory Metric Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Demailly's Smooth Regularized Maximum -/

section RegularizedMax

private def regBump : ContDiffBump (0 : ℝ) :=
  ⟨(2⁻¹ : ℝ), 1, by norm_num, by norm_num⟩

/-- Smooth, even, nonnegative unit-integral mollifier kernel supported in `(-1, 1)` used to
construct Demailly's regularized maximum. -/
def regKernel (s : ℝ) : ℝ :=
  regBump.normed MeasureTheory.volume s

/-- The mollifier kernel `regKernel` is smooth (`C^∞`). -/
theorem contDiff_regKernel : ContDiff ℝ ∞ regKernel := by
  change ContDiff ℝ ∞ (regBump.normed MeasureTheory.volume)
  exact regBump.contDiff_normed

/-- The mollifier kernel `regKernel` is continuous. -/
theorem continuous_regKernel : Continuous regKernel := by
  change Continuous (regBump.normed MeasureTheory.volume)
  exact regBump.continuous_normed

/-- The mollifier kernel `regKernel` is pointwise nonnegative. -/
theorem regKernel_nonneg (s : ℝ) : 0 ≤ regKernel s := by
  change 0 ≤ regBump.normed MeasureTheory.volume s
  exact regBump.nonneg_normed s

/-- The mollifier kernel `regKernel` is an even function. -/
@[simp]
theorem regKernel_neg (s : ℝ) : regKernel (-s) = regKernel s := by
  change regBump.normed MeasureTheory.volume (-s) = regBump.normed MeasureTheory.volume s
  exact regBump.normed_neg s

private theorem regKernel_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : regKernel s = 0 := by
  by_contra hne
  have hmem : s ∈ Function.support (regBump.normed MeasureTheory.volume) := hne
  rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hmem
  exact absurd hs (not_le_of_gt hmem)

private theorem regKernel_eq_zero_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : regKernel s = 0 :=
  regKernel_eq_zero_of_one_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)

private theorem regKernel_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : regKernel s = 0 :=
  regKernel_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by linarith)]; exact hs)

/-- The total integral of `regKernel` over `[-1, 1]` equals `1`. -/
theorem integral_regKernel_neg_one_one : ∫ s in (-1 : ℝ)..1, regKernel s = 1 := by
  have hsupp : Function.support (regBump.normed MeasureTheory.volume) ⊆ Ioc (-1 : ℝ) 1 := by
    intro s hs
    have hball : s ∈ Metric.ball (0 : ℝ) regBump.rOut := by
      rwa [ContDiffBump.support_normed_eq regBump (μ := MeasureTheory.volume)] at hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hball
    exact ⟨hball.1, hball.2.le⟩
  change ∫ s in (-1 : ℝ)..1, regBump.normed MeasureTheory.volume s = 1
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  exact regBump.integral_normed

private theorem integral_mul_regKernel_neg_one_one : ∫ s in (-1 : ℝ)..1, s * regKernel s = 0 := by
  have hneg : ∫ s in (-1 : ℝ)..1, (-s) * regKernel (-s) = ∫ s in (-1 : ℝ)..1, s * regKernel s := by
    rw [intervalIntegral.integral_comp_neg (f := fun s ↦ s * regKernel s)]
    norm_num
  have hodd : ∫ s in (-1 : ℝ)..1, (-s) * regKernel (-s) =
      -(∫ s in (-1 : ℝ)..1, s * regKernel s) := by
    simp_rw [regKernel_neg, neg_mul, intervalIntegral.integral_neg]
  linarith

private def regCdf (y : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..y, regKernel s

private theorem hasDerivAt_regCdf (y : ℝ) : HasDerivAt regCdf (regKernel y) y := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ continuous_regKernel.continuousAt
  · exact continuous_regKernel.intervalIntegrable (-1) y
  · exact continuous_regKernel.stronglyMeasurableAtFilter _ _

private theorem contDiff_regCdf : ContDiff ℝ ∞ regCdf := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_regCdf y).differentiableAt, ?_⟩
  have hd : deriv regCdf = regKernel := funext fun y ↦ (hasDerivAt_regCdf y).deriv
  rw [hd]
  exact contDiff_regKernel

private theorem regCdf_eq_zero_of_le_neg_one {y : ℝ} (hy : y ≤ -1) : regCdf y = 0 := by
  rw [regCdf, intervalIntegral.integral_symm]
  have hz : ∫ s in y..(-1 : ℝ), regKernel s = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le hy] at hs
      exact regKernel_eq_zero_of_le_neg_one hs.2)
  rw [hz, neg_zero]

private theorem regCdf_eq_one_of_one_le {y : ℝ} (hy : 1 ≤ y) : regCdf y = 1 := by
  rw [regCdf, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_regKernel.intervalIntegrable (-1) 1)
    (continuous_regKernel.intervalIntegrable 1 y),
    integral_regKernel_neg_one_one]
  have hz : ∫ s in (1 : ℝ)..y, regKernel s = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le hy] at hs
      exact regKernel_eq_zero_of_one_le hs.1.le)
  rw [hz, add_zero]

private theorem regCdf_mem_Icc (y : ℝ) : regCdf y ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono : Monotone regCdf :=
    monotone_of_hasDerivAt_nonneg hasDerivAt_regCdf regKernel_nonneg
  rcases le_or_gt y (-1) with hy1 | hy1
  · rw [regCdf_eq_zero_of_le_neg_one hy1]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt 1 y with hy2 | hy2
    · rw [regCdf_eq_one_of_one_le hy2]
      exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨?_, ?_⟩
      · simpa only [regCdf_eq_zero_of_le_neg_one le_rfl] using hmono hy1.le
      · simpa only [regCdf_eq_one_of_one_le le_rfl] using hmono hy2.le

private theorem integral_regCdf_neg_one_one : ∫ y in (-1 : ℝ)..1, regCdf y = 1 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_id y) (fun y _ ↦ hasDerivAt_regCdf y)
    (continuous_const.intervalIntegrable (-1) 1)
    (continuous_regKernel.intervalIntegrable (-1) 1)
  simp only [id_eq, one_mul, regCdf_eq_one_of_one_le le_rfl,
    regCdf_eq_zero_of_le_neg_one le_rfl, mul_one, mul_zero, sub_zero,
    integral_mul_regKernel_neg_one_one] at hibp
  linarith

/-- Smooth cumulative step function `∫_{-1}^{t/ε} regKernel(s) ds` interpolating smoothly from `0`
on `(-∞, -ε]` to `1` on `[ε, +∞)`. -/
def regStep (ε t : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..(t / ε), regKernel s

private theorem regStep_eq_regCdf (ε : ℝ) : regStep ε = fun t ↦ regCdf (t / ε) := rfl

/-- For every `ε : ℝ`, `regStep ε` is `C^∞`. -/
theorem contDiff_regStep (ε : ℝ) : ContDiff ℝ ∞ (regStep ε) := by
  rw [regStep_eq_regCdf]
  exact contDiff_regCdf.comp (contDiff_id.div_const ε)

private theorem hasDerivAt_regStep (ε t : ℝ) :
    HasDerivAt (regStep ε) (ε⁻¹ * regKernel (t / ε)) t := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / ε) (1 / ε) t :=
    (hasDerivAt_id' t).div_const ε
  have hcomp : HasDerivAt (regCdf ∘ fun x : ℝ ↦ x / ε) (regKernel (t / ε) * (1 / ε)) t :=
    (hasDerivAt_regCdf (t / ε)).comp t hdiv
  rw [regStep_eq_regCdf]
  refine hcomp.congr_deriv ?_
  rw [one_div, mul_comm]

/-- For `0 < ε` and `t ≤ -ε`, `regStep ε t = 0`. -/
theorem regStep_eq_zero_of_le_neg {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε) : regStep ε t = 0 := by
  rw [regStep_eq_regCdf]
  exact regCdf_eq_zero_of_le_neg_one (by rw [div_le_iff₀ hε]; linarith)

/-- For `0 < ε` and `ε ≤ t`, `regStep ε t = 1`. -/
theorem regStep_eq_one_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : regStep ε t = 1 := by
  rw [regStep_eq_regCdf]
  exact regCdf_eq_one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

/-- Values of `regStep ε t` lie in `[0, 1]`. -/
theorem regStep_mem_Icc (ε t : ℝ) : regStep ε t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [regStep_eq_regCdf]
  exact regCdf_mem_Icc (t / ε)

/-- Demailly's smooth convex regularized maximum `t ↦ ∫_{-ε}^t regStep ε u du` approximating
`max t 0` uniformly within `ε` for `0 < ε`. -/
def regMax (ε t : ℝ) : ℝ :=
  ∫ u in (-ε)..t, regStep ε u

/-- Definitional formula for `TauCeti.regMax`. -/
theorem regMax_def (ε t : ℝ) : regMax ε t = ∫ u in (-ε)..t, regStep ε u := (rfl)

private theorem continuous_regStep (ε : ℝ) : Continuous (regStep ε) := by
  rw [regStep_eq_regCdf]
  exact contDiff_regCdf.continuous.comp (continuous_id.div_const ε)

private theorem hasDerivAt_regMax (ε t : ℝ) : HasDerivAt (regMax ε) (regStep ε t) t := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (continuous_regStep ε).continuousAt
  · exact (continuous_regStep ε).intervalIntegrable (-ε) t
  · exact (continuous_regStep ε).stronglyMeasurableAtFilter _ _

/-- **Smoothness of `regMax`:** for every `ε : ℝ`, `regMax ε` is `C^∞`. -/
theorem contDiff_regMax (ε : ℝ) : ContDiff ℝ ∞ (regMax ε) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_regMax ε t).differentiableAt, ?_⟩
  have hd : deriv (regMax ε) = regStep ε := funext fun t ↦ (hasDerivAt_regMax ε t).deriv
  rw [hd]
  exact contDiff_regStep ε

/-- **Lower exactness of `regMax`:** for `0 < ε` and `t ≤ -ε`, `regMax ε t = 0`. -/
theorem regMax_eq_zero_of_le_neg {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε) : regMax ε t = 0 := by
  rw [regMax_def, intervalIntegral.integral_symm]
  have hz : ∫ u in t..(-ε), regStep ε u = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu ↦ by
      rw [Set.uIoc_of_le ht] at hu
      exact regStep_eq_zero_of_le_neg hε hu.2)
  rw [hz, neg_zero]

private theorem regMax_at_eps {ε : ℝ} (hε : 0 < ε) : regMax ε ε = ε := by
  rw [regMax_def]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun x ↦ regStep ε x) hε.ne'
    (a := (-1 : ℝ)) (b := 1)
  have hfun : (fun x : ℝ ↦ regStep ε (ε * x)) = regCdf := by
    funext y
    rw [regStep_eq_regCdf]
    dsimp only
    rw [mul_div_cancel_left₀ y hε.ne']
  rw [hfun, smul_eq_mul] at hcomp
  have hmul : ε * ∫ x in (-1 : ℝ)..1, regCdf x = ∫ x in (-ε)..ε, regStep ε x := by
    rw [hcomp, mul_neg, mul_one, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [← hmul, integral_regCdf_neg_one_one, mul_one]

/-- **Upper exactness of `regMax`:** for `0 < ε` and `ε ≤ t`, `regMax ε t = t`. -/
theorem regMax_eq_id_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : regMax ε t = t := by
  rw [regMax_def, ← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_regStep ε).intervalIntegrable (-ε) ε)
    ((continuous_regStep ε).intervalIntegrable ε t)]
  change regMax ε ε + ∫ u in ε..t, regStep ε u = t
  rw [regMax_at_eps hε]
  have hconst : ∫ u in ε..t, regStep ε u = ∫ _u in ε..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht] at hu
    exact regStep_eq_one_of_ge hε hu.1
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- **First-derivative bounds:** `0 ≤ (regMax ε)' t ≤ 1` for every `ε` and `t`. -/
theorem deriv_regMax_mem_Icc (ε t : ℝ) : deriv (regMax ε) t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_regMax ε t).deriv]
  exact regStep_mem_Icc ε t

/-- **Convexity of `regMax`:** for `0 < ε`, the second derivative of `regMax ε` is nonnegative
everywhere. -/
theorem deriv_deriv_regMax_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ deriv (deriv (regMax ε)) t := by
  have hd1 : deriv (regMax ε) = regStep ε := funext fun u ↦ (hasDerivAt_regMax ε u).deriv
  rw [hd1, (hasDerivAt_regStep ε t).deriv]
  exact mul_nonneg (inv_nonneg.mpr hε.le) (regKernel_nonneg _)

/-- **Lower bound:** for `0 < ε` and all `t : ℝ`, `max t 0 ≤ regMax ε t`. -/
theorem max_zero_le_regMax {ε : ℝ} (hε : 0 < ε) (t : ℝ) : max t 0 ≤ regMax ε t := by
  refine max_le ?_ ?_
  · let g : ℝ → ℝ := fun u ↦ regMax ε u - u
    have hg_deriv : ∀ u, HasDerivAt g (regStep ε u - 1) u :=
      fun u ↦ (hasDerivAt_regMax ε u).sub (hasDerivAt_id u)
    have hg_anti : Antitone g := antitone_of_hasDerivAt_nonpos hg_deriv fun u ↦
      sub_nonpos.mpr (regStep_mem_Icc ε u).2
    rcases le_or_gt t ε with hle | hgt
    · have h0 : g ε ≤ g t := hg_anti hle
      have hge : g ε = 0 := by simp [g, regMax_at_eps hε]
      linarith
    · rw [regMax_eq_id_of_ge hε hgt.le]
  · have hmono : Monotone (regMax ε) := monotone_of_hasDerivAt_nonneg (hasDerivAt_regMax ε)
      fun u ↦ (regStep_mem_Icc ε u).1
    rcases le_or_gt t (-ε) with hle | hgt
    · rw [regMax_eq_zero_of_le_neg hε hle]
    · have h0 : regMax ε (-ε) ≤ regMax ε t := hmono hgt.le
      rwa [regMax_eq_zero_of_le_neg hε le_rfl] at h0

/-- **Upper error bound:** for `0 < ε` and all `t : ℝ`, `regMax ε t ≤ max t 0 + ε`. -/
theorem regMax_le_max_zero_add {ε : ℝ} (hε : 0 < ε) (t : ℝ) : regMax ε t ≤ max t 0 + ε := by
  rcases le_or_gt t (-ε) with hle | hgt
  · rw [regMax_eq_zero_of_le_neg hε hle]
    exact add_nonneg (le_max_right t 0) hε.le
  · let g : ℝ → ℝ := fun u ↦ regMax ε u - u
    have hg_deriv : ∀ u, HasDerivAt g (regStep ε u - 1) u :=
      fun u ↦ (hasDerivAt_regMax ε u).sub (hasDerivAt_id u)
    have hg_anti : Antitone g := antitone_of_hasDerivAt_nonpos hg_deriv fun u ↦
      sub_nonpos.mpr (regStep_mem_Icc ε u).2
    have hgt' : g t ≤ g (-ε) := hg_anti hgt.le
    have hneg : g (-ε) = ε := by
      simp [g, regMax_eq_zero_of_le_neg hε le_rfl]
    have hle_t : regMax ε t ≤ t + ε := by linarith
    exact hle_t.trans (add_le_add (le_max_left t 0) le_rfl)

end RegularizedMax

/-! ### Part 2: Manifold `i∂∂̄` Chain Rule and Convex Composition Bounds -/

section ManifoldDDbarChainRule

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma realHalfDC_comp_fun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realHalfDC E (⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩ :
        C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)).val =
      fun y ↦ deriv f (g y) • (realHalfDC E g).val y := by
  let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩
  change (realHalfDC E fg).val = _
  funext y
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  rw [smul_apply, smul_eq_mul, realHalfDC_apply fg, realHalfDC_apply g]
  have hfg_fun : (fg : M → ℝ) = f ∘ g := rfl
  rw [hfg_fun, mvfderiv_scalar_comp (g.contMDiff.mdifferentiableAt (by simp))
    ((hf.differentiable (by simp)) (g y))]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Pointwise `i∂∂̄` chain rule on complex manifolds:** for any smooth `f : ℝ → ℝ` and smooth
`g : M → ℝ`, evaluating `realIDelDelBar E (f ∘ g)` on `(v, J v)` splits into `f'(g x)` times
`realIDelDelBar E g` plus the nonnegative gradient-squared Hessian term scaled by
`(1/2) f''(g x)`. -/
theorem realIDelDelBar_comp_eval₂_J {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    (realIDelDelBar E fg).eval₂ x v (J x v) =
      deriv f (g x) * (realIDelDelBar E g).eval₂ x v (J x v) +
        (2⁻¹ : ℝ) * deriv (deriv f) (g x) *
          ((mvfderiv 𝓘(ℝ, E) g x v) ^ 2 + (mvfderiv 𝓘(ℝ, E) g x (J x v)) ^ 2) := by
  intro fg J
  have hcomp_1form : (realHalfDC E fg).val = fun y ↦ deriv f (g y) • (realHalfDC E g).val y :=
    realHalfDC_comp_fun hf g
  have hh_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ deriv f (g y)) :=
    ((contDiff_infty_iff_deriv.mp hf).2.contMDiff).comp g.contMDiff
  have hh_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ deriv f (g y)) x :=
    hh_smooth.mdifferentiableAt (by simp)
  have hα_diff : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y ((realHalfDC E g).val y)) x :=
    (realHalfDC E g).mdifferentiableAt x
  rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar, hcomp_1form,
    mextDeriv_fun_smul_apply hh_diff hα_diff v (J x v)]
  have hmvf_h : mvfderiv 𝓘(ℝ, E) (fun y ↦ deriv f (g y)) x =
      deriv (deriv f) (g x) • mvfderiv 𝓘(ℝ, E) g x :=
    mvfderiv_scalar_comp (g.contMDiff.mdifferentiableAt (by simp))
      (((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)) (g x))
  rw [hmvf_h]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [realHalfDC_apply, realHalfDC_apply, J.apply_apply, map_neg,
    SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
  ring

/-- **Convex composition lower bound for `i∂∂̄`:** if `f : ℝ → ℝ` is smooth and convex
(`∀ t, 0 ≤ f''(t)`), then
`(realIDelDelBar E (f ∘ g))_x(v, J v) ≥ f'(g x) * (realIDelDelBar E g)_x(v, J v)`. -/
theorem realIDelDelBar_comp_ge_of_convex {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hconv : ∀ t : ℝ, 0 ≤ deriv (deriv f) t)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    deriv f (g x) * (realIDelDelBar E g).eval₂ x v (J x v) ≤
      (realIDelDelBar E fg).eval₂ x v (J x v) := by
  intro fg J
  rw [realIDelDelBar_comp_eval₂_J hf g x v]
  have hnonneg : 0 ≤ (2⁻¹ : ℝ) * deriv (deriv f) (g x) *
      ((mvfderiv 𝓘(ℝ, E) g x v) ^ 2 + (mvfderiv 𝓘(ℝ, E) g x (J x v)) ^ 2) := by
    have h2 : 0 ≤ deriv (deriv f) (g x) := hconv (g x)
    positivity
  linarith

end ManifoldDDbarChainRule

/-! ### Part 3: Explicit Complex Hessian of the Logarithmic Bump on `ℂ × ℂ` -/

/-! ### Part 4: Rank-1 `(1, 1)`-Form Nilpotency, Radial Integrals, and `[Nontrivial]` Witnesses -/

end TauCeti

/-! ### Part 5: Regularized-Maximum Constant-Floor Cutoff on Complex Manifolds -/

end
