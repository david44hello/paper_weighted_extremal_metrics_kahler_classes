/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Poincare.Potential of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Star
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.SegmentIncrement
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.Integral
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.Real
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Average
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Dilation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Potential estimates for `C¹` functions

This file proves the pointwise estimate that controls the oscillation of a `C¹` function about
its mean by a Riesz potential of its derivative. Let `Ω` be an open subset of a finite-dimensional
real normed space `E` of dimension `n`, star-convex about `x` and contained in `closedBall x D`,
let `μ` be an additive Haar measure, and let `u` be `C¹` on `Ω`. Then

`∫⁻ y in Ω, ‖u x - u y‖ₑ ∂μ ≤ D ^ n / n * ∫⁻ y in Ω, ‖Du y‖ₑ * ‖x - y‖ₑ ^ (1 - n) ∂μ`,

and consequently, for every `S ⊆ Ω` of positive measure,

`‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤ D ^ n / (n μ(S)) * ∫⁻ y in Ω, ‖Du y‖ₑ * ‖x - y‖ₑ ^ (1 - n) ∂μ`.

For a bounded convex open `Ω` and `x ∈ Ω` one may take `D = diam Ω`; this is
Gilbarg–Trudinger, Lemma 7.16. Integrating the right-hand side in `x` and bounding the Riesz
potential `y ↦ ‖x - y‖ ^ (1 - n)` in `Lᵖ` yields the Poincaré–Wirtinger inequality.

For a `C¹` function `u` with compact support, restricting the integrated oscillation bound on
`ball x D` to a shell `ρ < ‖y - x‖ < D` outside the support, where `u` vanishes, and letting
`D → ∞` gives the pointwise bound `‖u x‖ ≤ (n ω)⁻¹ ∫ ‖Du y‖ ‖x - y‖ ^ (1 - n) dy` with
`ω = μ(B(0, 1))`, which is Gilbarg–Trudinger, Lemma 7.14. Combined with the `Lᵖ` bounds for
Riesz potentials, it yields Sobolev inequalities for compactly supported functions.

The statements use lower Lebesgue integrals, so no integrability of the derivative or of the
kernel is assumed.

## Main declarations

* `TauCeti.setLIntegral_closedBall_lintegral_segment_le`: integrating a function along the
  segments from `x` to the points of `closedBall x D` gives at most `D ^ n / n` times its Riesz
  potential at `x`.
* `TauCeti.setLIntegral_enorm_sub_le_of_starConvex`: the integrated oscillation bound.
* `TauCeti.enorm_sub_setAverage_le_of_starConvex`: the bound on the deviation from the mean over
  any subset of positive measure.
* `TauCeti.enorm_sub_setAverage_le_of_convex`: the form for convex sets with `D = diam Ω`.
* `TauCeti.enorm_le_lintegral_enorm_fderiv_mul_enorm_sub_rpow`: the pointwise potential bound for
  compactly supported functions.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemmas 7.14 and 7.16.
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set Module Topology
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F} {Ω S : Set E} {x : E} {D : ℝ}

/-- The substitution `w = x + t • (y - x)`, of Jacobian `t ^ n`, in the integral over
`y ∈ closedBall x D` of `g` at the point of parameter `t` on the segment from `x` to `y`,
weighted by the length of the segment. -/
theorem lintegral_comp_add_smul_sub_mul_ite (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E → ℝ≥0∞) (x : E) (D : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y, g (x + t • (y - x)) * (if ‖x - y‖ ≤ D then ENNReal.ofReal ‖x - y‖ else 0) ∂μ =
      ∫⁻ w, ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) - 1)) *
        (g w * if ‖x - w‖ ≤ t * D then ENNReal.ofReal ‖x - w‖ else 0) ∂μ := by
  set f : E → ℝ≥0∞ := fun w =>
    g w * if ‖x - w‖ ≤ t * D then ENNReal.ofReal ‖x - w‖ else 0
  have hKf : ∀ y, g (x + t • (y - x)) *
      (if ‖x - y‖ ≤ D then ENNReal.ofReal ‖x - y‖ else 0) =
      ENNReal.ofReal t⁻¹ * f (AffineMap.homothety x t y) := by
    intro y
    have hw : AffineMap.homothety x t y = x + t • (y - x) := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    have hnorm : ‖x - (x + t • (y - x))‖ = t * ‖x - y‖ := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, norm_sub_rev]
    simp only [f, hw, hnorm, mul_le_mul_iff_right₀ ht]
    split_ifs
    · have h1 : ENNReal.ofReal t⁻¹ * ENNReal.ofReal t = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), inv_mul_cancel₀ ht.ne',
          ENNReal.ofReal_one]
      rw [ENNReal.ofReal_mul ht.le]
      calc
        _ = ENNReal.ofReal t⁻¹ * ENNReal.ofReal t * (g (x + t • (y - x)) *
            ENNReal.ofReal ‖x - y‖) := by rw [h1, one_mul]
        _ = _ := by ring
    · simp
  calc
    _ = ∫⁻ y, ENNReal.ofReal t⁻¹ * f (AffineMap.homothety x t y) ∂μ := lintegral_congr hKf
    _ = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| * ∫⁻ w, f w ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Measure.lintegral_comp_homothety μ f x ht.ne']
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
      congr 2
      rw [abs_of_nonneg (by positivity), Real.rpow_sub ht, Real.rpow_neg ht.le,
        Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv, mul_comm]

/-- **Averaging along segments produces the Riesz potential.** Integrating a function `g` along
the segments from `x` to the points `y` of `closedBall x D`, weighted by their lengths, gives at
most `D ^ n / n` times the Riesz potential `∫ w, g w * ‖x - w‖ ^ (1 - n)`, where `n` is the
dimension of the space. -/
theorem setLIntegral_closedBall_lintegral_segment_le {g : E → ℝ≥0∞}
    (hg : Measurable g) (x : E) (D : ℝ) :
    ∫⁻ y in closedBall x D, (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ ∂μ ≤
      ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ w, g w * ‖x - w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : ∀ y : E, ‖x - y‖ₑ = 0 := fun y => by
      rw [Subsingleton.elim x y, sub_self, eNorm_zero]
    simp [hzero]
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  -- The integrand as a function of the parameter `t` and of `y`.
  set K : ℝ → E → ℝ≥0∞ := fun t y =>
    g (x + t • (y - x)) * if ‖x - y‖ ≤ D then ENNReal.ofReal ‖x - y‖ else 0
  -- The same integrand after the substitution `w = x + t • (y - x)`.
  set L : ℝ → E → ℝ≥0∞ := fun t w => ENNReal.ofReal (t ^ (-(n : ℝ) - 1)) *
    (g w * if ‖x - w‖ ≤ t * D then ENNReal.ofReal ‖x - w‖ else 0) with hL_def
  have hKmeas : Measurable (Function.uncurry fun y t => K t y) := by
    refine (hg.comp (?_ : Measurable fun q : E × ℝ => x + q.2 • (q.1 - x))).mul
      (Measurable.ite (measurableSet_le (?_ : Measurable fun q : E × ℝ => ‖x - q.1‖)
        measurable_const) (?_ : Measurable fun q : E × ℝ => ENNReal.ofReal ‖x - q.1‖)
        measurable_const)
    all_goals fun_prop
  have hLmeas : Measurable (Function.uncurry fun w t => L t w) := by
    refine (?_ : Measurable fun q : E × ℝ => ENNReal.ofReal (q.2 ^ (-(n : ℝ) - 1))).mul
      ((hg.comp measurable_fst).mul (Measurable.ite
        (measurableSet_le (?_ : Measurable fun q : E × ℝ => ‖x - q.1‖)
          (?_ : Measurable fun q : E × ℝ => q.2 * D))
        (?_ : Measurable fun q : E × ℝ => ENNReal.ofReal ‖x - q.1‖) measurable_const))
    all_goals fun_prop
  have hK : ∀ y, (closedBall x D).indicator
      (fun y => (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ) y =
        ∫⁻ t in Ioc (0 : ℝ) 1, K t y := by
    intro y
    by_cases hy : y ∈ closedBall x D
    · rw [indicator_of_mem hy, ← lintegral_mul_const' _ _ eNorm_ne_top]
      simp only [K, ite_eq_left (mem_closedBall_iff_norm'.1 hy), ofReal_norm]
    · rw [indicator_of_notMem hy]
      simp [K, ite_eq_right (mt mem_closedBall_iff_norm'.2 hy)]
  -- Exchange the integrals over `y` and `t`, substitute `w = x + t • (y - x)` for each `t`,
  -- exchange back, and integrate out `t` for each `w`.
  calc
    _ = ∫⁻ y, (∫⁻ t in Ioc (0 : ℝ) 1, K t y) ∂μ :=
      (lintegral_indicator measurableSet_closedBall _).symm.trans (lintegral_congr hK)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, K t y ∂μ :=
      lintegral_lintegral_swap hKmeas.aemeasurable
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ w, L t w ∂μ := setLIntegral_congr_fun measurableSet_Ioc
      fun t ht => lintegral_comp_add_smul_sub_mul_ite μ g x D ht.1
    _ = ∫⁻ w, (∫⁻ t in Ioc (0 : ℝ) 1, L t w) ∂μ :=
      (lintegral_lintegral_swap hLmeas.aemeasurable).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal (D ^ n / n) * (g w * ‖x - w‖ₑ ^ (1 - (n : ℝ))) ∂μ :=
      lintegral_mono fun w => by
        simpa only [hL_def, ofReal_norm, Real.rpow_natCast] using
          (lintegral_mono_set Ioc_subset_Ioi_self).trans <| setLIntegral_Ioi_rpow_mul_ite_le
            (Nat.cast_pos.2 hn) (g w) (norm_nonneg (x - w)) D
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The integrated oscillation bound.** If `u` is `C¹` on an open set `Ω` which is star-convex
about `x` and contained in `closedBall x D`, then the integral over `Ω` of `‖u x - u y‖` is
bounded by `D ^ n / n` times the Riesz potential at `x` of the norm of the derivative of `u`,
where `n` is the dimension of the space. -/
theorem setLIntegral_enorm_sub_le_of_starConvex (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hx : StarConvex ℝ x Ω) (hD : Ω ⊆ closedBall x D) :
    ∫⁻ y in Ω, ‖u x - u y‖ₑ ∂μ ≤
      ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ := by
  classical
  -- The norm of the derivative, extended by zero off `Ω`.
  set g : E → ℝ≥0∞ := Ω.indicator fun w => ‖fderiv ℝ u w‖ₑ with hg_def
  have hcont := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hg : Measurable g := by
    rw [hg_def, ← piecewise_eq_indicator]
    exact hcont.eNorm.measurable_piecewise continuousOn_const hΩ.measurableSet
  -- The segment estimate for `u` between `x` and a point `y` of `Ω`.
  have hseg : ∀ y ∈ Ω,
      ‖u x - u y‖ₑ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ := by
    intro y hy
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω :=
      fun t ht => hx.add_smul_sub_mem hy ht.1 ht.2
    have h := enorm_sub_le_lintegral_enorm_fderiv_apply (u := u) x (y - x)
      (fun t ht => (hu.differentiableOn one_ne_zero _ (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
    rw [add_sub_cancel, eNorm_sub_rev] at h
    rw [← lintegral_mul_const' _ _ eNorm_ne_top, setLIntegral_congr Ioc_ae_eq_Icc]
    refine h.trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
    simp only [g, indicator_of_mem (hmem t ht), eNorm_sub_rev x y]
    exact ContinuousLinearMap.le_opENorm _ _
  calc
    ∫⁻ y in Ω, ‖u x - u y‖ₑ ∂μ ≤
        ∫⁻ y in Ω, (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ ∂μ :=
      setLIntegral_mono' hΩ.measurableSet hseg
    _ ≤ ∫⁻ y in closedBall x D, (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ ∂μ :=
      lintegral_mono_set hD
    _ ≤ _ := setLIntegral_closedBall_lintegral_segment_le hg x D
    _ = _ := by
      rw [← lintegral_indicator hΩ.measurableSet]
      simp only [g, indicator_mul_left]

/-- **The potential estimate for the mean.** If `u` is `C¹` on an open set `Ω` which is
star-convex about `x` and contained in `closedBall x D`, then for every `S ⊆ Ω` of positive
measure the deviation of `u x` from the mean of `u` over `S` is bounded by `D ^ n / (n μ(S))`
times the Riesz potential at `x` of the norm of the derivative of `u`, where `n` is the dimension
of the space. -/
theorem enorm_sub_setAverage_le_of_starConvex [CompleteSpace F] (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (hx : StarConvex ℝ x Ω) (hD : Ω ⊆ closedBall x D) (hS : S ⊆ Ω)
    (hS₀ : μ S ≠ 0) :
    ‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤
      ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) / μ S *
        ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ := by
  have hS_top : μ S ≠ ∞ := ((measure_mono (hS.trans hD)).trans_lt measure_closedBall_lt_top).ne
  have hcore := setLIntegral_enorm_sub_le_of_starConvex (μ := μ) hΩ hu hx hD
  rw [ENNReal.div_eq_inv_mul, mul_assoc]
  have hSm : AEStronglyMeasurable u (μ.restrict S) :=
    (hu.continuousOn.aestronglyMeasurable hΩ.measurableSet).mono_measure
      (Measure.restrict_mono hS le_rfl)
  calc
    ‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤ (μ S)⁻¹ * ∫⁻ y in S, ‖u x - u y‖ₑ ∂μ := by
      rw [eNorm_sub_rev, ← ENNReal.div_eq_inv_mul, ← setLAverage_eq]
      refine (enorm_setAverage_sub_le_setLAverage hSm hS₀ hS_top (u x)).trans_eq ?_
      exact congrArg (laverage _) (funext fun y => eNorm_sub_rev _ _)
    _ ≤ (μ S)⁻¹ * ∫⁻ y in Ω, ‖u x - u y‖ₑ ∂μ := by gcongr
    _ ≤ _ := by gcongr

/-- **Gilbarg–Trudinger, Lemma 7.16.** If `u` is `C¹` on a bounded convex open set `Ω` and
`x ∈ Ω`, then for every `S ⊆ Ω` of positive measure the deviation of `u x` from the mean of `u`
over `S` is bounded by `(diam Ω) ^ n / (n μ(S))` times the Riesz potential at `x` of the norm of
the derivative of `u`, where `n` is the dimension of the space. -/
theorem enorm_sub_setAverage_le_of_convex [CompleteSpace F] (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ 1 u Ω) (hx : x ∈ Ω) (hS : S ⊆ Ω)
    (hS₀ : μ S ≠ 0) :
    ‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤
      ENNReal.ofReal (diam Ω ^ finrank ℝ E / finrank ℝ E) / μ S *
        ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ :=
  enorm_sub_setAverage_le_of_starConvex hΩ hu (hΩc.starConvex hx)
    (fun _ hy => mem_closedBall.2 (dist_le_diam_of_mem hb hy hx)) hS hS₀

end TauCeti
