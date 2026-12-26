/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Complex.JensenFormula of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import WeightedYTD.Library.TauCeti.Analysis.Meromorphic.Divisor
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Jensen's inequality at a zero of the centre, and relative zero counts

Mathlib's `AnalyticOnNhd.sum_divisor_le` bounds the number of zeros of `f` in `closedBall c r` by
`log (M / ‖f c‖) / log (R / r)` when `f` is analytic on `closedBall c R`, bounded by `M ≥ 1` on
`sphere c R`, and nonzero at the centre. This file removes the last hypothesis: if `f` vanishes to
finite order `m` at `c`, with trailing coefficient `a = meromorphicTrailingCoeffAt f c`, then the
number of zeros in `closedBall c r` is at most `m + (log (M / ‖a‖) - m log R) / log (R / r)`.
For `m = 0` the trailing coefficient is `f c` and this is Mathlib's bound.

At a centre where `f` does not vanish, the file also counts zeros under a bound
`‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R` relative to the value at the centre. The hypothesis `1 ≤ M`
of Mathlib's bound is then automatic, by the maximum modulus principle
(`DiffContOnCl.one_le_of_forall_mem_sphere_norm_le_mul`).

The value `‖a‖` cannot simply replace `‖f c‖` in Mathlib's bound: for `f z = z`, `c = 0`,
`r = 1/4`, `R = 1/2` and `M = 1` there is one zero in `closedBall 0 (1/4)` while
`log (M / ‖a‖) / log (R / r) = 0`. Here the bound is `1 + log 2 / log 2 = 2`.

When `f` is holomorphic and zero-free on a closed disc, the mean value property of Jensen's
formula replaces the circle average of `log ‖f‖` by `log ‖f c‖`, so the boundary `L¹` norm of
`log ‖f‖` is determined by the mean of `log⁺ ‖f‖`.

Exponentiating the sub-mean-value inequality for `log ‖f‖` with Jensen's inequality for `exp`
gives the sub-mean-value inequality for `‖f‖ ^ p`, for every `p ≥ 0`, on circles and, after
polar integration, on discs. For `p < 1` this does not follow from the mean value property of `f`
and Hölder's inequality.

## Main results

* `AnalyticOnNhd.sum_divisor_le_analyticOrderNatAt_add` — Jensen's bound for the number of zeros
  of `f` in a disc about a point where `f` has finite order.
* `AnalyticOnNhd.sum_divisor_le_log_div_log`: at most `log M / log (R / r)` zeros in
  `closedBall z₀ r` under a relative bound `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`, with
  `f z₀ ≠ 0`.
* `AnalyticOnNhd.sum_divisor_le_log_div_log_of_closedBall_subset`: the same count for any closed
  disc contained in `closedBall z₀ r`, not necessarily centred at `z₀`.
* `AnalyticOnNhd.sum_divisor_half_le`: at most `log M / log 2` zeros in `closedBall z₀ (R / 2)`
  under the same bound.
* `AnalyticOnNhd.le_circleAverage_log_norm`: Jensen's inequality from below, the circle average of
  `log ‖f‖` is at least `k * log r + log ‖τ‖`, where `k` is the order of `f` at the centre and `τ`
  its trailing coefficient there.
* `AnalyticOnNhd.log_norm_le_circleAverage_log_norm`: sub-mean-value inequality
  `Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c r` when `f` is analytic near
  `closedBall c |r|` and `f c ≠ 0` (the order-zero case, valid also at `r = 0`).
* `AnalyticOnNhd.exists_forall_le_circleAverage_log_norm`: for `f` analytic on `ball c R` and
  `s > 0`, a uniform lower bound for these averages on the circles with radii in `[s, R)`.
* `AnalyticOnNhd.circleAverage_abs_log_norm_of_ne_zero`: for `f` holomorphic and zero-free on a
  closed disc about `c`, the circle average of `|log ‖f‖|` is twice that of `log⁺ ‖f‖` minus
  `log ‖f c‖`.
* `AnalyticOnNhd.norm_rpow_le_circleAverage`: for `0 ≤ p`, `‖f c‖ ^ p` is at most the circle
  average of `‖f‖ ^ p`, by Jensen's inequality for `exp` applied to the sub-mean-value inequality
  for `log ‖f‖`.
* `AnalyticOnNhd.norm_rpow_le_setAverage_ball`: the same sub-mean-value inequality for the average
  of `‖f‖ ^ p` over a disc, by polar integration.

## Implementation notes

The termwise comparison of the two discs adapts the proof of Mathlib's
`AnalyticOnNhd.sum_divisor_le` by Stefan Kebekus. The centre, whose term in Jensen's sum vanishes,
is kept separately with its order `m` and trailing coefficient instead of being excluded by
`f c ≠ 0`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, §11.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., §3.61.
-/

public section

open Metric MeromorphicOn Real

variable {c : ℂ} {r R : ℝ} {f : ℂ → ℂ}

namespace AnalyticOnNhd

open Set

variable {z₀ : ℂ}

/-- **Jensen's inequality from below.** If `f` is analytic on the closed disc of radius `|r|`
about `c`, with `r ≠ 0`, the circle average of `log ‖f‖` is at least `k * log r + log ‖τ‖`, where
`k` is the order of `f` at `c` and `τ` its trailing coefficient there.

This is Jensen's formula `MeromorphicOn.circleAverage_log_norm` with the contributions of the zeros
other than `c` dropped, each of which is nonnegative.

Two conventions are in force. The radius `r` may be negative, and then `Real.log r = Real.log |r|`,
which matches the circle of radius `|r|` that the average is taken over. If `f` vanishes
identically near `c`, then `analyticOrderNatAt f c = 0` by convention and the trailing coefficient
is `0`, so the inequality reads `0 ≤ 0` through `Real.log 0 = 0` rather than the mathematical
`-∞ ≤ -∞`. -/
theorem le_circleAverage_log_norm (hf : AnalyticOnNhd ℂ f (closedBall c |r|)) (hr : r ≠ 0) :
    analyticOrderNatAt f c * Real.log r + Real.log ‖meromorphicTrailingCoeffAt f c‖ ≤
      circleAverage (fun z ↦ Real.log ‖f z‖) c r := by
  rw [hf.meromorphicOn.circleAverage_log_norm hr,
    hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf c (by simp)) (by simp), Int.cast_natCast]
  have hsum : 0 ≤ ∑ᶠ u, (divisor f (closedBall c |r|) u : ℝ) * Real.log (r * ‖c - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall c |r|
    · refine mul_nonneg (mod_cast hf.divisor_nonneg u) ?_
      rcases eq_or_ne u c with rfl | huc
      · simp
      · rw [mem_closedBall, dist_comm, dist_eq_norm] at hu
        have hpos : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huc.symm)
        rw [← Real.log_abs]
        exact Real.log_nonneg (by simpa [← div_eq_mul_inv, abs_div, one_le_div hpos] using hu)
    · simp [hu]
  linarith

/-- **Sub-mean-value inequality for `log ‖f‖`** (Jensen's inequality at a nonvanishing centre).
If `f` is analytic on a neighbourhood of `closedBall c |r|` and `f c ≠ 0`, then
`Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c r`. -/
theorem log_norm_le_circleAverage_log_norm (hf : AnalyticOnNhd ℂ f (closedBall c |r|))
    (hfc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hord : analyticOrderNatAt f c = 0 := by
      by_contra hne
      exact hfc (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne)
    have htrail : meromorphicTrailingCoeffAt f c = f c :=
      (hf c (mem_closedBall_self (abs_nonneg r))).meromorphicTrailingCoeffAt_of_ne_zero hfc
    simpa [hord, htrail] using hf.le_circleAverage_log_norm hr

end AnalyticOnNhd

/-! ### Example

For the polynomial `f z = z - 1` on `closedBall 0 4` one may take `M = 5`, since
`‖w - 1‖ ≤ 5 = 5 ‖f 0‖` on `sphere 0 4`, so `f` has at most `log 5 / log 2` zeros in
`closedBall 0 2`. -/

