/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Average.Oscillation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Integral
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.L1Space.Integrable
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Average
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Average.InnerProduct
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Mean oscillation about the average

Measuring the mean oscillation of a function about its own average rather than about a constant
`c` costs at most a factor `2`: `⨍_s ‖f - f_s‖ ≤ 2 ⨍_s ‖f - c‖`. So a bound on the oscillation
about any convenient constant gives one about the average, the form used by the John–Nirenberg
inequality. The same factor-`2` comparison holds for the `Lᵖ` deviation on a set of finite measure
(`1 ≤ p ≤ ∞`), and for the `L^γ` (`1 ≤ γ`) Bochner and lower integrals:
`∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` and `⨍_s ‖f - f_s‖^γ ≤ 2^γ ⨍_s ‖f - c‖^γ`.
In square mean this reads `∫_s ‖f - f_s‖² ≤ 4 ∫_s ‖f - c‖²` on a set of finite measure; in a real
inner product space the factor `4` drops to `1`
(`TauCeti.MeasureTheory.Integral.Average.InnerProduct`), and this also holds for the averaged square
deviation: `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²`.

Taking for `c` the average `f'_s` of `f` under a larger measure `ν' ≥ μ`, and enlarging the
measure on the right, compares the mean oscillations under the two measures:
`∫⁻_s ‖f - f_s‖ₑ^γ dμ ≤ 2^γ ∫⁻_s ‖f - f'_s‖ₑ^γ dν'`, with no integrability assumption.

In a real inner product space, the square mean oscillation about the average on a subset `t ⊆ s`
is at most the `L²` mass on `s`: `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²`. On balls of a finite-dimensional
space with an additive Haar measure, the averaged form is
`⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `t ≤ R`, with `d` the dimension,
and in any normed space of values the `γ`-th powers satisfy the same bound up to the factor `2^γ`.
If `H = Hh + Hw` on `B(c, R)`, the `L^γ` mean oscillation of `H` on `B(c, t)` is controlled by
that of `Hh` and by `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`.

## Main results

* `TauCeti.setLAverage_enorm_sub_setAverage_le`: the mean oscillation of `f` about its
  average is at most twice its mean oscillation about any constant.
* `TauCeti.eLpNorm_sub_setAverage_le`: the same factor-`2` comparison for the `Lᵖ` deviation on a
  set of finite measure, `1 ≤ p ≤ ∞`.
* `TauCeti.eLpNorm_top_sub_setAverage_le_of_ae_dist_le`: if `f` varies by at most `K` almost
  everywhere on `Ω`, then `‖f - f_s‖_{L^∞(Ω)} ≤ K` for every `s ⊆ Ω` of positive finite measure.
* `TauCeti.setLAverage_enorm_sub_const_eq_top`, `TauCeti.setLAverage_enorm_add_const_sub` and
  `TauCeti.setLAverage_enorm_add_sub_le`: the mean oscillation is infinite off integrability on a
  set of finite measure, ignores constants and is subadditive.
  `TauCeti.setLAverage_enorm_sub_const_rpow_eq_top` is the infinite case for the `p`-th order
  oscillation, `1 ≤ p`.
* `TauCeti.setLAverage_enorm_sub_setAverage_le_add_two_mul`: the mean oscillation on a set is
  Lipschitz for the `L¹` distance on that set.
* `TauCeti.setLAverage_enorm_sub_setAverage_congr_ae`,
  `TauCeti.setLAverage_enorm_const_smul_sub_setAverage`: the mean oscillation depends only on the
  a.e. class of `f` and is homogeneous.
* `TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero`: on a set of
  finite measure, a function with zero mean oscillation is a.e. equal to its average there.
* `TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage`,
  `TauCeti.setLAverage_setLAverage_enorm_sub_le`: the mean oscillation of `f` on `s` and the
  average of `‖f x - f y‖ₑ` over pairs of points of `s` agree up to a factor `2`.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le`: the square mean oscillation of `f` about its
  average is at most four times its square mean oscillation about any constant.
* `TauCeti.setIntegral_norm_sub_setAverage_le_two_mul`: `∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖`.
* `TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul`,
  `TauCeti.setLIntegral_enorm_sub_setAverage_le_two_mul`:
  `∫⁻_s ‖f - f_s‖^γ ≤ 2^γ ∫⁻_s ‖f - c‖^γ` for `1 ≤ γ`, and its case `γ = 1`, for measurable `f`.
* `TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul`:
  `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` for `1 ≤ γ`.
* `TauCeti.setLIntegral_restrict_enorm_sub_setAverage_le_two_mul`: restricting the measure to any
  set `Ω` costs at most a factor `2`, `∫_{s ∩ Ω} ‖f - f_{s ∩ Ω}‖ ≤ 2 ∫_s ‖f - f_s‖`, with no
  integrability or finiteness assumption.
* `TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_of_le`: for `1 ≤ p` and measures `ν ≤ ν'`,
  `∫⁻_s ‖f - f_{s,ν}‖ₑ^p dν ≤ 2^p ∫⁻_s ‖f - f_{s,ν'}‖ₑ^p dν'`, with no integrability assumption.
* `TauCeti.rpow_setAverage_norm_le_setAverage_norm_rpow`: Jensen's inequality
  `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ` for `γ ≥ 1`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_eq_zero`:
  `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ` for `γ ≥ 1`, with no completeness or measurability
  assumption when `c = 0` whenever the codomain is incomplete or `f` is not a.e. strongly
  measurable on `s`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le`: `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`
  for `γ ≥ 1` and a.e. strongly measurable `f` on `s`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq`:
  `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²` in a real inner product space.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset`:
  `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²` for `t ⊆ s`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_mul`:
  `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `‖g‖²` integrable on
  `B(c, R)` and `0 ≤ t ≤ R`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_mul`: for `1 ≤ γ`, `‖g‖^γ` integrable on
  `B(c, R)` and `0 ≤ t ≤ R`, `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖^γ ≤ 2^γ (R / t)^d ⨍_{B(c, R)} ‖g‖^γ`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add`: the `L^γ` mean oscillation of a
  sum `H = Hh + Hw` on `B(c, t)` is at most `2^γ 2^(γ - 1)` times that of `Hh` plus
  `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`, for `0 ≤ t ≤ R`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s : Set X}

/-- The `Lᵖ` deviation of `f` from its average over a set `s` of finite measure is at most twice
its `Lᵖ` deviation from any constant `c`: `‖f - f_s‖_{Lᵖ(s)} ≤ 2 ‖f - c‖_{Lᵖ(s)}` for
`1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sub_setAverage_le (hs : μ s ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (c : F) :
    eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s) ≤
      2 * eLpNorm (fun x ↦ f x - c) p (μ.restrict s) := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  set N := eLpNorm (fun x ↦ f x - c) p (μ.restrict s)
  rcases eq_or_ne N ∞ with hN | hN
  · simp [hN]
  -- A finite `Lᵖ` deviation from `c` makes `f` integrable on `s`, so `f_s - c` is the average of
  -- `f - c`, which Hölder's inequality bounds by `N`.
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hg : MemLp (fun x ↦ f x - c) p (μ.restrict s) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (lt_top_iff_ne_top.2 hN)
  have hfi : IntegrableOn f s μ :=
    ((hg.integrable hp).add (integrable_const c)).congr (.of_forall fun x ↦ by simp)
  have heq : (⨍ y in s, f y ∂μ) - c = ⨍ y in s, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hfi (integrableOn_const hs), setAverage_const h0 hs]
  have hcancel : μ s ^ (-(p.toReal)⁻¹) * μ s ^ (1 / p.toReal) = 1 := by
    rw [← ENNReal.rpow_add _ _ h0 hs, one_div, neg_add_cancel, ENNReal.rpow_zero]
  calc eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s)
      = eLpNorm ((fun x ↦ f x - c) - fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := by
        congr 1
        ext x
        simp [← heq]
    _ ≤ N + eLpNorm (fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := eLpNorm_sub_le hp
    _ = N + ‖⨍ y in s, (f y - c) ∂μ‖ₑ * μ s ^ (1 / p.toReal) := by
        rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (by simpa using h0),
          Measure.restrict_apply_univ]
    _ ≤ N + μ s ^ (-(p.toReal)⁻¹) * N * μ s ^ (1 / p.toReal) := by
        gcongr
        exact enorm_setAverage_le hp
    _ = 2 * N := by rw [mul_comm _ N, mul_assoc, hcancel, mul_one, two_mul]

end TauCeti
