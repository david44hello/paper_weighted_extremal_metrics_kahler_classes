/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Lebesgue.Indicator of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Field.Basic
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.NNReal

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Lebesgue integrals of indicators

On a null-measurable set `K`, the lower Lebesgue integral of `‖1_s - 1_t‖ₑ` is at most the
measure of `(s ∆ t) ∩ K`: the integrand is the indicator of the symmetric difference. For a step
function `∑ᵢ 1_{Aᵢ} cᵢ` over finitely many pairwise disjoint measurable sets, the lower Lebesgue
integral of `‖∑ᵢ 1_{Aᵢ} cᵢ‖ₑ ^ r`, `r > 0`, is `∑ᵢ ‖cᵢ‖ₑ ^ r μ(Aᵢ)`; for a single null-measurable
set `s`, the integral of `‖1_s c‖ₑ ^ r` is `‖c‖ₑ ^ r μ(s)`. In particular `∫ |1_s|ᵖ = μ s` for
`p > 0`.

For countably many pairwise disjoint measurable sets `Qᵢ` and a function `g`, at most one of the
pieces `1_{Qᵢ} g` is nonzero at each point. So for `0 < r` and `0 < p` the `ℓʳ` sum of the pieces
satisfies `(∑' i, ‖1_{Qᵢ} g‖ₑ ^ r) ^ (p / r) = 1_{⋃ i, Qᵢ} ‖g‖ₑ ^ p`, and its lower Lebesgue
integral is the integral of `‖g‖ₑ ^ p` over `⋃ i, Qᵢ`.

## Main statements

* `TauCeti.setLIntegral_mul_enorm_indicator_sub_indicator`: a weighted integral of the distance
  between real indicators equals the integral of the weight on their symmetric difference.
* `MeasureTheory.Measure.setLIntegral_enorm_indicator_one_sub_le`: on `K`, the `L¹` distance
  between the indicators of `s` and `t` is at most the measure of `(s ∆ t) ∩ K`.
* `MeasureTheory.lintegral_enorm_rpow_sum_indicator_const`: the integral of the `r`-th power of
  the norm of a step function over pairwise disjoint sets.
* `MeasureTheory.lintegral_enorm_rpow_indicator_const`: the integral of the `r`-th power of the
  norm of a constant times the indicator of one set.
* `MeasureTheory.lintegral_enorm_rpow_indicator_one`: `∫ |1_s|ᵖ = μ s` for `p > 0`.
* `TauCeti.eNorm_indicator_rpow`: `‖1_s g‖ₑ ^ r = 1_s ‖g‖ₑ ^ r` for `0 < r`.
* `TauCeti.rpow_tsum_eNorm_indicator_rpow`, `TauCeti.lintegral_rpow_tsum_eNorm_indicator_rpow`:
  the `ℓʳ` sum of the pieces of a function on pairwise disjoint sets, pointwise and integrated.
-/

public section

namespace TauCeti

open Function _root_.MeasureTheory Set
open scoped ENNReal symmDiff

section Pieces

variable {α ι F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]

/-- For `0 < r`, the `r`-th power of `‖1_s g‖ₑ` is the indicator of `s` applied to `‖g‖ₑ ^ r`. -/
theorem eNorm_indicator_rpow (s : Set α) (g : α → F) {r : ℝ} (hr : 0 < r) (x : α) :
    ‖s.indicator g x‖ₑ ^ r = s.indicator (fun y => ‖g y‖ₑ ^ r) x := by
  by_cases hx : x ∈ s <;> simp [hx, ENNReal.zero_rpow_of_pos hr]

end Pieces

end TauCeti
