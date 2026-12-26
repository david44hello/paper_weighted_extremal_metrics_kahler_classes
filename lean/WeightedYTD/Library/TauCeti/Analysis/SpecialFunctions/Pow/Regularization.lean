/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.SpecialFunctions.Pow.Regularization of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Real powers used in quadratic regularizations

This file records elementary facts about the regularization `(a ^ 2 + t) ^ e` as `t → 0⁺`.
They provide convergence when `a ≠ 0` or the exponent is nonnegative, and domination for
nonpositive exponents.
For a positive regularization parameter the corresponding powers of a norm are continuous,
including at the origin.

## Main declarations

* `TauCeti.continuousAt_sq_add_rpow`: for `a ≠ 0` or `0 ≤ e`, the regularized power is
  continuous in the regularization parameter at zero.
* `TauCeti.tendsto_sq_add_rpow`: a quadratically regularized real power converges as the
  regularization parameter tends to zero from above.
* `TauCeti.sq_add_rpow_le`: for a nonpositive exponent, the regularized power is bounded by its
  value at zero.
* `TauCeti.norm_sq_add_rpow_div_two_le`: `(‖x‖ ^ 2 + c) ^ (q / 2) ≤ ‖x‖ ^ q` for `c ≥ 0`,
  `q ≤ 0` and `‖x‖ ≠ 0`.
* `TauCeti.continuous_norm_sq_add_rpow`: for `c > 0`, `x ↦ (‖x‖ ^ 2 + c) ^ q` is continuous.
-/

public section

namespace TauCeti

open Filter Topology

/-- If `a ≠ 0`, `t ≥ 0`, and `e ≤ 0`, then the regularized power `(a ^ 2 + t) ^ e` is bounded by
its value at `t = 0`. -/
theorem sq_add_rpow_le {a : ℝ} (ha : a ≠ 0) {t : ℝ} (ht : 0 ≤ t) {e : ℝ} (he : e ≤ 0) :
    (a ^ 2 + t) ^ e ≤ (a ^ 2 + 0) ^ e :=
  Real.rpow_le_rpow_of_nonpos (by simpa using sq_pos_of_ne_zero ha) (by linarith) he

/-! ### Regularizations of a norm -/

section Norm

/-- For `c ≥ 0`, `q ≤ 0` and `‖x‖ ≠ 0`, the regularized power `(‖x‖ ^ 2 + c) ^ (q / 2)` is at
most `‖x‖ ^ q`. -/
theorem norm_sq_add_rpow_div_two_le {E : Type*} [SeminormedAddCommGroup E] {c : ℝ} (hc : 0 ≤ c)
    {x : E} (hx : ‖x‖ ≠ 0) {q : ℝ} (hq : q ≤ 0) : (‖x‖ ^ 2 + c) ^ (q / 2) ≤ ‖x‖ ^ q :=
  (sq_add_rpow_le hx hc (by linarith)).trans_eq
    (by rw [add_zero, Real.sq_rpow_div_two (norm_nonneg x)])

end Norm

end TauCeti
