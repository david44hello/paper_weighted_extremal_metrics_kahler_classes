/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Data.ENat.Monoid of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Data.ENat.Monoid

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Successor bounds and cancellation in extended natural numbers

Krull dimensions take values in `WithBot ℕ∞`, and a dimension formula often has the shape
`c + 1 = k` for a natural number `k`. In `WithBot ℕ∞` the inequality `c < c + 1` fails for
`c = ⊥` and `c = ⊤`, but a successor equal to a natural number rules both cases out, so `c < k`.

A successor bound in `ℕ∞` also gives a nonzero order after coercion to `WithTop ℕ∞`.

Two dimension formulas `a + b = N` and `a' + b' = N` with the same finite nonnegative total can
be compared: the first summands compare in the opposite direction to the second summands.
Additive cancellation fails in `WithBot ℕ∞` in general, because of `⊥` and `⊤`.

## Main results

* `ENat.coe_ne_zero_of_add_one_le`: a successor bound gives a nonzero extended order.
* `ENat.WithBot.lt_natCast_of_add_one_eq`: if `c + 1 = k` with `k : ℕ`, then `c < k`.
* `ENat.WithBot.le_iff_le_of_add_eq`: if `a + b = N = a' + b'` with `0 ≤ N < ⊤`, then
  `a ≤ a' ↔ b' ≤ b`.
* `ENat.WithBot.add_lt_top_of_lt_top`: `x + y < ⊤` in `WithBot ℕ∞` when `x < ⊤` and `y < ⊤`.
-/

public section

namespace ENat

/-- An extended order above a successor remains nonzero after adjoining a new top element. -/
theorem coe_ne_zero_of_add_one_le {n r : ℕ∞} (h : n + 1 ≤ r) : (r : WithTop ℕ∞) ≠ 0 := by
  have hr : (0 : ℕ∞) < r := (add_pos_of_right zero_lt_one n).trans_le h
  exact_mod_cast hr.ne'

end ENat

