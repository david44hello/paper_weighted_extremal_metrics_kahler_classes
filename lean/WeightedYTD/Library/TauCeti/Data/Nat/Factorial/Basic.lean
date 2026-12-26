/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Data.Nat.Factorial.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Nonvanishing factorials and falling-factorial bounds

The factorial of a natural number is nonzero. Registering this fact as an instance
also lets `NeZero.charZero` infer nonvanishing of factorials cast to characteristic-zero
scalars, so constructions requiring an invertible factorial apply automatically there.

The file also records `Nat.sq_eq_descFactorial_two_add`, the expansion `n ^ 2 = (n)₂ + n` of a
square into falling factorials, which converts second factorial moments into second moments;
`Nat.pow_succ_le_descFactorial_succ_add`, `n ^ (k + 1) ≤ (n)_{k + 1} + ((k + 1).choose 2) * n ^ k`,
the pairwise-collision upper bound on `n ^ (k + 1) - (n)_{k + 1}`;
`Nat.six_pow_mul_factorial_le_factorial_two_mul_add_one`, `6 ^ n * n ! ≤ (2 * n + 1)!`, the
termwise comparison of the power series of `x * exp (x ^ 2 / 6)` and `sinh x`;
`Nat.factorial_succ_sq_le_four_pow_mul_factorial_two_mul`, `((n + 1)!)² ≤ 4 ^ n * (2 * n)!`, the
termwise comparison that sums moment bounds `((n + 1)!)² aⁿ` against the series of `cosh`;
`Nat.pow_three_le_two_mul_descFactorial_three`, `n ^ 3 ≤ 2 * (n)₃` for `6 ≤ n`, comparing the
number of triples of `n` elements with the number of injective ones;
`Nat.pow_three_le_factorial`, `n ^ 3 ≤ n !` for `6 ≤ n`;
`Nat.factorial_le_pow_sub_one`, `n ! ≤ n ^ (n - 1)`;
`Nat.pow_dvd_factorial_of_mul_le`, the elementary divisibility `p ^ m ∣ j!` whenever `p * m ≤ j`
and `0 < p`;
`Nat.factorial_add_mul_factorial_add_le`, `(s + j)! * (s + j)! ≤ (2 * s + j)! * j !`, which bounds
products of factorials in double hypergeometric series;
`Nat.factorial_add_le_two_pow_mul_factorial_mul_factorial`, `(k + n)! ≤ 2 ^ (k + n) * k ! * n !`,
which splits the factorial of a sum at the cost of a geometric factor;
`Nat.ascFactorial_two_mul_le_pow_add`, `n (n + 1) ⋯ (n + 2k - 1) ≤ (n + k) ^ (2k)`, the inequality
of arithmetic and geometric means for a rising factorial of even length;
`Nat.factorial_div_mul_factorial_div_dvd`, `(i / d)! * (j / d)! ∣ ((i + j) / d)!`;
`Nat.dvd_factorial_sub_one_add_one`, `n ∣ (n - 1 + 1)!` for `n ≠ 0`, which exhibits `n!` as a
factorial of the form `(i + 1)!` divisible by `n`; and
`Nat.succ_dvd_factorial_succ_div_factorial`, `N + 1 ∣ (N + 1)! / n !` for `n ≤ N`, used to clear
denominators in linear combinations of `ξ ^ n / n!`.
-/

public section

namespace TauCeti

/-- Natural factorials are nonzero, also enabling automatic nonvanishing of their
casts to characteristic-zero scalars. -/
instance instNeZeroFactorial {n : ℕ} : NeZero n.factorial :=
  ⟨Nat.factorial_ne_zero n⟩

end TauCeti

