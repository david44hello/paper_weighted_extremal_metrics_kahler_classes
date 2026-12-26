/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Algebra.Order.Field.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Inequalities in ordered fields

This file records a bound on a sum of two reciprocals in a linearly ordered field. It turns a lower
bound on a reciprocal sum `1 / b + 1 / c` with `b ≤ c` into an upper bound on the smaller
denominator `b`; the classifications of sorted triangle-group signatures use it to bound their
second parameter.

It also records an a priori bound from a difference of two quadratic penalties
`b² / (2τ) - a² / (2τ₀)` with `τ < τ₀`: if `a ≤ R + b`, a bound on this difference bounds `a`.
This is the arithmetic behind the equicoercivity of penalized energies in Moreau–Yosida
regularization.

It records that for `0 < d`, `0 < a` and `e < a`, the time `d * e / a` lies strictly before `d`;
this is where a timed piece of duration `d` running across `[0, a]` reaches `e`.

It also records how to remove a term `ε * C` from a bound valid for every `ε ∈ (0, δ₀]`, that a
bound `a * r ^ 2 * t ≤ C` for every `r > 0` with `0 < a` forces `t ≤ 0`, and how to transfer
bounds from maximizers of `f + εw` when the barrier `w` is bounded above.

Finally, it records the rescaling identity `q |q x - m| = q² |x - m / q|` for `q > 0`, which
converts between the two usual forms of an approximation `x ≈ m / q`.

It also records a perturbation bound for quotients, `|x / a - y / b| ≤ 2 (e + y δ) / b` when
`(1 - δ) b ≤ a ≤ b`, `δ ≤ 1 / 2` and `|x - y| ≤ e`, the comparison
`2 t / (t² + ρ²) ≤ (2 t / r) (2 r / (r² + ρ²))` for `0 < t`, `0 < r ≤ ρ`, which compares the
profiles `2 t / (t² + ρ²)` of two scales `t` and `r` outside the radius `r`, and the clearing
bound `a * b ≤ 1` from `a ≤ (1 + b)⁻¹` for `0 ≤ b`, the identity `min 1 y * max 1 y⁻¹ = 1` for
`0 < y`, and an error-budget bound: if `0 ≤ ε`, `0 < K` and `K` dominates `a + b` then
`ε / (2 K) * a + b * (ε / (2 K)) ≤ ε / 2`. It also records the absorption bound
`C (K₀ + N) ≤ 2 C (1 + γ) (K + N)` from `K₀ + N = K + γ N + 2 β e H`, `H ≤ C (K₀ + N)` and
`2 C β e H ≤ H / 2`, together with the bookkeeping bound
`C (M + N P + N) ≤ C (1 + P) (M + N)` for nonnegative `C`, `M` and `P`.

It records that `(b - a)⁻¹ ≤ 2 / b` for `0 < b` and `2 a < b`, and that
`a / ((b - a) b) ≤ 2 a / b²` for `0 ≤ a` and `2 a < b`, the form in which a kernel estimate
`a / ((b - a) b)` outside a disc of radius `a` becomes an inverse-square bound.

Finally, it records a polynomial barrier bound: if `r ≤ M`, `0 < ε`, `1 ≤ c` and `n` is larger
than `M / ε`, then the barrier `ε * (c * (1 + n ^ 2))` exceeds `r`.

It also records that `|p| * (C₀ * (Lam / lam)) ≤ A` follows from
`|p| ≤ A / (C₀ + 1) * (lam / Lam)`, the choice of exponent range in an estimate where `p` is
multiplied by a constant `C₀` times a ratio `Lam / lam` of ellipticity bounds.

It records that a quotient `p / q` with `0 < q` is bounded by `c` in absolute value once
`|p| ≤ c q` (`TauCeti.abs_div_le_of_abs_le`).

It further records the power inequality `L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)`
from `L / (2 r) < m + 1`, which bounds the volume of a convex set containing a ball and a point.

It also records how to bound a sum `U + Y` from `U ≤ 2 Z + 2 M² Y` and `c / 2 * Y ≤ a Z + b W`:
solve the second estimate for `Y` and substitute it into the first.

It also records that the normalized position `(c - a) / (b - a)` of a point `c ∈ [a, b]` lies in
`[0, 1]`, also when the interval is degenerate, and that for a finite family of nonnegative
elements the sum `1 + ∑ i ∈ s, (x i)⁻¹` is positive and bounds each reciprocal `(x j)⁻¹`.
Finally, a nonnegative quantity bounded by `A / t ^ k` with `0 < t` forces `0 ≤ A`, and for
nonnegative elements in a linearly ordered semifield the bounded-metric gauge `t ↦ t / (1 + t)` is
nonnegative, strictly below `1`, monotone, subadditive, subhomogeneous under factors `≥ 1`, and
zero only at `0`; it also reflects the strict order on `[0, ∞)`
(`TauCeti.div_one_add_lt_div_one_add_iff`) and is comparable to `min 1 t`:
`min 1 t / 2 ≤ t / (1 + t) ≤ min 1 t`. For `0 ≤ w` the truncation `w / (1 + ε w)` lies between
`0` and `w` when `0 ≤ ε`, and below `1 / ε` when `0 < ε`.
Finally, `C x² ≤ F x` with `0 < C` and `x, F ≥ 0` gives `x ≤ F / C`, the last step of an energy
estimate.

It also records the quadratic absorption bound `S ≤ ((M + B) / q + 1) * P` from
`q * S ^ 2 ≤ B * P ^ 2 + M * S * P` for positive `q` and nonnegative `B`, `M`, `P`.

## Main results

* `TauCeti.mul_le_iff_bounds`: characterize `a * t ≤ b` by the lower or upper bound on `t`
  determined by the sign of `a`, including the zero-coefficient case.
* `TauCeti.le_of_forall_mem_Ioc_mul_le`: if `a ≤ m + ε * C` for every `ε ∈ (0, δ₀]`, then
  `a ≤ m`.
* `TauCeti.add_le_of_le_affine_sub`: an affine quadratic interpolation bound above its initial
  value forces the corresponding endpoint lower bound.
* `TauCeti.nonpos_of_forall_pos_mul_sq_mul_le`: if `0 < a` and `a * r ^ 2 * t ≤ C` for every
  `r > 0`, then `t ≤ 0`.
* `BddAbove.le_of_forall_pos_exists_add_mul_le`: transfer a bound at maximizers of
  `f + εw` to `f` when `w` is bounded above.
* `TauCeti.one_div_add_one_div_le_two_div`: for `0 < b ≤ c`, the sum `1 / b + 1 / c` is at most
  `2 / b`.
* `TauCeti.le_of_sq_div_sub_sq_div_le`: an upper bound on `a` from `a ≤ R + b` and an upper bound
  on `b² / (2τ) - a² / (2τ₀)`, for `0 < τ < τ₀`.
* `TauCeti.pos_of_mem_Ioo_neg_one_div`: if `t ∈ (-1 / s, 1 / s)` then `0 < s`.
* `TauCeti.mul_div_lt_self`: `d * e / a < d` for `0 < d`, `0 < a` and `e < a`.
* `TauCeti.mul_abs_mul_sub_eq_sq_mul_abs_sub_div`: `q |q x - m| = q² |x - m / q|` for `q > 0`.
* `TauCeti.abs_div_sub_div_le`: `|x / a - y / b| ≤ 2 (e + y δ) / b` for a relative perturbation
  `(1 - δ) b ≤ a ≤ b` of the denominator with `δ ≤ 1 / 2` and `|x - y| ≤ e`.
* `TauCeti.two_mul_div_add_sq_le_mul`: `2 t / (t² + ρ²) ≤ (2 t / r) (2 r / (r² + ρ²))` for
  `0 < t` and `0 < r ≤ ρ`.
* `TauCeti.min_one_mul_max_one_inv`: `min 1 y * max 1 y⁻¹ = 1` for `0 < y`.
* `TauCeti.mul_le_one_of_le_inv_one_add`: `a * b ≤ 1` for `0 ≤ b` and `a ≤ (1 + b)⁻¹`.
* `TauCeti.pow_five_lt_of_mul_div_le`: `ε ^ 5 < g` from `0 < ε`, `ε * n ^ 2 < M`,
  `0 < D ≤ n ^ 2` and `ε ^ 2 * ε ^ 2 * (M / D) ≤ g`.
* `TauCeti.sub_mul_mul_one_add_sq_neg_of_lt`: the strict inequality
  `r - ε * (c * (1 + n ^ 2)) < 0` for `r ≤ M`, `0 < ε`, `1 ≤ c` and `M / ε < n`.
* `TauCeti.sub_div_sub_mem_Icc`: `(c - a) / (b - a) ∈ [0, 1]` for `c ∈ [a, b]`.
* `TauCeti.one_add_sum_inv_pos`, `TauCeti.inv_le_one_add_sum_inv`: for nonnegative `x i`,
  `0 < 1 + ∑ i ∈ s, (x i)⁻¹` and `(x j)⁻¹ ≤ 1 + ∑ i ∈ s, (x i)⁻¹` for `j ∈ s`.
* `TauCeti.nonneg_of_le_div_pow`: `0 ≤ A` from `0 ≤ a` and `a ≤ A / t ^ k` with `0 < t`.
* `TauCeti.div_mul_add_mul_div_le_half`: `ε / (2 K) * a + b * (ε / (2 K)) ≤ ε / 2` when
  `0 ≤ ε`, `0 < K` and `a + b ≤ K`.
* `TauCeti.inv_sub_le_two_div`: `(b - a)⁻¹ ≤ 2 / b` for `0 < b` and `2 a < b`.
* `TauCeti.div_sub_mul_le_two_mul_div_sq`: `a / ((b - a) b) ≤ 2 a / b²` for `0 ≤ a` and
  `2 a < b`.
* `TauCeti.mul_pow_le_two_pow_mul_succ_mul_pow`: `L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) *
  (r / 2) ^ n)` for `0 < r`, `1 ≤ n` and `L / (2 r) < m + 1`.
* `TauCeti.add_le_mul_add_mul_of_le_of_le`: `U + Y ≤ (2 + (2 M² + 1) (2 / c) (a + b)) (Z + W)` from
  `U ≤ 2 Z + 2 M² Y` and `c / 2 * Y ≤ a Z + b W`.
* `TauCeti.le_two_mul_of_le_add_mul`: `J ≤ 2 * Y` from `J ≤ Y + X * J`, `X ≤ 1 / 2` and `0 ≤ J`.
* `TauCeti.le_div_of_le_add_mul`: `x ≤ R / (1 - c)` from `x ≤ R + c * x` and `c < 1`.
* `TauCeti.exists_pos_le_mul_and_mul_lt_mul_inv`: choosing a uniform cutoff constant `c > 0`
  yielding both `δ ≤ cutoff` and `M * L < weight * δ⁻¹` from `δ ≤ c / L`.
* `TauCeti.ciSup_le_two_mul_of_le_add_mul`: the same absorption for the supremum of a bounded
  nonnegative family `Φ` with `Φ i ≤ X + c * Φ (f i)` and `c ≤ 1 / 2`.
* `TauCeti.div_one_add_nonneg`, `TauCeti.div_one_add_lt_one`, `TauCeti.div_one_add_le_one`,
  `TauCeti.div_one_add_mono`, `TauCeti.div_one_add_add_le`, `TauCeti.mul_div_one_add_mul_le`,
  `TauCeti.div_one_add_eq_zero_iff`: nonnegativity, unit bound, monotonicity, subadditivity,
  scaling bound, and zero characterization of the gauge `t / (1 + t)` for `0 ≤ t`.
* `TauCeti.div_one_add_mul_nonneg`, `TauCeti.div_one_add_mul_le_self`,
  `TauCeti.div_one_add_mul_le_one_div`: for `0 ≤ w`, the truncation `w / (1 + ε w)` lies between
  `0` and `w` when `0 ≤ ε`, and is at most `1 / ε` when `0 < ε`.
* `TauCeti.two_mul_sq_inv_mul_lt_one_iff`: `2 * (r ^ 2)⁻¹ * t < 1` iff `t < r ^ 2 / 2` for `r ≠ 0`.
* `TauCeti.exists_mem_Ioo_zero_one_sub_ne_intCast`: every element `r` of a linearly ordered field
  admits `δ ∈ (0, 1)` such that `r - δ` is not an integer.
* `TauCeti.ne_intCast_of_mem_Ioo_zero_one`, `TauCeti.neg_ne_intCast_of_mem_Ioo_zero_one`: neither
  an element of `(0, 1)` nor its negation is an integer.
* `TauCeti.ne_intCast_of_mem_Ioo_neg_one_zero`: an element of `(-1, 0)` is never an integer.
* `TauCeti.ne_mul_intCast_of_mem_Ioo`: for `0 < p`, an element of `(p m, p (m + 1))` is not an
  integer multiple of `p`.
* `TauCeti.add_mul_div_le_add`: `t + m * M / t ≤ m + M` for `0 < t` and `m ≤ t ≤ M`.
* `TauCeti.mul_le_sq_div_of_add_mul_le`: `a * b ≤ c ^ 2 / (4 * k)` for `0 < k` and
  `0 ≤ a + k * b ≤ c`.
* `TauCeti.le_div_of_mul_sq_le_mul`: `x ≤ F / C` from `C x² ≤ F x` for `0 < C`, `0 ≤ F` and
  `0 ≤ x`, the last step of an energy estimate.
* `TauCeti.le_div_of_mul_sq_le`: `N ≤ Q * D / c` from `c G² ≤ D N` and `N² ≤ Q G²` for `0 < c` and
  `0 ≤ Q, D, N`, the arithmetic of a Lipschitz estimate.
* `TauCeti.strictMonoOn_add_inv`: the sum of an element and its inverse increases on `Set.Ici 1`.
-/

public section

namespace TauCeti

/-- A nonnegative quantity bounded by `A / t ^ k` with `t > 0` forces `0 ≤ A`. -/
theorem nonneg_of_le_div_pow {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a A t : α} {k : ℕ} (ht : 0 < t) (h : a ≤ A / t ^ k) (ha : 0 ≤ a) : 0 ≤ A := by
  simpa using (le_div_iff₀ (pow_pos ht k)).1 (ha.trans h)

end TauCeti

