/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Meromorphic.Divisor of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Divisors and orders of meromorphic functions

Divisor values record finite meromorphic orders, while local finiteness controls sums over
their support.

At a point `z ∈ U`, Mathlib's `MeromorphicOn.divisor f U` evaluates to
`(meromorphicOrderAt f z).untop₀`, while zero counts of analytic functions are stated in terms of
`analyticOrderNatAt f z`. The comparison identifies the local multiplicity; in particular the
divisor vanishes where `f` is analytic and nonzero, with no meromorphy hypothesis. Local
finiteness also gives finite divisor support on subsets of compact sets and bounded regions whose
closures lie in the meromorphic domain. For whole-space divisors, it makes norm sublevels
of support finite and bounds sums over their subsets by the corresponding closed-ball count.

## Main results

* `MeromorphicOn.divisor_eq_analyticOrderNatAt` — at a point where `f` is analytic, the divisor
  reads `analyticOrderNatAt f z`.
* `MeromorphicOn.inter_support_analyticOrderNatAt_subset_support_divisor`,
  `AnalyticOnNhd.support_divisor_eq`, and `AnalyticOnNhd.support_divisor_univ_eq` — support
  relations between `analyticOrderNatAt f` and `MeromorphicOn.divisor f`.
* `AnalyticOnNhd.support_divisor_subset` — the divisor support of an analytic function is
  contained in any set containing its zeros on the domain.
* `AnalyticOnNhd.divisor_closedBall_apply` and `AnalyticOnNhd.finsum_subtype_eq_finsum_divisor` —
  on a closed ball where `f` is analytic, the divisor records the orders of the zeros in the ball,
  so order-weighted sums over those zeros are divisor sums.
* `AnalyticAt.divisor_apply_eq_zero` — the divisor vanishes where `f` is analytic and nonzero.
* `AnalyticAt.notMem_divisor_support_of_ne_zero`, `AnalyticAt.apply_eq_zero_of_divisor_ne_zero` —
  such a point is off the divisor support, so any support point where `f` is analytic is a zero.
* `AnalyticOnNhd.divisor_neg_eq_of_even` — the whole-space divisor of an even analytic function is
  even.
* `MeromorphicOn.divisor_norm_sublevel_finite` — finitely many support points occur in each
  norm sublevel over a proper normed field.
* `AnalyticOnNhd.tsum_divisor_subtype_le_sum_closedBall` — a support-subset multiplicity sum
  is bounded by the containing closed-ball count.
* `MeromorphicOn.meromorphicOrderAt_eq_of_divisor_eq` — equal divisors determine equal finite
  meromorphic orders.
* `MeromorphicOn.zero_lt_divisor_iff_of_analyticAt` — at a point of analyticity and finite order,
  the divisor is positive exactly at a zero.
* `MeromorphicOn.coe_divisor_eq_meromorphicOrderAt` and
  `AnalyticOnNhd.coe_divisor_eq_meromorphicOrderAt` — at a point of finite meromorphic order in
  `U` (in particular on a preconnected set where `f` is analytic and nonzero somewhere), the
  divisor agrees with `meromorphicOrderAt`.
* `AnalyticOnNhd.one_le_divisor_of_eq_zero` and `AnalyticOnNhd.divisor_apply_eq_zero_iff` — on a
  preconnected set where `f` is analytic and somewhere nonzero, the divisor is at least `1` at
  every zero and vanishes exactly off the zeros.
* `AnalyticOnNhd.single_restrict_le_divisor` — the divisor of an analytic function dominates the
  restricted singleton at any zero of finite order.
* `MeromorphicOn.divisor_finite_inter_support_of_isCompact` — finite divisor support on a
  subset of a compact set in the meromorphic domain.
* `MeromorphicOn.divisor_finite_inter_support` — finite divisor support on a bounded region
  whose closure lies in the meromorphic domain.
* `MeromorphicOn.divisor_congr_nhdsNE` and `Filter.EventuallyEq.divisor_eq` — divisor congruence
  from punctured-neighbourhood or neighbourhood-of-set germ equality.
* `MeromorphicOn.negPart_divisor_apply_eq_toNat` — the pole divisor `(divisor f U)⁻ z` is the
  pole order `(-divisor f U z).toNat`.
* `MeromorphicOn.negPart_divisor_apply_eq_zero_iff` and
  `MeromorphicOn.toNat_neg_divisor_apply_eq_zero_iff` — at `z ∈ U`, `(divisor f U)⁻ z = 0`, or
  equivalently `(-divisor f U z).toNat = 0`, iff `0 ≤ meromorphicOrderAt f z`.
* `MeromorphicOn.toNat_neg_divisor_deriv` — a pole of order `k` of `f` is a pole of order `k + 1`
  of `deriv f`, and `deriv f` has no other poles.
* `Function.Periodic.divisor` — a period of `f` is a period of its divisor on the whole space.
* `MeromorphicOn.divisor_neg`, `AnalyticOnNhd.negPart_divisor_add_right`, and
  `AnalyticOnNhd.negPart_divisor_add_left` — invariance of divisors under negation and of pole
  divisors under adding an analytic function (without meromorphicity hypotheses on the other
  summand).
-/

public section

/-- At a point `z ∈ U` where a function meromorphic on `U` is analytic, its divisor on `U`
equals its order of vanishing `analyticOrderNatAt f z`. This includes a point near which `f`
vanishes identically: there the analytic order is infinite and both sides read `0`.

The divisor is defined through `meromorphicOrderAt`, while zero counts of analytic functions are
stated through `analyticOrderNatAt`; this lemma translates between the two, so that a statement
about divisor values of a function analytic on `U` becomes one about its orders of vanishing. It
says nothing at a pole, where `f` is not analytic. -/
theorem MeromorphicOn.divisor_eq_analyticOrderNatAt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜} {z : 𝕜}
    (hm : MeromorphicOn f U) (hf : AnalyticAt 𝕜 f z) (hz : z ∈ U) :
    divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [hm.divisor_apply hz, hf.meromorphicOrderAt_eq, analyticOrderNatAt]
  cases analyticOrderAt f z <;> simp

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {U R K : Set 𝕜}


