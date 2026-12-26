/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Data.Fintype.BigOperators of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Data.Nat.Factorial.BigOperators

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Products and sums over finite types

`Fintype.prod_sumLex_ne_inl` (`Fintype.sum_sumLex_ne_inl`) splits a product (or sum) over a
lexicographic sum of two finite types with a deleted left index into products over the remaining
left indices and all right indices.

A product (or sum) of values that are all equal to `d` on the indices satisfying `p`, and trivial
elsewhere, is `d` raised to (or scaled by) the number of such indices
(`Fintype.prod_ite_eq_pow_card`, `Fintype.sum_ite_eq_card_nsmul`).

For a finite type `ι` and finite coordinate sets `s i`, a product or sum over maps taking their
`i`th value in `s i` of a quantity depending only on two distinct coordinates counts each pair of
values once for every choice of the remaining coordinates (`Fintype.prod_piFinset_apply_apply`,
`Fintype.sum_piFinset_apply_apply`). Counting arguments use this to reduce a sum over labelled
copies of a pattern to a sum over one pair of its vertices.

More generally, any product or sum over such a box splits at one, two, or three distinct
coordinates (`Fintype.prod_piFinset_eq_prod_filter_prod_update`,
`Fintype.prod_piFinset_eq_prod_filter_prod_prod_update`,
`Fintype.prod_piFinset_eq_prod_filter_prod_prod_prod_update`, and their additive counterparts):
multiply over the maps with prescribed values at those coordinates, and then over all values of
those coordinates, substituted with `Function.update`. Telescoping arguments use this to test a
few coordinates while the others stay fixed.

Prescribing the values of the maps in such a box on a finset `I` of coordinates leaves as many
maps as the volume of the cells outside `I`
(`Fintype.card_filter_piFinset_forall_eq_of_forall_mem`), so the volume of the box is that number
times the volume of the cells on `I` (`Fintype.prod_card_eq_card_filter_piFinset_mul_prod`). The
cases of one, two and three coordinates are stated separately. The box of vectors
`r : Fin n → ℕ` with `r i ≤ i` has `n!` elements (`Fintype.card_piFinset_range_add_one`).

Splitting at a single coordinate `e` averages it out: if `G` does not see the value at `e`, the
sum of `a (f e) * G f` over a finite box (`Fintype.sum_piFinset_apply_mul_eq_zero`) or over all
maps `f` (`Fintype.sum_apply_mul_eq_zero`) vanishes as soon as `a` sums to zero. Second-moment
computations over uniformly random colorings use this to discard every term containing a coordinate
that occurs only once.

When `p` holds, `Fintype.labelDev p i v` is the indicator of `v = i` minus `1 / |ι|`. Otherwise
it is zero (`Fintype.labelDev_eq`). If the label count casts to a nonzero element of the division
ring, the deviations sum to zero over `v` (`Fintype.sum_labelDev`). In a linearly ordered division
ring each deviation has absolute value at most one (`Fintype.abs_labelDev_le_one`).
Quasirandom splitting arguments average it over all labellings.

A product or sum over maps that agree with a fixed map `f` away from `i` reduces to a product
or sum over the value at `i` (`Fintype.prod_ite_eq_update`, `Fintype.sum_ite_eq_update`).
A double sum `∑ i, ∑ k, B (update (update u i (a i)) k (c i k))` splits into its diagonal part
`∑ i, B (update u i (c i i))` and its off-diagonal part (`Fintype.sum_sum_update_update`), in
which the two updating families may be exchanged (`Fintype.sum_sum_ite_update_update_comm`).
Commutator computations for derivations acting on all arguments of a multilinear map use this.

A product or sum over maps on `Fin (n + 1)` splits over their first `n` values and their last value
(`Fintype.prod_fin_snoc`, `Fintype.sum_fin_snoc`). A product or sum over pairs in
`(α × β) × (γ × δ)` whose first coordinates satisfy `r p.1.1 p.2.1` splits over pairs in `α × γ`
satisfying `r` and both second coordinates (`Fintype.prod_filter_fst`, `Fintype.sum_filter_fst`),
and on a lexicographic product `V ×ₗ ι` over an irreflexive base `V`, a product or sum over
strictly increasing pairs `p.1 < p.2` splits into intra-cluster and inter-cluster pairs
(`Fintype.prod_filter_lt_lex`, `Fintype.sum_filter_lt_lex`). A product or sum over strictly
increasing triples of a function of the clusters that is trivial when two consecutive clusters
coincide counts each strictly increasing triple of clusters `(Fintype.card ι) ^ 3` times
(`Fintype.prod_filter_lt_lex_triple`, `Fintype.sum_filter_lt_lex_triple`).

A triple sum `∑ i, ∑ k, ∑ l, c i k l • x i k l` of a coefficient invariant under cyclic
permutations of its indices against a family whose cyclic sums `x i k l + x k l i + x l i k`
vanish is zero (`Fintype.sum_sum_sum_smul_eq_zero_of_cyclic`), in any torsion-free module over a
semiring with cancellation by nonzero scalars in which `3 ≠ 0`.

Multiplying or summing a function of the last nonzero coordinate `j` satisfying a predicate `p`
over all vectors `c : ι → k` that are nonzero on a finset `I` counts each `j` satisfying `p` and
bounding `I` from above `(|k| - 1) ^ #(insert j I) * |k| ^ #{r : ι | r < j ∧ r ∉ I}` times
(`Fintype.prod_by_last_nonzero_coord`, `Fintype.sum_by_last_nonzero_coord`), and
`Fintype.pow_card_mul_pow_card_insert_mul_pow_card_filter_lt_notMem` relates these coefficients for
a finset `I` strictly below `j` to the unconstrained coefficient
`(|k| - 1) * |k| ^ #{r : ι | r < j}`.

Repeating each index `i` of `ι` as often as `Fintype.card (κ i)` via an equivalence
`e : (Σ i, κ i) ≃ α`, the elements whose index satisfies `P` number
`∑ i with P i, Fintype.card (κ i)` (`Fintype.card_filter_equiv_sigma`).
-/

public section

open Finset

namespace Fintype

/-! ### Lexicographic sums and indicator products -/

/-! ### Products and sums over `Fintype.piFinset` boxes -/

/-! ### Label deviation -/

/-! ### Double sums over coordinate updates -/

open Function in
/-- A double sum of a function of twice updated families splits into its diagonal, where the
second update overwrites the first, and its off-diagonal part. -/
theorem sum_sum_update_update {ι P Q : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid Q]
    (B : (ι → P) → Q) (u a : ι → P) (c : ι → ι → P) :
    ∑ i, ∑ k, B (update (update u i (a i)) k (c i k)) =
      ∑ i, B (update u i (c i i)) +
        ∑ i, ∑ k, if k = i then 0 else B (update (update u i (a i)) k (c i k)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h (k : ι) : B (update (update u i (a i)) k (c i k)) =
      (if k = i then B (update (update u i (a i)) k (c i k)) else 0) +
        (if k = i then 0 else B (update (update u i (a i)) k (c i k))) := by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

open Function in
/-- In the off-diagonal part of a double sum of a function of twice updated families, the two
families may be exchanged, since updating two different slots does not depend on the order. -/
theorem sum_sum_ite_update_update_comm {ι P Q : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid Q] (B : (ι → P) → Q) (u a b : ι → P) :
    ∑ i, ∑ k, (if k = i then 0 else B (update (update u i (a i)) k (b k))) =
      ∑ i, ∑ k, (if k = i then 0 else B (update (update u i (b i)) k (a k))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne k i with rfl | hki
  · simp
  · simp only [hki, hki.symm, ↓reduceIte]
    rw [update_comm hki.symm]

/-! ### Tuples on `Fin (n + 1)` -/

/-! ### Filtered products over products and lexicographic products -/

/-! ### Cyclic triple sums -/

/-! ### Grouping vectors by last nonzero coordinate -/

/-! ### Cardinality along a sigma equivalence -/

end Fintype
