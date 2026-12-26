/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Data.Fin.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Basic results about finite ordinal types

This file collects elementary facts about finite ordinal types, including the classification of
permutations of `Fin 2`, the consecutive pair `(castSucc i, succ i)` that is the extreme pair
`(0, n)` of `Fin (n + 1)`, sums of indices and of reversed indices, indicator sums indexed by
`Fin n`, the final value of a partial product, sums of families vanishing beyond an index, the
signed count `Fin.card_filter_lt_sub_card_filter_gt` of indices above versus below `i : Fin N`,
and the cyclic index arithmetic of `Fin 3`.

`Fintype.sum_ite_eq` evaluates a sum whose indicator compares two elements of the index type.
When the comparison is instead between a natural number and the `Fin.val` of the index — as it is
whenever a family is indexed by `ℕ` and summed over `Fin n` — the index may fall outside the
range, so the value is a `dite` rather than a plain application.

## Main results

* `Equiv.Perm.eq_one_or_swap_fin_two` and `Equiv.Perm.univ_fin_two`: every permutation of
  `Fin 2` is the identity or the transposition, and these form the set of all permutations;
  so a function of a pair that is invariant under the swap is invariant under every permutation
  (`Equiv.Perm.apply_comp_fin_two`).
* `TauCeti.forall_cons_swap_eq_zero_iff`: vanishing of the final coordinates after swapping
  coordinate zero with coordinate `d` in a vector built with `Fin.cons`.
* `Fin.sum_univ_eq_sum_castLE_add`: a sum over `Fin n` of a family vanishing beyond `i`
  splits as its sum over the first `i` indices plus its value at `i`.
* `Fin.rev_finRotate_rev` and `Fin.rev_finRotate_symm`: reversal carries forward rotation to
  backward rotation and conversely.
* `Fin.finRotate_rev_finRotate_rev`: negation modulo `n`, written as `i ↦ finRotate n i.rev`, is
  an involution.
* `Fin.finRotate_neg_finRotate`: negation modulo `n` reverses the rotation, `-(i + 1) + 1 = -i`.
* `Fin.coe_finRotate_pow`: a power of the rotation `finRotate n` adds its exponent modulo `n`;
  `Fin.coe_finRotate_of_add_one_lt` is the step away from the last index, where no wrapping occurs.
* `Fin.iterate_finRotate_apply`: the same for the iterates `(finRotate n)^[k]`.
* `Fin.forall_iff_forall_mod`: a statement about every `i : Fin n` is one about every `i % n`,
  `i : ℕ`.
* `Fin.finRotate_pow_apply_zero`: the `k`-th power of `finRotate (n + 1)` sends `0` to `k`.
* `Fin.coe_finRotate_pow_rev_lt_iff`: reversal followed by rotation by `n` keeps the first `n`
  indices of `Fin (n + m)` among themselves.
* `Fin.coe_finRotate_eq_ite`: the value of `finRotate n` on any `Fin n`, with wrap-around
  determined by whether the index plus one equals `n`.
* `Fin.finCongr_finRotate`: transport along an equality of lengths commutes with rotation.
* `Fin.finRotate_ofNat`: reading natural times modulo `k`, `finRotate k` moves to the next time;
  `Fin.image_range_ofNat_eq_image_univ`: at least `k` consecutive times visit every entry of a
  tuple of length `k`.
* `Finset.sum_range_const_sub_succ`: the sum of a reversed initial segment of natural numbers.
* `Fin.sum_val_eq_choose_two`: the sum of the values of `Fin n` is `n.choose 2`.
* `Fin.sum_rev_castLE`: the sum of the values of a reversed embedded finite ordinal.
* `Fin.succ_eq_one_iff`, `Fin.succ_eq_last_iff_add_one_eq_zero`,
  `Fin.succ_add_one_of_add_one_ne_zero`: cyclic successor endpoint identities on `Fin n`.
* `Fin.castLE_last`: the last index of an initial segment embeds as the specified endpoint.
* `Fin.castAdd_ne_natAdd`, `Fin.natAdd_ne_castAdd`: the first `m` and the last `n` indices of
  `Fin (m + n)` are distinct.
* `Fin.natAdd_comp_finProdFinEquiv_injective`: listing `Fin n × Fin k` as `Fin (n * k)` after
  the first `m` indices is injective.
* `Fin.map_partialProd`, `Fin.comp_partialProd`: applying a monoid homomorphism entrywise commutes
  with `Fin.partialProd` (`Fin.map_partialSum` and `Fin.comp_partialSum` for `Fin.partialSum`).
* `Fin.forall_eq_prod_Iio_iff`, `Fin.forall_eq_sum_Iio_iff`: a family on `Fin k` is the family of
  partial products (sums) over `Finset.Iio` of `f` exactly when it starts at `1` (`0`) and each
  step multiplies by (adds) the corresponding value of `f`.
* `Fin.partialProd_one`, `Fin.partialSum_one`: the first partial product (sum) of a tuple in a
  monoid is its first entry.
* `Fin.partialProd_last_eq_mul_tail`, `Fin.partialProd_last_eq_init_mul`: the final partial
  product of a tuple in a monoid, split at its first or its last entry.
* `Fin.castSucc_add_one_of_ne_last`, `Fin.castSucc_sub_one_of_ne_zero`: how `Fin.castSucc`
  interacts with the cyclic successor and predecessor.
* `Fin.castSucc_last_add_one`: adding one to the penultimate index gives the last index.
* `Fin.zero_sub_one_eq_last`, `Fin.neg_one_eq_last`: subtracting one from `0`, or negating one,
  gives the last index.
* `Fin.succ_sub_one_eq_castSucc`: subtracting one from `i.succ` gives `i.castSucc`.
* `Fin.eq_castSucc_last_or_eq_last`: an index `≥ n` of `Fin (n + 2)` is the penultimate or the
  last one.
* `Fin.exists_succ_succ_eq`: the indices `> 1` of `Fin (n + 2)` are the double successors.
* `Fin.exists_orderHom_succAbove_eq`: each `l.succAbove` has a monotone retraction on the
  indices different from `l`.
* `Fin.last_ne_zero`, `Fin.castSucc_last_ne_zero`, `Fin.castSucc_last_ne_one`, `Fin.last_ne_one`:
  the last and penultimate indices differ from `0` and `1` in the nondegenerate cases.
* `Fin.sum_univ_eq_zero_add_last_add_sum_erase`: a sum over `Fin (n + 1)` with its first and last
  summands split off.
* `Fin.natCast_ne_zero`: the cast of a natural number `0 < a < n` to `Fin n` (under
  `open Fin.NatCast`) is nonzero.
* `Fin.val_one_of_two_le`: the element `1` of `Fin m` has value `1` once `2 ≤ m`.
* `Fin.two_mul_val_lt_two_mul_add_one` and `Fin.two_mul_val_add_one_lt_two_mul_add_one`: the
  indices `2 * k` and `2 * k + 1`, for `k : Fin ℓ`, lie in `Fin (2 * ℓ + 1)`.
* `Fin.insertNth_insertNth`: two insertions into a tuple commute, up to reindexing by `succAbove`
  and `predAbove`; the dual of Mathlib's `Fin.removeNth_removeNth_eq_swap`.
* `Fin.insertNth_append_castAdd` and `Fin.insertNth_append_natAdd`: insertion into either block
  of an appended tuple, used to compute faces of cross products of cubes.
* `Fin.predAbove_succ_succAbove`: `Fin.predAbove p` inverts `p.succ.succAbove`, the
  counterpart of Mathlib's `Fin.predAbove_succAbove` for `p.castSucc.succAbove`.
* `Fin.val_succAbove`: the value of `p.succAbove i`, read off the comparison of `i` with `p`.
* `Fin.castSucc_le_succAbove`: `p.succAbove i` lies weakly above `i.castSucc`.
* `Fin.val_predAbove`: the value of `p.predAbove i`, read off the comparison of `i` with `p`.
* `Fin.natAdd_succAbove_castAdd` and `Fin.natAdd_succAbove_natAdd`: skipping a point of the
  second block of `Fin (n + (m + 1))`, on either block.
* `Fin.finRotate_succ_eq_succ_succAbove` and `Fin.finRotate_succ_succAbove_of_ne`: the cyclic
  successor of `Fin (n + 1)` against the embeddings `Fin.succ` and `i.succ.succAbove` of `Fin n`,
  as used when a new entry is inserted into a cyclic sequence.
* `Fin.finRotate_castSucc`: the cyclic successor of a non-last index `i.castSucc` is `i.succ`.
* `Fin.eq_succ_or_eq_castSucc_or_eq_succAbove`: every index of `Fin (n + 1)` is `i.succ`,
  `i.castSucc`, or a value `i.succ.succAbove k` with `k ≠ i`.
* `Fin.ite_even_comp_finRotate_symm`: rotating a tuple of even length alternating between two
  entries swaps the two entries.
* `Fin.succAbove_adjacent_cases`: the positions `p` of `Fin (n + 1)` cyclically adjacent to
  `p.succAbove i`.
* `Fin.swap_castSucc_succ_succAbove`: the transposition of `k.castSucc` and `k.succ` exchanges the
  embeddings of `Fin n` skipping either of them.
* `Fin.card_filter_prod_succAbove`: a count of pairs in `Fin (n + 1)` split at a point in each
  coordinate.
* `Fin.val_orderSucc_of_lt` and `Fin.orderSucc_eq_self_of_not_lt`: the order successor of `Fin n`
  read off the value, below and at the top element.  Mathlib's `Fin.orderSucc_castSucc` and
  `Fin.orderSucc_last` state the same thing in the `castSucc`/`last` normal form; these are the
  versions keyed on the inequality `i + 1 < n`.
* `Fin.insertNth_castAdd_comp_castAdd`, `Fin.insertNth_castAdd_apply_natAdd`,
  `Fin.insertNth_natAdd_apply_castAdd` and `Fin.insertNth_natAdd_comp_natAdd`: the entries of a
  tuple indexed by `Fin ((k + 1) + (l + 1))` after inserting an entry into one of the two blocks.
* `Fin.Ioo_eq_empty_of_le_two` and `Fin.eq_empty_of_subset_Ioo_of_le_two`: open intervals in
  `Fin n`, and hence finsets inside them, are empty when `n ≤ 2`.
* `Fin.partialProd_last_eq_prod_ofFn` and `Fin.partialSum_last_eq_sum_ofFn`: the final partial
  product (sum) is the ordered product (sum) of all the entries, in any monoid.
* `Fin.partialProd_last`: the final partial product is the product of all the entries.
* `Fin.partialSum_last`: the final partial sum is the sum of all the entries.
* `Fin.last_mul_partialProd`: the last entry times the final partial product of the initial
  segment is the product of all the entries of a tuple in a commutative monoid.
* `Fin.apply_last_mul_inv_mul_partialProd_last`: in a group, for a tuple `y` and an element `g`,
  `y (last n) * (g * partialProd y (last (n + 1)))⁻¹ = (g * partialProd (init y) (last n))⁻¹`,
  that is, the last entry of `y` cancels on the left of the inverse of `g` times the final partial
  product.
* `Fin.partialProd_contractNth_castSucc`: multiplying two adjacent entries of a tuple does not
  change its final partial product.
* `Fin.prod_contractNth_castSucc` and `Fin.sum_contractNth_castSucc`: multiplying (adding) two
  adjacent entries of a tuple does not change the product (sum) of all its entries.
* `TauCeti.add_one_ne_self`: adding one in `Fin n` is nontrivial when `2 ≤ n`.
* `TauCeti.add_one_add_one_ne_self`: adding one twice in `Fin n` is nontrivial when `3 ≤ n`;
  `TauCeti.sub_one_ne_self` and `TauCeti.add_one_ne_sub_one` are the companions for subtraction.
* `TauCeti.apply_eq_apply_zero_of_add_one`: a function on `Fin (n + 1)` unchanged by adding one
  is constant.
* `TauCeti.eq_add_one_or_eq_add_two_fin_three`: a distinct index of `Fin 3` is one of the two
  shifts of the other.
* `TauCeti.funext_fin_three`: two functions on `Fin 3` agreeing at an index and at its two shifts
  are equal.
* `TauCeti.add_one_add_one_fin_three`, `TauCeti.add_one_add_two_fin_three`,
  `TauCeti.add_two_add_one_fin_three` and `TauCeti.add_two_add_two_fin_three`: the shifts by `1`
  and `2` compose cyclically in `Fin 3`.
* `TauCeti.sum_fin_three_rotate`: a sum over `Fin 3` read off starting from an arbitrary index.
* `TauCeti.neg_one_pow_val_add_one`: for `n` even, adding one in `Fin n` flips the sign `(-1) ^ ·`
  read off the value.
* `TauCeti.sum_ite_val_add`: a sum against the indicator of `b = k + j` picks out the summand at
  `b - j`, or vanishes when there is no such index.
* `TauCeti.sum_ite_eq_val` and `TauCeti.sum_ite_val_eq`: the case `j = 0`, a sum against the
  indicator of `b = k` picks out the summand at `b`.
* `TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff`: listing blocks consecutively orders their
  entries lexicographically.
* `TauCeti.exists_foldl_eq_of_parent`: a decreasing parent table gives paths from its root.
* `TauCeti.notMem_Ioo_castSucc_succ`: a monotone `Fin` family has no value strictly between
  consecutive entries.
* `TauCeti.twoBlockPartition`, `TauCeti.twoBlockPartition_apply`,
  `TauCeti.card_twoBlockPartition_zero`, and `TauCeti.card_twoBlockPartition_one`: the two-block
  ranking of `Fin m` into sizes `r` and `m - r`.
* `Fin.exists_succ_lt_lt_castSucc`: a `Fin` family in a linear order that starts above a level,
  ends below it and never equals it drops below the level at some step.
* `Antitone.eq_of_mem_Ioo_of_mem_Icc_fin`: for an antitone `Fin` family, the open interval between
  two consecutive values meets the closed interval of no other step.
* `Fin.append_init_castLE`, `Fin.append_init_zero`, `Fin.append_init_last`,
  `Fin.append_init_eq_or_eq`, `Fin.forall_append_init_castSucc_succ`: two chains with a common
  point glue to the chain `Fin.append (Fin.init x₁) x₂`, whose endpoints, points and steps are
  those of the two chains.
* `TauCeti.exists_mem_Icc_castSucc_succ`: consecutive closed intervals cover the interval
  between the first and last values of any `Fin` family with at least two entries.
* `TauCeti.univ_eq_Iic_union_Ici_union_iUnion_Icc_castSucc_succ`: in a linear order, the two outer
  rays of a `Fin` family and the consecutive closed intervals cover the whole order.
* `TauCeti.apply_zero_le_of_forall_mem_range`, `TauCeti.le_apply_last_of_forall_mem_range`: points
  that lie in the range of a monotone `Fin` family lie between its first and last values.
* `TauCeti.apply_fin_eq_of_val_eq`: evaluating a dependent family indexed by `Fin (f i)` at equal
  outer indices and finite ordinals with equal underlying values gives the same value.
-/

public section

namespace Fin

/-- The value of `p.succAbove i`: the value of `i` below `p`, and one more from `p` on. -/
theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  unfold succAbove
  split_ifs <;> simp_all [lt_def]

/-- Skipping a point of the second block of `Fin (n + (m + 1))` fixes the first block. -/
@[simp]
theorem natAdd_succAbove_castAdd {n m : ℕ} (j : Fin (m + 1)) (k : Fin n) :
    (natAdd n j).succAbove (castAdd m k) = castAdd (m + 1) k := by
  ext
  simp only [val_succAbove, val_castAdd, val_natAdd]
  have := k.isLt
  split_ifs <;> omega

/-- Skipping a point of the second block of `Fin (n + (m + 1))` is skipping it in that block. -/
@[simp]
theorem natAdd_succAbove_natAdd {n m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (natAdd n j).succAbove (natAdd n i) = natAdd n (j.succAbove i) := by
  ext
  simp only [val_succAbove, val_natAdd]
  split_ifs <;> omega

/-! ### Inserting an entry into a tuple indexed by a sum of two blocks -/

/-- Inserting `x` at a slot `i` of the first block of `Fin ((k + 1) + (l + 1))` and restricting to
that block is inserting `x` at `i` into the restriction of `y` to its first `k` entries. -/
theorem insertNth_castAdd_comp_castAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) :
    (fun a : Fin (k + 1) => insertNth (α := fun _ => α)
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y (castAdd (l + 1) a)) =
      insertNth (α := fun _ => α) i x
        (fun b : Fin k => y (Fin.cast (show k + (l + 1) = k + 1 + l by omega)
          (castAdd (l + 1) b))) := by
  rw [eq_insertNth_iff]
  refine ⟨insertNth_apply_same _ _ _, funext fun b => ?_⟩
  have : (castAdd (l + 1) (i.succAbove b) : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (castAdd (l + 1) b)) := by
    ext
    simp only [val_castAdd, val_succAbove, val_cast]
  simp only [removeNth, this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the first block of `Fin ((k + 1) + (l + 1))` leaves the entries of
the second block as the corresponding entries of `y`, shifted down by one. -/
@[simp]
theorem insertNth_castAdd_apply_natAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) (b : Fin (l + 1)) :
    insertNth (α := fun _ => α) (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y
      (natAdd (k + 1) b) =
      y (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
  have : (natAdd (k + 1) b : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove, val_cast]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the second block of `Fin (k + (l + 1))` leaves the entries of the
first block as the corresponding entries of `y`. -/
@[simp]
theorem insertNth_natAdd_apply_castAdd {α : Type*} {k l : ℕ} (i : Fin (l + 1)) (x : α)
    (y : Fin (k + l) → α) (a : Fin k) :
    insertNth (α := fun _ => α) (natAdd k i : Fin (k + l + 1)) x y
      (castAdd (l + 1) a) = y (castAdd l a) := by
  have : (castAdd (l + 1) a : Fin (k + l + 1)) =
      (natAdd k i : Fin (k + l + 1)).succAbove (castAdd l a) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot `i` of the second block of `Fin (k + (l + 1))` and restricting to that
block is inserting `x` at `i` into the restriction of `y` to its last `l` entries. -/
theorem insertNth_natAdd_comp_natAdd {α : Type*} {k l : ℕ} (i : Fin (l + 1)) (x : α)
    (y : Fin (k + l) → α) :
    (fun b : Fin (l + 1) => insertNth (α := fun _ => α)
      (natAdd k i : Fin (k + l + 1)) x y (natAdd k b)) =
      insertNth (α := fun _ => α) i x (fun c : Fin l => y (natAdd k c)) := by
  rw [eq_insertNth_iff]
  refine ⟨insertNth_apply_same _ _ _, funext fun c => ?_⟩
  have : (natAdd k (i.succAbove c) : Fin (k + l + 1)) =
      (natAdd k i : Fin (k + l + 1)).succAbove (natAdd k c) := by
    ext
    simp only [val_natAdd, val_succAbove]
    split_ifs <;> omega
  simp only [removeNth, this, insertNth_apply_succAbove]

end Fin

namespace Equiv.Perm

/-- A permutation of `Fin 2` is either the identity or the transposition. -/
theorem eq_one_or_swap_fin_two (e : Equiv.Perm (Fin 2)) :
    e = 1 ∨ e = Equiv.swap 0 1 := by
  by_cases h0 : e 0 = 0
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · apply Fin.eq_one_of_ne_zero
      intro h1
      exact Fin.zero_ne_one (e.injective (h1.trans h0.symm)).symm
  · right
    have h0' : e 0 = 1 := Fin.eq_one_of_ne_zero _ h0
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h0'
    · have h1 : e 1 = 0 := by
        by_contra h
        have h1' : e 1 = 1 := Fin.eq_one_of_ne_zero _ h
        exact Fin.zero_ne_one (e.injective (h1'.trans h0'.symm)).symm
      simpa using h1

/-- The permutations of `Fin 2`, as a finite set, are the identity and the transposition. -/
theorem univ_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} := by
  classical
  ext e
  simpa using e.eq_one_or_swap_fin_two

end Equiv.Perm


