/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Data.Fin.Tuple.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Order.Interval.Set.Fin
import WeightedYTD.Library.TauCeti.Data.Fin.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Insertions and appends in tuples

The positions `k.castSucc` and `k.succ` of `Fin (m + 1)` are adjacent: each one skips the other
to land on `k` (`Fin.succAbove_castSucc_self`, `Fin.succAbove_succ_self`). This file reads off
the entry of an insertion at one of them in the other position, and compares updating the two
insertions there. It also shows how `Fin.snoc` interacts with reindexing along a map extended to
send the last position to the last position. The image of an initial segment under `Fin.cons`
is obtained by inserting the first entry into the corresponding image for the tail.
Dropping the first entries of a tuple corresponds to `List.drop` on its list of entries.
Inserting an entry commutes with dropping the first or last entry away from the insertion
(`Fin.tail_insertNth_succ`, `Fin.init_insertNth_castSucc`) and with contracting two adjacent
entries away from it (`Fin.contractNth_castSucc_castSucc_insertNth_succ`,
`Fin.contractNth_succ_castSucc_insertNth_castSucc`).
A tuple of length three is determined by its three entries. A tuple in a sum type that starts on
the left and ends on the right steps from left to right, and does so exactly once if it never
steps back from right to left. Finally, a tuple can be built by finite dependent choice, each
entry chosen relative to the set of the earlier ones.

## Main results

* `Fin.insertNth_castSucc_apply_succ` and `Fin.insertNth_succ_apply_castSucc`: after inserting at
  one of two adjacent positions, the other position holds the `k`-th entry of the tuple.
* `Fin.update_insertNth_castSucc`: inserting at `k.castSucc` and updating `k.succ` is inserting at
  `k.succ` and updating `k.castSucc`.
* `Fin.snoc_comp_snoc_castSucc_comp`: reindexing along `g` and then appending agrees with
  appending and then reindexing along the extension of `g` that fixes the last position.
* `Fin.tail_contractNth_succ`, `Fin.init_contractNth_castSucc`: contracting two adjacent entries
  away from the first (last) one commutes with dropping the first (last) entry.
* `Fin.snoc_comp_swap_castSucc`: exchanging two entries other than the last one commutes with
  appending.
* `Fin.cons_comp_swap_succ`: exchanging two entries other than the first one commutes with
  prepending.
* `Fin.tail_tail_comp_swap_zero_one`: exchanging the first two entries leaves
  `Fin.tail (Fin.tail a)` unchanged.
* `Fin.tail_snoc`: dropping the first entry commutes with appending a last one.
* `Fin.tail_single_zero`, `Fin.tail_single_succ`: dropping the first entry of `Pi.single i x`
  gives the zero tuple for `i = 0` and `Pi.single j x` for `i = j.succ`.
* `Fin.snoc_tail_comp_rev`: appending the first entry to the reversed tail reverses the tuple.
* `Fin.contractNth_castSucc_comp_rev`: contracting two adjacent entries commutes with reversing
  the tuple, up to reversing the operation.
* `Fin.init_comp_rev`: dropping the last entry of the reversed tuple is reversing the tail.
* `Fin.init_cons`: dropping the last entry commutes with prepending a first one.
* `Fin.snoc_self_zero_succ`: in `q 0, …, q n, q 0`, the entry after the `i`-th is `q (i + 1)`.
* `Fin.forall_snoc_eq_iff_snoc_eq`: appending one entry to each of two tuples gives the same
  equality pattern exactly when the old patterns agree and the new entries repeat the same
  positions.
* `Fin.update_append_castAdd`, `Fin.update_append_natAdd`: updating an entry of `Fin.append u v`
  updates the corresponding entry of `u` or of `v`.
* `Fin.append_comp_swap_castAdd`, `Fin.append_comp_swap_natAdd`: exchanging two entries of
  `Fin.append u v` exchanges the corresponding entries of `u` or of `v`.
* `Fin.comp_append`, `Fin.comp_append_comp_cast`, `Fin.comp_cast_comp_cast`: postcomposing an
  appended (or casted appended) tuple with a function, and collapsing nested `Fin.cast`
  precompositions.
* `Fin.append_comp_finSumFinEquiv`, `Fin.sumElim_comp_finSumFinEquiv_symm`: converting between
  `Fin.append` and `Sum.elim` across `finSumFinEquiv`.
* `Fin.append_single_zero`, `Fin.append_zero_single`: padding `Pi.single` on the right or left by
  `0` reindexes `Pi.single` by `Fin.castAdd` or `Fin.natAdd`.
* `Fin.append_inj`: `Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v'`.
* `Fin.append_zero_zero`, `Fin.append_eq_zero_iff`: the concatenation of two tuples is zero
  exactly when both tuples are zero.
* `Fin.contractNth_zero_cons`, `Fin.contractNth_succ_cons`: contracting entries of a tuple
  `Fin.cons x a`.
* `Fin.contractNth_castSucc_castSucc_snoc`, `Fin.contractNth_castSucc_last_snoc`: contracting
  entries of a tuple `Fin.snoc a x`.
* `Fin.init_contractNth_castSucc_last`: contracting the last two entries and dropping the last
  one drops the last two entries.
* `Fin.contractNth_last`: contracting at the last position drops the last entry.
* `Fin.contractNth_castSucc_castSucc_apply_last` and `Fin.contractNth_castSucc_last_apply_last`:
  the last entry of a contraction.
* `Fin.contractNth_castSucc_eq_update_removeNth_succ`: contracting the entries `j` and `j + 1`
  is deleting entry `j + 1` and then overwriting entry `j` by the contraction.
* `Fin.update_removeNth_succ_eq_removeNth_castSucc`: deleting entry `j + 1` and then overwriting
  entry `j` by the deleted entry is deleting entry `j`.
* `Fin.contractNth_castSucc_eq_removeNth_succ_of_apply_succ_eq_one`,
  `Fin.contractNth_castSucc_eq_removeNth_castSucc_of_apply_castSucc_eq_one`: multiplying two
  adjacent entries one of which is `1` deletes that entry.
* `Fin.contractNth_castSucc_const`: contracting two adjacent entries of a constant tuple.
* `Fin.contractNth_castSucc_insertNth_castSucc`: inserting an entry before entry `j` and
  contracting the two overwrites entry `j` by the contraction.
* `Fin.contractNth_castSucc_window_apply`: contracting two adjacent entries inside a window of
  consecutive entries is contracting them in the whole tuple.
* `Fin.contractNth_castSucc_castAdd_apply_castAdd`, `Fin.contractNth_castSucc_castAdd_apply_natAdd`,
  `Fin.contractNth_castSucc_natAdd_apply_castAdd`, `Fin.contractNth_castSucc_natAdd_apply_natAdd`:
  contracting inside one of the two blocks of a tuple of length `p + q + 1` contracts inside that
  block and leaves the other block unchanged.
* `Fin.insertNth_apply_zero_of_ne_zero`, `Fin.insertNth_apply_last_of_ne_last`: inserting away
  from the first (last) position keeps the first (last) entry.
* `Fin.insertNth_apply_of_ne_fin_two`: in a pair, inserting at one position puts the single entry
  of the tuple at the other one.
* `Fin.contractNth_castSucc_insertNth_succ_castSucc`: contracting the two steps of a path that
  meet at an inserted vertex.
* `Fin.removeNth_succ_cons`: deleting an entry of `Fin.cons x a` other than the first deletes
  the corresponding entry of `a`.
* `Fin.removeNth_comp`: deleting an entry commutes with applying a function to every entry.
* `Fin.insertNth_one_ne_zero`: inserting the entry `1` gives a nonzero tuple.
* `Fin.injective_apply_zero_one_two`: a tuple of length three is determined by its entries.
* `Fin.injective_comp_succAbove_of_eq` and `Fin.range_comp_succAbove_of_eq`: if `b p = b q`,
  deleting the entry at `p` or at `q` gives an injective tuple in the same cases, and does not
  change the set of entries.
* `Fin.exists_isLeft_castSucc_and_isRight_succ`: a tuple in `α ⊕ β` from the left summand to the
  right one steps from left to right somewhere.
* `Fin.exists_isRight_castSucc_and_isLeft_succ_or_monotone`: a tuple in `α ⊕ β` either steps from
  right to left somewhere or never leaves the right summand once it has entered it.
* `Fin.existsUnique_isLeft_castSucc_and_isRight_succ`: a tuple in `α ⊕ β` from the left summand to
  the right one that never steps back steps from left to right exactly once.
* `Fin.comp_succ_succAbove_comp_predAbove`: when adjacent entries at `p.castSucc` and `p.succ`
  agree, deleting `p.succ` via `p.succ.succAbove` and pulling back along `p.predAbove` recovers the
  tuple.
* `Fin.insertNth_comp_succAbove_eq_comp_swap`: inserting `f i.castSucc` at `i.succ.succ` and
  deleting `i.castSucc.castSucc` swaps the entries of `f` at `i.castSucc` and `i.succ`.
* `Fin.ofFn_drop_eq_drop_ofFn`: dropping the first `s` entries of a tuple is `List.drop s` of
  its list of entries.
* `Fin.exists_tuple_forall_image_Iio`: finite dependent choice, building a tuple each of whose
  entries is chosen relative to the set of the earlier entries.
* `Fin.range_fin_two`: the range of a pair `u : Fin 2 → α` is `{u 0, u 1}`.
-/

public section

namespace Fin

variable {m : ℕ} {α : Sort*}

/-- Exchanging the entries `j.succ` and `k.succ` of `Fin.cons z c` is prepending `z` to `c` with
the entries `j` and `k` exchanged. -/
theorem cons_comp_swap_succ {n : ℕ} (z : α) (c : Fin n → α) (j k : Fin n) :
    cons z c ∘ Equiv.swap j.succ k.succ = cons z (c ∘ Equiv.swap j k) := by
  funext i
  refine cases ?_ (fun i ↦ ?_) i
  · simp [Equiv.swap_apply_of_ne_of_ne, (succ_ne_zero j).symm, (succ_ne_zero k).symm]
  · rw [Function.comp_apply, ← (succ_injective n).map_swap j k i]
    simp

/-- Swapping the first two entries of a tuple of length at least two leaves `Fin.tail (Fin.tail a)`
unchanged. -/
@[simp]
theorem tail_tail_comp_swap_zero_one {n : ℕ} (a : Fin (n + 2) → α) :
    tail (tail (a ∘ Equiv.swap 0 1)) = tail (tail a) :=
  funext fun r => by
    simp [tail, Equiv.swap_apply_of_ne_of_ne (succ_ne_zero _) (succ_succ_ne_one r)]

/-- Reversing `a` and dropping the last entry is reversing the tail of `a`. -/
theorem init_comp_rev {α : Type*} {n : ℕ} (a : Fin (n + 1) → α) :
    init (a ∘ rev) = tail a ∘ rev := by
  funext i
  simp [init, tail, rev_castSucc]

end Fin


