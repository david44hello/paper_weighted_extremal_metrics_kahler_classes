/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Data.Finset.Inversions of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Cover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Order

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Inversions of a map on a finite set

For a map `f : α → β` between linear orders and a finite set `s ⊆ α`, the inversions of `f` on
`s` are the pairs `a < b` of elements of `s` whose order `f` reverses, `f b < f a`. When `f` is
injective, the parity of their number is the sign of the permutation of `s` obtained by comparing
the order of `s` with the order of its image `f(s)`. For a permutation `σ` of `Fin n`,
`TauCeti.sign_eq_neg_one_pow_card_inversion` identifies `(-1) ^ #(Finset.univ.inversions σ)` with
`Equiv.Perm.sign σ`.

These signs compare two orderings of the same finite set. In a signed cube totalization the edge
`S ⟶ S ∪ {a}` carries the sign `(-1) ^ #{b ∈ S | b < a}`, and reordering the indices of the cube
by `f` changes these signs by the inversion signs of `f` on the two vertices of the edge
(`Finset.neg_one_pow_card_inversions_insert`). Inversion signs are multiplicative under
composition (`Finset.neg_one_pow_card_inversions_comp`).

## Main definitions

* `Finset.inversions f s`: the pairs `(a, b)` of elements of `s` with `a < b` and `f b < f a`.

## Main results

* `Finset.inversions_univ`: on a whole finite type, the inversions are all pairs `a < b` with
  `f b < f a`.
* `Finset.prod_univ_inversions`: a product over the inversions of `f` on a whole finite type is the
  double product over all pairs `(i, j)` of the factors at the inversions, and `1` elsewhere.
* `Finset.inversions_comp_swap`: swapping adjacent entries that are in order adds their inversion
  and relabels the others.
* `Finset.mk_notMem_map_inversions_swap`: the exchanged increasing pair is absent from the
  relabelled inversions.
* `Finset.card_inversions_comp_swap_add_one`: exchanging the values at an inversion `(i, j)` with
  `i ⋖ j` removes exactly one inversion.
* `Finset.sum_lt_comp_swap`: exchanging adjacent indices in a weighted sum over ordered pairs
  replaces only their mutual contribution.
* `Finset.notMem_inversions_iff`: for an injective map, a pair `i < j` of elements of `s` is not an
  inversion exactly when `f i < f j`.
* `Finset.card_inversions_insert`: adjoining a new element `a` to `s` adds the inversions
  involving `a`.
* `Finset.card_inversions_insert_add_card_filter_lt`: for an injective map, the same comparison
  of `insert a s` with `s` as a count of elements, up to an even number.
* `Finset.neg_one_pow_card_inversions_insert`: the inversion sign of an injective map on
  `insert a s`, compared with that on `s`, is the sign relating the position of `a` in `s` to the
  position of `f a` in `f(s)`.
* `Finset.even_card_inversions_comp`: the inversion counts of `f` on `s`, of `g` on `f(s)` and of
  `g ∘ f` on `s` add up to an even number.
* `Finset.neg_one_pow_card_inversions_comp`: the inversion sign of `g ∘ f` on `s` is the product
  of the inversion signs of `f` on `s` and of `g` on `f(s)`.
* `Finset.card_inversions_map_symm`: the inverse of an equivalence `e` has as many inversions on
  `e(s)` as `e` has on `s`.
* `Finset.prod_univ_inversions_eq_comp_succAbove`: deleting the entry at `k` of a tuple splits
  a product over its inversions into the product over the inversions of the remaining entries and
  the factors at the inversions involving `k`.
* `Finset.card_univ_inversions_eq_comp_succAbove`: deleting the entry at `k` of a tuple removes
  the inversions involving `k`.
* `Finset.neg_one_pow_card_univ_inversions_comp_succAbove`: the inversion sign of a tuple compared
  with the inversion sign of the tuple with its entry at `k` deleted.
* `Finset.inversions_univ_rev`: every increasing pair is an inversion of the reversal.
* `Finset.card_univ_inversions_rev`: the reversal of `Fin n` has `n.choose 2` inversions.
* `Finset.card_univ_inversions_single`: for `c > 0`, the indicator `Pi.single l c` on `Fin n` has
  `n - 1 - l` inversions.
* `Finset.neg_one_pow_card_univ_inversions_comp_rev`: reversing an injective tuple of length `n`
  multiplies its inversion sign by `(-1) ^ n.choose 2`.
* `Equiv.Perm.inversions_swap_mul_of_lt`: swapping adjacent target values in increasing
  source order inserts exactly the inversion between their preimages.
* `Equiv.Perm.sum_inversions_inv`: inversion reindexes a weighted inversion sum by exchanging
  the images in each source pair.
* `Equiv.Perm.eq_one_of_monotone`: a monotone permutation of a finite linear order is the identity.
* `exists_covBy_inversion_of_not_monotone`: a non-monotone map on a finite linear order has an
  adjacent inversion `i ⋖ j` with `f j < f i`.
-/

public section

open Function

namespace Finset

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- The inversions of `f` on `s`: the pairs `(a, b)` of elements of `s` with `a < b` whose order
`f` reverses, `f b < f a`. -/
def inversions (f : α → β) (s : Finset α) : Finset (α × α) :=
  {p ∈ s ×ˢ s | p.1 < p.2 ∧ f p.2 < f p.1}

/-- On the whole of a finite type, the inversions of `f` are all the pairs `a < b` with
`f b < f a`. -/
theorem inversions_univ [Fintype α] (f : α → β) :
    univ.inversions f = univ.filter fun p : α × α ↦ p.1 < p.2 ∧ f p.2 < f p.1 := by
  rw [inversions, univ_product_univ]

end Finset

