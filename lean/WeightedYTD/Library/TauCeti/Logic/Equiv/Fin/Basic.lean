/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Logic.Equiv.Fin.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring
import WeightedYTD.Library.TauCeti.Data.Fin.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Equivalences for finite indices and consecutive blocks of natural numbers

The equivalence omitting the last finite index embeds preceding indices by `Fin.castSucc`.
The quotient-remainder equivalence identifies a natural number with a block number and a
position inside that block. This file records the induced block permutations and compatibility
of nested blocks with the finite-product indexing equivalence.
It also concatenates two finite blocks with the second block read in reverse order, and splits
the first pair off a doubly indexed family listed pair by pair through `finProdFinEquiv`, and
splits `Fin n` as `Fin (n - r) ⊕ Fin r` with the initial block of `r` indices moved to the end. The
index `finProdFinEquiv (i, c)` of `Fin (l * n)` lies among the first `k * n` exactly when `i < k`,
and is then the index `finProdFinEquiv (i, c)` of `Fin (k * n)`.

It also concatenates two finite blocks with the second block read in reverse order. For two
blocks of equal length, laid out as the bottom and the top row of a rectangle and read
counterclockwise around it, exchanging the two blocks reverses the concatenated order, and
reversing each block is reversing the concatenated order followed by a rotation by one block.
Finally, `TauCeti.apply_comp_finCycle` iterates a single-step rotation rule (`Fin.cons` to
`Fin.snoc`) along `finCycle`, and `TauCeti.apply_comp_finCycle_of_anticyclic` specializes it to
anticyclic functions.
`TauCeti.finProdFinTwoEquiv` identifies `Fin (2 ^ n) × Fin 2` with `Fin (2 ^ (n + 1))`.
`TauCeti.homotopyIndexEquiv` splits `Fin (n + 1) × Fin (n + 2)` into off-diagonal, diagonal, and
superdiagonal pairs.
`TauCeti.iterateProd` iterates maps `G k × α → G (k + 1)` to `G 0 × (Fin k → α) → G k`, appending
one entry of the tuple at each step, and `TauCeti.iterateProdEquiv` does the same for equivalences.
`Fin.option_elim'_comp_finSuccEquiv` recovers a tuple from its first entry and tail.
`Fin.divNat_finProdFinEquiv` reads back the first component of `finProdFinEquiv (a, b)` with
`Fin.divNat`.
-/

public section

namespace TauCeti

/-- The family `(b (0, 0), b (0, 1), b (1, 0), b (1, 1), …)` of a doubly indexed family, listed
pair by pair through `finProdFinEquiv`, splits off its first pair. -/
theorem comp_finProdFinEquiv_symm_succ {α : Type*} {m : ℕ} (b : Fin (m + 1) × Fin 2 → α) :
    (fun r : Fin (2 * (m + 1)) ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (m + 1)) r))) =
      Matrix.vecCons (b (0, 0)) (Matrix.vecCons (b (0, 1))
        (fun r : Fin (2 * m) ↦
          (b ∘ Prod.map Fin.succ id) (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)))) := by
  ext r
  refine Fin.cases ?_ (fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r) r
  · congr 1
    ext <;> simp [Fin.coe_divNat, Fin.coe_modNat]
  · congr 1
    ext <;> simp [Fin.coe_divNat, Fin.coe_modNat, fun k ↦ Nat.lt_succ_of_le (Nat.mod_le 1 k)]
  · simp only [Matrix.cons_val_succ]
    congr 1
    ext <;> simp [Fin.coe_divNat, Fin.coe_modNat] <;> omega

end TauCeti


