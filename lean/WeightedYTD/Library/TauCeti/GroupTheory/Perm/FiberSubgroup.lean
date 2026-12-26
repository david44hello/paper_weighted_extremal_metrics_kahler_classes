/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.GroupTheory.Perm.FiberSubgroup of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.SetTheory.Cardinal.Finite
public import WeightedYTD.Library.TauCeti.GroupTheory.Perm.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Support.Finset.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Permutations preserving the fibers of a map

Given `f : α → ι`, the permutations `σ` of `α` with `f (σ a) = f a` for every `a` form a subgroup
of `Equiv.Perm α`, here called `TauCeti.fiberSubgroup f`.  This file records that subgroup, the
transpositions it contains, the behaviour of the construction under conjugation, composition and
pairing two maps, the unions of fibers it preserves, its description for the two summands of
`α ⊕ β` as the image of `Equiv.Perm.sumCongrHom` (`TauCeti.fiberSubgroup_isLeft`), the criteria
for it to be trivial, at most a transposition, and a point stabilizer, and the isomorphism
restricting a fiber-preserving permutation to each fiber,

`fiberSubgroup f ≃* ∀ i, Equiv.Perm {a // f a = i}`,

together with the two formulas reading that isomorphism, and its inverse, through a family of
equivalences `{a // f a = i} ≃ β i` of the fibers, which is how a concrete description of the
fibers is fed into it.

For finite `α` the cosets of `fiberSubgroup f` are the rearrangements of `f`: the coset of `g`
records the map `f ∘ g⁻¹`, and this identifies `Equiv.Perm α ⧸ fiberSubgroup f`, equivariantly,
with the maps `α → ι` having fibers of the same sizes as those of `f`
(`TauCeti.quotientFiberSubgroupEquiv`).  When the fibers of `f` are the rows of a tabloid this is
the description of the tabloids as the row-colourings of `α`, and the fixed points of a
permutation `π` on the cosets are the rearrangements `c` with `c ∘ π = c`
(`TauCeti.card_fixedPoints_quotient_fiberSubgroup`).

Splitting off the fiber over one value `y`, a fiber-preserving permutation is a permutation of
that fiber together with a fiber-preserving permutation of its complement
(`TauCeti.subtypeCongrEquivFiberSubgroup`), so the order of `fiberSubgroup f` is the factorial of
the size of that fiber times the order of the fiber subgroup of the complement
(`TauCeti.natCard_fiberSubgroup_eq_factorial_mul`).

The order of `fiberSubgroup f` is the product of the factorials of the fiber sizes
(`TauCeti.natCard_fiberSubgroup`).  Summing these orders over all colourings `α → ι`, each
weighted by a function of its fiber sizes, therefore gives `(card α)!` times the sum of the weight
over the fiber-size functions of total `card α` (`TauCeti.sum_natCard_fiberSubgroup_smul`), the
orbit-stabilizer count that averages power sums over the symmetric group.  Since every function
`ι → ℕ` of total `k` is the fiber-size function of a colouring of `Fin k`, there are at most
`card ι ^ k` of them (`Finset.card_piAntidiag_univ_le`).

Mathlib already studies these permutations, but through the domain action of `Equiv.Perm α` on
`α → ι`: `DomMulAct.stabilizerMulEquiv` is the same isomorphism stated on
`(MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ f)ᵐᵒᵖ`.  The `ᵈᵐᵃ`/`ᵐᵒᵖ` wrapping makes it awkward to use
where the object of interest is a subgroup of `Equiv.Perm α` itself, as it is for the row and
column groups of a Young tableau; `fiberSubgroup` is that subgroup.  The two presentations are
identified by `fiberSubgroupMulEquivStabilizer`, and the isomorphism above is Mathlib's
`DomMulAct.stabilizerMulEquiv` transported along it. Through it, the orbit-stabilizer theorem says
that the number of rearrangements `f ∘ σ` of `f` times the order of `fiberSubgroup f` is
`(Nat.card α)!` (`TauCeti.natCard_orbit_mul_natCard_fiberSubgroup`).
-/

public section

namespace TauCeti

variable {α ι κ : Type*}

section Count

open Finset

variable [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **Every distribution of the points of `α` among the colours is the fiber-size function of some
colouring**: a function `d : ι → ℕ` with total `card α` is `i ↦ #{a | f a = i}` for some
`f : α → ι`. -/
theorem exists_forall_card_filter_eq {d : ι → ℕ} (hd : ∑ i, d i = Fintype.card α) :
    ∃ f : α → ι, ∀ i, #{a | f a = i} = d i := by
  -- label the points of `α` by the points of `Σ i, Fin (d i)` and colour each by its block
  let e := Fintype.equivOfCardEq (show Fintype.card α = Fintype.card (Σ i, Fin (d i)) by
    simp [hd])
  refine ⟨fun a => (e a).1, fun i => ?_⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (e.subtypeEquiv fun a => Iff.rfl :
      {a // (e a).1 = i} ≃ {x : Σ i, Fin (d i) // x.1 = i}),
    Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]

end Count

end TauCeti
