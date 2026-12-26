/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.GroupTheory.Perm.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Elementary facts about permutations

`TauCeti.sum_sign_smul_eq_zero_of_mul_swap` cancels a signed sum invariant under a fixed
transposition, for arbitrary additive commutative groups.

This file records general-purpose facts about permutations: a map intertwining two permutations
intertwines their integer powers (`Function.Semiconj.perm_zpow_right`), a transposition
preserves the complement of a set containing neither of its swapped points, an identity between
transpositions,
a permutation transporting two points outside a fixed set to another such pair,
the values of the three-cycle written as a product of two transpositions sharing a point,
a characterization of permutations with a unique fixed point, functions constant on a permutation
orbit, the orbit relation of an involution, a positive-power representative of a relation inside a
periodic orbit, a function whose difference `z ↦ c (σ⁻¹ z) - c z` joins points in the same orbit
(`Equiv.Perm.SameCycle.exists_comp_symm_sub_eq`, `Equiv.Perm.exists_comp_symm_sub_eq_sum`), the
vanishing sum of such a difference over a finite type and summation by parts along a permutation
(`Equiv.Perm.sum_comp_symm_sub_eq_zero`, `Equiv.Perm.two_mul_sum_comp_symm_sub_mul_self`), the
functions that are such differences when `σ` is a single cycle on each fibre of a map, namely those
summing to zero on every fibre (`Equiv.Perm.exists_comp_symm_sub_eq_iff_forall_sum_eq_zero`), a
transposition of the only two points of a type forming one cycle on each fibre over a
subsingleton, a permutation transported along an injection, the combination of two
permutations transported along injections with disjoint ranges, a fiber-preserving permutation
carrying one finite family to another with the same equality pattern
(`TauCeti.exists_perm_apply_eq_of_eq_iff`), the fact that a permutation
is a single cycle on each of its own orbits, the transport of its cycles along an equivalence of
types, the fact that a permutation agreeing on a set with a single cycle on it is itself a single
cycle there (`Equiv.Perm.IsCycleOn.congr`), transport of cycle quotients along conjugating
equivalences, and the factorization of an invariant function through a map on whose fibres the
permutation is a single cycle, also stated for the difference `x ↦ c (σ⁻¹ x) - c x`
(`Equiv.Perm.forall_comp_symm_sub_eq_zero_iff`), and a correction by a power of a cycle for a
permutation commuting with it. The set of points on the
cycle through `x` has `Function.minimalPeriod σ x` elements, counted by `Set.ncard`
(`Equiv.Perm.ncard_setOf_sameCycle`, and `Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle`
for a single cycle through every point), so an equivalence that sends each cycle of one
permutation onto a cycle of another preserves minimal periods
(`Equiv.Perm.minimalPeriod_eq_of_forall_sameCycle_iff`). Points over distinct classes of the cycle
quotient are distinct (`Equiv.Perm.ne_of_sameCycle_out`), the representatives `Quotient.out` of the
`⟨σ⟩`-orbits pick exactly one point on every cycle
(`Equiv.Perm.existsUnique_sameCycle_orbitRel_out`), every such class is nonempty
(`Equiv.Perm.card_sameCycle_out_pos`), and precomposing with `σ` does not change a sum over a
`σ`-orbit (`Equiv.Perm.sum_filter_sameCycle_comp`). It also identifies functions invariant under a
permutation with functions on its cycle quotient (`TauCeti.invariantColouringEquiv`). Finally, right
multiplication by `a` is a single cycle on the whole group exactly when `a` generates it
(`Equiv.isCycleOn_mulRight_univ_iff`). Alternating a signed sum over permutations a second time,
along a sign-preserving map of permutation groups, multiplies it by the number of permutations
alternated over (`TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul`), and a signed sum over the
permutations of `Fin (n + 1)` evaluated on a tuple `Fin.cons x w` expands along the slot that
receives `x` (`TauCeti.sum_sign_smul_cons_comp_eq_sum_insertNth`), or along the entry moved to the
front or to any other slot (`TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth`,
`TauCeti.sum_sign_smul_comp_eq_sum_insertNth_removeNth`). Removing a pair `{a, σ a}` from an
involution `σ` by left multiplication with `Equiv.swap a (σ a)` leaves an involution that agrees
with `σ` off the pair (`Function.Involutive.swap_mul`,
`Function.Involutive.swap_mul_apply_eq_self_or`), and multiplying back on the right recovers `σ`
(`Function.Involutive.swap_mul_mul_swap`). An involutive permutation of an infinite type has
infinitely many cycles (`Equiv.Perm.infinite_quotient_sameCycle_of_involutive`). A permutation of a
finite type sends as many points into a set as out of it
(`Equiv.Perm.card_filter_not_and_apply_eq`), the total decrease of a natural-number valued
function along it equals the total increase (`Equiv.Perm.sum_tsub_comp_eq_sum_comp_tsub`), a
permutation fixing every point except possibly one is the identity
(`Equiv.Perm.eq_one_of_forall_ne_apply_eq_self`), and a type admitting a transposition is
nontrivial (`Equiv.Perm.IsSwap.nontrivial`, `Equiv.Perm.IsSwap.two_le_card`). A transposition is
an involution (`Equiv.Perm.IsSwap.mul_self_eq_one`). A nontrivial permutation of a finite linear
order moves some element strictly upward and some element strictly downward
(`Equiv.Perm.exists_lt_apply_of_ne_one`, `Equiv.Perm.exists_apply_lt_of_ne_one`), and for any two
distinct elements `i ≠ j` of a linear order, either `σ` or `σ * Equiv.swap i j` preserves their
order (`Equiv.Perm.lt_or_mul_swap_lt`), with `(σ * Equiv.swap i j)⁻¹ = σ⁻¹ * Equiv.swap (σ i) (σ j)`
(`Equiv.Perm.mul_swap_inv`). A family relabelled along `σ⁻¹` takes at `σ a` its old value at `a`
(`Equiv.Perm.comp_inv_apply_of_apply_eq`).
-/

public section

namespace TauCeti

open Equiv Equiv.Perm

variable {α σ : Type*}

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Alternating a signed sum over the permutations of `α` a second time, along any
sign-preserving map `ext` from the permutations of `β`, only multiplies it by the number of
permutations of `β`. With `ext` the
extension of permutations of a block of indices by the identity, this is the statement that the
alternatization of a partially alternatized multilinear map is a multiple of the alternatization. -/
theorem sum_sign_smul_sum_sign_smul_eq_card_nsmul {β M : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup M] (ext : Perm β → Perm α) (hext : ∀ τ, sign (ext τ) = sign τ)
    (T : Perm α → M) :
    ∑ σ : Perm α, sign σ • ∑ τ : Perm β, sign τ • T (σ * ext τ) =
      Fintype.card (Perm β) • ∑ σ : Perm α, sign σ • T σ := by
  rw [← Finset.card_univ, ← Finset.sum_const]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight (ext τ)) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, sign_mul, hext, mul_smul, smul_comm]

/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the slot that receives
the first entry: rearranging `Fin.cons x w` by all permutations is the same as inserting `x` at
each position `j`, with sign `(-1) ^ j`, into all rearrangements of `w`. Applied to the summand of
an alternatization, this expands the alternatization along its first argument, in the manner of
the Laplace expansion of a determinant along a column. -/
theorem sum_sign_smul_cons_comp_eq_sum_insertNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (x : α) (w : Fin n → α) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (Fin.cons x w ∘ σ) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (j.insertNth x (w ∘ τ)) := by
  cases n with
  | zero => simp [Fin.insertNth_zero']
  | succ n =>
  -- Reindex by Mathlib's `decomposeFin'`: `(decomposeFin'Symm j τ⁻¹)⁻¹` sends `j` to `0` and
  -- `j.succAbove m` to `(τ m).succ`, so it rearranges `Fin.cons x w` into
  -- `j.insertNth x (w ∘ τ)`, and its sign is `(-1) ^ j * sign τ`.
  symm
  simp_rw [Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
    (decomposeFin'.symm.trans (Equiv.inv _))) _ _ fun ⟨j, τ⟩ => ?_
  have hcomp : Fin.cons x w ∘ ⇑((decomposeFin'Symm j τ⁻¹)⁻¹) = j.insertNth x (w ∘ τ) := by
    rw [Fin.eq_insertNth_iff]
    refine ⟨by simp, funext fun m => ?_⟩
    have : (decomposeFin'Symm j τ⁻¹)⁻¹ (j.succAbove m) = (τ m).succ :=
      Perm.inv_eq_iff_eq.mpr (by simp)
    simp only [Fin.removeNth, Function.comp_apply, this, Fin.cons_succ]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq,
    Equiv.inv_apply, decomposeFin'_symm]
  rw [hcomp, Perm.sign_inv, sign_decomposeFin'Symm, Perm.sign_inv, mul_smul]
  simp [Units.smul_def]

/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the entry moved to the
front: rearranging `w` by all permutations is the same as moving each entry `w j` to the front,
with sign `(-1) ^ j`, followed by all rearrangements of the remaining entries `j.removeNth w`.
This is the expansion of an alternatization along the entry placed in its first argument. -/
theorem sum_sign_smul_comp_eq_sum_cons_removeNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (w : Fin (n + 1) → α) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (w ∘ σ) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (Fin.cons (w j) (j.removeNth w ∘ τ)) := by
  cases n with
  | zero =>
    -- Both permutation groups are trivial and `Fin.cons (w 0) (Fin.removeNth 0 w) = w`.
    have h1 : ∀ σ : Perm (Fin (0 + 1)), σ = 1 := fun σ => Equiv.ext fun i => Fin.ext (by omega)
    rw [Fintype.sum_eq_single 1 (fun σ hσ => (hσ (h1 σ)).elim), Fin.sum_univ_one,
      Fintype.sum_eq_single 1 (fun σ hσ => (hσ (Subsingleton.elim _ _)).elim)]
    simp only [Perm.sign_one, Perm.coe_one, Function.comp_id, one_smul, Fin.val_zero, pow_zero]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ n =>
  -- Reindex by Mathlib's `decomposeFin'`: `decomposeFin'Symm j τ` sends `0` to `j` and `m.succ`
  -- to `j.succAbove (τ m)`, so it rearranges `w` into `Fin.cons (w j) (j.removeNth w ∘ τ)`,
  -- and its sign is `(-1) ^ j * sign τ`.
  simp_rw [Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv decomposeFin'.symm _ _ fun ⟨j, τ⟩ => ?_
  have hcomp : w ∘ decomposeFin'Symm j τ = Fin.cons (w j) (j.removeNth w ∘ τ) := by
    funext m
    cases m using Fin.cases <;> simp [Fin.removeNth]
  rw [decomposeFin'_symm, hcomp, sign_decomposeFin'Symm, mul_smul]
  simp [Units.smul_def]

/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the entry moved to an
arbitrary slot `p`: rearranging `w` by all permutations is, up to the sign `(-1) ^ p`, the same as
inserting each entry `w j` at `p`, with sign `(-1) ^ j`, into all rearrangements of the remaining
entries `j.removeNth w`. -/
theorem sum_sign_smul_comp_eq_sum_insertNth_removeNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (w : Fin (n + 1) → α) (p : Fin (n + 1)) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (w ∘ σ) =
      (-1 : ℤ) ^ (p : ℕ) • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (p.insertNth (w j) (j.removeNth w ∘ τ)) := by
  -- Precomposing with `p.cycleRange` moves the front slot to `p` and costs the sign `(-1) ^ p`.
  have h := sum_sign_smul_comp_eq_sum_cons_removeNth (fun u => g (u ∘ p.cycleRange)) w
  simp only [Function.comp_assoc, Fin.cons_comp_cycleRange] at h
  rw [← h, ← Fintype.sum_equiv (Equiv.mulRight p.cycleRange)
    (fun σ => sign (σ * p.cycleRange) • g (w ∘ ⇑(σ * p.cycleRange))) _ fun σ => rfl]
  simp only [sign_mul, Fin.sign_cycleRange, Perm.coe_mul, mul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm, Units.smul_def ((-1) ^ (p : ℕ))]
  simp

end TauCeti

/-! ### Removing a transposition from an involution -/


