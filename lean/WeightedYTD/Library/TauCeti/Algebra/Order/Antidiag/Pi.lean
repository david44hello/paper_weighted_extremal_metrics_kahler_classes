/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Algebra.Order.Antidiag.Pi of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Support, disjointness and size of function antidiagonals

`Finset.piAntidiag s n` is the finset of functions with support contained in `s` whose values sum
to `n` over `s`. Such a function therefore vanishes at every point outside `s`, and for a fixed `s`
the finsets `Finset.piAntidiag s n` are pairwise disjoint across sums `n`. For `s = univ` in a
finite type `ι` and `μ = ℕ`, the members of the antidiagonals of sums `< T` have every entry `< T`,
so there are at most `T ^ card ι` of them; this counts the Taylor coefficients of degree `< T` of a
function of `card ι` variables.

## Main results

* `Finset.piAntidiag_singleton_eq`: the compositions of `n` supported on a singleton `{i}` are
  the single function with value `n` at `i`.
* `Finset.eq_zero_of_notMem_of_mem_piAntidiag`: a member of `Finset.piAntidiag s n` vanishes off
  `s`.
* `Finset.pairwiseDisjoint_piAntidiag`, `Finset.sum_biUnion_piAntidiag`: the function antidiagonals
  over `s` are pairwise disjoint across target sums, so a sum over a union of antidiagonals is taken
  value by value.
* `Finset.sum_le_of_mem_biUnion_piAntidiag`: the members of the antidiagonals of sums `≤ T` over
  `s` have sum `≤ T` over `s`.
* `Finset.card_biUnion_range_piAntidiag_le`: there are at most `T ^ card ι` multi-indices
  `α : ι → ℕ` of total degree `< T`.
* `Finset.sigmaPiAntidiagUnivEquiv`: the disjoint union of the antidiagonals
  `Finset.piAntidiag univ n` over all `n` is the type of all functions `ι → μ`, so a series over
  multi-indices can be grouped by total degree.
-/

public section

namespace Finset

variable {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ] [HasAntidiagonal μ] [DecidableEq μ]
  {s : Finset ι} {n : μ} {f : ι → μ} {i : ι}

/-- The function antidiagonals `Finset.piAntidiag s n` are pairwise disjoint across sums `n`. -/
theorem pairwiseDisjoint_piAntidiag (s : Finset ι) (t : Set μ) :
    t.PairwiseDisjoint (piAntidiag s) :=
  fun _ _ _ _ hmn ↦ disjoint_left.2 fun _ hm hn ↦
    hmn ((mem_piAntidiag.1 hm).1.symm.trans (mem_piAntidiag.1 hn).1)

/-- The disjoint union `Σ n, piAntidiag univ n` of the function antidiagonals over a finite type
`ι` is the type `ι → μ` of all functions, by forgetting the sum `n`. -/
@[expose, simps]
def sigmaPiAntidiagUnivEquiv (ι μ : Type*) [Fintype ι] [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] :
    (Σ n : μ, piAntidiag (univ : Finset ι) n) ≃ (ι → μ) where
  toFun x := x.2
  invFun f := ⟨∑ i, f i, f, mem_piAntidiag.2 ⟨rfl, fun i _ ↦ mem_univ i⟩⟩
  left_inv := by
    rintro ⟨n, f, hf⟩
    obtain ⟨rfl, -⟩ := mem_piAntidiag.1 hf
    rfl
  right_inv _ := rfl

end Finset
