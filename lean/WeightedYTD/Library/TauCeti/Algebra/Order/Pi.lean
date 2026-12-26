/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Algebra.Order.Pi of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.IsBotOne
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Set.Function

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Pointwise order and single-coordinate functions

When zero is the bottom element in each coordinate, a single-coordinate function is below
another function precisely when its value at the selected coordinate is below the other
function's value there.

`MonotoneOn.abs_apply_sub_le` bounds the distance between two outputs of a monotone
operator on families using the images of their pointwise maximum and minimum. This is the
order-theoretic step of the cell entropy argument of M. G. Crandall and A. Majda,
*Monotone difference approximations for scalar conservation laws*, Mathematics of Computation
34 (1980), 1–21, adapted from B. Braams, `lean-NASC`,
`NASC/ConservationLaws/Basic.lean`, `monotoneUpdate_entropy_inequality`,
<https://github.com/bjbraams/lean-NASC>.
-/

public section

namespace Pi

/-- Compare a single-coordinate function to another function by comparing their values at the
selected coordinate, when zero is the bottom element in each coordinate. -/
@[simp]
theorem single_le_iff {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    [∀ i, Preorder (α i)] [∀ i, Zero (α i)] [∀ i, IsBotZeroClass (α i)]
    {i : ι} {a : α i} {f : ∀ j, α j} :
    Pi.single i a ≤ f ↔ a ≤ f i := by
  simp [Pi.single, update_le_iff]

end Pi

variable {ι κ G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

