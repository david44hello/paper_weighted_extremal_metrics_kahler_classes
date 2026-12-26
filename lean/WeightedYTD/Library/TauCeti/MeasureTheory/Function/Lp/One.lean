/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.One of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
public import Mathlib.Algebra.Order.Module.PositiveLinearMap

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The constant one in `L∞`

This file equips `L∞(μ)` with the class `1` of the constant function one, for any normed group
with a distinguished element `1` and on an arbitrary measure space. Unlike
`MeasureTheory.Lp.const`, the construction needs no finite-measure hypothesis because the
essential supremum of a constant is always finite. Its norm is that of `1` unless `μ = 0`. In a
real Banach space its integral is `μ.real univ • 1`, the total mass times `1`, which is zero when
the mass is infinite.

Every real `L∞` class `f` satisfies `f ≤ ‖f‖ • 1` (`MeasureTheory.Lp.le_norm_smul_one`), so the
constant one is an order unit, and a positive linear functional on `L∞` is controlled by its value
at one; in particular it is continuous (`PositiveLinearMap.continuous_lpTop`). Conversely, a
nonnegative class `f` satisfies `‖‖f‖ • 1 - f‖ ≤ ‖f‖`
(`MeasureTheory.Lp.norm_norm_smul_one_sub_le_of_nonneg`), which tests positivity of a functional
bounded by its value at one.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E] [One E]

/-- The class of the constant function one, as an element of `L∞(μ)`. -/
instance inftyOne : One (Lp E ∞ μ) where
  one := (memLp_top_const (1 : E)).toLp fun _ => 1

/-- The representative of `1 : L∞(μ)` is almost everywhere the constant function one. -/
theorem coeFn_one : ((1 : Lp E ∞ μ) : α → E) =ᵐ[μ] 1 :=
  MemLp.coeFn_toLp (memLp_top_const (1 : E))

end MeasureTheory.Lp

