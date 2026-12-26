/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Normed.Module.RCLike.Rpow of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Rescaling a vector by a real root

For `a ≥ 0` and `q ≠ 0`, scaling a vector `v` in a seminormed space over `𝕜 = ℝ` or `ℂ` by
the real scalar `a ^ (1 / q)` multiplies `‖v‖ ^ q` by `a`. This is how weights are absorbed into
the points of a finite family when estimating `ℓᵖ` sums. The extremal vector `‖x‖ ^ (r - 2) • x`
of the `Lʳ` norm has norm at most `‖x‖ ^ (r - 1)`.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The extremal vector `‖x‖ ^ (r - 2) • x` of the `Lʳ` norm has norm at most `‖x‖ ^ (r - 1)`. -/
theorem norm_ofReal_rpow_sub_two_smul_le (r : ℝ) (x : E) :
    ‖((‖x‖ ^ (r - 2) : ℝ) : 𝕜) • x‖ ≤ ‖x‖ ^ (r - 1) := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  -- `x ^ y * x ^ z ≤ x ^ (y + z)` holds for every `x ≥ 0`, including `‖x‖ = 0`.
  have h := Real.le_rpow_add (norm_nonneg x) (r - 2) 1
  rwa [Real.rpow_one, show r - 2 + 1 = r - 1 by ring] at h

end TauCeti
