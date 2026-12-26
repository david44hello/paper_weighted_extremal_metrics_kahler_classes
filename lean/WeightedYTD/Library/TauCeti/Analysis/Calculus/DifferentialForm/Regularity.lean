/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.DifferentialForm.Regularity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Regularity of the exterior derivative

The exterior derivative of a `C^(r+1)` form is `C^r`. The relative statements use
`UniqueDiffOn`, not openness, so they apply to boundary and corner chart ranges.
In particular, the exterior derivative preserves smooth fixed-coefficient forms.
Neither the model space nor the coefficient space needs to be finite-dimensional or complete.

We use Mathlib's `ContinuousAlternatingMap.alternatizeUncurryFinCLM`: the exterior derivative
is this continuous linear map applied to the derivative of the form. Thus regularity follows
from the corresponding regularity of `fderivWithin` without a new alternatization construction.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

namespace TauCeti

open ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {r p : WithTop ℕ∞} {ω : E → E [⋀^Fin k]→L[𝕜] F}
  {s : Set E} {x : E}

/-- A `C^p` form has a `C^r` exterior derivative within a unique-differentiability set
at a point of that set, provided `r + 1 ≤ p`. -/
theorem contDiffWithinAt_extDerivWithin (hω : ContDiffWithinAt 𝕜 p ω s x)
    (hs : UniqueDiffOn 𝕜 s) (hrp : r + 1 ≤ p) (hx : x ∈ s) :
    ContDiffWithinAt 𝕜 r (extDerivWithin ω s) s x := by
  simpa +unfoldPartialApp only [Function.comp_def, alternatizeUncurryFinCLM_apply,
    extDerivWithin] using
    (alternatizeUncurryFinCLM 𝕜 E F).contDiff.comp_contDiffWithinAt
      (hω.fderivWithin_right hs hrp hx)

end TauCeti
