/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.TwoForm.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smooth differential two-forms on manifolds

The generic smooth differential-form carrier already records the alternating map in each tangent
fibre. This module supplies the degree-two view used by the symplectic API: `SmoothTwoForm` is
the scalar degree-two specialization, and its bilinear, evaluation, and constant-form operations
are derived from `SmoothForm`.

The degree-two specialization supplies the bilinear view used by the symplectic modules while
retaining the generic form's alternating-map and smooth-section structure.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth real differential two-form is the generic smooth scalar form in degree two. -/
abbrev SmoothTwoForm (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  SmoothForm I M ℝ 2

end TauCeti

end
