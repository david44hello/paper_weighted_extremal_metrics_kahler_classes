/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.Rescale of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Lagrangian.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Constant rescaling of smooth symplectic forms

Multiplication by a nonzero real constant preserves nondegeneracy and symplecticity of a smooth
two-form. Its tangent-space symplectic forms are the rescalings of the original tangent-space
forms. Consequently symplectic complements and all four linear subspace predicates are unchanged.
Every constant multiple of a form invariant under an almost complex structure is invariant, and
positive multiples preserve tameness and compatibility.
This comparison allows the linear rescaling API to apply directly to tangent images of immersed
or embedded submanifolds, including when the scale is negative.

Primitives scale by the same constant, with the convention `σ = -dθ`.

The conventions follow McDuff--Salamon, *Introduction to Symplectic Topology*, Section 3.4.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- Every constant multiple of a two-form invariant under `J` is invariant under `J`. -/
theorem Invariant.smul {J : SmoothAlmostComplexStructure I M} (h : σ.Invariant J) (c : ℝ) :
    (c • σ).Invariant J := invariant_iff.2 fun x v w ↦ by
  rw [SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, invariant_iff.1 h]

end TauCeti.SmoothTwoForm
