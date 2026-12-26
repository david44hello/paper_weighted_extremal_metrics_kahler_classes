/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Almost complex structures of finite regularity

`TauCeti.ContMDiffAlmostComplexStructure I n M` is a `Cⁿ` section of the tangent
endomorphism bundle whose square is minus the identity in every fibre. The regularity
parameter `n : ℕ∞` includes continuous structures and the smooth endpoint.

`TauCeti.ContMDiffAlmostComplexStructure.smoothEquiv` identifies the infinite-regularity
carrier with the existing `SmoothAlmostComplexStructure`. Forgetting regularity preserves the
underlying section and commutes with evaluation. Applying a structure to a vector field along a
map preserves every regularity order at most that of the structure. On a manifold modelled on a
nontrivial space no fibre is the identity (`toEndomorphism_ne_id`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (almost complex structures) and Appendix B (finite regularity).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A `Cⁿ` tangent endomorphism whose square is minus the identity in every fibre.
The ambient manifold is smooth; the structure need only have regularity `n`. -/
structure ContMDiffAlmostComplexStructure (I : ModelWithCorners ℝ E H) (n : ℕ∞) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying endomorphism section with its specified regularity. -/
  toEndomorphism :
    ContMDiffSection I (E →L[ℝ] E) n
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  /-- The defining identity holds at every point, not just on a chosen open set. -/
  square_neg : ∀ x, (toEndomorphism x).comp (toEndomorphism x) = -ContinuousLinearMap.id ℝ _

namespace ContMDiffAlmostComplexStructure

variable {n m l : ℕ∞} {J K : ContMDiffAlmostComplexStructure I n M}

/-- Evaluate the structure at a point and then at a tangent vector. -/
instance : CoeFun (ContMDiffAlmostComplexStructure I n M) fun _ =>
    (x : M) → TangentSpace I x → TangentSpace I x :=
  ⟨fun J x ↦ J.toEndomorphism x⟩

/-- The underlying real-linear almost complex structure on a tangent fibre. -/
def almostComplexStructureAt (J : ContMDiffAlmostComplexStructure I n M) (x : M) :
    AlmostComplexStructure (TangentSpace I x) where
  toLinearMap := (J.toEndomorphism x).toLinearMap
  square_neg := by
    ext v
    exact congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v) (J.square_neg x)

/-- Applying the structure twice negates a tangent vector. -/
@[simp]
theorem apply_apply (J : ContMDiffAlmostComplexStructure I n M) (x : M)
    (v : TangentSpace I x) : J x (J x v) = -v :=
  (J.almostComplexStructureAt x).apply_apply v

/-- At infinite regularity, retain the existing smooth almost complex structure carrier. -/
def toSmooth (J : ContMDiffAlmostComplexStructure I ⊤ M) : SmoothAlmostComplexStructure I M where
  toEndomorphism := J.toEndomorphism
  square_neg := J.square_neg

/-- Smooth conversion preserves the action on tangent vectors. -/
theorem toSmooth_apply (J : ContMDiffAlmostComplexStructure I ⊤ M) (x : M)
    (v : TangentSpace I x) : J.toSmooth x v = J x v := (rfl)

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- View a smooth structure at any specified regularity. -/
def toContMDiff (J : SmoothAlmostComplexStructure I M) (n : ℕ∞) :
    ContMDiffAlmostComplexStructure I n M where
  toEndomorphism := ⟨J.toEndomorphism, J.toEndomorphism.contMDiff.of_le (by simp)⟩
  square_neg := J.square_neg

@[simp]
theorem toContMDiff_toEndomorphism_apply (J : SmoothAlmostComplexStructure I M) (n : ℕ∞)
    (x : M) : (J.toContMDiff n).toEndomorphism x = J.toEndomorphism x := (rfl)

/-- Changing the regularity of a smooth structure leaves its pointwise action unchanged. -/
theorem toContMDiff_apply (J : SmoothAlmostComplexStructure I M) (n : ℕ∞) (x : M)
    (v : TangentSpace I x) : J.toContMDiff n x v = J x v := (rfl)

end SmoothAlmostComplexStructure

end TauCeti
