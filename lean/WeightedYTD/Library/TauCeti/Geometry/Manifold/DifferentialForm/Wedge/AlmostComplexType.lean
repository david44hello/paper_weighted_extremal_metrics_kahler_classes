/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The `(p,q)` type of wedge products of smooth forms on an almost complex manifold

Let `J` be a smooth almost complex structure on a manifold `M`. This file shows that the type
decomposition of complex-valued smooth forms is compatible with the paired wedge
`TauCeti.SmoothForm.wedgeWith μ` for every complex-bilinear pairing `μ` of the coefficients, by
applying the fibrewise statements of
`TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType` in every tangent space.

The derivation of smooth forms along a smooth endomorphism field `A` of the tangent bundle is a
derivation of the paired wedge, for every continuous real-bilinear pairing. For `A = J` and a
complex-bilinear pairing, it follows that the wedge of smooth forms of types `(p,q)` and
`(p',q')` has type `(p + p', q + q')`, and that the type-`(P,Q)` component of a wedge is the sum
of the wedges of the type components of the factors whose types add up to `(P,Q)`.

## Main declarations

* `ContMDiffSection.alternatingDerivation_wedgeWith`: the Leibniz rule for the derivation along a
  smooth endomorphism field.
* `TauCeti.SmoothForm.IsOfType.wedgeWith`: types add under the wedge of smooth forms.
* `TauCeti.SmoothAlmostComplexStructure.wedgeWithType`: the complex-bilinear paired wedge
  on the submodules of type forms, with the total degree regrouped into type degrees.
* `TauCeti.SmoothAlmostComplexStructure.typeProjection_wedgeWith`: the type components of a
  wedge of smooth forms.
* `TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure_wedge_zero_right`: right
  `C^∞(M)`-linearity of `covectorComplexStructure`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

variable {E H M F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] {k l : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)

namespace TauCeti

variable [IsManifold I ∞ M] {μ} {J : SmoothAlmostComplexStructure I M}

namespace SmoothForm

variable {φ : SmoothForm I M F₁ k} {ψ : SmoothForm I M F₂ l} {p q p' q' : ℕ}

/-- For a complex-bilinear pairing, the wedge of smooth forms of types `(p,q)` and `(p',q')` has
type `(p + p', q + q')`. -/
theorem IsOfType.wedgeWith (hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b)
    (hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b) (hφ : φ.IsOfType J p q)
    (hψ : ψ.IsOfType J p' q') : (wedgeWith μ φ ψ).IsOfType J (p + p') (q + q') :=
  isOfType_iff_forall.2 ⟨by rw [← hφ.add_eq, ← hψ.add_eq]; ring, fun x ↦ by
    simp only [coe_wedgeWith, RoughForm.wedgeWith_apply']
    exact (hφ.apply x).pairedWedge hμ₁ hμ₂ (hψ.apply x)⟩

end SmoothForm

end TauCeti
