/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Associativity of wedge products of rough forms

Iterated paired wedges agree when their fibrewise coefficient pairings have equal composites.
This holds on any charted space, including manifolds with boundary or corners, without regularity
assumptions on the forms or pairings in the base variable. The tangent fibres and value fibres
need no chosen norm. On intermediate and final value fibres, multiplication need only be
continuous for each fixed scalar. Fixed-coefficient forms and the ordinary real-valued wedge
are special cases.

These identities supply the algebraic associativity underlying products of smooth forms and
cohomology classes. Degrees are identified by the canonical reassociation of finite tuples.
The normalization follows John M. Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 14.
-/

public section

namespace TauCeti

open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {k l m : ℕ}

namespace RoughForm

variable {F₁ F₂ F₃ F₁₂ F₂₃ G : Type*}
  [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [SeminormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  [SeminormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂]
  [SeminormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- The fixed-coefficient paired wedge is associative for pairings with equal composites. -/
theorem wedgeWith_assoc (μ₁₂ : F₁ →L[ℝ] F₂ →L[ℝ] F₁₂) (μ₁₂₃ : F₁₂ →L[ℝ] F₃ →L[ℝ] G)
    (μ₂₃ : F₂ →L[ℝ] F₃ →L[ℝ] F₂₃) (μ₁₂₃' : F₁ →L[ℝ] F₂₃ →L[ℝ] G)
    (h : ∀ a b c, μ₁₂₃ (μ₁₂ a b) c = μ₁₂₃' a (μ₂₃ b c))
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) (χ : RoughForm I M F₃ m)
    (x : M) (v : Fin (k + l + m) → TangentSpace I x) :
    (φ.wedgeWith μ₁₂ ψ).wedgeWith μ₁₂₃ χ x v =
      φ.wedgeWith μ₁₂₃' (ψ.wedgeWith μ₂₃ χ) x
        (v ∘ Fin.cast (Nat.add_assoc k l m).symm) := by
  simp only [wedgeWith_apply']
  exact ContinuousAlternatingMap.pairedWedge_assoc μ₁₂ μ₁₂₃ μ₂₃ μ₁₂₃'
    μ₁₂.continuous₂ μ₁₂₃.continuous₂ μ₂₃.continuous₂ μ₁₂₃'.continuous₂ h (φ x) (ψ x) (χ x) v

end RoughForm

end TauCeti
