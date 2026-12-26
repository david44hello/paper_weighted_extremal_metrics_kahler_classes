/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Reduction

/-!
# Blowups along smooth centres

A blowup of a complex manifold along a closed submanifold `C` is given by its universal property: the ideal
of `C` becomes principal, and every holomorphic map from a manifold with this property factors uniquely. A
refinement of models is a composition of blowups when it is obtained in finitely many steps, each with a
smooth centre in the central fibre.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Manifolds

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Type u} [TopologicalSpace W]
  [ChartedSpace F W]

/-- `C` is a closed complex submanifold: near each of its points it is the zero set of a surjective linear map
in a holomorphic chart. -/
structure IsSmoothCentre (C : Set W) : Prop where
  closed : IsClosed C
  chart : ∀ y ∈ C, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ W, y ∈ φ.source ∧
    ∃ (k : ℕ) (l : F →L[ℂ] (Fin k → ℂ)), 1 ≤ k ∧ Function.Surjective l ∧
      ∀ p ∈ φ.source, (p ∈ C ↔ l (φ p - φ y) = 0)

/-- The germ of `f` at `p` lies in the ideal of the set `C`. -/
def VanishesOn (C : Set W) (p : W) (f : W → ℂ) : Prop :=
  IsHolomorphicNear (F := F) f p ∧ ∀ᶠ q in 𝓝 p, q ∈ C → f q = 0

/-- The pullback under `h` of the ideal of `C` is principal near `v`. -/
def IsPrincipalCentre {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F'] {V : Type u}
    [TopologicalSpace V] [ChartedSpace F' V] (h : V → W) (C : Set W) (v : V) : Prop :=
  ∃ g : V → ℂ, IsHolomorphicNear (F := F') g v ∧
    (∀ f, VanishesOn (F := F) C (h v) f →
      ∃ a, IsHolomorphicNear (F := F') a v ∧ ∀ᶠ p in 𝓝 v, f (h p) = a p * g p) ∧
    ∃ f a, VanishesOn (F := F) C (h v) f ∧ IsHolomorphicNear (F := F') a v ∧ a v ≠ 0 ∧
      ∀ᶠ p in 𝓝 v, f (h p) = a p * g p

/-- The holomorphic map `π` is the blowup of the manifold `W` along the closed submanifold `C`. -/
structure IsBlowup {W' : Type u} [TopologicalSpace W'] [ChartedSpace F W'] (π : W' → W) (C : Set W) :
    Prop where
  centre : IsSmoothCentre (F := F) C
  holomorphic : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ π
  dense : Dense {z | π z ∉ C}
  principal : ∀ z, IsPrincipalCentre (F := F) (F' := F) π C z
  universal : ∀ {F' V : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    [TopologicalSpace V] [ChartedSpace F' V] [IsManifold 𝓘(ℂ, F') ∞ V] (h : V → W),
    ContMDiff 𝓘(ℂ, F') 𝓘(ℂ, F) ∞ h → Dense {v | h v ∉ C} →
      (∀ v, IsPrincipalCentre (F := F) (F' := F') h C v) →
        ∃! H : V → W', ContMDiff 𝓘(ℂ, F') 𝓘(ℂ, F) ∞ H ∧ ∀ v, π (H v) = h v

end Manifolds

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- A holomorphic map from the model `𝒵` to the model `𝒴` that is the identity of the product away from the
central fibres. -/
structure Refinement (𝒵 𝒴 : SncModel E M) where
  /-- The map of the total spaces. -/
  map : 𝒵.Y → 𝒴.Y
  holomorphic : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ map
  map_point : ∀ x l, map (𝒵.point x l) = 𝒴.point x l

variable (E M) in
/-- **Common refinements.** Mesquita-Piccione, *A non-Archimedean theory of complex spaces and the cscK problem*,
Section 3.1: any two models are dominated by a third one, by Hironaka's theorem. -/
def Published.CommonRefinement : Prop :=
  ∀ 𝒴 𝒴' : SncModel E M, ∃ 𝒵 : SncModel E M, Nonempty (Refinement 𝒵 𝒴) ∧ Nonempty (Refinement 𝒵 𝒴')

namespace Refinement

/-- The composition of two refinements. -/
def comp {𝒵 𝒴' 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴') (q : Refinement 𝒴' 𝒴) : Refinement 𝒵 𝒴 where
  map := q.map ∘ p.map
  holomorphic := q.holomorphic.comp p.holomorphic
  map_point x l := by rw [Function.comp_apply, p.map_point, q.map_point]

/-- The refinement is a composition of finitely many blowups along smooth centres in the central fibres. -/
inductive IsBlowups : ∀ {𝒵 𝒴 : SncModel E M}, Refinement 𝒵 𝒴 → Prop
  | iso {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴) (q : Refinement 𝒴 𝒵) :
      (∀ z, q.map (p.map z) = z) → (∀ y, p.map (q.map y) = y) → IsBlowups p
  | step {𝒵 𝒴' 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴') (q : Refinement 𝒴' 𝒴) (C : Set 𝒴.Y) :
      IsBlowups p → (∀ y ∈ C, 𝒴.Central y) → IsBlowup (F := E × ℂ) q.map C → IsBlowups (p.comp q)

/-- The exceptional locus: the points at which the refinement is not a local isomorphism. -/
def exceptional {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴) : Set 𝒵.Y :=
  {z | ¬Function.Injective fun w : E × ℂ => (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) p.map z w : E × ℂ)}

end Refinement

/-- The test configuration `𝒳` is the product of `M` with the projective line, and its class is `α` plus the
central fibre. -/
def Test.IsProduct {D : KahlerTorus E M r} (𝒳 : Test D) : Prop :=
  Function.Bijective (fun y => (𝒳.toM y, 𝒳.base y)) ∧ 𝒳.IsReduced ∧ ∀ i, 𝒳.div i = 1

/-- The model is obtained from the product by blowups along smooth centres in the central fibres. -/
def KahlerTorus.IsBlowupModel (D : KahlerTorus E M r) (𝒴 : SncModel E M) : Prop :=
  ∃ (𝒳 : Test D) (p : Refinement 𝒴 𝒳.toSncModel), 𝒳.IsProduct ∧ p.IsBlowups

end WeightedYTD
