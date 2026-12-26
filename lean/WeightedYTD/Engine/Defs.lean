/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Geodesic rays, orbit distance and radial slopes in a metric space

Everything here is about a metric space with a distinguished class of segments. The space of
finite-energy potentials with its weak plurisubharmonic geodesics is the case that the paper uses.
Curves are functions on `ℝ`. A segment is read on `[0, 1]` and a ray on `[0, ∞)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace WeightedYTD

/-- The facts about distinguished segments that the argument uses. Existence, constant speed,
convexity of the distance between two segments, restriction, and dependence on `[0, 1]` only. -/
structure SegmentAxioms {X : Type*} [MetricSpace X] (Seg : (ℝ → X) → Prop) : Prop where
  exists_seg : ∀ x y : X, ∃ γ, Seg γ ∧ γ 0 = x ∧ γ 1 = y
  speed : ∀ γ, Seg γ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)
  convex : ∀ γ σ, Seg γ → Seg σ → ConvexOn ℝ (Icc (0 : ℝ) 1) fun t => dist (γ t) (σ t)
  restrict : ∀ γ, Seg γ → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
    Seg fun t => γ (a + t * (b - a))
  congr : ∀ γ σ, Seg γ → EqOn γ σ (Icc (0 : ℝ) 1) → Seg σ

/-- A ray from `o`: every initial piece, rescaled to `[0, 1]`, is a distinguished segment. -/
def IsRayFrom {X : Type*} (Seg : (ℝ → X) → Prop) (o : X) (U : ℝ → X) : Prop :=
  U 0 = o ∧ ∀ S : ℝ, 0 < S → Seg fun t => U (t * S)

/-- The action of the imaginary directions of a complex torus. `A ξ` is an isometry that preserves
segments, `ξ` runs through a finite-dimensional real vector space, and the orbit of `o` in a fixed
direction is a segment. -/
structure OrbitAction {X V : Type*} [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Seg : (ℝ → X) → Prop) (o : X) (A : V → X → X) : Prop where
  zero : ∀ x, A 0 x = x
  add : ∀ ξ η x, A (ξ + η) x = A ξ (A η x)
  isometry : ∀ ξ, Isometry (A ξ)
  seg : ∀ ξ γ, Seg γ → Seg fun t => A ξ (γ t)
  orbit_seg : ∀ ξ, Seg fun t => A (t • ξ) o

/-- The action of the imaginary directions, where no direction except zero fixes `o`. -/
structure OrbitAxioms {X V : Type*} [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Seg : (ℝ → X) → Prop) (o : X) (A : V → X → X) : Prop extends OrbitAction Seg o A where
  free : ∀ ξ, A ξ o = o → ξ = 0

/-- The distance to the orbit of `o`. -/
def orbitDist {X V : Type*} [MetricSpace X] (o : X) (A : V → X → X) (x : X) : ℝ :=
  ⨅ ξ : V, dist (A ξ o) x

/-- The chordal distance of two rays, `lim d(U_s, W_s) / s`. -/
def chordal {X : Type*} [MetricSpace X] (U W : ℝ → X) : ℝ :=
  limsup (fun s : ℝ => dist (U s) (W s) / s) atTop

/-- The orbit norm at infinity of a ray, `lim d_G(U_s) / s`. -/
def orbitNorm {X V : Type*} [MetricSpace X] (o : X) (A : V → X → X) (U : ℝ → X) : ℝ :=
  limsup (fun s : ℝ => orbitDist o A (U s) / s) atTop

/-- The facts about an energy that the argument uses: it never takes the value `-∞`, it vanishes at
`o`, it is lower semicontinuous and convex along distinguished segments. -/
structure EnergyAxioms {X : Type*} [MetricSpace X] (Seg : (ℝ → X) → Prop) (o : X)
    (F : X → EReal) : Prop where
  ne_bot : ∀ x, F x ≠ ⊥
  zero : F o = 0
  lsc : LowerSemicontinuous F
  convex : ∀ γ, Seg γ → ∀ t ∈ Icc (0 : ℝ) 1,
    F (γ t) ≤ ((1 - t : ℝ) : EReal) * F (γ 0) + ((t : ℝ) : EReal) * F (γ 1)

/-- The radial slope `lim F(U_s) / s` of an energy along a ray. -/
def radial {X : Type*} (F : X → EReal) (U : ℝ → X) : EReal :=
  limsup (fun s : ℝ => F (U s) / (s : EReal)) atTop

/-- The coercivity threshold, the supremum of all real `lam` such that `F ≥ lam d_G - C` for some
real `C`. -/
def threshold {X V : Type*} [MetricSpace X] (o : X) (A : V → X → X) (F : X → EReal) : EReal :=
  sSup {l : EReal | ∃ lam C : ℝ, l = lam ∧ ∀ x, ((lam * orbitDist o A x - C : ℝ) : EReal) ≤ F x}

end WeightedYTD
