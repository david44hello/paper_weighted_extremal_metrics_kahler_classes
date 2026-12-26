/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
public import WeightedYTD.Engine.Defs

/-!
# Published results that enter as hypotheses

Every definition in this file is a proposition that states a theorem of other authors on the objects
of `Defs`. None of them is asserted here. The theorems of the paper take the ones that they need as
hypotheses.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ}

namespace KahlerTorus

variable (D : KahlerTorus E M r)

/-- The slice `𝓔_0 = {x ∈ 𝓔^{1,T} : E(x) = 0}`. -/
abbrev Slice : Type _ := {x : D.FinPot // D.energyFin x = 0}

/-- A weak geodesic segment inside the slice. -/
def SliceSeg (γ : ℝ → D.Slice) : Prop := D.IsWeakSegment fun t => (γ t).1

end KahlerTorus

namespace Published

open KahlerTorus

/-- **The metric space `(𝓔^{1,T}, d_1)`.** This is derived from `FiniteEnergyGeodesics` in `Derived.Geodesics`, it is
not a hypothesis of the main theorem. Darvas, *The Mabuchi geometry of finite energy classes*,
Theorem 2 and its proof: any two points are joined by a finite-energy geodesic, and such a geodesic
has constant speed. A piece of a finite-energy geodesic is one. Different smooth potentials have
positive distance. Berman–Darvas–Lu, *Convexity of the
extended K-energy*, Proposition 5.1: the distance between two finite-energy geodesics is convex.
The energy `E` is `1`-Lipschitz for `d_1` and affine along finite-energy geodesics. The invariant
part is a closed convex subspace, Darvas–Rubinstein, *Tian's properness conjectures*. The weak geodesic between smooth
potentials is defined here as the envelope of the smooth subgeodesics on the strip. `Derived.Geodesics` shows that this
is the usual one. -/
structure DarvasBermanLu (D : KahlerTorus E M r) : Prop where
  separates : ∀ u w : D.Pot, D.d1 u w = 0 → u = w
  energy_lipschitz : ∀ u w : D.Pot, |D.energy u.1 - D.energy w.1| ≤ D.d1 u w
  exists_seg : ∀ x y : D.FinPot, ∃ γ, D.IsWeakSegment γ ∧ γ 0 = x ∧ γ 1 = y
  speed : ∀ γ, D.IsWeakSegment γ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)
  restrict : ∀ γ, D.IsWeakSegment γ → ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    D.IsWeakSegment fun t => γ (a + t * (b - a))
  convex : ∀ γ σ, D.IsWeakSegment γ → D.IsWeakSegment σ →
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun t => dist (γ t) (σ t)
  energy_affine : ∀ γ, D.IsWeakSegment γ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    D.energyFin (γ t) = (1 - t) * D.energyFin (γ 0) + t * D.energyFin (γ 1)

/-- **The action of the complex torus.** Darvas–Rubinstein, *Tian's properness conjectures*,
Section 5, and Boucksom–Jonsson–Trusiani, *Weighted extremal Kähler metrics on resolutions of
singularities*, Proposition 1.8: pullback by elements of `G`, normalized to preserve `E`, acts by
isometries on the slice and preserves weak geodesics. The orbit of `0` in a fixed imaginary direction
is a geodesic, Mabuchi. -/
def TorusIsometries (D : KahlerTorus E M r) : Prop :=
  (∀ (a : Fin r → ℝ) (w : D.Pot), ∃ u, D.IsTranslate a w u) ∧
  ∀ o : D.Slice, (∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) →
    ∃ A : (Fin r → ℝ) → D.Slice → D.Slice, OrbitAction D.SliceSeg o A ∧
      ∀ (a : Fin r → ℝ) (w u : D.Pot) (h : D.energyFin (D.toFin w) = 0), D.IsTranslate a w u →
        (A a ⟨D.toFin w, h⟩).1 = D.toFin u

/-- **The weighted Mabuchi energy on `𝓔^{1,T}`.** Apostolov–Jubert–Lahdili, *Weighted K-stability and
coercivity*, Theorem 6.1: for smooth weights `v > 0` and `q` the largest lower semicontinuous
extension extends the energy on smooth potentials, takes values in `ℝ ∪ {∞}`, is convex along
finite-energy geodesics and linear in the weights. Remark 1.2: for a balanced pair the energy does
not change when a constant is added to the potential. Theorem 6.17: a sequence that is bounded for
`d_1` and for the energy has a convergent subsequence. -/
structure ApostolovJubertLahdili (D : KahlerTorus E M r) : Prop where
  extends_smooth : ∀ v q, D.IsPosWeight v → D.IsWeight q → ∀ u : D.Pot,
    D.mabuchiFin v q (D.toFin u) = (D.mabuchi v q u.1 : ℝ)
  ne_bot : ∀ v q, D.IsPosWeight v → D.IsWeight q → ∀ x, D.mabuchiFin v q x ≠ ⊥
  convex : ∀ v q, D.IsPosWeight v → D.IsWeight q → ∀ γ, D.IsWeakSegment γ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, D.mabuchiFin v q (γ t) ≤
      ((1 - t : ℝ) : EReal) * D.mabuchiFin v q (γ 0) + ((t : ℝ) : EReal) * D.mabuchiFin v q (γ 1)
  add : ∀ v q v' q', D.IsPosWeight v → D.IsWeight q → D.IsPosWeight v' → D.IsWeight q' → ∀ x,
    D.mabuchiFin (fun y => v y + v' y) (fun y => q y + q' y) x =
      D.mabuchiFin v q x + D.mabuchiFin v' q' x
  smul : ∀ (c : ℝ) v q, 0 < c → D.IsPosWeight v → D.IsWeight q → ∀ x,
    D.mabuchiFin (fun y => c * v y) (fun y => c * q y) x = (c : EReal) * D.mabuchiFin v q x
  add_const : ∀ v q, D.IsPosWeight v → D.IsWeight q → D.Balanced v q → ∀ (u u' : D.Pot) (c : ℝ),
    (∀ x, u'.1 x = u.1 x + c) → D.mabuchi v q u'.1 = D.mabuchi v q u.1
  compact : ∀ v q, D.IsPosWeight v → D.IsWeight q → ∀ (x : ℕ → D.FinPot) (C : ℝ),
    (∀ z : D.Pot, z.1 = 0 → ∀ j, dist (D.toFin z) (x j) ≤ C) →
    (∀ j, D.mabuchiFin v q (x j) ≤ (C : ℝ)) →
    ∃ (y : D.FinPot) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y)

/-- **Invariance of the weighted Mabuchi energy.** Apostolov–Jubert–Lahdili, Section 3 after
Theorem 3.6: if all affine moment equations hold, the energy of a potential depends only on its
metric and is invariant under the complex torus. -/
def MabuchiInvariant (D : KahlerTorus E M r) : Prop :=
  ∀ v q, D.IsPosWeight v → D.IsWeight q → D.AffineBalanced v q → ∀ (a : Fin r → ℝ) (w u : D.Pot),
    D.IsTranslate a w u → D.mabuchi v q u.1 = D.mabuchi v q w.1

/-- **The existence criterion in terms of coercivity.** Jubert–Pan, *Extremal Sasaki manifolds and
weighted K-stability*, Theorem B, with Apostolov–Jubert–Lahdili, Theorem 1, for the direction from
existence to coercivity: for smooth positive `v`, `w` there is a `(v, w)`-extremal metric in the class
exactly when the relative weighted Mabuchi energy is coercive modulo the complex torus. The energy is the one of
Apostolov–Jubert–Lahdili, Definition 1.1. The first variation on p. 8 of Jubert–Pan is printed with an additional factor `v`. -/
def JubertPan (D : KahlerTorus E M r) : Prop :=
  ∀ (v w : (Fin r → ℝ) → ℝ) (c₀ : ℝ) (c : Fin r → ℝ), D.IsPosWeight v → D.IsPosWeight w →
    D.AffineBalanced v (fun y => w y * (c₀ + ∑ i, c i * y i)) →
    ((∃ u, D.IsSolution v (fun y => w y * (c₀ + ∑ i, c i * y i)) u) ↔
      ∃ lam C : ℝ, 0 < lam ∧ ∀ u : D.Pot,
        lam * sInf {j | ∃ (a : Fin r → ℝ) (u' : D.Pot), D.IsTranslate a u u' ∧ j = D.aubinJ u'.1} - C ≤
          D.mabuchi v (fun y => w y * (c₀ + ∑ i, c i * y i)) u.1)

/-- **The functional `J` and the distance.** Darvas–Rubinstein, *Tian's properness conjectures*,
Proposition 5.5: on smooth potentials of energy zero `J` is comparable with the distance to `0`. -/
def DarvasRubinstein (D : KahlerTorus E M r) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z u : D.Pot, z.1 = 0 → D.energy u.1 = 0 →
    c * D.d1 z u - C ≤ D.aubinJ u.1 ∧ D.aubinJ u.1 ≤ C * D.d1 z u + C

/-- **The weak geodesic ray of a test configuration.** Sjöström Dyrefelt, *K-semistability of cscK
manifolds with transcendental cohomology class*, Section 4: every smooth dominating Kähler test
configuration has a weak geodesic ray from `0` at bounded distance from its smooth ray. -/
def ConfigurationRays (D : KahlerTorus E M r) : Prop :=
  ∀ 𝒳 : Test D, ∃ U : ℝ → D.FinPot, 𝒳.IsRay U

end Published

end WeightedYTD
