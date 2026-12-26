/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Inputs.Published

/-!
# Weak geodesics and finite-energy geodesics

The weak geodesic between two smooth potentials is the supremum of the subgeodesics below them, where a subgeodesic is
a plurisubharmonic function on the strip. A finite-energy geodesic is a limit of such geodesics for smooth potentials
that decrease to the two endpoints. The published theorems on the metric space `(𝓔^{1,T}, d_1)` are stated for these
geodesics. `Derived.Geodesics` shows that `envelope` and `IsWeakSegment` in `Defs.Space`, which use smooth subgeodesics
only and arbitrary approximations, give the same geodesics.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (M) in
/-- The open strip `0 < Re z < 1` in `ℂ × M`. -/
def strip : TopologicalSpace.Opens (Cylinder M) where
  carrier := {p | 0 < p.1.re ∧ p.1.re < 1}
  is_open' := by
    have h : Continuous fun p : Cylinder M => p.1.re := Complex.continuous_re.comp continuous_fst
    exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

theorem contMDiff_strip_snd :
    ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) ∞ fun p : strip M => Cylinder.snd p.1 :=
  Cylinder.contMDiff_snd.comp contMDiff_subtype_val

namespace KahlerTorus

variable {r : ℕ} (D : KahlerTorus E M r)

/-- A subgeodesic: a family `φ_t`, `0 < t < 1`, of functions on `M` with values in `[-∞, ∞)` such that the function
`(z, x) ↦ φ_{Re z}(x)` on the strip is plurisubharmonic relative to the pullback of `ω`. -/
def IsSubgeodesic (φ : ℝ → M → EReal) : Prop :=
  IsThetaPsh (SmoothForm.mpullback (fun p : strip M => Cylinder.snd p.1) contMDiff_strip_snd D.ω₀)
    fun p => φ p.1.1.re p.1.2

/-- The weak geodesic between two smooth potentials: for `0 < t < 1` the supremum of the subgeodesics whose limits at
the ends lie below the two potentials. -/
def geodesic (u w : D.Pot) (t : ℝ) (x : M) : EReal :=
  if t ≤ 0 then (u.1 x : EReal) else if 1 ≤ t then (w.1 x : EReal) else
    sSup {c | ∃ φ : ℝ → M → EReal, D.IsSubgeodesic φ ∧
      (∀ y, limsup (fun s => φ s y) (𝓝[>] (0 : ℝ)) ≤ (u.1 y : EReal)) ∧
      (∀ y, limsup (fun s => φ s y) (𝓝[<] (1 : ℝ)) ≤ (w.1 y : EReal)) ∧ c = φ t x}

variable [T2Space M] [CompactSpace M]

/-- A finite-energy geodesic: smooth potentials `u_j` and `w_j` decrease and converge to the endpoints, and the weak
geodesics between `u_j` and `w_j` converge to `γ`. -/
def IsFiniteGeodesic (γ : ℝ → D.FinPot) : Prop :=
  ∃ (u w : ℕ → D.Pot) (σ : ℕ → ℝ → D.FinPot),
    (∀ y, Antitone fun j => (u j).1 y) ∧ (∀ y, Antitone fun j => (w j).1 y) ∧
    Tendsto (fun j => D.toFin (u j)) atTop (𝓝 (γ 0)) ∧ Tendsto (fun j => D.toFin (w j)) atTop (𝓝 (γ 1)) ∧
    (∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, D.RepresentsE (σ j t) (D.geodesic (u j) (w j) t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun j => σ j t) atTop (𝓝 (γ t))

end KahlerTorus

namespace Published

open KahlerTorus

/-- **The metric space `(𝓔^{1,T}, d_1)` and its geodesics.** Darvas, *The Mabuchi geometry of finite energy classes*,
Theorem 2 and its proof: different smooth potentials have positive distance, any two points are joined by a
finite-energy geodesic, and such a geodesic has constant speed. A piece of a finite-energy geodesic is one.
Berman–Darvas–Lu, *Convexity of the extended K-energy*, Proposition 5.1: the distance between two finite-energy
geodesics is convex. The energy `E` is `1`-Lipschitz for `d_1` and affine along finite-energy geodesics. The invariant
part is a closed convex subspace, Darvas–Rubinstein, *Tian's properness conjectures*. `approximants` is the theorem of
Chen in the form of Apostolov–Jubert–Lahdili, *Weighted K-stability and coercivity*, (31) to (33): the weak geodesic
between two smooth potentials is a uniform limit of functions with the same boundary values that are smooth up to the
boundary of the strip and have a positive form `ω + dd^c Φ`. -/
structure FiniteEnergyGeodesics [T2Space M] [CompactSpace M] {r : ℕ} (D : KahlerTorus E M r) : Prop where
  separates : ∀ u w : D.Pot, D.d1 u w = 0 → u = w
  energy_lipschitz : ∀ u w : D.Pot, |D.energy u.1 - D.energy w.1| ≤ D.d1 u w
  approximants : ∀ (u w : D.Pot) (ε : ℝ), 0 < ε → ∃ φ : ℝ → M → ℝ, D.IsSmoothSubgeodesic φ ∧
    (∀ y, φ 0 y = u.1 y) ∧ (∀ y, φ 1 y = w.1 y) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, D.geodesic u w t x ≤ ((φ t x + ε : ℝ) : EReal)
  exists_geodesic : ∀ x y : D.FinPot, ∃ γ, D.IsFiniteGeodesic γ ∧ γ 0 = x ∧ γ 1 = y
  speed : ∀ γ, D.IsFiniteGeodesic γ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)
  restrict : ∀ γ, D.IsFiniteGeodesic γ → ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    D.IsFiniteGeodesic fun t => γ (a + t * (b - a))
  convex : ∀ γ σ, D.IsFiniteGeodesic γ → D.IsFiniteGeodesic σ →
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun t => dist (γ t) (σ t)
  energy_affine : ∀ γ, D.IsFiniteGeodesic γ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    D.energyFin (γ t) = (1 - t) * D.energyFin (γ 0) + t * D.energyFin (γ 1)

end Published

end WeightedYTD
