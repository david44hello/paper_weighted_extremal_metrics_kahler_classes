/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Published
public import WeightedYTD.Engine.Threshold

/-!
# The steps of the paper that lead to the main theorem

Statements of Propositions Proposition 2.1, Proposition 2.2, Proposition 3.1 and of Theorem 4.1.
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

/-- The ordinary energy `M_{1, R}` with `R` the average of the scalar curvature. It is a positive
multiple of the Mabuchi energy. -/
def ordinary : D.FinPot → EReal := D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage

/-- **Proposition 2.1, the comparison of the two rays.** For a test configuration with
arbitrary multiplicities the ordinary energy has the same finite slope along the smooth ray and
along the weak geodesic ray. -/
def OrdinarySlopes : Prop :=
  ∀ (𝒳 : Test D) (U : ℝ → D.FinPot) (P : ℝ → D.Pot), 𝒳.IsRay U → 𝒳.IsNormalizedRay P →
    ∃ c : ℝ, Tendsto (fun s : ℝ => D.ordinary (U s) / (s : EReal)) atTop (𝓝 (c : EReal)) ∧
      Tendsto (fun s : ℝ => D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (P s).1 / s) atTop (𝓝 c)

/-- **Proposition 2.2 for the smooth ray.** For a reduced central fibre and a balanced pair
with `v > 0` the weighted energy has slope `F_{v,q}(𝒳, 𝒜)` along the smooth ray. -/
def WeightedSlopeSmooth : Prop :=
  ∀ (𝒳 : Test D), 𝒳.IsReduced → ∀ v q, D.IsPosWeight v → D.IsWeight q → D.Balanced v q →
    ∀ P : ℝ → D.Pot, 𝒳.IsNormalizedRay P →
      Tendsto (fun s : ℝ => D.mabuchi v q (P s).1 / s) atTop (𝓝 (𝒳.futaki v q))

/-- **Proposition 3.1.** After a base change of degree `d` a test configuration is a limit
of test configurations with reduced central fibre. -/
def Reduction : Prop :=
  ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsRay U →
    ∃ (d : ℕ) (𝒵 : ℕ → Test D) (W : ℕ → ℝ → D.FinPot), 1 ≤ d ∧
      (∀ j, (𝒵 j).IsReduced ∧ (𝒵 j).IsRay (W j)) ∧
      Tendsto (fun j => chordal (fun s => W j (s / d)) U) atTop (𝓝 0) ∧
      Tendsto (fun j => ((d : ℝ)⁻¹ : EReal) * radial D.ordinary (W j)) atTop
        (𝓝 (radial D.ordinary U))

/-- **Theorem 4.1.** A weak geodesic ray of finite ordinary slope is a limit of the rays of
test configurations, with convergent ordinary slopes. -/
def Approximation : Prop :=
  ∀ U : ℝ → D.FinPot, D.IsWeakRay U → radial D.ordinary U ≠ ⊤ →
    ∃ (𝒳 : ℕ → Test D) (W : ℕ → ℝ → D.FinPot), (∀ j, (𝒳 j).IsRay (W j)) ∧
      Tendsto (fun j => chordal (W j) U) atTop (𝓝 0) ∧
      Tendsto (fun j => radial D.ordinary (W j)) atTop (𝓝 (radial D.ordinary U))

end KahlerTorus

end WeightedYTD
