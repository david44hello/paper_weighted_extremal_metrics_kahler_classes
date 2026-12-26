/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonArch

/-!
# Published results behind the continuity of the twisted energy

The estimate for mixed energies of model potentials with the energies of both arguments, the continuity of
the energy pairing along decreasing sequences, and the inversion of the Monge–Ampère operator. The continuity
of the twisted energy is derived from these in `Derived.Twist`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- The functional `J(MA(f), g) = E(f) - E(g) + ∫ (g - f) dMA(f)` of two Kähler potentials on `M^NA`. -/
def KahlerTorus.NAKahler.pairJ {D : KahlerTorus E M r} (f g : D.NAKahler) : ℝ :=
  f.energy - g.energy + f.integralMA fun v => g.toFun v - f.toFun v

namespace Published

open KahlerTorus

/-- **The estimate for the twisted energy.** Boucksom–Jonsson, *Measures of finite energy in pluripotential
theory: a synthetic approach*, Theorem 3.6 with the two estimates in the proof of Lemma 4.4, which use the energies of
both arguments. By Mesquita-Piccione, Section 4.2, the results hold for the class `α`. They are applied to the fixed
class `K_M`, which is bounded by multiples of `α`: for Kähler potentials `f`, `g` with supremum zero, the value at the
trivial valuation, the difference of the twisted energies is at most
`C J(MA(f), g)^a (1 + |E(f)| + |E(g)|)^(1 - a)` with `a = 2^{-n}`. -/
def TwistEstimate [T2Space M] (D : KahlerTorus E M r) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : D.NAKahler, (⨆ v, f.toFun v) = 0 → (⨆ v, g.toFun v) = 0 →
    |f.twist - g.twist| ≤ C * f.pairJ g ^ ((2 : ℝ) ^ (-(finrank ℂ E : ℝ))) *
      (1 + |f.energy| + |g.energy|) ^ (1 - (2 : ℝ) ^ (-(finrank ℂ E : ℝ)))

/-- **Continuity along decreasing sequences.** Mesquita-Piccione, Section 4.4, and MW, Section 1.3 and the
proof of Lemma 5.0.3: for Kähler potentials that decrease to potentials of finite energy the energies and the
functional `J` converge. A potential takes its supremum at the trivial valuation `v₀`. -/
structure DecreasingContinuity [T2Space M] (D : KahlerTorus E M r) : Prop where
  energy : ∀ (φ : D.NAFin) (f : ℕ → D.NAKahler), D.NAApproximates f φ.toFun →
    Tendsto (fun j => (f j).energy) atTop (𝓝 φ.energy)
  pairJ : ∀ (φ ψ : D.NAFin) (f g : ℕ → D.NAKahler) (μ : NAMeasure E M), D.NAApproximates f φ.toFun →
    D.NAApproximates g ψ.toFun → φ.IsMA μ →
      Tendsto (fun j => ((f j).pairJ (g j) : EReal)) atTop (𝓝 (D.naJ μ ψ))
  exists_trivial : ∃ v₀ : DivPoint E M, (∀ (φ : D.NAFin) v, φ.toFun v ≤ φ.toFun v₀) ∧
    ∀ (f : D.NAKahler) v, f.toFun v ≤ f.toFun v₀

/-- **Continuity of the inverse Monge–Ampère operator.** MW, Theorem B with Theorem 5.1.2 (1): the measures
`ν_j = MA(ψ_j)` converge strongly to `μ = MA(φ)` when `J(ν_j, φ) → 0`, and then the potentials converge
strongly after normalization of the supremum. -/
def CalabiYauInverse (D : KahlerTorus E M r) : Prop :=
  ∀ (φ : D.NAFin) (ψ : ℕ → D.NAFin) (μ : NAMeasure E M) (ν : ℕ → NAMeasure E M), φ.IsMA μ →
    (∀ j, (ψ j).IsMA (ν j)) → (∀ j, (ψ j).sup = φ.sup) →
    Tendsto (fun j => D.naJ (ν j) φ) atTop (𝓝 0) →
      D.NAStrong ψ φ ∧ ∀ h, Tendsto (fun j => (ν j).toFun h) atTop (𝓝 (μ.toFun h))

end Published

end WeightedYTD
