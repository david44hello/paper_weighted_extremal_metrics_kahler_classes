/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonArch
public import WeightedYTD.Defs.Blowup

/-!
# The two equivariant constructions of Section 4

`EquivariantMultiplier` is the principalization of the multiplier ideals of an invariant ray on models to
which the torus lifts, with the estimate (4.1). `EquivariantFujita` is Lemma 4.7, the
approximation of an envelope by test configurations, with the convergence of the energy and the slope.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ}

namespace KahlerTorus

variable (D : KahlerTorus E M r)

/-- **Estimate (4.1) on equivariant models.** For every `k ≥ 1` the potential `φ = U^NA` of an
invariant ray lies between a model function `g` of an equivariant model and `g - (A + 1)/k`. -/
def EquivariantMultiplier : Prop :=
  ∀ (U : ℝ → D.FinPot) (φ : D.NAFin), D.IsWeakRay U → D.IsNAOf U φ → ∀ k : ℕ, 1 ≤ k →
    ∃ (𝒴 : Model D) (d : 𝒴.ι → ℝ), D.IsBlowupModel 𝒴.toSncModel ∧
      ∀ v : DivPoint E M, φ.toFun v ≤ 𝒴.modelFun d v ∧
        𝒴.modelFun d v ≤ φ.toFun v + (v.logDisc + 1) / k

/-- **Lemma 4.7.** The envelope `ψ` of a model function of an equivariant model is approximated
from below by test configurations. After a shift by a constant `b` the energies converge, and the slopes
of the ordinary Mabuchi energy converge to its value at `ψ`. -/
def EquivariantFujita : Prop :=
  ∀ (𝒴 : Model D) (d : 𝒴.ι → ℝ) (ψ : D.NAFin) (m : ℝ), D.IsBlowupModel 𝒴.toSncModel →
    D.IsNAEnvelope ψ (𝒴.modelFun d) → ψ.IsMabuchi m → ∃ (𝒳 : ℕ → Test D) (b : ℝ),
      (∀ j v, (𝒳 j).modelFun (𝒳 j).div v ≤ ψ.toFun v + b) ∧
      Tendsto (fun j => ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow (𝒳 j).Ω fun _ => 1) atTop
        (𝓝 (ψ.energy + b)) ∧
      ∀ θ : ∀ j, SmoothTwoForm 𝓘(ℝ, E × ℂ) (𝒳 j).Y,
        (∀ j, (𝒳 j).IsDivisorForm (θ j) fun i => 1 - ((𝒳 j).mult i : ℝ)) →
          Tendsto (fun j => (𝒳 j).mabuchiNA (θ j)) atTop
            (𝓝 (4 * Real.pi * D.vol / (finrank ℂ E).factorial * m))

end KahlerTorus

end WeightedYTD
