/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.LocusIdeal
public import WeightedYTD.Derived.LocusDivisor

/-!
# Reduction to a divisorial non-Kähler locus

The multiplier ideal of a multiple of the minimal potential of a form slightly below a class depends only on
the class, and its zero set is the non-Kähler locus. When it is principalized by blowups, the class is the sum
of a Kähler class and an effective rational divisor whose support lies in the non-Kähler locus.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- The reduction to a divisorial non-Kähler locus. Let `D ≥ 𝒴_0` on a model that is obtained from the product by
blowups. There is a form `Θ'` slightly below the class `α + D`, and a multiplier ideal `I` of a multiple of its
minimal potential that is trivial off the central fibre, with the following property. On every composition of
blowups on which `I` is principal there is an effective rational divisor `∑ e_i E_i` with support in the
non-Kähler locus of the pulled-back class, and the class minus this divisor is Kähler. -/
def KahlerTorus.DivisorialLocus (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ), D.IsBlowupModel 𝒴 → (∀ i, (𝒴.mult i : ℝ) ≤ d i) →
    ∃ (a : ℝ) (Θ' : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g : 𝒴.Y → ℝ) (d' : 𝒴.ι → ℝ) (l : ℕ)
      (I : HolIdeal (E × ℂ) 𝒴.Y), 0 < a ∧ 𝒴.IsPotential (a • D.ω₀) Θ' g d' ∧ IsMinimalIdeal Θ' l I ∧
      (∀ y, ¬𝒴.Central y → I.Mem y 1) ∧
      ∀ (𝒵 : SncModel E M) (p : Refinement 𝒵 𝒴) (G : 𝒵.ι → ℕ), p.IsBlowups → p.IsPrincipal I G →
        ∃ e : 𝒵.ι → ℚ, (∀ i, 0 ≤ e i) ∧ 𝒵.IsKahlerClass D.ω₀ (fun i => pullDiv 𝒵 𝒴 d i - e i) ∧
          ∀ Θ g, 𝒵.IsPotential D.ω₀ Θ g (pullDiv 𝒵 𝒴 d) →
            ∀ i, 0 < e i → 𝒵.comp i ⊆ nonKahlerLocus Θ

variable [T2Space M] [CompactSpace M] {D : KahlerTorus E M r}

open KahlerTorus Published

/-- **The reduction to a divisorial non-Kähler locus** from the regularization theorem. -/
theorem divisorialLocus (hP : ModelFunctions E M) (hR : Regularization E M) (hC : BigCurrent E M)
    (hL : LocusPullback E M) (hN : BoundedNef E M) (hE : ExceptionalDivisor E M) : D.DivisorialLocus := by
  intro 𝒴 d h𝒴 hd
  obtain ⟨Θ, g, hΘ⟩ := SncModel.exists_isPotential D 𝒴 d
  obtain ⟨a, Θ', g', d', l, I, κ, w, ha, hl, hΘ', hI, hoff, hκ, hw, hsing, hloc⟩ :=
    exists_locusIdeal hR hC hE h𝒴 hd hΘ
  exact ⟨a, Θ', g', d', l, I, ha, hΘ', hI, hoff, fun 𝒵 p G hp hG =>
    exists_locusDivisor hP hL hN hE hΘ hl hκ hw hsing hoff hloc p hp hG⟩

end WeightedYTD
