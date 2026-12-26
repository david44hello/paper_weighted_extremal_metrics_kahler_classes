/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonKahler
import WeightedYTD.Derived.LocusDivisorExt

/-!
# The divisor of the non-Kähler locus on a composition of blowups

When the ideal of the non-Kähler locus is principal on a composition of blowups, the pulled-back class is the
sum of a Kähler class and an effective rational divisor with support in the non-Kähler locus.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

variable [T2Space M] [CompactSpace M] {D : KahlerTorus E M r}

open KahlerTorus Published

/-- The effective divisor on a composition of blowups on which the ideal is principal. -/
theorem exists_locusDivisor (hP : ModelFunctions E M) (hL : LocusPullback E M) (hN : BoundedNef E M)
    (hE : ExceptionalDivisor E M) {𝒴 𝒵 : SncModel E M} {d : 𝒴.ι → ℝ} {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} (hΘ : 𝒴.IsPotential D.ω₀ Θ g d) {κ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {w : 𝒴.Y → EReal} {I : HolIdeal (E × ℂ) 𝒴.Y} {l : ℕ} (hl : 1 ≤ l) (hκ : κ.IsKahlerForm (E × ℂ))
    (hw : IsThetaPsh (Θ - κ) w) (hsing : HasAnalyticSing w I (1 / l))
    (hoff : ∀ y, ¬𝒴.Central y → I.Mem y 1) (hI : ∀ q, I.Mem q 1 ↔ q ∉ nonKahlerLocus Θ)
    (p : Refinement 𝒵 𝒴) (hp : p.IsBlowups) {G : 𝒵.ι → ℕ} (hG : p.IsPrincipal I G) :
    ∃ e : 𝒵.ι → ℚ, (∀ i, 0 ≤ e i) ∧ 𝒵.IsKahlerClass D.ω₀ (fun i => pullDiv 𝒵 𝒴 d i - e i) ∧
      ∀ Θ₁ g₁, 𝒵.IsPotential D.ω₀ Θ₁ g₁ (pullDiv 𝒵 𝒴 d) →
        ∀ i, 0 < e i → 𝒵.comp i ⊆ nonKahlerLocus Θ₁ := by
  have hΘc : Θ.IsClosed := hΘ.isClosed D.kahler.isClosed
  -- the locus does not contain the points off the central fibre
  have hbig : nonKahlerLocus Θ ≠ Set.univ := fun h => by
    have := D.connected
    obtain ⟨x⟩ : Nonempty M := inferInstance
    exact (hI _).1 (hoff _ (𝒴.not_central_point' x 1)) (h ▸ Set.mem_univ _)
  -- the bounded potential in the class of the pullback minus `G / l`
  obtain ⟨θG, hθG⟩ := 𝒵.exists_divisorForm fun i => 1 / (l : ℝ) * (G i : ℝ)
  obtain ⟨v, B, hv, hvB⟩ := p.exists_bounded_psh hw hsing hG hθG
  -- the exceptional divisor and the Kähler class with a real divisor
  obtain ⟨δ, θδ, hδ0, hδexc, hθδ, β, hβ, hβeq⟩ := hE 𝒵 𝒴 p κ hp hκ
  have hclosed : (SmoothForm.mpullback p.map p.contMDiff_real (Θ - κ) - θG).IsClosed :=
    ((hΘc.sub hκ.isClosed).mpullback _ _).sub hθG.closed_invariant.1
  obtain ⟨f, hf⟩ := hN 𝒵 _ β v B hclosed hβ hv hvB
  have hpull := p.isPotential_pullback hP hΘ
  obtain ⟨g₁, h₁⟩ := hpull.add_smul hθG (-1)
  obtain ⟨g₂, h₂⟩ := h₁.add_smul hθδ (-1)
  have hclass : 𝒵.IsKahlerClass D.ω₀ fun i => pullDiv 𝒵 𝒴 d i - (1 / (l : ℝ) * (G i : ℝ) + δ i) := by
    refine ⟨_, fun q => g₂ q + f q, hf, ?_⟩
    have h₃ := h₂.add_ddc f
    have e₁ : SmoothForm.mpullback p.map p.contMDiff_real Θ + (-1 : ℝ) • θG + (-1 : ℝ) • θδ + ddc f =
        SmoothForm.mpullback p.map p.contMDiff_real (Θ - κ) - θG + β + ddc f := by
      rw [hβeq, map_sub, neg_one_smul, neg_one_smul]
      abel
    have e₂ : (fun i => pullDiv 𝒵 𝒴 d i + -1 * (1 / (l : ℝ) * (G i : ℝ)) + -1 * δ i) =
        fun i => pullDiv 𝒵 𝒴 d i - (1 / (l : ℝ) * (G i : ℝ) + δ i) := by
      funext i; ring
    rw [e₁, e₂] at h₃
    exact h₃
  have hl0 : (0 : ℝ) < 1 / l := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    positivity
  obtain ⟨e, he0, he1, he2⟩ := SncModel.exists_rational
    (fun i => add_nonneg (mul_nonneg hl0.le (Nat.cast_nonneg (G i))) (hδ0 i)) hclass
  -- the support
  refine ⟨e, he0, he2, fun Θ₁ g₁ hΘ₁ i hi => ?_⟩
  obtain ⟨f₁, hf₁⟩ := hΘ₁.exists_ddc hpull
  rw [hf₁, nonKahlerLocus_add_ddc, hL 𝒵 𝒴 p Θ hΘc hbig]
  by_cases hGi : G i = 0
  · have h := he1 i hi
    rw [hGi, Nat.cast_zero, mul_zero, zero_add] at h
    exact (hδexc i h).trans Set.subset_union_right
  · refine fun z hz => Or.inl ?_
    by_contra hn
    obtain ⟨a, -, ha⟩ := (hG z).1 1 ((hI _).2 hn)
    have h1 := ha.self_of_nhds
    have h2 : 𝒵.monomial G z z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      have h3 : 𝒵.localEqn z i z = 0 := by simp [SncModel.localEqn, hz]
      rw [h3, zero_pow hGi])
    rw [h2, mul_zero] at h1
    exact one_ne_zero h1

end WeightedYTD
