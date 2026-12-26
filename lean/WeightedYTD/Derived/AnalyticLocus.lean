/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonKahler
public import WeightedYTD.Derived.LocusIdeal
import WeightedYTD.Derived.LocusIdealPsh
import all WeightedYTD.Derived.LocusIdeal

/-!
# The two descriptions of the non-Kähler locus

By the regularization theorem the locus defined by locally bounded potentials is the locus defined by Kähler
currents with analytic singularities.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published LocusIdeal

/-- A Kähler current with a potential that is bounded near a point can be replaced by one with analytic
singularities whose ideal is trivial at the point. -/
theorem nonKahlerLocus_eq_analyticLocus (hR : Regularization E M) {𝒴 : SncModel E M}
    {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} (hΘ : Θ.IsClosed) : nonKahlerLocus Θ = analyticLocus Θ := by
  ext p
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨κ, u, B, hκ, hu, hB⟩
    -- the form `Θ - κ / 2` still has a positive current with a potential that is bounded near `p`
    have hκ2 : ((1 / 2 : ℝ) • κ).IsKahlerForm (E × ℂ) := kahler_smul hκ (by norm_num)
    have hu' : IsThetaPsh (Θ - (1 / 2 : ℝ) • κ) u := by
      have h1 := LocusPsh.isThetaPsh_add_form hu (exists_kahler_local hR 𝒴 hκ2) fun q v => by
        by_cases hv : v = 0
        · subst hv
          rw [smul_zero]
          exact (SmoothBundleForm.eval₂_self ((1 / 2 : ℝ) • κ) q (0 : E × ℂ)).ge
        · exact ((kahler_iff.1 hκ2).2.2 q v hv).le
      have h2 : Θ - κ + (1 / 2 : ℝ) • κ = Θ - (1 / 2 : ℝ) • κ := by
        module
      rwa [h2] at h1
    -- regularization
    obtain ⟨A, hA, hreg⟩ := hR 𝒴 (Θ - (1 / 2 : ℝ) • κ) κ (hΘ.sub (hκ.isClosed.smul _)) hκ ⟨u, hu'⟩
    obtain ⟨l, hl⟩ := exists_nat_gt (2 * A)
    have hl' : 0 < (l : ℝ) := (mul_pos two_pos hA).trans hl
    have hAl : A / l < 1 / 2 := by
      rw [div_lt_iff₀ hl']
      linarith
    obtain ⟨I, w, hI, hw, hsing⟩ := hreg l
    refine ⟨(1 / 2 - A / l) • κ, fun q => ((1 / l : ℝ) : EReal) * w q, I, 1 / l,
      kahler_smul hκ (sub_pos.2 hAl), ?_, by positivity, ?_, ?_⟩
    · have h1 := LocusPsh.isThetaPsh_smul hw (c := 1 / l) (by positivity)
      have h2 : (1 / l : ℝ) • ((l : ℝ) • (Θ - (1 / 2 : ℝ) • κ) + A • κ) =
          Θ - (1 / 2 - A / l) • κ := by
        rw [smul_add, smul_smul, smul_smul, one_div_mul_cancel hl'.ne', one_smul, sub_smul,
          one_div_mul_eq_div]
        abel
      rwa [h2] at h1
    · have h1 := hasAnalyticSing_mul (b := 1 / l) (by positivity) hsing
      rwa [mul_one] at h1
    · obtain ⟨B', hB'⟩ := minimalPotential_ge hu' hB
      exact (hI p 1).2 ⟨Eventually.of_forall fun q => contMDiffAt_const, weightIntegral_lt_top l hB'⟩
  · rintro ⟨κ, u, I, c, hκ, hu, hc, hsing, h1⟩
    obtain ⟨B, hB⟩ := bounded_of_unit hc hsing h1
    exact ⟨κ, u, B, hκ, hu, hB⟩

theorem bigCurrent (hR : Regularization E M) (h : AnalyticCurrent E M) : BigCurrent E M := by
  intro 𝒴 Θ hΘ hne
  rw [nonKahlerLocus_eq_analyticLocus hR hΘ] at hne ⊢
  obtain ⟨κ, u, I, c, hκ, hu, hc, hsing, hI⟩ := h 𝒴 Θ hΘ hne
  exact ⟨κ, u, hκ, hu, fun p hp => bounded_of_unit hc hsing ((hI p).2 hp)⟩

theorem locusPullback (hR : Regularization E M) (h : AnalyticLocusPullback E M) : LocusPullback E M := by
  intro 𝒵 𝒴 p Θ hΘ hne
  rw [nonKahlerLocus_eq_analyticLocus hR hΘ] at hne ⊢
  rw [nonKahlerLocus_eq_analyticLocus hR (hΘ.mpullback p.map p.contMDiff_real)]
  exact h 𝒵 𝒴 p Θ hΘ hne

end WeightedYTD
