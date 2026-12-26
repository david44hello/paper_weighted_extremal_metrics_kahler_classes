/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Rays
import WeightedYTD.Derived.MaxPot
import WeightedYTD.Proofs.Multiplier

/-!
# Rays with ordered potentials, and the growth of a ray

`OrderedRays` follows from the maximal ray of the maximum of two potentials and the distance formula for
ordered potentials: the maximum of the two rays lies below the maximal ray. The bound `U_s ≤ C s` follows from the bound for the supremum, because the speed of a
weak geodesic ray is constant.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- Two rays of energy zero whose potentials have the maximum `k` lie at distance at most `s E(k)` below their maximum. -/
theorem orderedRays (hL : MaximalRays D) (hO : OrderedDistance D) : OrderedRays D := by
  intro U U' φ φ' k hU hU' hφ hφ' _ _ hk
  obtain ⟨w, hw⟩ := hL k
  obtain ⟨u, hu, huv⟩ := hφ
  obtain ⟨u', hu', huv'⟩ := hφ'
  have key : ∀ s : ℝ, ∃ z : D.FinPot, 0 ≤ s → dist z (U s) ≤ s * k.energy ∧ dist z (U' s) ≤ s * k.energy := by
    intro s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact ⟨U s, fun h => absurd h (not_le.2 hs)⟩
    · obtain ⟨o, ho, hUo⟩ := hU.1
      obtain ⟨o', ho', hUo'⟩ := hU'.1
      have h1 : o = o' := KahlerTorus.Pot.ext (ho.trans ho'.symm)
      refine ⟨U 0, fun _ => ⟨by simp, ?_⟩⟩
      rw [hUo, hUo', h1]
      simp
    · obtain ⟨z, hz⟩ := exists_representsE_max hO (hu s hs) (hu' s hs)
      obtain ⟨hE, hle⟩ := hw s hs
      have h1 := hE z _ hz fun p => max_le
        (hle U φ u ⟨hU.1, hU.2.2⟩ hu huv (fun v => hk v ▸ le_max_left _ _) p)
        (hle U' φ' u' ⟨hU'.1, hU'.2.2⟩ hu' huv' (fun v => hk v ▸ le_max_right _ _) p)
      refine ⟨z, fun _ => ⟨?_, ?_⟩⟩
      · rw [dist_comm, hO _ _ ⟨_, _, hu s hs, hz, fun p => le_max_left _ _⟩, hU.2.1 s hs.le, sub_zero]
        exact h1
      · rw [dist_comm, hO _ _ ⟨_, _, hu' s hs, hz, fun p => le_max_right _ _⟩, hU'.2.1 s hs.le, sub_zero]
        exact h1
  choose W hW using key
  exact ⟨W, hW⟩

/-- A weak geodesic ray grows at most linearly. -/
theorem exists_growth (hG : DarvasBermanLu D) (hB : SupBound D) {U : ℝ → D.FinPot} (hU : D.IsWeakRay U)
    {u : ℝ → M → EReal} (hu : ∀ s, 0 < s → D.RepresentsE (U s) (u s)) :
    ∃ C : ℝ, ∀ s, 1 ≤ s → ∀ x, u s x ≤ ((C * s : ℝ) : EReal) := by
  obtain ⟨C, hC, hsup⟩ := hB
  obtain ⟨⟨o, ho, hUo⟩, -, hseg⟩ := hU
  refine ⟨C * dist (U 0) (U 1) + C, fun s hs x => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have h1 := hG.speed _ (hseg s hs0) 0 ⟨le_rfl, zero_le_one⟩ s⁻¹
    ⟨(inv_pos.2 hs0).le, inv_le_one_of_one_le₀ hs⟩
  simp only [zero_mul, one_mul, inv_mul_cancel₀ hs0.ne', zero_sub, abs_neg,
    abs_of_pos (inv_pos.2 hs0)] at h1
  have h2 : dist (U 0) (U s) = s * dist (U 0) (U 1) := by
    rw [h1, mul_inv_cancel_left₀ hs0.ne']
  refine (hsup o (U s) (u s) ho (hu s hs0) x).trans (EReal.coe_le_coe_iff.2 ?_)
  rw [← hUo, h2]
  nlinarith [mul_le_mul_of_nonneg_left hs hC]

/-- The multiplier ideals of a ray with the bound that every ray has. -/
theorem multiplierIdeals (hG : DarvasBermanLu D) (hB : SupBound D) (hI : BoundedMultiplierIdeals D) :
    MultiplierIdeals D := by
  intro U φ u hU hu hφ
  obtain ⟨C, hC⟩ := exists_growth hG hB hU hu
  exact ⟨C, hC, hI U φ u C hU hu hφ hC⟩

end WeightedYTD
