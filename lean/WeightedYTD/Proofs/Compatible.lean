/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.WeightedSlope
public import WeightedYTD.Proofs.Assembly
import WeightedYTD.Proofs.Corollary

/-!
# The ray of a test configuration is unique

Two weak rays at bounded distance from the same smooth ray are equal, by convexity of the distance. So the
printed form of Theorem C gives the slope along every ray that satisfies `IsRay`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- Two weak rays of energy zero from `0` at bounded distance from each other agree for `s ≥ 0`. -/
theorem KahlerTorus.IsWeakRay.eq_of_dist_le (hG : DarvasBermanLu D) {U U' : ℝ → D.FinPot}
    (hU : D.IsWeakRay U) (hU' : D.IsWeakRay U') {K : ℝ} (h : ∀ s, 0 ≤ s → dist (U s) (U' s) ≤ K) (s : ℝ)
    (hs : 0 ≤ s) : U s = U' s := by
  obtain ⟨⟨o, ho, ho'⟩, -, hseg⟩ := hU
  obtain ⟨⟨z, hz, hz'⟩, -, hseg'⟩ := hU'
  have h0 : dist (U 0) (U' 0) = 0 := by
    rw [ho', hz', Pot.ext (ho.trans hz.symm), dist_self]
  have hbound : ∀ᶠ S : ℝ in atTop, dist (U s) (U' s) ≤ s / S * K := by
    filter_upwards [eventually_ge_atTop s, eventually_gt_atTop (0 : ℝ)] with S hsS hS
    have hmem : s / S ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs hS.le, (div_le_one hS).2 hsS⟩
    have hconv := (hG.convex _ _ (hseg S hS) (hseg' S hS)).2 (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hmem.2) hmem.1 (sub_add_cancel 1 (s / S))
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_mul, one_mul, h0,
      div_mul_cancel₀ s hS.ne'] at hconv
    exact hconv.trans (mul_le_mul_of_nonneg_left (h S hS.le) hmem.1)
  have hlim : Tendsto (fun S : ℝ => s / S * K) atTop (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_const_nhds.div_atTop tendsto_id).mul_const K
  exact dist_le_zero.1 (ge_of_tendsto hlim hbound)

/-- The ray of a test configuration is unique. -/
theorem Test.IsRay.unique (hG : DarvasBermanLu D) {𝒳 : Test D} {U U' : ℝ → D.FinPot} (hU : 𝒳.IsRay U)
    (hU' : 𝒳.IsRay U') (s : ℝ) (hs : 0 ≤ s) : U s = U' s := by
  haveI := D.connected
  obtain ⟨hW, P, K, hP, hK⟩ := hU
  obtain ⟨hW', P', K', hP', hK'⟩ := hU'
  refine hW.eq_of_dist_le hG hW' (K := K + K') (fun t ht => ?_) s hs
  have h1 := hK' t ht
  rw [← 𝒳.isNormalizedRay_unique D.dim_pos hP hP' t ht] at h1
  exact (dist_triangle_right _ _ (D.toFin (P t))).trans (add_le_add (hK t ht) h1)

/-- Theorem C for every ray that satisfies `IsRay` and for the normalized smooth ray. -/
theorem sjostromDyrefelt_of_theoremC (hG : DarvasBermanLu D) (hM : ApostolovJubertLahdili D)
    (hC : TheoremC D) : SjostromDyrefelt D := by
  haveI := D.connected
  intro 𝒳 θ hθ
  obtain ⟨⟨W, hW, hlim⟩, hsmooth⟩ := hC 𝒳 θ hθ
  refine ⟨fun U hU => hlim.congr' ?_, fun P hP => ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [hW.unique hG hU s hs]
  · obtain ⟨Q, hQ⟩ := 𝒳.exists_isSmoothRay
    refine (hsmooth Q hQ).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    obtain ⟨-, c, hc⟩ := hP s hs
    have hweight : D.IsWeight fun _ => D.scalAverage :=
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩
    rw [hM.add_const _ _ (isPosWeight_one D) hweight (balanced_one D.dim_pos) (Q s) (P s) (-c)
      fun x => by rw [hc, hQ, sub_eq_add_neg]]

/-- Every test configuration has a ray. -/
theorem configurationRays_of_theoremC (hC : TheoremC D) : ConfigurationRays D := by
  intro 𝒳
  obtain ⟨θ, hθ⟩ := 𝒳.exists_isDivisorForm fun i => 1 - (𝒳.mult i : ℝ)
  obtain ⟨⟨U, hU, -⟩, -⟩ := hC 𝒳 θ hθ
  exact ⟨U, hU⟩

end WeightedYTD
