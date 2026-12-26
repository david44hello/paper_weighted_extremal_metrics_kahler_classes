/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.Assembly
import all WeightedYTD.Proofs.Assembly
import all WeightedYTD.Proofs.Constants

/-!
# The orbit norm is a limit

The limit superior in the definition of the orbit norm `N_T(U)` of a weak geodesic ray is a limit, first part of
Lemma 1.3.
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

/-- The orbit norm of a weak geodesic ray is the limit of `d_G(U_s) / s`. -/
theorem tendsto_normT (hG : DarvasBermanLu D) (hT : TorusIsometries D) {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) :
    Tendsto (fun s : ℝ => D.orbitDistFin (U s) / s) atTop (𝓝 (D.normT U)) := by
  have := D.connected
  obtain ⟨o, A, ho, hA, hA'⟩ := exists_orbit hG hT
  have h1 := tendsto_orbitNorm (sliceSegmentAxioms hG) hA (isRayFrom_sliceRay hG hU ho)
  rw [orbitNorm_sliceRay hT ho hA' hU.2.1] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [← orbitDistFin_eq hT ho hA', sliceRay_of_nonneg _ hs]

end WeightedYTD
