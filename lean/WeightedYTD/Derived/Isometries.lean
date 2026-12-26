/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.OrbitGeodesic
public import WeightedYTD.Derived.IsoEnvelope

/-!
# The complex torus acts by isometries

Pullback by an element of the complex torus preserves the length of paths and the subgeodesics. So it acts by
isometries on the slice `E = 0` and preserves weak geodesics.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- The action of the complex torus on the slice of energy zero. -/
theorem torusIsometries (hG : DarvasBermanLu D) : TorusIsometries D := by
  refine ⟨exists_isTranslate_iso, fun o ho => ?_⟩
  obtain ⟨z, hz, hoz⟩ := ho
  have hEz : D.energy z.1 = 0 := by rw [hz, energy_zero_iso]
  let A : (Fin r → ℝ) → D.Slice → D.Slice := fun a x =>
    ⟨D.shiftFin a x.1, (energyFin_shiftFin hG a x.1).trans x.2⟩
  refine ⟨A, ⟨fun x => Subtype.ext (shiftFin_zero hG x.1),
    fun a b x => Subtype.ext (shiftFin_add hG a b x.1),
    fun a => Isometry.of_dist_eq fun x y => (isometry_shiftFin hG a).dist_eq x.1 y.1,
    fun a γ hγ => IsWeakSegment.shift hG a hγ, fun a => ?_⟩, fun a w u h hu => ?_⟩
  · have h1 := isWeakSegment_orbit hz a (fun t => D.shiftPot (t • a) z)
      fun t => isTranslate_shiftPot hG (t • a) hEz
    have h2 : (fun t : ℝ => (A (t • a) o).1) = fun t => D.toFin (D.shiftPot (t • a) z) :=
      funext fun t => (congrArg (D.shiftFin (t • a)) hoz).trans (shiftFin_toFin hG (t • a) z)
    change D.IsWeakSegment fun t : ℝ => (A (t • a) o).1
    rw [h2]
    exact h1
  · rw [eq_shiftPot_of_isTranslate hG (energy_eq_zero_of_energyFin hG h) hu]
    exact shiftFin_toFin hG a w

end WeightedYTD
