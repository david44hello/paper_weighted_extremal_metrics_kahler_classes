/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Paper.OwnSteps

/-!
# The slice of energy zero as a space with segments

The published facts about `(𝓔^{1,T}, d_1)` put the slice `E = 0` into the setting of `Engine`.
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

namespace KahlerTorus

/-- The largest lower semicontinuous extension is lower semicontinuous. -/
theorem lowerSemicontinuous_lscExt (F : D.Pot → ℝ) : LowerSemicontinuous (D.lscExt F) := by
  intro x y hy
  have h1 : ∃ z, y < z ∧ z < D.lscExt F x := exists_between hy
  obtain ⟨z, hyz, hz⟩ := h1
  have h2 : ∀ᶠ u in comap D.toFin (𝓝 x), z < (F u : EReal) := eventually_lt_of_lt_liminf hz
  obtain ⟨s, hs, hsub⟩ := mem_comap.1 h2
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 hs
  filter_upwards [ht.mem_nhds hxt] with w hw
  refine hyz.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  exact mem_comap.2 ⟨t, ht.mem_nhds hw, fun u hu => le_of_lt (show z < (F u : EReal) from hsub (hts hu))⟩

theorem uniformContinuous_energy (h : DarvasBermanLu D) :
    UniformContinuous fun u : D.Pot => D.energy u.1 := by
  refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε, hε, fun {a b} hab => ?_⟩
  rw [Real.dist_eq]
  exact (h.energy_lipschitz a b).trans_lt hab

theorem energyFin_toFin (h : DarvasBermanLu D) (u : D.Pot) :
    D.energyFin (D.toFin u) = D.energy u.1 :=
  UniformSpace.Completion.extension_coe (uniformContinuous_energy h) u

theorem continuous_energyFin : Continuous D.energyFin := UniformSpace.Completion.continuous_extension

/-- The segments of the slice satisfy the axioms of the abstract part. -/
theorem sliceSegmentAxioms (h : DarvasBermanLu D) : SegmentAxioms D.SliceSeg where
  exists_seg x y := by
    obtain ⟨γ, hγ, h0, h1⟩ := h.exists_seg x.1 y.1
    have hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, D.energyFin (γ t) = 0 := fun t ht => by
      rw [h.energy_affine γ hγ t ht, h0, h1, x.2, y.2]; simp
    classical
    refine ⟨fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨γ t, hE t ht⟩ else x, ?_, ?_, ?_⟩
    · obtain ⟨u, w, σ, hσ, hlim⟩ := hγ
      refine ⟨u, w, σ, hσ, fun t ht => ?_⟩
      simpa only [ht, dite_true] using hlim t ht
    · simp [h0]
    · simp [h1]
  speed γ hγ s hs t ht := h.speed _ hγ s hs t ht
  convex γ σ hγ hσ := h.convex _ _ hγ hσ
  restrict γ hγ a ha b hb := h.restrict _ hγ a ha b hb
  congr γ σ hγ hE := by
    obtain ⟨u, w, τ, hτ, hlim⟩ := hγ
    exact ⟨u, w, τ, hτ, fun t ht => by simpa only [hE ht] using hlim t ht⟩

/-- A weak ray, read in the slice. Negative times are sent to the starting point. -/
def sliceRay (U : ℝ → D.FinPot) (hU : ∀ s, 0 ≤ s → D.energyFin (U s) = 0) (s : ℝ) : D.Slice :=
  ⟨U (max s 0), hU _ (le_max_right _ _)⟩

theorem sliceRay_of_nonneg {U : ℝ → D.FinPot} (hU : ∀ s, 0 ≤ s → D.energyFin (U s) = 0) {s : ℝ}
    (hs : 0 ≤ s) : (sliceRay U hU s).1 = U s := by
  simp [sliceRay, hs]

theorem isRayFrom_sliceRay (h : DarvasBermanLu D) {U : ℝ → D.FinPot} (hU : D.IsWeakRay U)
    {o : D.Slice} (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) :
    IsRayFrom D.SliceSeg o (sliceRay U hU.2.1) := by
  obtain ⟨⟨z, hz, hz'⟩, hE, hseg⟩ := hU
  obtain ⟨z₁, hz₁, ho⟩ := ho
  refine ⟨Subtype.ext ?_, fun S hS => ?_⟩
  · rw [sliceRay_of_nonneg _ le_rfl, hz', ho]
    congr 1
    exact Pot.ext (hz.trans hz₁.symm)
  · obtain ⟨u, w, σ, hσ, hlim⟩ := hseg S hS
    refine ⟨u, w, σ, hσ, fun t ht => ?_⟩
    have h2 := sliceRay_of_nonneg hE (mul_nonneg ht.1 hS.le)
    simpa only [h2] using hlim t ht

/-- A ray of the slice is a weak ray. -/
theorem isWeakRay_of_isRayFrom {W : ℝ → D.Slice} {o : D.Slice}
    (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) (hW : IsRayFrom D.SliceSeg o W) :
    D.IsWeakRay fun s => (W s).1 := by
  obtain ⟨z, hz, ho⟩ := ho
  exact ⟨⟨z, hz, by simp only [hW.1, ho]⟩, fun s _ => (W s).2, fun S hS => hW.2 S hS⟩

/-- The chordal distance of two rays does not depend on where they are read. -/
theorem chordal_sliceRay {U W : ℝ → D.FinPot} (hU : ∀ s, 0 ≤ s → D.energyFin (U s) = 0)
    (hW : ∀ s, 0 ≤ s → D.energyFin (W s) = 0) :
    chordal (sliceRay U hU) (sliceRay W hW) = chordal U W := by
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Subtype.dist_eq, sliceRay_of_nonneg _ hs, sliceRay_of_nonneg _ hs]

/-- The radial slope of a ray does not depend on where it is read. -/
theorem radial_sliceRay (F : D.FinPot → EReal) {U : ℝ → D.FinPot}
    (hU : ∀ s, 0 ≤ s → D.energyFin (U s) = 0) :
    radial (fun x : D.Slice => F x.1) (sliceRay U hU) = radial F U := by
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [sliceRay_of_nonneg _ hs]

/-- The distance to the orbit of the potential zero, in the slice. -/
theorem orbitDistFin_eq (hT : TorusIsometries D) {o : D.Slice}
    (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) {A : (Fin r → ℝ) → D.Slice → D.Slice}
    (hA : ∀ (a : Fin r → ℝ) (w u : D.Pot) (h : D.energyFin (D.toFin w) = 0), D.IsTranslate a w u →
      (A a ⟨D.toFin w, h⟩).1 = D.toFin u) (x : D.Slice) :
    D.orbitDistFin x.1 = orbitDist o A x := by
  obtain ⟨z, hz, hoz⟩ := ho
  have hEz : D.energyFin (D.toFin z) = 0 := hoz ▸ o.2
  have ho' : o = ⟨D.toFin z, hEz⟩ := Subtype.ext hoz
  unfold orbitDistFin orbitDist
  rw [iInf]
  congr 1
  ext d
  constructor
  · rintro ⟨a, w, u, hw, hu, rfl⟩
    have hwz : w = z := Pot.ext (hw.trans hz.symm)
    subst hwz
    exact ⟨a, by simp only [ho', Subtype.dist_eq, hA a w u hEz hu]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨u, hu⟩ := hT.1 a z
    exact ⟨a, z, u, hz, hu, by simp only [ho', Subtype.dist_eq, hA a z u hEz hu]⟩

end KahlerTorus

end WeightedYTD
