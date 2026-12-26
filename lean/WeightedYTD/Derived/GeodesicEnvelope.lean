/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Geodesics
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Derived.GeodesicEnvelopePotential
import WeightedYTD.Derived.IsoCylinder
import WeightedYTD.Derived.LocusDivisorKahler
import WeightedYTD.Derived.LocusIdealPsh
import all WeightedYTD.Derived.LocusIdeal

/-!
# The envelope of smooth subgeodesics is the weak geodesic

A smooth subgeodesic is a subgeodesic, and the smooth approximants of the weak geodesic are competitors of the envelope.
So the envelope of the smooth subgeodesics is the weak geodesic.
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

/-- A smooth subgeodesic is a subgeodesic. -/
theorem isSubgeodesic_of_smooth {φ : ℝ → M → ℝ} (h : D.IsSmoothSubgeodesic φ) :
    D.IsSubgeodesic fun t x => (φ t x : EReal) := by
  obtain ⟨Φ, hΦ, hpos⟩ := h
  -- the inclusion of the strip and the projection to `M`
  have hι : ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, ℂ × E) ∞ (Subtype.val : strip M → Cylinder M) :=
    contMDiff_subtype_val
  have hιR : ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) ∞ (Subtype.val : strip M → Cylinder M) :=
    contMDiff_subtype_val
  have hs : ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) ∞ (Cylinder.snd : Cylinder M → M) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact _root_.contMDiff_snd (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, E)) (M := ℂ) (N := M)
  have hsι : ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) ∞ fun p : strip M => Cylinder.snd p.1 := hs.comp hι
  let f : SmoothFun (ℂ × E) (strip M) := Φ.comp ⟨Subtype.val, hιR⟩
  let θ : SmoothTwoForm 𝓘(ℝ, ℂ × E) (strip M) :=
    SmoothForm.mpullback (fun p : strip M => Cylinder.snd p.1) contMDiff_strip_snd D.ω₀
  have hform : θ + ddc f = SmoothForm.mpullback (Subtype.val : strip M → Cylinder M) hιR
      (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc Φ) := by
    rw [map_add, mpullback_ddc_iso hι hιR]
    congr 1
    exact (SmoothForm.mpullback_mpullback _ _ hιR Cylinder.contMDiff_snd D.ω₀).symm
  -- the form is semipositive on the strip
  have hsemi : ∀ (q : strip M) (v : ℂ × E), 0 ≤ (θ + ddc f).eval₂ q v (Complex.I • v : ℂ × E) :=
    fun q v => by
      rw [hform]
      refine le_of_le_of_eq (hpos q.1 ⟨q.2.1.le, q.2.2.le⟩
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) (Subtype.val : strip M → Cylinder M) q v)) ?_
      refine Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
      refine congrArg (fun s : ℂ × E => (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ +
        ddc Φ).eval₂ q.1 (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) (Subtype.val : strip M → Cylinder M) q v) s) ?_
      exact (MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
        (hι.mdifferentiableAt (by simp)) Complex.I v).symm
  -- the form has local potentials
  have hloc : ∀ q : strip M, ∃ G : SmoothFun (ℂ × E) (strip M),
      ∀ᶠ p in 𝓝 q, ∀ a b : ℂ × E, (θ + ddc f).eval₂ p a b = (ddc G).eval₂ p a b := fun q => by
    obtain ⟨G, hG⟩ := GeoEnvelope.exists_local_potential D.kahler (Cylinder.snd q.1)
    refine ⟨G.comp ⟨fun p : strip M => Cylinder.snd p.1, contMDiff_strip_snd⟩ + f, ?_⟩
    have hc : Tendsto (fun p : strip M => Cylinder.snd p.1) (𝓝 q) (𝓝 (Cylinder.snd q.1)) :=
      (contMDiff_strip_snd (E := E)).continuous.tendsto q
    filter_upwards [hc.eventually hG] with p hp a b
    have h1 : ddc (G.comp ⟨fun p : strip M => Cylinder.snd p.1, contMDiff_strip_snd⟩ + f) =
        SmoothForm.mpullback (fun p : strip M => Cylinder.snd p.1) contMDiff_strip_snd (ddc G) +
          ddc f := by
      rw [mpullback_ddc_iso hsι contMDiff_strip_snd]
      simp only [ddc, map_add, smul_add]
    rw [h1]
    refine (SmoothBundleForm.eval₂_add _ _ _ _ _).trans
      (Eq.trans ?_ (SmoothBundleForm.eval₂_add _ _ _ _ _).symm)
    refine congrArg (· + (ddc f).eval₂ p a b) ?_
    refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans
      (Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm)
    exact hp _ _
  have h0 := LocusPsh.isThetaPsh_add_form (LocusIdeal.isThetaPsh_zero (F := ℂ × E) (W := strip M))
    hloc hsemi
  rw [zero_add] at h0
  have h1 := IsThetaPsh.of_add_ddc h0
  have h2 : (fun p : strip M => (f p : EReal) + 0) = fun p => (φ p.1.1.re p.1.2 : EReal) :=
    funext fun p => by
      rw [add_zero]
      exact congrArg _ (hΦ p.1)
  rw [h2] at h1
  exact h1

/-- A smooth subgeodesic is continuous in time. -/
private theorem continuous_time {φ : ℝ → M → ℝ} (h : D.IsSmoothSubgeodesic φ) (y : M) :
    Continuous fun s => (φ s y : EReal) := by
  obtain ⟨Φ, hΦ, -⟩ := h
  have h1 : Continuous fun s : ℝ => ((s : ℂ), y) :=
    Complex.continuous_ofReal.prodMk continuous_const
  have h2 : Continuous fun s : ℝ => Φ (((s : ℂ), y) : Cylinder M) :=
    Φ.contMDiff.continuous.comp h1
  have h3 : (fun s : ℝ => Φ (((s : ℂ), y) : Cylinder M)) = fun s => φ s y := funext fun s => hΦ _
  rw [h3] at h2
  exact continuous_coe_real_ereal.comp h2

/-- The envelope of the smooth subgeodesics is the weak geodesic. -/
theorem coe_envelope_eq_geodesic (h : FiniteEnergyGeodesics D) (u w : D.Pot) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : M) : (D.envelope u w t x : EReal) = D.geodesic u w t x := by
  have hbdd := bddAbove_envelope_iso u w ht x
  have hne := nonempty_envelope_iso u w t x
  refine le_antisymm ?_ ?_
  · -- every competitor lies below the geodesic
    have hle : ∀ φ : ℝ → M → ℝ, D.IsSmoothSubgeodesic φ → (∀ y, φ 0 y ≤ u.1 y) → (∀ y, φ 1 y ≤ w.1 y) →
        (φ t x : EReal) ≤ D.geodesic u w t x := fun φ hφ h0 h1 => by
      unfold geodesic
      split_ifs with ht0 ht1
      · rw [le_antisymm ht0 ht.1]
        exact EReal.coe_le_coe_iff.2 (h0 x)
      · rw [le_antisymm ht.2 ht1]
        exact EReal.coe_le_coe_iff.2 (h1 x)
      · refine le_sSup ⟨fun t x => (φ t x : EReal), isSubgeodesic_of_smooth hφ, fun y => ?_, fun y => ?_, rfl⟩
        · rw [(((continuous_time hφ y).tendsto 0).mono_left nhdsWithin_le_nhds).limsup_eq]
          exact EReal.coe_le_coe_iff.2 (h0 y)
        · rw [(((continuous_time hφ y).tendsto 1).mono_left nhdsWithin_le_nhds).limsup_eq]
          exact EReal.coe_le_coe_iff.2 (h1 y)
    obtain ⟨_, φ₀, hφ₀, h0, h1, -⟩ := id hne
    have hbot : D.geodesic u w t x ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle φ₀ hφ₀ h0 h1)
    by_cases htop : D.geodesic u w t x = ⊤
    · rw [htop]; exact le_top
    · rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      refine csSup_le hne ?_
      rintro _ ⟨φ, hφ, h0, h1, rfl⟩
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
      exact hle φ hφ h0 h1
  · -- the approximants are competitors
    refine EReal.le_of_forall_lt_iff_le.1 fun c hc => ?_
    have hc' : D.envelope u w t x < c := EReal.coe_lt_coe_iff.1 hc
    obtain ⟨φ, hφ, h0, h1, hle⟩ := h.approximants u w (c - D.envelope u w t x) (sub_pos.2 hc')
    refine (hle t ht x).trans (EReal.coe_le_coe_iff.2 ?_)
    have h2 : φ t x ≤ D.envelope u w t x :=
      le_csSup hbdd ⟨φ, hφ, fun y => (h0 y).le, fun y => (h1 y).le, rfl⟩
    linarith

end WeightedYTD
