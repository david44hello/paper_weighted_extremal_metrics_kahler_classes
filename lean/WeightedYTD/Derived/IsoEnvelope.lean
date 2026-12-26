/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.IsoAction
public import WeightedYTD.Derived.IsoCylinder
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The action on weak geodesics

The pullback under `(z, x) ↦ (z, exp(i a) x)` preserves smooth subgeodesics, so it preserves the envelope and
weak segments.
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

namespace KahlerTorus

variable (D) in
/-- The map `(z, x) ↦ (z, exp(i a) x)`. -/
private def cylMap (a : Fin r → ℝ) (p : Cylinder M) : Cylinder M := (p.1, D.T.imag a p.2)

/-- The pullback of a smooth subgeodesic, plus `o_a`, is a smooth subgeodesic. -/
theorem IsSmoothSubgeodesic.shift {φ : ℝ → M → ℝ} (h : D.IsSmoothSubgeodesic φ) (a : Fin r → ℝ) :
    D.IsSmoothSubgeodesic fun t x => φ t (D.T.imag a x) + (D.orbPot a).1 x := by
  obtain ⟨Φ, hΦ, hpos⟩ := h
  have hC : ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, ℂ × E) ∞ (cylMap D a) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact contMDiff_fst.prodMk ((D.T.contMDiff_imag_iso a).comp contMDiff_snd)
  have hCR : ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) ∞ (cylMap D a) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hC.restrictScalars ℝ
  have hs : ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) ∞ (Cylinder.snd : Cylinder M → M) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact _root_.contMDiff_snd (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, E)) (M := ℂ) (N := M)
  let F₁ : SmoothFun (ℂ × E) (Cylinder M) := Φ.comp ⟨cylMap D a, hCR⟩
  let F₂ : SmoothFun (ℂ × E) (Cylinder M) := (D.orbPot a).1.comp ⟨Cylinder.snd, Cylinder.contMDiff_snd⟩
  have hform : SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc (F₁ + F₂) =
      SmoothForm.mpullback (cylMap D a) hCR
        (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc Φ) := by
    have h1 : SmoothForm.mpullback (cylMap D a) hCR
        (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀) =
          SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd (D.T.pullForm_iso a D.ω₀) :=
      SmoothForm.mpullback_mpullback_of_comp_eq hCR Cylinder.contMDiff_snd Cylinder.contMDiff_snd
        (D.T.contMDiff_imag_real_iso a) rfl D.ω₀
    have h2 : SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd (D.T.pullForm_iso a D.ω₀) =
        SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc F₂ := by
      rw [← form_orbPot, form, addDdc, map_add, mpullback_ddc_iso hs Cylinder.contMDiff_snd]
    have h3 : ddc (F₁ + F₂) = ddc F₁ + ddc F₂ := by simp only [ddc, map_add, smul_add]
    rw [map_add, h1, h2, h3, mpullback_ddc_iso hC hCR]
    abel
  refine ⟨F₁ + F₂, fun p => ?_, fun p hp y => ?_⟩
  · exact congrArg (· + (D.orbPot a).1 p.2) (hΦ (cylMap D a p))
  · rw [hform]
    refine le_of_le_of_eq (hpos (cylMap D a p) hp
      (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) (cylMap D a) p y)) ?_
    refine Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
    refine congrArg (fun s : ℂ × E => (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ +
      ddc Φ).eval₂ (cylMap D a p) (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) (cylMap D a) p y) s) ?_
    exact (MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
      (hC.mdifferentiableAt (by simp)) Complex.I y).symm

theorem orbPot_neg_imag (hG : DarvasBermanLu D) (a : Fin r → ℝ) (x : M) :
    (D.orbPot (-a)).1 (D.T.imag a x) + (D.orbPot a).1 x = 0 := by
  let w := D.orbPot a
  have h : (D.shiftPot a (D.shiftPot (-a) w)).1 x = w.1 x := by
    rw [← shiftPot_add hG, add_neg_cancel, shiftPot_zero hG]
  have h2 : (D.shiftPot a (D.shiftPot (-a) w)).1 x =
      w.1 (D.T.imag (-a) (D.T.imag a x)) + (D.orbPot (-a)).1 (D.T.imag a x) + (D.orbPot a).1 x := rfl
  rw [h2, ← D.T.imag_add_iso, neg_add_cancel, D.T.imag_zero_iso] at h
  linarith

/-- The envelope of the images is the image of the envelope. -/
theorem envelope_shiftPot (hG : DarvasBermanLu D) (a : Fin r → ℝ) (u w : D.Pot) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : M) : D.envelope (D.shiftPot a u) (D.shiftPot a w) t x =
      D.envelope u w t (D.T.imag a x) + (D.orbPot a).1 x := by
  have h := (OrderIso.addRight ((D.orbPot a).1 x)).map_csSup' (nonempty_envelope_iso u w t (D.T.imag a x))
    (bddAbove_envelope_iso u w ht (D.T.imag a x))
  refine Eq.trans ?_ h.symm
  unfold envelope
  congr 1
  have hcancel : ∀ y, D.T.imag a (D.T.imag (-a) y) = y := fun y => by
    rw [← D.T.imag_add_iso, add_neg_cancel, D.T.imag_zero_iso]
  have hcancel' : ∀ y, D.T.imag (-a) (D.T.imag a y) = y := fun y => by
    rw [← D.T.imag_add_iso, neg_add_cancel, D.T.imag_zero_iso]
  have ho : ∀ y, (D.orbPot a).1 (D.T.imag (-a) y) + (D.orbPot (-a)).1 y = 0 := fun y => by
    have h1 := orbPot_neg_imag hG (-a) y
    rwa [neg_neg] at h1
  ext c
  constructor
  · rintro ⟨φ, hφ, h0, h1, rfl⟩
    have key : ∀ (s : ℝ) (v : D.Pot), (∀ y, φ s y ≤ (D.shiftPot a v).1 y) →
        ∀ y, φ s (D.T.imag (-a) y) + (D.orbPot (-a)).1 y ≤ v.1 y := fun s v hv y => by
      have h2 : φ s (D.T.imag (-a) y) ≤
          v.1 (D.T.imag a (D.T.imag (-a) y)) + (D.orbPot a).1 (D.T.imag (-a) y) := hv _
      rw [hcancel] at h2
      have h3 := ho y
      linarith
    refine ⟨φ t (D.T.imag (-a) (D.T.imag a x)) + (D.orbPot (-a)).1 (D.T.imag a x),
      ⟨_, hφ.shift (-a), key 0 u h0, key 1 w h1, rfl⟩, ?_⟩
    change φ t (D.T.imag (-a) (D.T.imag a x)) + (D.orbPot (-a)).1 (D.T.imag a x) + (D.orbPot a).1 x = φ t x
    rw [hcancel', add_assoc, orbPot_neg_imag hG, add_zero]
  · rintro ⟨_, ⟨φ, hφ, h0, h1, rfl⟩, rfl⟩
    exact ⟨_, hφ.shift a, fun y => add_le_add_left (h0 (D.T.imag a y)) ((D.orbPot a).1 y),
      fun y => add_le_add_left (h1 (D.T.imag a y)) ((D.orbPot a).1 y), rfl⟩

/-! ### The completion -/

variable (D) in
/-- The extension of `S_a` to the completion. -/
def shiftFin (a : Fin r → ℝ) : D.FinPot → D.FinPot := UniformSpace.Completion.map (D.shiftPot a)

theorem continuous_shiftFin (a : Fin r → ℝ) : Continuous (D.shiftFin a) :=
  UniformSpace.Completion.continuous_map

theorem shiftFin_toFin (hG : DarvasBermanLu D) (a : Fin r → ℝ) (w : D.Pot) :
    D.shiftFin a (D.toFin w) = D.toFin (D.shiftPot a w) :=
  UniformSpace.Completion.map_coe (isometry_shiftPot hG a).uniformContinuous w

theorem isometry_shiftFin (hG : DarvasBermanLu D) (a : Fin r → ℝ) : Isometry (D.shiftFin a) :=
  (isometry_shiftPot hG a).completion_map

theorem shiftFin_zero (hG : DarvasBermanLu D) (x : D.FinPot) : D.shiftFin 0 x = x := by
  refine UniformSpace.Completion.induction_on x (isClosed_eq (continuous_shiftFin 0) continuous_id)
    fun w => ?_
  exact (shiftFin_toFin hG 0 w).trans (congrArg D.toFin (shiftPot_zero hG w))

theorem shiftFin_add (hG : DarvasBermanLu D) (a b : Fin r → ℝ) (x : D.FinPot) :
    D.shiftFin (a + b) x = D.shiftFin a (D.shiftFin b x) := by
  refine UniformSpace.Completion.induction_on x (isClosed_eq (continuous_shiftFin _)
    ((continuous_shiftFin a).comp (continuous_shiftFin b))) fun w => ?_
  refine (shiftFin_toFin hG (a + b) w).trans ((congrArg D.toFin (shiftPot_add hG a b w)).trans ?_)
  exact (shiftFin_toFin hG a _).symm.trans (congrArg (D.shiftFin a) (shiftFin_toFin hG b w).symm)

private theorem energyFin_toFin_iso (hG : DarvasBermanLu D) (u : D.Pot) :
    D.energyFin (D.toFin u) = D.energy u.1 := by
  have h : UniformContinuous fun u : D.Pot => D.energy u.1 := by
    refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε, hε, fun {a b} hab => ?_⟩
    rw [Real.dist_eq]
    exact (hG.energy_lipschitz a b).trans_lt hab
  exact UniformSpace.Completion.extension_coe h u

theorem energy_eq_zero_of_energyFin (hG : DarvasBermanLu D) {u : D.Pot}
    (h : D.energyFin (D.toFin u) = 0) : D.energy u.1 = 0 := by
  rwa [energyFin_toFin_iso hG] at h

theorem energyFin_shiftFin (hG : DarvasBermanLu D) (a : Fin r → ℝ) (x : D.FinPot) :
    D.energyFin (D.shiftFin a x) = D.energyFin x := by
  have hc : Continuous D.energyFin := UniformSpace.Completion.continuous_extension
  refine UniformSpace.Completion.induction_on x (isClosed_eq (hc.comp (continuous_shiftFin a)) hc)
    fun w => ?_
  refine (congrArg D.energyFin (shiftFin_toFin hG a w)).trans ?_
  rw [energyFin_toFin_iso hG, energy_shiftPot hG]
  exact (energyFin_toFin_iso hG w).symm

theorem Represents.shift (hG : DarvasBermanLu D) (a : Fin r → ℝ) {x : D.FinPot} {f : M → ℝ}
    (h : D.Represents x f) :
    D.Represents (D.shiftFin a x) fun y => f (D.T.imag a y) + (D.orbPot a).1 y := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨fun j => D.shiftPot a (u j), fun y i j hij => ?_, fun y => ?_, ?_⟩
  · exact add_le_add_left (h1 (D.T.imag a y) hij) ((D.orbPot a).1 y)
  · exact (h2 (D.T.imag a y)).add_const ((D.orbPot a).1 y)
  · exact (((continuous_shiftFin a).tendsto x).comp h3).congr fun j => shiftFin_toFin hG a (u j)

/-- The extension of `S_a` preserves weak segments. -/
theorem IsWeakSegment.shift (hG : DarvasBermanLu D) (a : Fin r → ℝ) {γ : ℝ → D.FinPot}
    (h : D.IsWeakSegment γ) : D.IsWeakSegment fun t => D.shiftFin a (γ t) := by
  obtain ⟨u, w, σ, h1, h2⟩ := h
  refine ⟨fun j => D.shiftPot a (u j), fun j => D.shiftPot a (w j), fun j t => D.shiftFin a (σ j t),
    fun j t ht => ?_, fun t ht => ((continuous_shiftFin a).tendsto (γ t)).comp (h2 t ht)⟩
  have h3 := (h1 j t ht).shift hG a
  have h4 : D.envelope (D.shiftPot a (u j)) (D.shiftPot a (w j)) t =
      fun y => D.envelope (u j) (w j) t (D.T.imag a y) + (D.orbPot a).1 y :=
    funext fun y => envelope_shiftPot hG a (u j) (w j) ht y
  rw [h4]
  exact h3

end KahlerTorus

end WeightedYTD
