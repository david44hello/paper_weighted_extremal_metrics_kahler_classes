/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.WeightedSlope
public import WeightedYTD.Derived.TestRay
public import WeightedYTD.Derived.Isometries
import WeightedYTD.Proofs.TwistedSlopeGrowth
import WeightedYTD.Proofs.TwistedSlopeEnergy
import WeightedYTD.Proofs.TwistedSlopeCurve

/-!
# The slope of `J` along the twisted rays

The asymptotic slope of the Aubin functional exists along every twist of the smooth ray of a test
configuration, last part of Lemma 1.3. So the limit superior in `KahlerTorus.reducedJ` is a limit.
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

/-- The potential of energy zero of `exp(i a)^* ω` is every other invariant potential of this form minus its
energy. -/
private theorem orbPot_eq_sub_energy {a : Fin r → ℝ} (w : D.Pot)
    (hw : D.form w.1 = D.T.pullForm_iso a D.ω₀) (x : M) : (D.orbPot a).1 x = w.1 x - D.energy w.1 := by
  have := D.connected
  have h1 : ddc ((D.orbPot a).1 - w.1) = 0 := by
    have h2 : ddc (D.orbPot a).1 = ddc w.1 := add_left_cancel ((form_orbPot a).trans hw.symm)
    simp only [ddc, map_sub, smul_sub] at h2 ⊢
    exact sub_eq_zero.2 h2
  obtain ⟨c, hc⟩ := eq_const_of_ddc_eq_zero_iso h1
  have h3 : ∀ x, (D.orbPot a).1 x = w.1 x + c := fun x => by
    have h4 : (D.orbPot a).1 x - w.1 x = c := hc x
    linarith
  have h5 := energy_add_const D.dim_pos w (D.orbPot a) c h3
  rw [energy_orbPot] at h5
  rw [h3]
  linarith

/-- The slope of `J` along the twisted smooth ray exists. -/
private theorem exists_tendsto_twistedJ (hG : DarvasBermanLu D) (hC : CompatibleRay D) (𝒳 : Test D)
    {P : ℝ → D.Pot} (hP : 𝒳.IsNormalizedRay P) (a : Fin r → ℝ) :
    ∃ L : ℝ, Tendsto (fun s : ℝ =>
      sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop (𝓝 L) := by
  have := D.connected
  obtain ⟨R, hR⟩ := 𝒳.exists_isSmoothRay
  obtain ⟨u, -, h0, hform, hinv, hder, -⟩ := exists_orbitPotential D a
  obtain ⟨e, he⟩ := 𝒳.exists_tendsto_energy hG hC hR
  obtain ⟨B, hB⟩ := exists_orbitPotential_bound D h0 hder
  obtain ⟨k, K, hk, hK, hgrow⟩ := 𝒳.exists_pot_growth
  -- the twisted smooth ray before the normalization
  let Q : ℝ → M → ℝ := fun s x => (R s).1 (D.T.imag (s • a) x) + u s x
  have hQc : ∀ s, Continuous (Q s) := fun s =>
    ((R s).1.contMDiff.continuous.comp (D.T.contMDiff_imag_iso (s • a)).continuous).add
      (u s).contMDiff.continuous
  have hconv := convexOn_mean (D := D) hQc fun x => 𝒳.convexOn_twist hR a x fun σ => hder σ x
  have hup : ∀ s, 0 ≤ s → D.vol⁻¹ * intPow D.ω₀ (Q s) ≤ K + (k + B) * s := fun s hs => by
    refine mean_le (hQc s) fun x => ?_
    have h1 := (le_abs_self _).trans (hgrow (D.T.imag (s • a) x) (Real.exp s : ℂ))
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_exp, max_eq_right hs] at h1
    have h2 := (le_abs_self _).trans (hB s x)
    rw [abs_of_nonneg hs] at h2
    have h3 : (R s).1 (D.T.imag (s • a) x) = 𝒳.pot (𝒳.point (D.T.imag (s • a) x) (Real.exp s : ℂ)) :=
      hR s _
    change (R s).1 (D.T.imag (s • a) x) + u s x ≤ _
    rw [h3, add_mul]
    linarith
  obtain ⟨L, hL⟩ := exists_tendsto_div_of_convexOn hconv hup
  refine ⟨L - e - D.energy (u 1), ((hL.sub he).sub_const (D.energy (u 1))).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  obtain ⟨hPE, c, hc⟩ := hP s hs.le
  -- the constant of the normalization is the energy of the smooth ray
  have hcR : ∀ x, (P s).1 x = (R s).1 x + -c := fun x => by rw [hc x, hR s x, sub_eq_add_neg]
  have hcE : c = D.energy (R s).1 := by
    have h1 := energy_add_const D.dim_pos (R s) (P s) (-c) hcR
    linarith
  -- the orbit potential
  have hform' : D.form (u s) = D.T.pullForm_iso (s • a) D.ω₀ := SmoothBundleForm.ext_eval₂ fun x y z =>
    (hform s x y z).trans (D.T.eval₂_pullForm_iso (s • a) D.ω₀ x y z).symm
  let w : D.Pot := ⟨u s, isKahlerForm_of_act _ (hform s), hinv s⟩
  have hw := orbPot_eq_sub_energy w hform'
  have hwE : D.energy w.1 = s * D.energy (u 1) := energy_orbitPotential h0 hform hinv hder s
  -- the set has one element
  have hset : {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} =
      {D.aubinJ (D.shiftPot (s • a) (P s)).1} := by
    ext c'
    constructor
    · rintro ⟨u', hu', rfl⟩
      rw [eq_shiftPot_of_isTranslate hG hPE hu']
      rfl
    · rintro rfl
      exact ⟨_, isTranslate_shiftPot hG (s • a) hPE, rfl⟩
  have hval : ((D.shiftPot (s • a) (P s)).1 : M → ℝ) =
      fun x => Q s x + (-D.energy (R s).1 - s * D.energy (u 1)) := funext fun x => by
    change (P s).1 (D.T.imag (s • a) x) + (D.orbPot (s • a)).1 x = _
    rw [hw x, hwE, hcR, hcE]
    change _ = (R s).1 (D.T.imag (s • a) x) + u s x + _
    ring
  have hJ : D.aubinJ (D.shiftPot (s • a) (P s)).1 =
      D.vol⁻¹ * intPow D.ω₀ (Q s) - D.energy (R s).1 - s * D.energy (u 1) := by
    rw [aubinJ, energy_shiftPot hG, hPE, hval, mean_add_const (hQc s)]
    ring
  rw [hset, csInf_singleton, hJ]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp

/-- The slope of `J` along the twist of the smooth ray by `exp(i s a)` is a limit. -/
theorem tendsto_twistedJ (hG : DarvasBermanLu D) (hC : CompatibleRay D) (𝒳 : Test D) {P : ℝ → D.Pot}
    (hP : 𝒳.IsNormalizedRay P) (a : Fin r → ℝ) :
    Tendsto (fun s : ℝ => sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop
      (𝓝 (limsup (fun s : ℝ => sInf {c | ∃ u : D.Pot,
        D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_twistedJ hG hC 𝒳 hP a
  rwa [hL.limsup_eq]

end WeightedYTD
