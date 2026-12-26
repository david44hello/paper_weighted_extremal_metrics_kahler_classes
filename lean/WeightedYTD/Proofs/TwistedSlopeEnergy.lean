/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Rays
public import WeightedYTD.Proofs.OrbitPotential
public import WeightedYTD.Proofs.Constants
import WeightedYTD.Proofs.SliceGeometry
import WeightedYTD.Derived.GeoChange
import WeightedYTD.Derived.GeoEnergy
import Mathlib.Analysis.Convex.Slope
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Energies along the twisted rays, and slopes of convex functions

The energy of the orbit potentials is linear, the energy of the smooth ray has a slope, the mean of a
convex family is convex, and a convex function of at most linear growth has a slope. The lemmas on the orbit
are copied from `Derived.OrbitGeodesic`, the ones on integrals from `Derived.GeoChange`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Slopes of convex functions -/

/-- A convex function that is at most `A + B s` for `s ≥ 0` has a slope at infinity. -/
theorem exists_tendsto_div_of_convexOn {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) {A B : ℝ}
    (hb : ∀ s, 0 ≤ s → h s ≤ A + B * s) : ∃ L, Tendsto (fun s : ℝ => h s / s) atTop (𝓝 L) := by
  let g : ℝ → ℝ := fun s => (h (max 1 s) - h 0) / (max 1 s - 0)
  have hpos : ∀ s : ℝ, 0 < max 1 s := fun s => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hg : Monotone g := fun s t hst =>
    hh.secant_mono (Set.mem_univ 0) (Set.mem_univ _) (Set.mem_univ _) (hpos s).ne' (hpos t).ne'
      (max_le_max le_rfl hst)
  have hbdd : BddAbove (Set.range g) := by
    refine ⟨|A - h 0| + B, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1 := hb (max 1 s) (hpos s).le
    have h2 : |A - h 0| ≤ |A - h 0| * max 1 s :=
      le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _)
    have h3 := le_abs_self (A - h 0)
    simp only [g, sub_zero]
    rw [div_le_iff₀ (hpos s), add_mul]
    linarith
  have h1 := tendsto_atTop_ciSup hg hbdd
  have h2 : Tendsto (fun s : ℝ => h 0 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨_, (h1.add h2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs0 : s ≠ 0 := (lt_of_lt_of_le one_pos hs).ne'
  simp only [g, max_eq_right hs, sub_zero]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-! ### Integrals -/

namespace KahlerTorus

omit [T2Space M] [CompactSpace M] in
private theorem intPow_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

omit [T2Space M] in
private theorem intPow_add (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) : intPow β (fun x => f x + g x) = intPow β f + intPow β g :=
  integralTopForm_add_smul_of_compactSpace _ (β.wedgePow _).isSmoothForm hf hg

omit [T2Space M] in
private theorem intPow_add_const (β : SmoothTwoForm 𝓘(ℝ, E) M) {f : M → ℝ} (hf : Continuous f)
    (c : ℝ) : intPow β (fun x => f x + c) = intPow β f + c * intPow β fun _ => 1 := by
  rw [intPow_add β hf continuous_const, ← intPow_const_mul]
  simp only [mul_one]

omit [T2Space M] in
private theorem vol_pos [ConnectedSpace M] (hn : 0 < finrank ℂ E) : 0 < D.vol := by
  have h := D.kahler.mongeAmpereVolume_pos (n := finrank ℂ E) rfl hn
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at h
  simpa only [vol, intPow, one_smul] using h

omit [T2Space M] [CompactSpace M] in
/-- The top power of a Kähler form is nonnegative on positively oriented bases. -/
private theorem wedgePow_nonneg {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) (x : M)
    (b : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : b.orientation = (complexManifoldOrientation E M).orientationAt x) :
    0 ≤ (β.wedgePow (finrank ℂ E)).val x b := by
  have hnR : finrank ℝ E = 2 * finrank ℂ E := finrank_real_of_complex E
  have ho := hβ.tames.volumeOrientation_eq_complexManifoldOrientation (n := finrank ℂ E) rfl
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at ho
  rw [← ho] at hb
  have h := (hβ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
  rw [SmoothTwoForm.volumeForm_apply, _root_.smul_apply, smul_eq_mul] at h
  rw [SmoothForm.wedgePow_apply]
  exact ((mul_pos_iff_of_pos_left (by positivity)).mp h).le

/-- The integral of a nonnegative function against the top power of a Kähler form is nonnegative. -/
private theorem intPow_nonneg (hn : 0 < finrank ℂ E) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E) {f : M → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ intPow β f := by
  have : NeZero (2 * finrank ℂ E) := ⟨by omega⟩
  refine integralTopForm_nonneg _ fun x c hc => ?_
  rw [_root_.smul_apply, smul_eq_mul]
  exact mul_nonneg (hf x) (wedgePow_nonneg hβ x c hc)

/-- The mean over `ω^n` of a family of continuous functions that is convex in the parameter is convex. -/
theorem convexOn_mean {Q : ℝ → M → ℝ} (hc : ∀ s, Continuous (Q s))
    (hQ : ∀ x, ConvexOn ℝ Set.univ fun s => Q s x) :
    ConvexOn ℝ Set.univ fun s => D.vol⁻¹ * intPow D.ω₀ (Q s) := by
  have := D.connected
  have hn := D.dim_pos
  have hV : 0 < D.vol := vol_pos hn
  refine ⟨convex_univ, fun s _ t _ α β hα hβ hαβ => ?_⟩
  have h1 := intPow_nonneg hn D.kahler
    (f := fun x => (α * Q s x + β * Q t x) + -1 * Q (α * s + β * t) x) fun x => by
      have h2 := (hQ x).2 (Set.mem_univ s) (Set.mem_univ t) hα hβ hαβ
      simp only [smul_eq_mul] at h2
      linarith
  rw [intPow_add D.ω₀ (f := fun x => α * Q s x + β * Q t x) (g := fun x => -1 * Q (α * s + β * t) x)
      (((hc s).const_mul α).add ((hc t).const_mul β)) ((hc _).const_mul _),
    intPow_add D.ω₀ (f := fun x => α * Q s x) (g := fun x => β * Q t x)
      ((hc s).const_mul α) ((hc t).const_mul β), intPow_const_mul, intPow_const_mul,
    intPow_const_mul] at h1
  simp only [smul_eq_mul]
  have h3 : intPow D.ω₀ (Q (α * s + β * t)) ≤ α * intPow D.ω₀ (Q s) + β * intPow D.ω₀ (Q t) := by
    linarith
  calc D.vol⁻¹ * intPow D.ω₀ (Q (α * s + β * t))
      ≤ D.vol⁻¹ * (α * intPow D.ω₀ (Q s) + β * intPow D.ω₀ (Q t)) :=
        mul_le_mul_of_nonneg_left h3 (inv_pos.2 hV).le
    _ = _ := by ring

/-- The mean over `ω^n` is at most an upper bound of the function. -/
theorem mean_le {f : M → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ x, f x ≤ K) :
    D.vol⁻¹ * intPow D.ω₀ f ≤ K := by
  have := D.connected
  have hn := D.dim_pos
  have hV : 0 < D.vol := vol_pos hn
  have h1 := intPow_nonneg hn D.kahler (f := fun x => -1 * f x + K) fun x => by linarith [hK x]
  rw [intPow_add_const (f := fun x => -1 * f x) _ (hf.const_mul _), intPow_const_mul] at h1
  have h2 : (intPow D.ω₀ fun _ => 1) = D.vol := rfl
  rw [h2] at h1
  rw [inv_mul_le_iff₀ hV]
  linarith

/-- The mean of a function plus a constant. -/
theorem mean_add_const {f : M → ℝ} (hf : Continuous f) (c : ℝ) :
    (D.vol⁻¹ * intPow D.ω₀ fun x => f x + c) = D.vol⁻¹ * intPow D.ω₀ f + c := by
  have := D.connected
  have hV : 0 < D.vol := vol_pos D.dim_pos
  have h2 : (intPow D.ω₀ fun _ => 1) = D.vol := rfl
  rw [intPow_add_const _ hf, h2]
  field_simp

end KahlerTorus

/-! ### The energy along the orbit is linear -/

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem imag_add (T : TorusAction E M r) (a : Fin r → ℝ) (s t : ℝ) (x : M) :
    T.imag (t • a) (T.imag (s • a) x) = T.imag ((s + t) • a) x := by
  unfold TorusAction.imag
  rw [← T.act_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

omit [T2Space M] in
/-- The cocycle property of the orbit potentials. -/
private theorem orbit_add {a : Fin r → ℝ} {u : ℝ → SmoothFun E M} (h0 : u 0 = 0)
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ) (s t : ℝ) (x : M) :
    u (s + t) x = u s x + u t (D.T.imag (s • a) x) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => u (s + t) x - u t (D.T.imag (s • a) x)) 0 t := fun t => by
    refine (((hder (s + t) x).comp_const_add s t).fun_sub
      (hder t (D.T.imag (s • a) x))).congr_deriv ?_
    simp only [imag_add, sub_self]
  have h1 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  have h2 : u 0 (D.T.imag (s • a) x) = 0 := by rw [h0]; rfl
  simp only [add_zero, h2, sub_zero] at h1
  linarith

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem eval₂_add_smul (σ τ : SmoothTwoForm 𝓘(ℝ, E) M) (ρ : ℝ) (x : M) (y w : E) :
    (σ + ρ • τ).eval₂ x y w = σ.eval₂ x y w + ρ * τ.eval₂ x y w :=
  (SmoothBundleForm.eval₂_add _ _ _ _ _).trans (congrArg _ (SmoothForm.eval₂_smul _ _ _ _ _))

/-- The energy is additive along the orbit. -/
private theorem energy_orbit_add {a : Fin r → ℝ} {u : ℝ → SmoothFun E M} (h0 : u 0 = 0)
    (hform : ∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z))
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ) (s t : ℝ) :
    D.energy (u (s + t)) = D.energy (u s) + D.energy (u t) := by
  let h : SmoothFun E M := u (s + t) - u s
  have hh : ∀ x, h x = u t (D.T.imag (s • a) x) := fun x => by
    change u (s + t) x - u s x = _
    rw [orbit_add h0 hder]
    ring
  have h1 : u (s + t) = u s + h := (add_sub_cancel _ _).symm
  rw [h1, GeoEnergy.energy_add]
  congr 1
  rw [KahlerTorus.energy]
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  have h2 : D.form (ρ • u t) = D.ω₀ + ρ • ddc (u t) := by
    rw [form, addDdc, ddc, ddc, map_smul, smul_comm]
  have h3 : (h : M → ℝ) = fun x => u t (D.T.imag (s • a) x) := funext hh
  refine congrArg (D.vol⁻¹ * ·) ?_
  change intPow (D.form (u s) + ρ • ddc h) h = intPow (D.form (ρ • u t)) (u t)
  rw [h2, h3]
  refine GeoChange.intPow_act D.T _ (fun x y w => ?_) (u t)
  have h4 := eval₂_add_smul (D.form (u s)) (ddc h) ρ x y w
  have h5 := eval₂_add_smul D.ω₀ (ddc (u t)) ρ (D.T.imag (s • a) x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (s • a)) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (s • a)) x w)
  exact h4.trans (Eq.trans (congrArg₂ (· + ·) (hform s x y w)
    (congrArg (ρ * ·) (GeoChange.ddc_comp_act D.T _ hh x y w))) h5.symm)

/-- The energy is linear along the orbit. -/
private theorem energy_orbit {a : Fin r → ℝ} {u : ℝ → SmoothFun E M} (h0 : u 0 = 0)
    (hform : ∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z))
    (hinv : ∀ σ b x, u σ (D.T.real b x) = u σ x)
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ) (t : ℝ) :
    D.energy (u t) = t * D.energy (u 1) := by
  -- the velocity of the potentials is bounded
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y : M, ‖-(2 * Real.pi) * ∑ i, a i * D.m i y‖ ≤ B := by
    have hc : Continuous fun y : M => -(2 * Real.pi) * ∑ i, a i * D.m i y :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (D.m i).contMDiff.continuous)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨B, fun y => hB y (Set.mem_univ y)⟩
  have hbd : ∀ t, |D.energy (u t)| ≤ B * |t| := fun t => by
    let P : D.Pot := ⟨u t, isKahlerForm_of_act _ (hform t), hinv t⟩
    refine GeoChange.abs_energy_le P fun x => ?_
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := B)
      (fun s _ => (hder s x).hasDerivWithinAt) (fun s _ => hB _) (Set.mem_univ (0 : ℝ))
      (Set.mem_univ t)
    have h2 : u 0 x = 0 := by rw [h0]; rfl
    simpa [h2] using h1
  let e : ℝ →+ ℝ :=
    { toFun := fun t => D.energy (u t)
      map_zero' := by
        have h1 := hbd 0
        rw [abs_zero, mul_zero] at h1
        exact abs_nonpos_iff.1 h1
      map_add' := energy_orbit_add h0 hform hder }
  have hc : Continuous e := by
    refine continuous_of_continuousAt_zero e ?_
    rw [ContinuousAt, map_zero]
    refine squeeze_zero_norm (a := fun t => B * |t|) hbd ?_
    have h1 : Continuous fun t : ℝ => B * |t| := by fun_prop
    simpa using h1.tendsto 0
  have h1 := map_real_smul e hc t 1
  rwa [smul_eq_mul, smul_eq_mul, mul_one] at h1

/-- The orbit potentials grow at most linearly in the time. -/
theorem exists_orbitPotential_bound (D : KahlerTorus E M r) {a : Fin r → ℝ} {u : ℝ → SmoothFun E M}
    (h0 : u 0 = 0)
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ) :
    ∃ B : ℝ, ∀ t x, |u t x| ≤ B * |t| := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y : M, ‖-(2 * Real.pi) * ∑ i, a i * D.m i y‖ ≤ B := by
    have hc : Continuous fun y : M => -(2 * Real.pi) * ∑ i, a i * D.m i y :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (D.m i).contMDiff.continuous)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨B, fun y => hB y (Set.mem_univ y)⟩
  refine ⟨B, fun t x => ?_⟩
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := B)
    (fun s _ => (hder s x).hasDerivWithinAt) (fun s _ => hB _) (Set.mem_univ (0 : ℝ))
    (Set.mem_univ t)
  have h2 : u 0 x = 0 := by rw [h0]; rfl
  simpa [h2] using h1

/-- The energy is linear along the orbit potentials. -/
theorem energy_orbitPotential {a : Fin r → ℝ} {u : ℝ → SmoothFun E M} (h0 : u 0 = 0)
    (hform : ∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z))
    (hinv : ∀ σ b x, u σ (D.T.real b x) = u σ x)
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ) (t : ℝ) :
    D.energy (u t) = t * D.energy (u 1) := energy_orbit h0 hform hinv hder t

/-! ### The slope of the energy of the smooth ray -/

namespace KahlerTorus

/-- The energy is `1`-Lipschitz on `𝓔^{1,T}`. -/
private theorem abs_energyFin_sub_le (hG : DarvasBermanLu D) (x y : D.FinPot) :
    |D.energyFin x - D.energyFin y| ≤ dist x y := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (((continuous_energyFin.comp continuous_fst).sub
      (continuous_energyFin.comp continuous_snd)).abs) (continuous_fst.dist continuous_snd)
  | ih u w =>
    change |D.energyFin (D.toFin u) - D.energyFin (D.toFin w)| ≤ dist (D.toFin u) (D.toFin w)
    rw [energyFin_toFin hG, energyFin_toFin hG]
    exact (hG.energy_lipschitz u w).trans_eq (UniformSpace.Completion.dist_eq u w).symm

end KahlerTorus

/-- The energy of the smooth ray of a test configuration has a slope. -/
theorem Test.exists_tendsto_energy {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}
    (hG : DarvasBermanLu D) (hC : CompatibleRay D) (𝒳 : Test D) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    ∃ e : ℝ, Tendsto (fun s : ℝ => D.energy (P s).1 / s) atTop (𝓝 e) := by
  obtain ⟨W, -, ⟨K, hK⟩, hWe, -⟩ := hC 𝒳 P hP
  set e : ℝ := ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω fun _ => 1
  refine ⟨e, ?_⟩
  have hE : ∀ s, 0 ≤ s → |s * e - D.energy (P s).1| ≤ K := fun s hs => by
    rw [← hWe s hs, ← energyFin_toFin hG]
    exact (abs_energyFin_sub_le hG _ _).trans (hK s hs)
  have h1 : Tendsto (fun s : ℝ => K / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
    ?_ h1)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have h2 : D.energy (P s).1 / s - e = -(s * e - D.energy (P s).1) / s := by
    field_simp
    ring
  rw [h2, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (hE s hs.le) hs.le

end WeightedYTD
