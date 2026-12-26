/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Published
public import WeightedYTD.Proofs.OrbitPotential
public import WeightedYTD.Proofs.Constants
import WeightedYTD.Derived.GeoChange
import WeightedYTD.Derived.GeoEnergy
import WeightedYTD.Derived.GeoOrbit
import WeightedYTD.Derived.GeoStrip

/-!
# The orbit of the reference metric is a geodesic

The potentials of `exp(i t a)^* ω` form a smooth subgeodesic. Every subgeodesic below its end points lies below
it, by the maximum principle on the holomorphic curves `z ↦ (z, exp(-i z a) x)`.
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

/-- The potentials of energy zero of `exp(i t a)^* ω` for `0 ≤ t ≤ 1` form a weak geodesic segment. -/
theorem isWeakSegment_orbit {o : D.Pot} (ho : o.1 = 0) (a : Fin r → ℝ) (L : ℝ → D.Pot)
    (hL : ∀ t, D.IsTranslate (t • a) o (L t)) : D.IsWeakSegment fun t => D.toFin (L t) := by
  have := D.connected
  obtain ⟨u, hsm, h0, hform, hinv, hder, -⟩ := exists_orbitPotential D a
  let k : ℝ := D.energy (u 1)
  have hform0 : D.form o.1 = D.ω₀ := by rw [ho]; simp [form, addDdc, ddc]
  have hLform : ∀ t x (y z : E), (D.form (L t).1).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (t • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (t • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (t • a)) x z) := fun t x y z => by
    rw [(hL t).2, hform0]
  -- `L t` is the orbit potential minus a linear function of the time
  have hLu : ∀ t x, (L t).1 x = u t x + t * -k := fun t => by
    have h1 : D.form (L t).1 = D.form (u t) := SmoothBundleForm.ext_eval₂ fun x y z =>
      (hLform t x y z).trans (hform t x y z).symm
    have h2 : ddc ((L t).1 - u t) = 0 := by
      have h3 : ddc ((L t).1 - u t) = ddc (L t).1 - ddc (u t) := by
        simp only [ddc, map_sub, smul_sub]
      rw [h3, sub_eq_zero]
      exact add_left_cancel h1
    obtain ⟨c, hc⟩ := GeoStrip.eq_const_of_ddc_eq_zero h2
    have hc' : ∀ x, (L t).1 x = u t x + c := fun x => by
      have h3 : (L t).1 x - u t x = c := hc x
      linarith
    let P : D.Pot := ⟨u t, isKahlerForm_of_act _ (hform t), hinv t⟩
    have h4 := energy_add_const D.dim_pos P (L t) c hc'
    rw [(hL t).1] at h4
    have h5 : D.energy P.1 = t * k := energy_orbit h0 hform hinv hder t
    intro x
    rw [hc' x]
    linarith
  have hLsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => (L p.1).1 p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u p.1 p.2 + p.1 * -k :=
      hsm.add (contMDiff_fst.mul contMDiff_const)
    exact h1.congr fun p => hLu _ _
  have hLder : ∀ σ x, HasDerivAt (fun s => (L s).1 x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x) + -k) σ := fun σ x => by
    simp only [hLu]
    refine ((hder σ x).fun_add ((hasDerivAt_id σ).mul_const (-k))).congr_deriv ?_
    rw [one_mul]
  -- the envelope of the end points is the orbit
  have henv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, D.envelope (L 0) (L 1) t x = (L t).1 x := by
    intro t ht x
    refine IsGreatest.csSup_eq ⟨⟨fun t x => (L t).1 x, ?_, fun _ => le_rfl, fun _ => le_rfl, rfl⟩, ?_⟩
    · exact isSmoothSubgeodesic_orbit a (u := fun t => (L t).1) hLsm hLform hLder
    · rintro _ ⟨φ, hφ, hφ0, hφ1, rfl⟩
      exact le_orbit_of_isSmoothSubgeodesic a (u := fun t => (L t).1) hLsm hLform hLder hφ hφ0 hφ1 ht x
  refine ⟨fun _ => L 0, fun _ => L 1, fun _ t => D.toFin (L t), fun _ t ht => ?_,
    fun t _ => tendsto_const_nhds⟩
  refine ⟨fun _ => L t, fun _ => antitone_const, fun y => ?_, tendsto_const_nhds⟩
  rw [henv t ht y]
  exact tendsto_const_nhds

end WeightedYTD
