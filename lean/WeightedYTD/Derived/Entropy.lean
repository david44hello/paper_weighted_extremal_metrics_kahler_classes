/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Entropy
public import WeightedYTD.Inputs.Published
import WeightedYTD.Derived.GeoChange
import all WeightedYTD.Derived.GeoChange
import WeightedYTD.Derived.PrincipalValue
import WeightedYTD.Proofs.SliceGeometry

/-!
# The entropy inequality with the factor `1/2`

The entropy of a smooth potential is tested with `2 h_s`, where `h_s` is the potential of the divisor
`K_{𝒴 / M × ℙ¹} + 𝒴_{0,red} - 𝒴_0` on the fibre over `τ = e^{-s}`. The volume of `e^{2 h_s} ω^n` grows at most like a
power of `s`, so its logarithm has no slope. The slope formula gives the integral of the model function of this divisor.
The supremum over all models is the entropy of the Monge–Ampère measure.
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

/-- The mean of `e^h` over `ω^n` is positive. -/
private theorem mean_exp_pos {h : M → ℝ} (hh : Continuous h) :
    0 < D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (h x) := by
  have := D.connected
  have hV : 0 < D.vol := GeoChange.vol_pos D.dim_pos
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := M)) hh.continuousOn
  have h1 := GeoChange.intPow_nonneg D.dim_pos D.kahler
    (f := fun x => Real.exp (h x) + -Real.exp (h x₀)) fun x => by
      have h2 := Real.exp_le_exp.2 (hx₀ (Set.mem_univ x))
      linarith
  rw [GeoChange.intPow_add_const (f := fun x => Real.exp (h x)) _ (Real.continuous_exp.comp hh)] at h1
  have h3 : (intPow D.ω₀ fun _ => 1) = D.vol := rfl
  rw [h3] at h1
  have h4 := mul_pos (Real.exp_pos (h x₀)) hV
  exact mul_pos (inv_pos.2 hV) (by linarith)

/-- Gibbs' inequality: the entropy of a smooth potential bounds the integral of every function `h` from above, up to
the logarithm of the volume of `e^{2 h} ω^n`. -/
theorem mean_le_entropy {u : D.Pot} {f : M → ℝ} (hf : Continuous f)
    (hfu : ∀ h : M → ℝ, Continuous h → D.mean h u = D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (f x) * h x)
    {h : M → ℝ} (hh : Continuous h) :
    D.mean h u - Real.log (D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (2 * h x)) / 2 ≤ D.mean f u / 2 := by
  have := D.connected
  have hn := D.dim_pos
  have hV : 0 < D.vol := GeoChange.vol_pos hn
  have hK := mean_exp_pos (D := D) (hh.const_mul 2)
  set K := D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (2 * h x) with hKdef
  have he : Continuous fun x => Real.exp (2 * h x - f x) :=
    Real.continuous_exp.comp ((hh.const_mul 2).sub hf)
  have h1 : D.vol⁻¹ * intPow (D.form u.1) (fun x => Real.exp (2 * h x - f x)) = K := by
    refine (hfu _ he).trans ?_
    rw [hKdef]
    congr 2
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 := GeoChange.intPow_nonneg hn u.kahler
    (f := fun x => (K⁻¹ * Real.exp (2 * h x - f x) + (f x + (-2) * h x)) + (Real.log K - 1)) fun x => by
      have h3 := Real.add_one_le_exp (2 * h x - f x - Real.log K)
      rw [Real.exp_sub, Real.exp_log hK, div_eq_inv_mul] at h3
      linarith
  rw [GeoChange.intPow_add_const (f := fun x => K⁻¹ * Real.exp (2 * h x - f x) + (f x + (-2) * h x)) _
      ((he.const_mul _).add (hf.add (hh.const_mul _))),
    GeoChange.intPow_add (f := fun x => K⁻¹ * Real.exp (2 * h x - f x)) (g := fun x => f x + (-2) * h x) _
      (he.const_mul _) (hf.add (hh.const_mul _)),
    GeoChange.intPow_add (f := f) (g := fun x => (-2) * h x) _ hf (hh.const_mul _),
    GeoChange.intPow_const_mul, GeoChange.intPow_const_mul] at h2
  have h4 : intPow (addDdc D.ω₀ u.1) (fun _ => 1) = D.vol := GeoChange.intPow_form_one hn u.1
  rw [h4] at h2
  have h5 := mul_nonneg (inv_pos.2 hV).le h2
  have h6 : D.vol⁻¹ * (K⁻¹ * intPow (addDdc D.ω₀ u.1) (fun x => Real.exp (2 * h x - f x)) +
      (intPow (addDdc D.ω₀ u.1) f + -2 * intPow (addDdc D.ω₀ u.1) h) + (Real.log K - 1) * D.vol) =
      K⁻¹ * (D.vol⁻¹ * intPow (D.form u.1) (fun x => Real.exp (2 * h x - f x))) +
        (D.mean f u - 2 * D.mean h u) + (Real.log K - 1) := by
    unfold KahlerTorus.mean KahlerTorus.form
    field_simp
    ring
  rw [h6, h1, inv_mul_cancel₀ hK.ne'] at h5
  linarith

/-- The restriction of a potential of a vertical divisor to a fibre off the centre is continuous. -/
private theorem continuous_slice {𝒴 : SncModel E M} {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ}
    {d : 𝒴.ι → ℝ} (hg : 𝒴.IsPotential 0 θ g d) (l : ℂ) : Continuous fun x => g (𝒴.point x l) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hc : ¬𝒴.Central (𝒴.point x l) := by
    by_cases hl : l = 0 <;> simp [SncModel.Central, 𝒴.base_point, hl]
  obtain ⟨G, hG, -⟩ := hg.off_centre _ hc
  have h1 : ContinuousAt g (𝒴.point x l) :=
    (G.contMDiff.continuous.continuousAt).congr hG.symm
  have h2 : Continuous fun x => 𝒴.point x l :=
    𝒴.point_holomorphic.continuous.comp (continuous_id.prodMk continuous_const)
  exact ContinuousAt.comp (f := fun x => 𝒴.point x l) h1 h2.continuousAt

/-- The factor of the Mabuchi energy is positive. -/
private theorem factor_pos (D : KahlerTorus E M r) :
    0 < 4 * Real.pi * D.vol / (finrank ℂ E).factorial := by
  have := D.connected
  have hV : 0 < D.vol := GeoChange.vol_pos D.dim_pos
  positivity

/-- The lower bound of the ordinary Mabuchi energy at a point of energy zero, tested with a function `h`. -/
private theorem le_mabuchiFin (hG : DarvasBermanLu D) (h3 : ChenTian D) {x : D.FinPot}
    (hx : D.energyFin x = 0) {h : M → ℝ} (hh : Continuous h) {l l' : ℝ}
    (hl : Tendsto (D.mean h) (comap D.toFin (𝓝 x)) (𝓝 l))
    (hl' : Tendsto D.twistEnergy (comap D.toFin (𝓝 x)) (𝓝 l')) :
    ((4 * Real.pi * D.vol / (finrank ℂ E).factorial *
      (l - Real.log (D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (2 * h x)) / 2 + l') : ℝ) : EReal) ≤
        D.mabuchiFin (fun _ => 1) (fun _ => D.scalAverage) x := by
  have : NeBot (comap D.toFin (𝓝 x)) := UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot x
  have hE : Tendsto (fun u : D.Pot => D.energy u.1) (comap D.toFin (𝓝 x)) (𝓝 0) := by
    have h1 := ((continuous_energyFin (D := D)).tendsto x).comp (tendsto_comap (f := D.toFin))
    rw [hx] at h1
    exact h1.congr fun u => energyFin_toFin hG u
  have h1 := ((((hl.sub_const (Real.log (D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (2 * h x)) / 2)).add
    (hE.const_mul (D.scalAverage / (4 * Real.pi)))).add hl').const_mul
      (4 * Real.pi * D.vol / (finrank ℂ E).factorial))
  rw [mul_zero, add_zero] at h1
  rw [← ((continuous_coe_real_ereal.tendsto _).comp h1).liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun u => ?_)
  obtain ⟨f, hf, hfu, hM⟩ := h3 u
  refine EReal.coe_le_coe_iff.2 ?_
  beta_reduce
  rw [hM]
  refine mul_le_mul_of_nonneg_left ?_ (factor_pos D).le
  have h2 := mean_le_entropy hf hfu hh
  linarith

/-- The logarithm of a function that grows at most like a power has no slope. -/
private theorem tendsto_log_power_div (A : ℝ) (N : ℕ) :
    Tendsto (fun s : ℝ => (A + N * Real.log s) / 2 / s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => Real.log s / s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun s : ℝ => A / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 := (h2.add (h1.const_mul (N : ℝ))).div_const 2
  rw [mul_zero, add_zero, zero_div] at h3
  refine h3.congr fun s => ?_
  ring

/-- The slope of the ordinary Mabuchi energy bounds the integral of the model function of the logarithmic canonical
divisor of every model. -/
private theorem le_radial (hG : DarvasBermanLu D) (h2 : VolumeEstimate D) (h3 : ChenTian D)
    (h4 : EnergyContinuity D) {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) {φ : D.NAFin} (hφ : SlopeFormula D U φ)
    {μ : NAMeasure E M} (hμ : φ.IsMA μ) {t : ℝ} (ht : φ.IsTwist t) (𝒴 : SncModel E M) :
    ((4 * Real.pi * D.vol / (finrank ℂ E).factorial *
      (μ.toFun ⟨𝒴.modelFun 𝒴.logCanonical, Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ + t) : ℝ) : EReal) ≤
        radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U := by
  have := D.connected
  have hV : 0 < D.vol := GeoChange.vol_pos D.dim_pos
  obtain ⟨θ, hg⟩ := 𝒴.exists_isPotential_divPotential 𝒴.logCanonical
  set g := 𝒴.divPotential 𝒴.logCanonical
  have hc : ∀ s : ℝ, Continuous fun x => g (𝒴.point x (Real.exp s : ℂ)) := fun s => continuous_slice hg _
  choose l hl using fun s : ℝ => h4.mean _ (hc s) (U s)
  choose l' hl' using fun s : ℝ => h4.twist (U s)
  have hm := hφ.model μ hμ 𝒴 𝒴.logCanonical θ g hg l fun s _ => hl s
  have ht' := hφ.twist t ht l' fun s _ => hl' s
  obtain ⟨C, N, hC⟩ := h2 𝒴 θ g hg
  have hlim := ((hm.sub (tendsto_log_power_div (Real.log (D.vol⁻¹ * (|C| + 1))) N)).add ht').const_mul
    (4 * Real.pi * D.vol / (finrank ℂ E).factorial)
  rw [sub_zero] at hlim
  rw [← ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with s hs hs0
  have h5 := le_mabuchiFin hG h3 (hU.2.1 s hs0.le) (hc s) (hl s) (hl' s)
  have h6 : Real.log (D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (2 * g (𝒴.point x (Real.exp s : ℂ)))) ≤
      Real.log (D.vol⁻¹ * (|C| + 1)) + N * Real.log s := by
    have hA : 0 < D.vol⁻¹ * (|C| + 1) := by positivity
    rw [← Real.log_pow, ← Real.log_mul hA.ne' (pow_pos hs0 N).ne']
    refine Real.log_le_log (mean_exp_pos ((hc s).const_mul 2)) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hs.trans ?_) (inv_pos.2 hV).le
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (pow_pos hs0 N).le
  refine le_trans ?_ (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hs0.le) h5)
  rw [← EReal.coe_div]
  refine EReal.coe_le_coe_iff.2 ?_
  have h7 : 4 * Real.pi * D.vol / (finrank ℂ E).factorial *
      (l s / s - (Real.log (D.vol⁻¹ * (|C| + 1)) + N * Real.log s) / 2 / s + l' s / s) =
      4 * Real.pi * D.vol / (finrank ℂ E).factorial *
        (l s - (Real.log (D.vol⁻¹ * (|C| + 1)) + N * Real.log s) / 2 + l' s) / s := by
    ring
  beta_reduce
  rw [h7]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (factor_pos D).le) hs0.le
  linarith

/-- Rays of finite slope are maximal, and the slope of the ordinary Mabuchi energy is at least the non-Archimedean
Mabuchi functional. -/
theorem maximalRay (hG : DarvasBermanLu D) (hE : EnergyMeasure D) (h1 : FiniteSlopeRays D)
    (h2 : VolumeEstimate D) (h3 : ChenTian D) (h4 : EnergyContinuity D) : MaximalRay D := by
  intro U hU hS
  obtain ⟨φ, hφ⟩ := h1 U hU hS
  obtain ⟨μ, hμ⟩ := hE.exists_ma φ
  obtain ⟨t, ht⟩ := hE.exists_twist φ
  have hb := le_radial hG h2 h3 h4 hU hφ hμ ht
  have hc := factor_pos D
  set c := 4 * Real.pi * D.vol / (finrank ℂ E).factorial
  set S := radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U
  -- the potential has an approximation, so there is a model
  obtain ⟨f, -⟩ := φ.exists_approximates
  have hS' : S ≠ ⊥ := fun h => by
    have h5 := hb (f 0).Z
    rw [h] at h5
    exact EReal.coe_ne_bot _ (le_bot_iff.1 h5)
  have hSr : ((S.toReal : ℝ) : EReal) = S := EReal.coe_toReal hS hS'
  have hle : μ.entropy ≤ ((S.toReal / c - t : ℝ) : EReal) := by
    refine iSup_le fun 𝒴 => EReal.coe_le_coe_iff.2 ?_
    have h5 := hb 𝒴
    rw [← hSr, EReal.coe_le_coe_iff] at h5
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith
  have hbot : μ.entropy ≠ ⊥ := fun h => by
    have h5 : ((μ.toFun ⟨(f 0).Z.modelFun (f 0).Z.logCanonical, Submodule.subset_span ⟨(f 0).Z, _, rfl⟩⟩ : ℝ) :
        EReal) ≤ μ.entropy := le_iSup (fun 𝒴 : SncModel E M => (μ.toFun ⟨𝒴.modelFun 𝒴.logCanonical,
          Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal)) (f 0).Z
    rw [h] at h5
    exact EReal.coe_ne_bot _ (le_bot_iff.1 h5)
  have htop : μ.entropy ≠ ⊤ := fun h => by
    rw [h] at hle
    exact EReal.coe_ne_top _ (top_le_iff.1 hle)
  have hH : ((μ.entropy.toReal : ℝ) : EReal) = μ.entropy := EReal.coe_toReal htop hbot
  refine ⟨φ, μ.entropy.toReal + t, hφ.isNAOf, hφ.energy, ⟨μ, t, hμ, ht, ?_⟩, ?_⟩
  · rw [hφ.energy, mul_zero, zero_add, EReal.coe_add, hH]
  · rw [← hH, EReal.coe_le_coe_iff, le_sub_iff_add_le, le_div_iff₀ hc] at hle
    rw [← hSr, EReal.coe_le_coe_iff]
    linarith

end WeightedYTD
