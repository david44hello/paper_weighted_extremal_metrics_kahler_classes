/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Inputs.Symmetry
import WeightedYTD.Derived.LahdiliSumCurv
import WeightedYTD.Derived.PushInfinity
import all WeightedYTD.Derived.PushInfinity
import WeightedYTD.Derived.PushInfinityCut
import all WeightedYTD.Derived.PushInfinityCut
import WeightedYTD.Proofs.WeightedSlope
import all WeightedYTD.Proofs.WeightedSlope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The weighted energy on the punctured base for a weight of any sign

The weighted Mabuchi energy is the sum of its curvature part and the energy of the weight `q`. So the formula for the
energy on the base is the sum of the two formulas for the parts.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

namespace KahlerTorus

private theorem lsum_intDiv_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intDiv β (fun x => c * f x) = c * intDiv β f := by
  rw [intDiv, intPow_smul_const, intDiv]; ring

private theorem lsum_mabuchi_zero (v q : (Fin r → ℝ) → ℝ) : D.mabuchi v q 0 = 0 := by
  have h : ∀ t : ℝ, intDiv (D.form (t • (0 : SmoothFun E M))) (fun x =>
      (0 : SmoothFun E M) x * (q (D.mom (t • (0 : SmoothFun E M)) x) -
        D.scalPot v (t • (0 : SmoothFun E M)) x)) = 0 := fun t => by
    have h1 := (lsum_intDiv_const_mul (D.form (t • (0 : SmoothFun E M))) 0 fun _ => 0).trans (zero_mul _)
    refine Eq.trans (congrArg _ (funext fun x => ?_)) h1
    have h2 : (0 : SmoothFun E M) x = 0 := rfl
    rw [h2, zero_mul, zero_mul]
  unfold mabuchi
  simp only [h, intervalIntegral.integral_zero]

private theorem lsum_intPow_form_one (hn : 0 < finrank ℂ E) (u : SmoothFun E M) :
    (intPow (D.form u) fun _ => 1) = D.vol := by
  have h := integralTopForm_perturbedForm_wedgePow_eq (n := finrank ℂ E) rfl hn D.kahler
    ((Real.pi)⁻¹ • u)
  have h1 : D.form u = D.ω₀.perturbedForm ((Real.pi)⁻¹ • u) := by
    rw [form, addDdc, ddc, SmoothTwoForm.perturbedForm_def, map_smul]
  rw [finCongr_refl, Manifold.Orientation.reindex_refl, ← h1] at h
  simpa only [vol, intPow, one_smul] using h

/-- The integral of a bounded function has a bound that does not depend on the metric. -/
private theorem lsum_intDiv_le {u : SmoothFun E M} (hu : (D.form u).IsKahlerForm E) {f : M → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, f x ≤ C) :
    intDiv (D.form u) f ≤ (C + 1) * (((finrank ℂ E).factorial : ℝ)⁻¹ * D.vol) := by
  have := D.connected
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have h1 : 0 < intPow (D.form u) fun x => (C + 1) * 1 - f x :=
    intPow_pos D.dim_pos hu (continuous_const.sub hf) (fun x => by linarith [hC x]) (x₀ := x₀)
      (by linarith [hC x₀])
  have h2 : 0 < intDiv (D.form u) fun x => (C + 1) * 1 - f x := mul_pos (by positivity) h1
  rw [← intDiv_sub _ (f := fun _ => (C + 1) * 1) continuous_const hf,
    lsum_intDiv_const_mul (D.form u) (C + 1) fun _ => 1] at h2
  have h3 : (intDiv (D.form u) fun _ => 1) = ((finrank ℂ E).factorial : ℝ)⁻¹ * D.vol := by
    rw [intDiv, lsum_intPow_form_one D.dim_pos]
  rw [h3] at h2
  linarith

/-- The weighted Mabuchi energy is the sum of its curvature part and the energy of the weight `q`. Both sides have the
same derivative along the straight path. -/
private theorem lsum_mabuchi_add (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v)
    (hq : D.IsWeight q) (u : D.Pot) :
    D.mabuchi v q u.1 = D.mabuchi v (fun _ => 0) u.1 + D.weightEnergy q u.1 := by
  let pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, D.Pot := fun t ht => ⟨t • u.1, isKahlerForm_smul u ht, fun a x => by
    change t * u.1 (D.T.real a x) = t * u.1 x
    rw [u.invariant]⟩
  let γ : D.SmoothPath (pt 0 (Set.left_mem_Icc.2 zero_le_one)) (pt 1 (Set.right_mem_Icc.2 zero_le_one)) :=
    { toFun := fun t => t • u.1
      smooth := contMDiff_fst.mul (u.1.contMDiff.comp contMDiff_snd)
      mem := fun t ht => ⟨(pt t ht).kahler, (pt t ht).invariant⟩
      source := rfl
      target := rfl }
  have h0 : D.IsWeight fun _ => (0 : ℝ) := ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩
  let A : ℝ → ℝ := fun t => intDiv (D.form (t • u.1)) fun x => u.1 x * q (D.mom (t • u.1) x)
  let K : ℝ → ℝ := fun t => D.mabuchi v q (t • u.1) - D.mabuchi v (fun _ => 0) (t • u.1)
  have hu : Continuous u.1 := u.1.contMDiff.continuous
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, D.mom (t • u.1) x ∈ D.polytope := fun t ht x =>
    mom_mem_polytope hV (pt t ht) x
  have hqc : ContinuousOn q D.polytope := by
    obtain ⟨O, -, hsub, hqO⟩ := hq
    exact hqO.continuousOn.mono hsub
  have hqm : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous fun x => q (D.mom (t • u.1) x) := fun t ht =>
    hqc.comp_continuous (continuous_mom _) (hmem t ht)
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt K (A t) (Set.Icc 0 1) t := fun t ht => by
    have hd : ∀ x, deriv (fun s => γ.toFun s x) t = u.1 x := fun x => by
      have h3 : HasDerivAt (fun s : ℝ => s * u.1 x) (u.1 x) t := by
        simpa using (hasDerivAt_id t).mul_const (u.1 x)
      exact h3.deriv
    have h1 := (hV v q hv hq _ _ γ t ht).sub (hV v (fun _ => 0) hv h0 _ _ γ t ht)
    simp only [hd] at h1
    have hS : Continuous (D.scalPot v (t • u.1)) := continuous_scalPot_of_mem (pt t ht) hv.1 (hmem t ht)
    refine h1.congr_deriv ((intDiv_sub (D.form (t • u.1))
      (f := fun x => u.1 x * (q (D.mom (t • u.1) x) - D.scalPot v (t • u.1) x))
      (g := fun x => u.1 x * (0 - D.scalPot v (t • u.1) x))
      (hu.mul ((hqm t ht).sub hS)) (hu.mul (continuous_const.sub hS))).trans
        (congrArg _ (funext fun x => ?_)))
    ring
  have hK' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt K (A t) t := fun t ht =>
    (hK t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- the derivative is bounded, so it is integrable
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_polytope.exists_bound_of_continuousOn hqc
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |u.1 x * q (D.mom (t • u.1) x)| ≤ C₁ * C₂ := fun t ht x => by
    rw [abs_mul]
    exact mul_le_mul (hC₁ x trivial) (hC₂ _ (hmem t ht x)) (abs_nonneg _)
      ((norm_nonneg _).trans (hC₁ x trivial))
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |A t| ≤ (C₁ * C₂ + 1) * (((finrank ℂ E).factorial : ℝ)⁻¹ * D.vol) := fun t ht => by
    have hf : Continuous fun x => u.1 x * q (D.mom (t • u.1) x) := hu.mul (hqm t ht)
    refine abs_le'.2 ⟨lsum_intDiv_le (pt t ht).kahler hf fun x => (abs_le.1 (hbd t ht x)).2, ?_⟩
    have h1 := lsum_intDiv_le (pt t ht).kahler (f := fun x => -1 * (u.1 x * q (D.mom (t • u.1) x)))
      (continuous_const.mul hf) (C := C₁ * C₂) fun x => by linarith [(abs_le.1 (hbd t ht x)).1]
    rw [lsum_intDiv_const_mul] at h1
    change -A t ≤ _
    linarith [h1, show intDiv (D.form (pt t ht).1) (fun x => u.1 x * q (D.mom (t • u.1) x)) = A t from rfl]
  have hint : IntervalIntegrable A volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h1 : IntegrableOn (deriv K) (Set.Ioo 0 1) := by
      refine Measure.integrableOn_of_bounded (by simp) (measurable_deriv K).aestronglyMeasurable
        (M := (C₁ * C₂ + 1) * (((finrank ℂ E).factorial : ℝ)⁻¹ * D.vol)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [(hK' t ht).deriv]
      exact hA t (Set.Ioo_subset_Icc_self ht)
    exact h1.congr_fun (fun t ht => (hK' t ht).deriv) measurableSet_Ioo
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (hK t ht).continuousWithinAt) hK' hint
  have hK0 : K 0 = 0 := by
    simp only [K, zero_smul, lsum_mabuchi_zero, sub_zero]
  have hK1 : K 1 = D.mabuchi v q u.1 - D.mabuchi v (fun _ => 0) u.1 := by
    simp only [K, one_smul]
  rw [hK0, hK1, sub_zero] at h
  have h2 : D.weightEnergy q u.1 = ∫ t in (0 : ℝ)..1, A t := rfl
  rw [h2, h]
  ring

end KahlerTorus

/-- The energy on the punctured base for every weight `q`. -/
theorem lahdiliPunctured (hV : FirstVariation D) (h1 : LahdiliEnergy D) (h2 : LahdiliCurvature D) :
    LahdiliPunctured D := by
  intro hn 𝒳 v q hred hv hq P hP F hF hFc hF0
  have h0 : D.IsWeight fun _ => (0 : ℝ) := ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩
  have e1 := h1 hn 𝒳 q hred hq P hP F hF hFc hF0
  have e2 := h2 hn 𝒳 v hred hv P hP F hF hFc hF0
  have hae : ∀ᵐ l : ℂ, l ≠ 0 := by simp [ae_iff]
  -- the energy is a sum
  have hsum : ∀ s, 𝒳.modifiedMabuchi v q P s =
      𝒳.modifiedMabuchi v (fun _ => 0) P s + (2 * Real.pi)⁻¹ * D.weightEnergy q (P s).1 := fun s => by
    rw [Test.modifiedMabuchi, Test.modifiedMabuchi, lsum_mabuchi_add hV hv hq (P s)]
    ring
  -- both parts are integrable against the Laplacian of the test function
  obtain ⟨B, hB, hAB⟩ := 𝒳.exists_energy_extension hV hv hq hP
  obtain ⟨B₀, hB₀, hAB₀⟩ := 𝒳.exists_energy_extension hV hv h0 hP
  have hint : ∀ G : ℝ → ℝ, Continuous G → Integrable fun l : ℂ => G ‖l‖ * planeLap F l := fun G hG =>
    ((hG.comp continuous_norm).mul (continuous_planeLap hF)).integrable_of_hasCompactSupport
      (hasCompactSupport_planeLap hFc).mul_left
  have i1 : Integrable fun l : ℂ => 𝒳.modifiedMabuchi v (fun _ => 0) P (Real.log ‖l‖) * planeLap F l := by
    refine (hint B₀ hB₀).congr ?_
    filter_upwards [hae] with l hl
    rw [hAB₀ l hl]
  have i2 : Integrable fun l : ℂ =>
      (2 * Real.pi)⁻¹ * D.weightEnergy q (P (Real.log ‖l‖)).1 * planeLap F l := by
    refine (hint (fun t => B t - B₀ t) (hB.sub hB₀)).congr ?_
    filter_upwards [hae] with l hl
    rw [← hAB l hl, ← hAB₀ l hl, hsum, add_sub_cancel_left]
  have hleft : ∫ l : ℂ, 𝒳.modifiedMabuchi v q P (Real.log ‖l‖) * planeLap F l =
      (∫ l : ℂ, 𝒳.modifiedMabuchi v (fun _ => 0) P (Real.log ‖l‖) * planeLap F l) +
        ∫ l : ℂ, (2 * Real.pi)⁻¹ * D.weightEnergy q (P (Real.log ‖l‖)).1 * planeLap F l := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only [hsum, add_mul]
  -- the integral over the total space is a sum
  have hpull := 𝒳.continuous_pull hF.continuous hFc
  have hq' := 𝒳.continuous_weight hV hq
  have hcurv : Continuous fun y => -scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y +
      laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y := (𝒳.continuous_scalV hV hv.1).neg.add
    (continuous_laplacian 𝒳.kahler ((𝒳.contMDiff_weight hV hv.1).of_le (by simp)))
  have hright : (intDiv 𝒳.Ω fun y => 𝒳.pull F y * (q (fun i => 𝒳.mom i y) -
      scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y + laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y)) =
      (intDiv 𝒳.Ω fun y => 𝒳.pull F y * (-scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y +
        laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y)) +
      intDiv 𝒳.Ω fun y => 𝒳.pull F y * q fun i => 𝒳.mom i y := by
    refine eq_add_of_sub_eq ((intDiv_sub 𝒳.Ω
      (f := fun y => 𝒳.pull F y * (q (fun i => 𝒳.mom i y) -
        scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y + laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y))
      (g := fun y => 𝒳.pull F y * q fun i => 𝒳.mom i y) ?_ (hpull.mul hq')).trans
        (congrArg _ (funext fun y => by ring)))
    exact hpull.mul (((hq'.sub (𝒳.continuous_scalV hV hv.1))).add
      (continuous_laplacian 𝒳.kahler ((𝒳.contMDiff_weight hV hv.1).of_le (by simp))))
  refine hleft.trans ((congrArg₂ (· + ·) e2 e1).trans ?_)
  refine Eq.trans ?_ (congrArg (· + _) hright.symm)
  exact add_right_comm _ _ _

end WeightedYTD
