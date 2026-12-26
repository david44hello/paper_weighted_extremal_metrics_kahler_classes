/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Test functions on the plane that vanish near the origin

A smooth function with compact support is a limit of such functions with support off the origin. The integrals
of the Laplacians against a continuous function converge, since the area of a disc of radius `ε` is `π ε²` and
the integral of a Laplacian is zero.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace WeightedYTD

/-- The Laplacian of a function on the plane. -/
def planeLap (F : ℂ → ℝ) (l : ℂ) : ℝ :=
  iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]

private theorem planeLap_sub {F G : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (l : ℂ) :
    planeLap (fun z => F z - G z) l = planeLap F l - planeLap G l := by
  have h : iteratedFDeriv ℝ 2 (fun z => F z - G z) l = iteratedFDeriv ℝ 2 F l - iteratedFDeriv ℝ 2 G l :=
    iteratedFDeriv_sub_apply (hF.of_le (by simp)).contDiffAt (hG.of_le (by simp)).contDiffAt
  simp only [planeLap, h, ContinuousMultilinearMap.sub_apply]
  ring

private theorem abs_planeLap_le (F : ℂ → ℝ) (l : ℂ) : |planeLap F l| ≤ 2 * ‖iteratedFDeriv ℝ 2 F l‖ := by
  have h : ∀ v : ℂ, ‖v‖ = 1 → |iteratedFDeriv ℝ 2 F l ![v, v]| ≤ ‖iteratedFDeriv ℝ 2 F l‖ := fun v hv => by
    have h1 := (iteratedFDeriv ℝ 2 F l).le_opNorm ![v, v]
    simpa [Fin.prod_univ_two, hv] using h1
  refine (abs_add_le _ _).trans ?_
  linarith [h 1 (by simp), h Complex.I (by simp)]

private theorem continuous_planeLap {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) : Continuous (planeLap F) := by
  have h := hF.continuous_iteratedFDeriv (m := 2) (by simp)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![1, 1]).continuous.comp h).add
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![Complex.I, Complex.I]).continuous.comp h)

private theorem hasCompactSupport_planeLap {F : ℂ → ℝ} (hc : HasCompactSupport F) :
    HasCompactSupport (planeLap F) := by
  refine (hc.iteratedFDeriv (𝕜 := ℝ) 2).mono fun l hl => ?_
  intro h0
  exact hl (by simp only [planeLap, h0]; simp)

/-- The integral of a Laplacian is zero. -/
private theorem integral_planeLap {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∫ l : ℂ, planeLap F l = 0 := by
  have h1 : ∀ v : ℂ, (∫ l : ℂ, iteratedFDeriv ℝ 2 F l ![v, v]) = 0 ∧
      Integrable fun l : ℂ => iteratedFDeriv ℝ 2 F l ![v, v] := fun v => by
    let g : ℂ → ℝ := fun l => fderiv ℝ F l v
    have hg : ContDiff ℝ ∞ g := (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hgc : HasCompactSupport g := hc.fderiv_apply (𝕜 := ℝ) v
    have hd : ∀ l, iteratedFDeriv ℝ 2 F l ![v, v] = fderiv ℝ g l v := fun l => by
      rw [iteratedFDeriv_two_apply]
      have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) l) l :=
        (((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) l).hasFDerivAt
      have h3 := h2.clm_apply (hasFDerivAt_const v l)
      have h4 : fderiv ℝ g l = _ := h3.fderiv
      rw [h4]
      simp
    have hi : Integrable fun l : ℂ => fderiv ℝ g l v :=
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hgc.fderiv_apply (𝕜 := ℝ) v)
    have h5 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
      (f := fun _ : ℂ => (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hi)
      (by simpa using hg.continuous.integrable_of_hasCompactSupport hgc)
      (fun x _ => differentiableAt_const _) (fun x _ => (hg.differentiable (by simp)) x)
    simp only [hd]
    exact ⟨by simpa using h5, hi⟩
  unfold planeLap
  rw [integral_add (h1 1).2 (h1 Complex.I).2, (h1 1).1, (h1 Complex.I).1, add_zero]

/-- A smooth function with compact support has bounded derivatives. -/
private theorem exists_deriv_bound {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ 2, ∀ l, ‖iteratedFDeriv ℝ i F l‖ ≤ K := by
  have h1 : ∀ i : ℕ, ∃ K : ℝ, ∀ l, ‖iteratedFDeriv ℝ i F l‖ ≤ K := fun i =>
    (hF.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose K hK using h1
  refine ⟨max 0 (max (K 0) (max (K 1) (K 2))), le_max_left _ _, fun i hi l => (hK i l).trans ?_⟩
  interval_cases i <;> simp

/-- The second derivatives of `F χ(c l)` are at most of order `c²`. -/
private theorem norm_cut_le {F χ : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (hχ : ContDiff ℝ ∞ χ) {K K' : ℝ}
    (hK0 : 0 ≤ K) (hK0' : 0 ≤ K') (hK : ∀ i ≤ 2, ∀ l, ‖iteratedFDeriv ℝ i F l‖ ≤ K)
    (hK' : ∀ i ≤ 2, ∀ l, ‖iteratedFDeriv ℝ i χ l‖ ≤ K') {c : ℝ} (hc : 1 ≤ c) (l : ℂ) :
    ‖iteratedFDeriv ℝ 2 (fun z => F z * χ (c • z)) l‖ ≤ 4 * (K * (c ^ 2 * K')) := by
  have h1 := norm_iteratedFDeriv_mul_le (N := ∞) hF
    (g := fun z => χ (c • z)) (hχ.comp (contDiff_const_smul c)) l (n := 2) (by simp)
  have h2 : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => χ (c • z)) l‖ ≤ c ^ 2 * K' := fun i hi => by
    rw [iteratedFDeriv_comp_const_smul c (hχ.of_le (m := (i : ℕ∞ω)) (by exact_mod_cast le_top))]
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hc)]
    exact mul_le_mul (pow_le_pow_right₀ hc hi) (hK' i hi _) (norm_nonneg _) (by positivity)
  have h3 : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i F l‖ * ‖iteratedFDeriv ℝ (2 - i) (fun z => χ (c • z)) l‖ ≤
      K * (c ^ 2 * K') := fun i hi =>
    mul_le_mul (hK i hi l) (h2 _ (Nat.sub_le _ _)) (norm_nonneg _) hK0
  refine h1.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 := h3 0 (by norm_num)
  have e1 := h3 1 (by norm_num)
  have e2 := h3 2 le_rfl
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.cast_ofNat, mul_assoc]
  linarith

/-- A smooth function with compact support is the limit of smooth functions with compact support off the
origin, together with the integrals of the Laplacians against continuous functions. -/
theorem exists_cut_origin {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∃ G : ℕ → ℂ → ℝ, (∀ j, ContDiff ℝ ∞ (G j) ∧ HasCompactSupport (G j) ∧ 0 ∉ tsupport (G j)) ∧
      (∀ j l, |G j l| ≤ |F l|) ∧ (∀ l, l ≠ 0 → Tendsto (fun j => G j l) atTop (𝓝 (F l))) ∧
      ∀ a : ℂ → ℝ, Continuous a →
        Tendsto (fun j => ∫ l : ℂ, a l * planeLap (G j) l) atTop (𝓝 (∫ l : ℂ, a l * planeLap F l)) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  let c : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hc1 : ∀ j, 1 ≤ c j := fun j => by simp [c]
  have hc0 : ∀ j, 0 < c j := fun j => zero_lt_one.trans_le (hc1 j)
  let H : ℕ → ℂ → ℝ := fun j l => F l * χ (c j • l)
  have hH : ∀ j, ContDiff ℝ ∞ (H j) := fun j => hF.mul (hχ.comp (contDiff_const_smul (c j)))
  have hHc : ∀ j, HasCompactSupport (H j) := fun j => hFc.mul_right
  obtain ⟨K, hK0, hK⟩ := exists_deriv_bound hF hFc
  obtain ⟨K', hK0', hK'⟩ := exists_deriv_bound hχ χ.hasCompactSupport
  -- the support of the Laplacian of `H j`
  have hzero : ∀ j l, 2 / c j < ‖l‖ → planeLap (H j) l = 0 := fun j l hl => by
    have h1 : H j =ᶠ[𝓝 l] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hl] with z hz
      have h2 : χ (c j • z) = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 j)]
        exact ((div_lt_iff₀' (hc0 j)).1 hz).le)
      simp only [H, h2, mul_zero]
    have h3 : iteratedFDeriv ℝ 2 (H j) l = 0 := by
      rw [(h1.iteratedFDeriv ℝ 2).eq_of_nhds]
      exact congrFun (iteratedFDeriv_const_of_ne two_ne_zero (0 : ℝ)) l
    simp [planeLap, h3]
  have hbound : ∀ j l, |planeLap (H j) l| ≤ 8 * (K * K') * c j ^ 2 := fun j l => by
    refine (abs_planeLap_le _ _).trans ?_
    have h1 := norm_cut_le hF hχ hK0 hK0' hK hK' (hc1 j) l
    change ‖iteratedFDeriv ℝ 2 (H j) l‖ ≤ _ at h1
    nlinarith [h1]
  have hint : ∀ {a : ℂ → ℝ}, Continuous a → ∀ {G : ℂ → ℝ}, ContDiff ℝ ∞ G → HasCompactSupport G →
      Integrable fun l : ℂ => a l * planeLap G l := fun {a} ha {G} hG hGc =>
    (ha.mul (continuous_planeLap hG)).integrable_of_hasCompactSupport
      (hasCompactSupport_planeLap hGc).mul_left
  -- the integrals over the small discs
  have hsmall : ∀ a : ℂ → ℝ, Continuous a →
      Tendsto (fun j => ∫ l : ℂ, a l * planeLap (H j) l) atTop (𝓝 0) := fun a ha => by
    have h1 : ∀ j, ∫ l : ℂ, a l * planeLap (H j) l = ∫ l : ℂ, (a l - a 0) * planeLap (H j) l := fun j => by
      simp only [sub_mul]
      rw [integral_sub (hint ha (hH j) (hHc j)) (hint continuous_const (hH j) (hHc j)),
        integral_const_mul, integral_planeLap (hH j) (hHc j), mul_zero, sub_zero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B : ℝ := 32 * (K * K') * Real.pi with hB
    have hB0 : 0 ≤ B := by positivity
    obtain ⟨δ, hδ, hδa⟩ := Metric.continuousAt_iff.1 ha.continuousAt (ε / (B + 1)) (by positivity)
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 / δ)
    refine ⟨J, fun j hj => ?_⟩
    have hr : 2 / c j < δ := by
      rw [div_lt_iff₀ (hc0 j)]
      have h2 : (J : ℝ) ≤ j := by exact_mod_cast hj
      have h3 := (div_lt_iff₀ hδ).1 hJ
      simp only [c]
      nlinarith
    rw [dist_zero_right, h1]
    have h2 : (fun l : ℂ => (a l - a 0) * planeLap (H j) l) =
        (Metric.closedBall (0 : ℂ) (2 / c j)).indicator fun l => (a l - a 0) * planeLap (H j) l := by
      refine (Set.indicator_eq_self.2 fun l hl => ?_).symm
      by_contra hn
      rw [mem_closedBall_zero_iff, not_le] at hn
      exact hl (by simp only [hzero j l hn, mul_zero])
    rw [h2, integral_indicator Metric.isClosed_closedBall.measurableSet]
    have hvol : (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) (2 / c j)) = 4 * Real.pi / c j ^ 2 := by
      have h4 : (0 : ℝ) ≤ 2 / c j := (div_pos two_pos (hc0 j)).le
      simp only [Measure.real, Complex.volume_closedBall]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h4, ENNReal.coe_toReal,
        NNReal.coe_real_pi]
      ring
    have h5 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ))
      (s := Metric.closedBall (0 : ℂ) (2 / c j)) (f := fun l => (a l - a 0) * planeLap (H j) l)
      (C := ε / (B + 1) * (8 * (K * K') * c j ^ 2)) measure_closedBall_lt_top fun l hl => by
        rw [norm_mul]
        refine mul_le_mul ?_ (hbound j l) (norm_nonneg _) (by positivity)
        have h6 := hδa (x := l) (by
          rw [dist_zero_right]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.1 hl) hr)
        exact (Real.dist_eq _ _ ▸ h6).le
    refine h5.trans_lt ?_
    rw [hvol]
    have hcj : c j ≠ 0 := (hc0 j).ne'
    have h7 : ε / (B + 1) * (8 * (K * K') * c j ^ 2) * (4 * Real.pi / c j ^ 2) = ε * (B / (B + 1)) := by
      rw [hB]; field_simp; ring
    rw [h7]
    have h8 : B / (B + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one B)
    exact mul_lt_of_lt_one_right hε h8
  refine ⟨fun j l => F l - H j l, fun j => ⟨hF.sub (hH j), hFc.sub (hHc j), ?_⟩, fun j l => ?_,
    fun l hl => ?_, fun a ha => ?_⟩
  · rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 (hc0 j))] with z hz
    have h2 : χ (c j • z) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 j)]
      have h3 : ‖z‖ < (c j)⁻¹ := mem_ball_zero_iff.1 hz
      have h4 := mul_lt_mul_of_pos_left h3 (hc0 j)
      rw [mul_inv_cancel₀ (hc0 j).ne'] at h4
      exact h4.le)
    simp only [H, h2, mul_one, sub_self, Pi.zero_apply]
  · have h1 : F l - H j l = F l * (1 - χ (c j • l)) := by simp only [H]; ring
    change |F l - H j l| ≤ |F l|
    rw [h1, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (sub_nonneg.2 χ.le_one)]
    exact sub_le_self _ χ.nonneg
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 / ‖l‖)
    filter_upwards [eventually_ge_atTop J] with j hj
    have h0 : 0 < ‖l‖ := norm_pos_iff.2 hl
    have h2 : χ (c j • l) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 j)]
      have h3 : (J : ℝ) ≤ j := by exact_mod_cast hj
      have h4 := (div_lt_iff₀ h0).1 hJ
      change (2 : ℝ) ≤ _
      simp only [c]
      nlinarith)
    simp only [H, h2, mul_zero, sub_zero]
  · have h1 : ∀ j, ∫ l : ℂ, a l * planeLap (fun l => F l - H j l) l =
        (∫ l : ℂ, a l * planeLap F l) - ∫ l : ℂ, a l * planeLap (H j) l := fun j => by
      rw [← integral_sub (hint ha hF hFc) (hint ha (hH j) (hHc j))]
      refine integral_congr_ae (Eventually.of_forall fun l => ?_)
      change a l * planeLap (fun l => F l - H j l) l = _
      rw [planeLap_sub hF (hH j)]; ring
    simp only [h1]
    simpa using tendsto_const_nhds.sub (hsmall a ha)

end WeightedYTD
