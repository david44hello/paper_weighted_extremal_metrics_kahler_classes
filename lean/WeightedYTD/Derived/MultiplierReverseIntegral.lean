/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Transvection.Basic
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Two local facts about a complex hyperplane

The function `|l|⁻²` is not integrable near a point of the hyperplane `l = 0`. A holomorphic function whose zeros
lie on the hyperplane, and that does not vanish identically on it, has no zero.
-/

@[expose] public section

noncomputable section

open Module Filter Topology MeasureTheory

namespace WeightedYTD

section Integral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {l : V →L[ℂ] ℂ} {w : V}

/-- The part of a neighbourhood of `x₀` where `0 < |l| < ρ`. -/
private def tubeSet (l : V →L[ℂ] ℂ) (w x₀ : V) (δ ρ : ℝ) : Set V :=
  {x | ‖x - x₀ - l x • w‖ < δ ∧ 0 < ‖l x‖ ∧ ‖l x‖ < ρ}

omit [FiniteDimensional ℂ V] in
private theorem isOpen_tubeSet (x₀ : V) (δ ρ : ℝ) : IsOpen (tubeSet l w x₀ δ ρ) := by
  have h1 : Continuous fun x : V => ‖x - x₀ - l x • w‖ := by fun_prop
  have h2 : Continuous fun x : V => ‖l x‖ := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))

omit [FiniteDimensional ℂ V] in
private theorem tubeSet_subset {x₀ : V} {U : Set V} (hU : U ∈ 𝓝 x₀) :
    ∃ δ > 0, ∃ ρ > 0, tubeSet l w x₀ δ ρ ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, half_pos hε, ε / (2 * (‖w‖ + 1)), by positivity, fun x hx => hb ?_⟩
  obtain ⟨h1, -, h2⟩ := hx
  rw [Metric.mem_ball, dist_eq_norm]
  have h3 : x - x₀ = (x - x₀ - l x • w) + l x • w := by abel
  have h4 : ‖l x • w‖ ≤ ε / 2 := by
    rw [norm_smul]
    calc ‖l x‖ * ‖w‖ ≤ ε / (2 * (‖w‖ + 1)) * (‖w‖ + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  rw [h3]
  linarith [norm_add_le (x - x₀ - l x • w) (l x • w)]

/-- The contraction by `1/2` in the direction `w`. -/
private def halve (l : V →L[ℂ] ℂ) (w : V) : V →L[ℂ] V :=
  ContinuousLinearMap.id ℂ V + l.smulRight (-(1 / 2 : ℂ) • w)

omit [FiniteDimensional ℂ V] in
private theorem halve_apply (x : V) : halve l w x = x - (1 / 2 : ℂ) • l x • w := by
  change x + l x • (-(1 / 2 : ℂ) • w) = _
  module

omit [FiniteDimensional ℂ V] in
private theorem l_halve (hw : l w = 1) (x : V) : l (halve l w x) = l x / 2 := by
  rw [halve_apply, map_sub, map_smul, map_smul, hw]
  simp only [smul_eq_mul]
  ring

omit [FiniteDimensional ℂ V] in
private theorem image_halve (hw : l w = 1) (x₀ : V) (δ ρ : ℝ) :
    halve l w '' tubeSet l w x₀ δ ρ = tubeSet l w x₀ δ (ρ / 2) := by
  have key : ∀ x, halve l w x - x₀ - l (halve l w x) • w = x - x₀ - l x • w := fun x => by
    rw [l_halve hw, halve_apply]
    module
  have hn : ∀ x, ‖l (halve l w x)‖ = ‖l x‖ / 2 := fun x => by
    rw [l_halve hw, norm_div]
    norm_num
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨by rw [key]; exact h1, ?_, ?_⟩ <;> rw [hn] <;> linarith
  · rintro ⟨h1, h2, h3⟩
    have hy : halve l w (y + l y • w) = y := by
      rw [halve_apply, map_add, map_smul, hw]
      simp only [smul_eq_mul, mul_one]
      module
    have h4 := key (y + l y • w)
    have h5 := hn (y + l y • w)
    rw [hy] at h4 h5
    refine ⟨y + l y • w, ⟨by rw [← h4]; exact h1, ?_, ?_⟩, hy⟩ <;> linarith

private theorem det_halve (hw : l w = 1) : (halve l w : V →ₗ[ℂ] V).det = 1 / 2 := by
  have h1 : (halve l w : V →ₗ[ℂ] V) = LinearMap.transvection (l : V →ₗ[ℂ] ℂ) (-(1 / 2 : ℂ) • w) := by
    ext x
    simp [halve, LinearMap.transvection.apply]
  rw [h1, LinearMap.transvection.det]
  simp [hw]
  norm_num

variable [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The function `|l|⁻²` is not integrable near a point of the hyperplane `l = 0`. -/
theorem lintegral_inv_sq_eq_top (hw : l w = 1) {x₀ : V} (hx : l x₀ = 0) {U : Set V} (hU : U ∈ 𝓝 x₀) :
    ∫⁻ x in U ∩ {x | l x ≠ 0}, ENNReal.ofReal ((‖l x‖ ^ 2)⁻¹) ∂μ = ⊤ := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  obtain ⟨δ, hδ, ρ, hρ, hsub⟩ := tubeSet_subset (l := l) (w := w) hU
  set F : V → ENNReal := fun x => ENNReal.ofReal ((‖l x‖ ^ 2)⁻¹) with hF
  have h1 : ∫⁻ x in tubeSet l w x₀ δ (ρ / 2), F x ∂μ = ∫⁻ x in tubeSet l w x₀ δ ρ, F x ∂μ := by
    have hinj : Set.InjOn (halve l w) (tubeSet l w x₀ δ ρ) := by
      intro x _ y _ hxy
      have h2 : l x = l y := by
        have h3 := congrArg l hxy
        rw [l_halve hw, l_halve hw] at h3
        linear_combination 2 * h3
      rw [halve_apply, halve_apply, h2] at hxy
      exact sub_left_injective hxy
    have hd : ∀ x ∈ tubeSet l w x₀ δ ρ, HasFDerivWithinAt (halve l w)
        ((halve l w).restrictScalars ℝ) (tubeSet l w x₀ δ ρ) x := fun x _ =>
      ((halve l w).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    rw [← image_halve hw, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
      (isOpen_tubeSet x₀ δ ρ).measurableSet hd hinj]
    have hdet : |((halve l w).restrictScalars ℝ).det| = 1 / 4 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
        LinearMap.det_restrictScalars_eq_normSq, det_halve hw]
      norm_num [Complex.normSq_apply]
    refine lintegral_congr fun x => ?_
    rw [hdet, hF]
    simp only
    rw [← ENNReal.ofReal_mul (by norm_num), l_halve hw, norm_div]
    congr 1
    norm_num
    rw [div_pow, inv_div]
    ring
  by_contra hne
  have h2 : ∫⁻ x in tubeSet l w x₀ δ ρ, F x ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hne (lintegral_mono_set fun x hx => ⟨hsub hx, norm_pos_iff.1 hx.2.1⟩)
  have hB : MeasurableSet {x : V | ‖l x‖ < ρ / 2} :=
    (isOpen_lt (by fun_prop : Continuous fun x : V => ‖l x‖) continuous_const).measurableSet
  have h3 := lintegral_inter_add_diff (μ := μ) F (tubeSet l w x₀ δ ρ) hB
  have h4 : tubeSet l w x₀ δ ρ ∩ {x : V | ‖l x‖ < ρ / 2} = tubeSet l w x₀ δ (ρ / 2) := by
    ext x
    constructor
    · rintro ⟨⟨h5, h6, -⟩, h7⟩
      exact ⟨h5, h6, h7⟩
    · rintro ⟨h5, h6, h7⟩
      exact ⟨⟨h5, h6, by linarith⟩, h7⟩
  rw [h4, h1] at h3
  have h5 : ∫⁻ x in tubeSet l w x₀ δ ρ \ {x : V | ‖l x‖ < ρ / 2}, F x ∂μ = 0 := by
    have h6 := h3.trans (add_zero _).symm
    exact (ENNReal.add_right_inj h2).1 h6
  -- the shell contains an open set
  set O : Set V := tubeSet l w x₀ δ ρ ∩ {x : V | ρ / 2 < ‖l x‖} with hO
  have hOo : IsOpen O := (isOpen_tubeSet x₀ δ ρ).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun x : V => ‖l x‖))
  have hOn : O.Nonempty := by
    refine ⟨x₀ + ((3 / 4 * ρ : ℝ) : ℂ) • w, ?_⟩
    have h6 : l (x₀ + ((3 / 4 * ρ : ℝ) : ℂ) • w) = ((3 / 4 * ρ : ℝ) : ℂ) := by
      rw [map_add, map_smul, hx, hw]
      simp
    have h7 : ‖l (x₀ + ((3 / 4 * ρ : ℝ) : ℂ) • w)‖ = 3 / 4 * ρ := by
      rw [h6, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [h6]
      simpa using hδ
    · rw [h7]; positivity
    · rw [h7]; linarith
    · change ρ / 2 < _
      rw [h7]; linarith
  have h6 : ENNReal.ofReal ((ρ ^ 2)⁻¹) * μ O ≤ 0 := by
    rw [← h5, ← setLIntegral_const]
    have hsh : O ⊆ tubeSet l w x₀ δ ρ \ {x : V | ‖l x‖ < ρ / 2} := fun x hx' => ⟨hx'.1, fun h7 => by
      have h8 : ρ / 2 < ‖l x‖ := hx'.2
      have h9 : ‖l x‖ < ρ / 2 := h7
      exact lt_asymm h8 h9⟩
    refine (setLIntegral_mono' hOo.measurableSet fun x hx' => ?_).trans (lintegral_mono_set hsh)
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : 0 < ‖l x‖ := hx'.1.2.1
    have h8 : ‖l x‖ < ρ := hx'.1.2.2
    gcongr
  have h7 : 0 < ENNReal.ofReal ((ρ ^ 2)⁻¹) * μ O :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (hOo.measure_pos μ hOn).ne'
  exact absurd h6 (not_le.2 h7)

/-- The image of a neighbourhood under an injective holomorphic map: if the pullback of `F` with the Jacobian is at
least a multiple of `|l|⁻²`, then `F` is not integrable. -/
theorem lintegral_eq_top_of_pullback (hw : l w = 1) {U : Set V} (hU : IsOpen U) (h0 : (0 : V) ∈ U)
    {ψ : V → V} {ψ' : V → V →L[ℂ] V} (hd : ∀ x ∈ U ∩ {x | l x ≠ 0}, HasFDerivAt ψ (ψ' x) x)
    (hinj : Set.InjOn ψ (U ∩ {x | l x ≠ 0})) {N : Set V} (hN : ∀ x ∈ U ∩ {x | l x ≠ 0}, ψ x ∈ N)
    {F : V → ENNReal} {c : ℝ} (hc : 0 < c) (hF : ∀ x ∈ U ∩ {x | l x ≠ 0},
      ENNReal.ofReal (c * (‖l x‖ ^ 2)⁻¹) ≤ ENNReal.ofReal (‖(ψ' x).det‖ ^ 2) * F (ψ x)) :
    ∫⁻ x in N, F x ∂μ = ⊤ := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hS : MeasurableSet (U ∩ {x | l x ≠ 0}) :=
    (hU.inter (isOpen_ne_fun l.continuous continuous_const)).measurableSet
  have hdet : ∀ x, |((ψ' x).restrictScalars ℝ).det| = ‖(ψ' x).det‖ ^ 2 := fun x => by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
  refine top_le_iff.1 ?_
  calc (⊤ : ENNReal) = ENNReal.ofReal c * ∫⁻ x in U ∩ {x | l x ≠ 0}, ENNReal.ofReal ((‖l x‖ ^ 2)⁻¹) ∂μ := by
        rw [lintegral_inv_sq_eq_top μ hw (map_zero l) (hU.mem_nhds h0),
          ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    _ = ∫⁻ x in U ∩ {x | l x ≠ 0}, ENNReal.ofReal c * ENNReal.ofReal ((‖l x‖ ^ 2)⁻¹) ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in U ∩ {x | l x ≠ 0}, ENNReal.ofReal |((ψ' x).restrictScalars ℝ).det| * F (ψ x) ∂μ := by
        refine setLIntegral_mono' hS fun x hx => ?_
        rw [hdet, ← ENNReal.ofReal_mul hc.le]
        exact hF x hx
    _ = ∫⁻ x in ψ '' (U ∩ {x | l x ≠ 0}), F x ∂μ :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS
          (fun x hx => ((hd x hx).restrictScalars ℝ).hasFDerivWithinAt) hinj F).symm
    _ ≤ ∫⁻ x in N, F x ∂μ := lintegral_mono_set (Set.image_subset_iff.2 hN)

end Integral

section NoZero

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : V →L[ℂ] ℂ} {w : V}

/-- A holomorphic function whose zeros lie on a hyperplane, and that does not vanish identically on it near
`x₀`, is not zero at `x₀`. -/
theorem ne_zero_of_zeros_subset (hw : l w = 1) {x₀ : V} (hx : l x₀ = 0) {h : V → ℂ}
    (hh : AnalyticAt ℂ h x₀) (hoff : ∀ᶠ x in 𝓝 x₀, l x ≠ 0 → h x ≠ 0)
    (hfr : ∃ᶠ x in 𝓝 x₀, l x = 0 ∧ h x ≠ 0) : h x₀ ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hh.eventually_analyticAt.and hoff)
  obtain ⟨x₁, ⟨hl1, hx1⟩, hx1b⟩ := (hfr.and_eventually (Metric.ball_mem_nhds x₀ (half_pos hr))).exists
  set d : V := x₁ - x₀ with hd
  have hdn : ‖d‖ < r / 2 := by rwa [dist_eq_norm] at hx1b
  have hld : l d = 0 := by rw [hd, map_sub, hl1, hx, sub_zero]
  have hin : ∀ a : ℂ, ‖a‖ < 2 → x₀ + a • d ∈ Metric.ball x₀ r := fun a ha => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg a, norm_nonneg d]
  -- the restriction to the line through `x₁`
  have hφ : AnalyticOnNhd ℂ (fun a : ℂ => h (x₀ + a • d)) (Metric.ball 0 2) := fun a ha => by
    refine AnalyticAt.comp (g := h) (f := fun a : ℂ => x₀ + a • d) (hball _ (hin a (by simpa using ha))).1 ?_
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h0 : ∀ᶠ a : ℂ in 𝓝[≠] 0, h (x₀ + a • d) ≠ 0 := by
    rcases (hφ 0 (by simp)).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · have h2 := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 2).isPreconnected (by simp : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2) h1
        (by simp : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2)
      simp only [one_smul, Pi.zero_apply, hd, add_sub_cancel] at h2
      exact absurd h2 hx1
    · exact h1
  obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 h0
  set ρ : ℝ := min (ε / 2) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hε) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsph : ∀ a ∈ Metric.sphere (0 : ℂ) ρ, h (x₀ + a • d) ≠ 0 := fun a ha => by
    have ha' : ‖a‖ = ρ := by simpa using ha
    refine hεb ⟨by simpa [ha'] using hρε, ?_⟩
    intro h1
    have h1' : a = 0 := h1
    rw [h1', norm_zero] at ha'
    exact hρ0.ne ha'
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : ℂ) ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ0.le
  have hcont : ContinuousOn (fun a : ℂ => ‖h (x₀ + a • d)‖) (Metric.sphere 0 ρ) := fun a ha => by
    have ha' : ‖a‖ = ρ := by simpa using ha
    exact (hφ a (by simp [ha']; linarith)).continuousAt.norm.continuousWithinAt
  obtain ⟨a₀, ha₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  set c : ℝ := ‖h (x₀ + a₀ • d)‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 (hsph a₀ ha₀)
  -- the lower bound on the circle persists for small `t`
  have h2 : ∀ᶠ t : ℂ in 𝓝 0, ∀ a ∈ Metric.sphere (0 : ℂ) ρ, c / 2 < ‖h (x₀ + a • d + t • w)‖ := by
    refine hcomp.eventually_forall_of_forall_eventually fun a ha => ?_
    have ha' : ‖a‖ = ρ := by simpa using ha
    have h3 : ContinuousAt (fun p : ℂ × ℂ => x₀ + p.2 • d + p.1 • w) (0, a) := by fun_prop
    have h4 : ContinuousAt h (x₀ + ((0, a) : ℂ × ℂ).2 • d + ((0, a) : ℂ × ℂ).1 • w) := by
      simpa using (hball _ (hin a (by rw [ha']; linarith))).1.continuousAt
    have h5 : ContinuousAt (fun p : ℂ × ℂ => ‖h (x₀ + p.2 • d + p.1 • w)‖) (0, a) :=
      (ContinuousAt.comp (f := fun p : ℂ × ℂ => x₀ + p.2 • d + p.1 • w) h4 h3).norm
    refine h5.eventually (lt_mem_nhds ?_)
    have h6 : c ≤ ‖h (x₀ + a • d)‖ := hmin ha
    simp only [zero_smul, add_zero]
    linarith
  have h3 : ∀ᶠ t : ℂ in 𝓝 0, ‖t • w‖ < r / 2 := by
    have h4 : Continuous fun t : ℂ => ‖t • w‖ := by fun_prop
    exact (h4.tendsto 0).eventually (gt_mem_nhds (by simpa using half_pos hr))
  have hin' : ∀ a t : ℂ, ‖a‖ ≤ ρ → ‖t • w‖ < r / 2 → x₀ + a • d + t • w ∈ Metric.ball x₀ r := by
    intro a t ha ht
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have h4 : ‖a • d‖ ≤ r / 2 := by
      rw [norm_smul]
      nlinarith [norm_nonneg a, norm_nonneg d]
    linarith [norm_add_le (a • d) (t • w)]
  have h4 : ∀ᶠ t : ℂ in 𝓝[≠] 0, c / 2 ≤ ‖h (x₀ + t • w)‖ := by
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, h3.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h5 h6 h7
    have h7' : t ≠ 0 := h7
    have hnz : ∀ a : ℂ, ‖a‖ ≤ ρ → h (x₀ + a • d + t • w) ≠ 0 := fun a ha => by
      refine (hball _ (hin' a t ha h6)).2 ?_
      rw [map_add, map_add, map_smul, map_smul, hx, hld, hw]
      simpa using h7'
    have hdiff : DifferentiableOn ℂ (fun a : ℂ => (h (x₀ + a • d + t • w))⁻¹) (Metric.closedBall 0 ρ) := by
      intro a ha
      have ha' : ‖a‖ ≤ ρ := by simpa using ha
      have h8 : DifferentiableAt ℂ (fun a : ℂ => x₀ + a • d + t • w) a := by fun_prop
      have h9 := (hball _ (hin' a t ha' h6)).1.differentiableAt
      exact ((DifferentiableAt.comp a h9 h8).inv (hnz a ha')).differentiableWithinAt
    have hdc : DiffContOnCl ℂ (fun a : ℂ => (h (x₀ + a • d + t • w))⁻¹) (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rwa [closure_ball _ hρ0.ne']
    have h8 := Complex.norm_le_of_forall_mem_frontier_norm_le (C := (c / 2)⁻¹) Metric.isBounded_ball hdc
      (fun a ha => by
        rw [frontier_ball _ hρ0.ne'] at ha
        rw [norm_inv]
        exact inv_anti₀ (half_pos hc0) (h5 a ha).le) (subset_closure (Metric.mem_ball_self hρ0))
    rw [norm_inv] at h8
    have h9 := (inv_le_inv₀ (norm_pos_iff.2 (hnz 0 (by simpa using hρ0.le))) (half_pos hc0)).1 h8
    simpa using h9
  have h5 : Tendsto (fun t : ℂ => ‖h (x₀ + t • w)‖) (𝓝[≠] 0) (𝓝 ‖h x₀‖) := by
    have h6 : ContinuousAt (fun t : ℂ => x₀ + t • w) 0 := by fun_prop
    have h7 : ContinuousAt h (x₀ + (0 : ℂ) • w) := by simpa using hh.continuousAt
    have h8 := (ContinuousAt.comp (f := fun t : ℂ => x₀ + t • w) h7 h6).norm.tendsto
    simp only [Function.comp_apply, zero_smul, add_zero] at h8
    exact h8.mono_left nhdsWithin_le_nhds
  have h6 : c / 2 ≤ ‖h x₀‖ := ge_of_tendsto h5 h4
  exact norm_pos_iff.1 ((half_pos hc0).trans_le h6)

end NoZero

end WeightedYTD
