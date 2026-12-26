/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushFub3
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Tools for the weighted energy on curves: the potential is invariant under rotations

If the central fibre is reduced, the potential of a test configuration is invariant under rotations of
the base: the difference is a harmonic function on the plane with logarithmic growth.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

/-- A harmonic function on the plane with logarithmic growth that vanishes at the origin is zero. -/
theorem harmonic_log {H : ℂ → ℝ} (hH : InnerProductSpace.HarmonicOnNhd H Set.univ) {C : ℝ}
    (hC : ∀ z, H z ≤ C * (1 + Real.log (1 + ‖z‖))) (h0 : H 0 = 0) (z : ℂ) : H z = 0 := by
  obtain ⟨f, hf, hfH⟩ := hH.exists_analyticOnNhd_univ_re_eq
  have hre : ∀ z, (f z).re = H z := fun z => congrFun hfH z
  have hd : Differentiable ℂ f := fun z => (hf z trivial).differentiableAt
  set C' : ℝ := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  have hlog : ∀ z : ℂ, 0 ≤ Real.log (1 + ‖z‖) := fun z => Real.log_nonneg (by linarith [norm_nonneg z])
  have hb : ∀ T : ℝ, 1 + ‖z‖ < T →
      ‖f z - f 0‖ ≤ 2 * C' * ‖z‖ * (Real.log T ^ 0 / (1 * T + -(1 + ‖z‖)) + Real.log T ^ 1 / (1 * T + -(1 + ‖z‖))) := by
    intro T hT
    have hT1 : 1 < T := by linarith [norm_nonneg z]
    have hlT : 0 < Real.log T := Real.log_pos hT1
    have h1 := Complex.borelCaratheodory_zero (f := fun z => f z - f 0) (M := C' * (1 + Real.log T)) (R := T - 1)
      (z := z) (by positivity) (hd.sub_const _).differentiableOn (fun w hw => by
        have hw' : ‖w‖ < T - 1 := by simpa using hw
        change (f w - f 0).re ≤ _
        rw [Complex.sub_re, hre, hre, h0, sub_zero]
        have h2 : Real.log (1 + ‖w‖) ≤ Real.log T := Real.log_le_log (by positivity) (by linarith)
        have h3 := hlog w
        calc H w ≤ C * (1 + Real.log (1 + ‖w‖)) := hC w
          _ ≤ C' * (1 + Real.log (1 + ‖w‖)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith [le_abs_self C]
          _ ≤ C' * (1 + Real.log T) := by gcongr) (by linarith) (by simp; linarith) (by simp)
    refine h1.trans (le_of_eq ?_)
    have h4 : T - 1 - ‖z‖ ≠ 0 := by linarith
    have h5 : 1 * T + -(1 + ‖z‖) = T - 1 - ‖z‖ := by ring
    rw [h5]; field_simp
  have hlim : Tendsto (fun T : ℝ => 2 * C' * ‖z‖ * (Real.log T ^ 0 / (1 * T + -(1 + ‖z‖)) +
      Real.log T ^ 1 / (1 * T + -(1 + ‖z‖)))) atTop (𝓝 (2 * C' * ‖z‖ * (0 + 0))) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 _ 0 one_ne_zero).add
      (Real.tendsto_pow_log_div_mul_add_atTop 1 _ 1 one_ne_zero)).const_mul _
  have h1 : ‖f z - f 0‖ ≤ 2 * C' * ‖z‖ * (0 + 0) :=
    ge_of_tendsto hlim ((eventually_gt_atTop (1 + ‖z‖)).mono hb)
  have h2 : f z - f 0 = 0 := norm_le_zero_iff.1 (by simpa using h1)
  have h3 : (f z).re = (f 0).re := by rw [sub_eq_zero.1 h2]
  rw [hre, hre, h0] at h3
  exact h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

section Growth

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
/-- The potential grows at most like the logarithm of the coordinate near the central fibre. -/
theorem pot_growth_local (hred : 𝒳.IsReduced) (y₀ : 𝒳.Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 y₀, ¬𝒳.Central y →
    |𝒳.pot y| ≤ C * (1 + Real.log (1 + ‖coordInfty (𝒳.base y)‖)) := by
  have hlog : ∀ y : 𝒳.Y, 0 ≤ Real.log (1 + ‖coordInfty (𝒳.base y)‖) := fun y =>
    Real.log_nonneg (by linarith [norm_nonneg (coordInfty (𝒳.base y))])
  by_cases hy : 𝒳.Central y₀
  · obtain ⟨G, hG⟩ := 𝒳.isPotential.near_centre y₀ hy
    refine ⟨|G y₀| + 1 + ∑ i, |𝒳.div i|, by positivity, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 y₀, |G y| < |G y₀| + 1 :=
      (G.contMDiff.continuous.abs.tendsto y₀).eventually_lt_const (lt_add_one _)
    have h2 : ∀ᶠ y in 𝓝 y₀, y ∈ (𝒳.chart y₀).source :=
      (𝒳.chart y₀).open_source.mem_nhds (𝒳.chart_mem y₀).2
    have h3 : ∀ᶠ y in 𝓝 y₀, ∀ i, y₀ ∈ 𝒳.comp i → ‖𝒳.localEqn_push y₀ i y‖ < 1 := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : y₀ ∈ 𝒳.comp i
      · have h4 := (𝒳.localEqn_contMDiffAt y₀ i (𝒳.chart_mem y₀).2).continuousAt.norm
        have h5 : ‖𝒳.localEqn_push y₀ i y₀‖ = 0 := by simp [SncModel.localEqn_push, hi]
        exact (h4.eventually_lt_const (h5.trans_lt one_pos)).mono fun y h _ => h
      · exact Eventually.of_forall fun y h => absurd h hi
    filter_upwards [hG, h1, h2, h3] with y h4 h5 h6 h7 hyc
    -- the coordinate of the base is the product of the local equations
    obtain ⟨hinf, hprod⟩ := 𝒳.fibre_eq y₀ hy y h6
    have h8 : coordZero (𝒳.base y) = ∏ i, 𝒳.localEqn_push y₀ i y := by
      rw [hprod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : y₀ ∈ 𝒳.comp i <;> simp [SncModel.localEqn_push, h, hred i]
    have h9 : ∀ i, 𝒳.localEqn_push y₀ i y ≠ 0 := by
      intro i hi
      refine hyc ((𝒳.central_iff hy h6).2 (Finset.prod_eq_zero (Finset.mem_univ i) ?_))
      rw [hi, hred i, pow_one]
    have h10 : ∀ i, Real.log ‖𝒳.localEqn_push y₀ i y‖ ≤ 0 := by
      intro i
      by_cases h : y₀ ∈ 𝒳.comp i
      · exact Real.log_nonpos (norm_nonneg _) (h7 i h).le
      · simp [SncModel.localEqn_push, h]
    have h11 : Real.log ‖coordZero (𝒳.base y)‖ = ∑ i, Real.log ‖𝒳.localEqn_push y₀ i y‖ := by
      rw [h8, norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.2 (h9 i)]
    have h12 : -Real.log ‖coordZero (𝒳.base y)‖ ≤ Real.log (1 + ‖coordInfty (𝒳.base y)‖) := by
      have h13 : ‖coordInfty (𝒳.base y)‖ = ‖coordZero (𝒳.base y)‖⁻¹ := by
        generalize 𝒳.base y = b at hinf
        induction b using OnePoint.rec with
        | infty => exact absurd rfl hinf
        | coe z => simp [coordZero, coordInfty]
      have h14 : coordZero (𝒳.base y) ≠ 0 := by
        rw [h8]; exact Finset.prod_ne_zero_iff.2 fun i _ => h9 i
      rw [← Real.log_inv, h13]
      exact Real.log_le_log (by positivity) (by linarith)
    have h15 : |𝒳.logDiv 𝒳.div y₀ y| ≤ (∑ i, |𝒳.div i|) * Real.log (1 + ‖coordInfty (𝒳.base y)‖) := by
      rw [𝒳.logDiv_eq, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonpos (h10 i)]
      refine le_trans ?_ h12
      rw [h11, ← Finset.sum_neg_distrib]
      exact Finset.single_le_sum (f := fun i => -Real.log ‖𝒳.localEqn_push y₀ i y‖)
        (fun j _ => neg_nonneg.2 (h10 j)) (Finset.mem_univ i)
    have h16 := hlog y
    have h17 : 0 ≤ ∑ i, |𝒳.div i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [h4 hyc]
    refine (abs_sub _ _).trans ?_
    nlinarith [abs_nonneg (G y₀), mul_nonneg (abs_nonneg (G y₀)) h16]
  · obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre y₀ hy
    refine ⟨|G y₀| + 1, by positivity, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 y₀, |G y| < |G y₀| + 1 :=
      (G.contMDiff.continuous.abs.tendsto y₀).eventually_lt_const (lt_add_one _)
    filter_upwards [hG, h1] with y h2 h3 _
    rw [h2]
    have h4 := hlog y
    nlinarith [abs_nonneg (G y₀)]

omit [T2Space M] [CompactSpace M] in
theorem pot_growth (hred : 𝒳.IsReduced) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (l : ℂ),
    |𝒳.pot (𝒳.point x l)| ≤ C * (1 + Real.log (1 + ‖l‖)) := by
  choose C hC0 hC using pot_growth_local 𝒳 hred
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y₀ => {y | ¬𝒳.Central y →
    |𝒳.pot y| ≤ C y₀ * (1 + Real.log (1 + ‖coordInfty (𝒳.base y)‖))}) fun y₀ _ => hC y₀
  refine ⟨∑ y ∈ t, C y, Finset.sum_nonneg fun y _ => hC0 y, fun x l => ?_⟩
  obtain ⟨y₀, hy₀, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (𝒳.point x l)))
  have h1 := hy (𝒳.not_central_point x l)
  rw [coordInfty_point] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun y _ => hC0 y) hy₀) ?_)
  have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖l‖ by linarith [norm_nonneg l])
  linarith

end Growth

section Curve

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
theorem curve_holo (x : M) (c : ℂ) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ fun l : ℂ => 𝒳.point x (c * l) :=
  𝒳.point_holomorphic.comp (contMDiff_const.prodMk (contDiff_const.mul contDiff_id).contMDiff)

/-- The potential along a fibre of the projection to `M`. -/
def cpot (x : M) (c : ℂ) : SmoothFun ℂ ℂ :=
  ⟨fun l => 𝒳.pot (𝒳.point x (c * l)), fun l => by
    obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point x (c * l))
    have h := contMDiff_real_of_complex (curve_holo 𝒳 x c)
    exact ((G.contMDiff.comp h) l).congr_of_eventuallyEq ((h.continuous.tendsto l).eventually hG)⟩

omit [T2Space M] [CompactSpace M] in
/-- The form of the potential along a fibre is the pullback of the Kähler form. -/
theorem curve_form (x : M) (c l a b : ℂ) : (ddc (cpot 𝒳 x c)).eval₂ l a b =
    𝒳.Ω.eval₂ (𝒳.point x (c * l))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) (fun l : ℂ => 𝒳.point x (c * l)) l a)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) (fun l : ℂ => 𝒳.point x (c * l)) l b) := by
  obtain ⟨G, hG, hΩ⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point x (c * l))
  have h := contMDiff_real_of_complex (curve_holo 𝒳 x c)
  have hz : ∀ a : ℂ, (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (𝒳.point x (c * l))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) (fun l : ℂ => 𝒳.point x (c * l)) l a) : E) = 0 := fun a => by
    have h1 := mfderiv_comp_apply l (𝒳.toM_contMDiff_real.mdifferentiableAt (by simp))
      (h.mdifferentiableAt (by simp)) a
    have h2 : (𝒳.toM ∘ fun l : ℂ => 𝒳.point x (c * l)) = fun _ => x := funext fun l => 𝒳.toM_point x _
    rw [h2, mfderiv_const] at h1
    exact h1.symm
  refine Eq.trans ?_ (hΩ _ _).symm
  refine Eq.trans ?_ (SmoothBundleForm.eval₂_add
    (SmoothForm.mpullback 𝒳.toM 𝒳.toM_contMDiff_real D.ω₀) (ddc G) _ _ _).symm
  have h3 : (SmoothForm.mpullback 𝒳.toM 𝒳.toM_contMDiff_real D.ω₀).eval₂ (𝒳.point x (c * l))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) (fun l : ℂ => 𝒳.point x (c * l)) l a)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) (fun l : ℂ => 𝒳.point x (c * l)) l b) = 0 := by
    refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
    refine (congrArg₂ (fun a b : E => D.ω₀.eval₂ (𝒳.toM (𝒳.point x (c * l))) a b) (hz a) (hz b)).trans ?_
    simp
  rw [h3, zero_add]
  have hG' : (cpot 𝒳 x c : ℂ → ℝ) =ᶠ[𝓝 l] G.comp ⟨_, h⟩ := (h.continuous.tendsto l).eventually hG
  exact (ddc_congr hG' a b).trans (ddc_comp (curve_holo 𝒳 x c) h G l a b)

omit [T2Space M] [CompactSpace M] in
/-- The form along a fibre does not change under rotations. -/
theorem curve_form_rot (x : M) (θ : ℝ) (l a b : ℂ) :
    (ddc (cpot 𝒳 x (Complex.exp (Complex.I * θ)))).eval₂ l a b = (ddc (cpot 𝒳 x 1)).eval₂ l a b := by
  refine (curve_form 𝒳 x _ l a b).trans (Eq.trans ?_ (curve_form 𝒳 x 1 l a b).symm)
  let g : 𝒳.Y → 𝒳.Y := 𝒳.lift (fun i : Fin r => ((0 : Fin r → ℝ) i : ℂ)) (Complex.I * ((-θ : ℝ) : ℂ))
  have hg : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ g :=
    contMDiff_real_of_complex (𝒳.lift_holomorphic.comp
      (f := fun y => (((fun i : Fin r => ((0 : Fin r → ℝ) i : ℂ)), Complex.I * ((-θ : ℝ) : ℂ)), y))
      (contMDiff_const.prodMk contMDiff_id))
  have hcomm : (fun l : ℂ => 𝒳.point x (Complex.exp (Complex.I * θ) * l)) = g ∘ fun l : ℂ => 𝒳.point x (1 * l) := by
    funext l
    simp only [Function.comp_apply, g]
    rw [𝒳.lift_point]
    have h1 : (fun i : Fin r => ((0 : Fin r → ℝ) i : ℂ)) = 0 := by funext i; simp
    rw [h1, D.T.act_zero x]
    congr 1
    rw [one_mul]; congr 2; push_cast; ring
  have h := contMDiff_real_of_complex (curve_holo 𝒳 x 1)
  have hd : ∀ a : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) (fun l : ℂ => 𝒳.point x (Complex.exp (Complex.I * θ) * l)) l a : E × ℂ) =
      mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) g (𝒳.point x (1 * l))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) (fun l : ℂ => 𝒳.point x (1 * l)) l a) := fun a => by
    have h2 := mfderiv_comp_apply l (hg.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp)) a
    rw [← hcomm] at h2
    exact h2
  refine (congrArg₂ (fun a' b' : E × ℂ => 𝒳.Ω.eval₂ (𝒳.point x (Complex.exp (Complex.I * θ) * l)) a' b')
    (hd a) (hd b)).trans ?_
  refine (SmoothForm.eval₂_congr_basePoint 𝒳.Ω (congrFun hcomm l) _ _).trans ?_
  exact 𝒳.invariant 0 (-θ) (𝒳.point x (1 * l)) _ _

omit [T2Space M] [CompactSpace M] in
/-- The potential is invariant under the rotations of the base when the central fibre is reduced. -/
theorem pot_rot (hred : 𝒳.IsReduced) (x : M) (θ : ℝ) (l : ℂ) :
    𝒳.pot (𝒳.point x (Complex.exp (Complex.I * θ) * l)) = 𝒳.pot (𝒳.point x l) := by
  set φ : SmoothFun ℂ ℂ := cpot 𝒳 x (Complex.exp (Complex.I * θ)) - cpot 𝒳 x 1 with hφ
  have hφv : ∀ l, φ l = 𝒳.pot (𝒳.point x (Complex.exp (Complex.I * θ) * l)) - 𝒳.pot (𝒳.point x (1 * l)) :=
    fun l => rfl
  have h1 : ddc φ = 0 := by
    have h2 : ddc φ = ddc (cpot 𝒳 x (Complex.exp (Complex.I * θ))) - ddc (cpot 𝒳 x 1) := by
      simp only [hφ, ddc, map_sub, smul_sub]
    refine SmoothBundleForm.ext_eval₂ fun l a b => ?_
    rw [h2]
    refine (SmoothBundleForm.eval₂_sub _ _ _ _ _).trans ?_
    refine (congrArg (· - (ddc (cpot 𝒳 x 1)).eval₂ l a b) (curve_form_rot 𝒳 x θ l a b)).trans ?_
    exact (sub_self _).trans (SmoothBundleForm.eval₂_zero l a b).symm
  have h3 : InnerProductSpace.HarmonicOnNhd (φ : ℂ → ℝ) Set.univ := by
    intro l _
    have h4 := harmonic_line h1 (0 : ℂ) (z := 0) (v := 1) (t := l) (by simp)
    have h5 : (fun s : ℂ => inChart φ 0 (0 + s • 1)) = φ := by
      funext s; simp [inChart]
    rwa [h5] at h4
  obtain ⟨C, hC0, hC⟩ := pot_growth 𝒳 hred
  have h6 : ∀ z : ℂ, φ z ≤ (2 * C) * (1 + Real.log (1 + ‖z‖)) := by
    intro z
    have h7 := hC x (Complex.exp (Complex.I * θ) * z)
    have h8 := hC x (1 * z)
    have h9 : ‖Complex.exp (Complex.I * θ) * z‖ = ‖z‖ := by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h9] at h7
    rw [one_mul] at h8
    rw [hφv, one_mul]
    linarith [(abs_le.1 h7).2, (abs_le.1 h8).1]
  have h10 := harmonic_log h3 h6 (by rw [hφv]; simp) l
  rw [hφv, one_mul] at h10
  linarith

omit [T2Space M] [CompactSpace M] in
theorem pot_norm (hred : 𝒳.IsReduced) (x : M) (l : ℂ) :
    𝒳.pot (𝒳.point x l) = 𝒳.pot (𝒳.point x (‖l‖ : ℂ)) := by
  rw [← pot_rot 𝒳 hred x (Complex.arg l) (‖l‖ : ℂ)]
  congr 2
  rw [mul_comm Complex.I, mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I l).symm

end Curve

end WeightedYTD.Push
