/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Proofs.TorusLift
public import WeightedYTD.Proofs.Reduction
import all WeightedYTD.Proofs.TorusLift
import all WeightedYTD.Proofs.Reduction
import all WeightedYTD.Proofs.RicciDifference
import all WeightedYTD.Proofs.WeightedSlope
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.RootsOfUnity.Complex
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# The Jacobian of a model as a unit times a monomial

The Jacobian of the map `(toM, τ)` of a model is near each central point a holomorphic function without zeros
times the monomial `∏ z_i ^ (m i)`, and the exponents give the log discrepancies of the components. The
lemmas are those of `Proofs.FujitaSlope`, where they are private, with the prefix `mc_`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Holomorphic functions with zeros in coordinate hyperplanes -/

section Flat

/-- An injective holomorphic function of one variable has a nonzero derivative. -/
private theorem mc_deriv_ne_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hinj : Set.InjOn h U) : deriv h 0 ≠ 0 := by
  intro hd
  let f : ℂ → ℂ := fun z => h z - h 0
  have hf : AnalyticAt ℂ f 0 := hh.sub analyticAt_const
  have hne : ¬∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := fun h0 => by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds h0, nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z h2 h3 h4
      exact h4 (hinj h3 (mem_of_mem_nhds hU) (sub_eq_zero.1 h2))
    exact h1.exists.elim fun _ h => h
  obtain ⟨n, g, hg, hg0, hfac⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  have hf0 : f 0 = 0 := sub_self _
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h1 := hfac.self_of_nhds
    rw [hf0] at h1
    simp at h1
    exact hg0 h1.symm
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : HasDerivAt f (1 * g 0 + (0 - 0) * deriv g 0) 0 := by
      have h2 : HasDerivAt (fun z : ℂ => (z - 0) * g z) (1 * g 0 + (0 - 0) * deriv g 0) 0 :=
        ((hasDerivAt_id' (0 : ℂ)).sub_const 0).mul hg.differentiableAt.hasDerivAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hfac] with z hz
      rw [hz]; simp
    have h2 : deriv f 0 = 0 := by
      have h3 : deriv f 0 = deriv h 0 := deriv_sub_const _
      rw [h3, hd]
    rw [h1.deriv] at h2
    simp at h2
    exact hg0 h2
  -- the `n`-th root
  let q : ℂ → ℂ := fun z => Complex.exp ((n : ℂ)⁻¹ * (Complex.log (g z * (g 0)⁻¹) + Complex.log (g 0)))
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), g z * (g 0)⁻¹ ∈ Complex.slitPlane := by
    refine (hg.continuousAt.mul_const (g 0)⁻¹).eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [mul_inv_cancel₀ hg0]
    exact Complex.one_mem_slitPlane
  have hq : AnalyticAt ℂ q 0 :=
    (analyticAt_const.mul (((hg.mul analyticAt_const).clog hslit.self_of_nhds).add analyticAt_const)).cexp
  have hqn : ∀ᶠ z in 𝓝 (0 : ℂ), q z ^ n = g z := by
    filter_upwards [hslit] with z hz
    have h1 : g z * (g 0)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hz
    change Complex.exp _ ^ n = _
    rw [← Complex.exp_nat_mul, mul_inv_cancel_left₀ hnC, Complex.exp_add, Complex.exp_log h1,
      Complex.exp_log hg0, inv_mul_cancel_right₀ hg0]
  let ψ : ℂ → ℂ := fun z => z * q z
  have hψ : AnalyticAt ℂ ψ 0 := analyticAt_id.mul hq
  have hψd : HasDerivAt ψ (1 * q 0 + 0 * deriv q 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).mul hq.differentiableAt.hasDerivAt
  have hψ0 : deriv ψ 0 ≠ 0 := by
    rw [hψd.deriv, one_mul, zero_mul, add_zero]
    exact Complex.exp_ne_zero _
  have hmap : map ψ (𝓝 0) = 𝓝 0 := by
    have h1 := (hψ.hasStrictDerivAt).map_nhds_eq hψ0
    have h2 : ψ 0 = 0 := zero_mul _
    rwa [h2] at h1
  have hW : U ∩ {z | f z = ψ z ^ n} ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem hU ?_
    filter_upwards [hfac, hqn] with z h1 h2
    change f z = (z * q z) ^ n
    rw [h1, mul_pow, h2, sub_zero, smul_eq_mul]
  have himg : ψ '' (U ∩ {z | f z = ψ z ^ n}) ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]; exact image_mem_map hW
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ψ '' (U ∩ {z | f z = ψ z ^ n}) ∧
      ζ * s ∈ ψ '' (U ∩ {z | f z = ψ z ^ n}) ∧ s ≠ 0 := by
    have h2 : Tendsto (fun s : ℂ => ζ * s) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun s : ℂ => ζ * s := continuous_const.mul continuous_id
      simpa using h3.tendsto 0
    filter_upwards [nhdsWithin_le_nhds himg, nhdsWithin_le_nhds (h2.eventually himg),
      self_mem_nhdsWithin] with s h3 h4 h5 using ⟨h3, h4, h5⟩
  obtain ⟨s, ⟨a, ⟨haU, ha⟩, has⟩, ⟨b, ⟨hbU, hb⟩, hbs⟩, hs⟩ := h1.exists
  have h2 : f a = f b := by
    change f a = ψ a ^ n at ha
    change f b = ψ b ^ n at hb
    rw [ha, hb, has, hbs, mul_pow, hζ.pow_eq_one, one_mul]
  have h3 : a = b := hinj haU hbU (sub_left_injective h2)
  rw [← h3, has] at hbs
  exact hζ1 (mul_right_cancel₀ hs (by rw [one_mul]; exact hbs.symm))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem mc_eq_zero_of_mul {f g : V → ℂ} {x : V} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ v in 𝓝 x, f v * g v = 0) : (∀ᶠ v in 𝓝 x, f v = 0) ∨ ∀ᶠ v in 𝓝 x, g v = 0 := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.eventually_analyticAt.and hg.eventually_analyticAt).and h)
  have h1 : ∃ v ∈ Metric.ball x ρ, f v ≠ 0 := by
    by_contra h2
    push Not at h2
    exact hn.1 (by filter_upwards [Metric.ball_mem_nhds x hρ] with v hv using h2 v hv)
  obtain ⟨v, hv, hfv⟩ := h1
  have h2 : g =ᶠ[𝓝 v] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv, (hB v hv).1.1.continuousAt.eventually_ne hfv] with w h3 h4
    exact (mul_eq_zero.1 (hB w h3).2).resolve_left h4
  have h3 : AnalyticOnNhd ℂ g (Metric.ball x ρ) := fun w hw => (hB w hw).1.2
  have h4 := h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((convex_ball x ρ).isPreconnected) hv h2
  exact hn.2 (by filter_upwards [Metric.ball_mem_nhds x hρ] with w hw using h4 hw)

private theorem mc_exists_eq_zero_of_prod {κ : Type*} (s : Finset κ) {f : κ → V → ℂ} {x : V}
    (hf : ∀ i, AnalyticAt ℂ (f i) x) (h : ∀ᶠ v in 𝓝 x, ∏ i ∈ s, f i v = 0) :
    ∃ i ∈ s, ∀ᶠ v in 𝓝 x, f i v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd h.self_of_nhds (by simp)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi] at h
    have h1 : AnalyticAt ℂ (fun v => ∏ j ∈ s, f j v) x := Finset.analyticAt_fun_prod s fun j _ => hf j
    rcases mc_eq_zero_of_mul (hf i) h1 h with h2 | h2
    · exact ⟨i, Finset.mem_insert_self _ _, h2⟩
    · obtain ⟨j, hj, h3⟩ := ih h2
      exact ⟨j, Finset.mem_insert_of_mem hj, h3⟩

/-- A holomorphic function with zeros in some hyperplanes through the origin that vanishes on none of the
hyperplanes does not vanish at the origin. -/
private theorem mc_ne_zero_of_hyperplanes [FiniteDimensional ℂ V] {κ : Type*} [Fintype κ]
    {P : V → ℂ} (hP : AnalyticAt ℂ P 0) (l : κ → V →L[ℂ] ℂ) {w : V} (hw : ∀ i, l i w = 1)
    (hz : ∀ᶠ v in 𝓝 0, P v = 0 → ∃ i, l i v = 0)
    (hne : ∀ i, ¬∀ᶠ v in 𝓝 0, l i v = 0 → P v = 0) : P 0 ≠ 0 := by
  intro h0
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hP.eventually_analyticAt.and hz)
  -- a small circle in the direction `w`
  obtain ⟨R, hR, hRw⟩ : ∃ R : ℝ, 0 < R ∧ ∀ t : ℂ, ‖t‖ ≤ R → ‖t • w‖ < ρ / 2 := by
    refine ⟨ρ / 2 / (‖w‖ + 1), by positivity, fun t ht => ?_⟩
    rw [norm_smul]
    have h1 : 0 < ‖w‖ + 1 := by positivity
    calc ‖t‖ * ‖w‖ ≤ ρ / 2 / (‖w‖ + 1) * ‖w‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ < ρ / 2 / (‖w‖ + 1) * (‖w‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = ρ / 2 := div_mul_cancel₀ _ h1.ne'
  have hin : ∀ a ∈ Metric.ball (0 : V) (ρ / 2), ∀ t : ℂ, ‖t‖ ≤ R → a + t • w ∈ Metric.ball (0 : V) ρ := by
    intro a ha t ht
    rw [mem_ball_zero_iff] at ha ⊢
    linarith [norm_add_le a (t • w), hRw t ht]
  have hball2 : Metric.ball (0 : V) (ρ / 2) ∈ 𝓝 (0 : V) := Metric.ball_mem_nhds _ (by positivity)
  have hcircle : ∀ t : ℂ, ‖t‖ = R → P (t • w) ≠ 0 := by
    intro t ht h1
    have h2 := hin 0 (Metric.mem_ball_self (by positivity)) t ht.le
    rw [zero_add] at h2
    obtain ⟨i, hi⟩ := (hB _ h2).2 h1
    rw [map_smul, hw, smul_eq_mul, mul_one] at hi
    rw [hi, norm_zero] at ht
    exact hR.ne ht
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere _ _
  obtain ⟨c, hc, hcP⟩ : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Metric.sphere (0 : ℂ) R, c < ‖P (t • w)‖ := by
    have hcont : ContinuousOn (fun t : ℂ => ‖P (t • w)‖) (Metric.sphere (0 : ℂ) R) := fun t ht => by
      have h1 := hin 0 (Metric.mem_ball_self (by positivity)) t (mem_sphere_zero_iff_norm.1 ht).le
      rw [zero_add] at h1
      have h2 : ContinuousAt (fun t : ℂ => t • w) t := by fun_prop
      exact (ContinuousAt.comp (f := fun t : ℂ => t • w) (hB _ h1).1.continuousAt h2).norm.continuousWithinAt
    have hnn : (Metric.sphere (0 : ℂ) R).Nonempty := NormedSpace.sphere_nonempty.2 hR.le
    obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hnn hcont
    have h1 : 0 < ‖P (t₀ • w)‖ := norm_pos_iff.2 (hcircle _ (mem_sphere_zero_iff_norm.1 ht₀))
    exact ⟨‖P (t₀ • w)‖ / 2, by positivity, fun t ht => (half_lt_self h1).trans_le (hmin ht)⟩
  have h1 : ∀ᶠ a in 𝓝 (0 : V), ∀ t ∈ Metric.sphere (0 : ℂ) R, c < ‖P (a + t • w)‖ := by
    refine hcomp.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 := hin 0 (Metric.mem_ball_self (by positivity)) t (mem_sphere_zero_iff_norm.1 ht).le
    have h3 : ContinuousAt (fun q : V × ℂ => q.1 + q.2 • w) (0, t) := by fun_prop
    have h4 : ContinuousAt (fun q : V × ℂ => ‖P (q.1 + q.2 • w)‖) (0, t) :=
      (ContinuousAt.comp (f := fun q : V × ℂ => q.1 + q.2 • w) (x := ((0 : V), t))
        (hB _ h2).1.continuousAt h3).norm
    have h5 := h4.eventually (lt_mem_nhds (a := c) (by simpa using hcP t ht))
    simpa [nhds_prod_eq] using h5
  have h2 : ∀ᶠ a in 𝓝 (0 : V), ‖P a‖ < c := by
    have h3 : ‖P 0‖ < c := by rw [h0, norm_zero]; exact hc
    exact hP.continuousAt.norm.eventually (gt_mem_nhds h3)
  -- near the origin there is a zero on each line
  have h3 : ∀ᶠ a in 𝓝 (0 : V), ∏ i, P (a - l i a • w) = 0 := by
    filter_upwards [h1, h2, hball2] with a h4 h5 h6
    have h7 : ∃ t : ℂ, ‖t‖ ≤ R ∧ P (a + t • w) = 0 := by
      by_contra hno
      push Not at hno
      have hd : ∀ t : ℂ, ‖t‖ ≤ R → DifferentiableAt ℂ (fun t : ℂ => (P (a + t • w))⁻¹) t := fun t ht => by
        have h8 : DifferentiableAt ℂ (fun t : ℂ => a + t • w) t := by fun_prop
        exact (DifferentiableAt.comp t (hB _ (hin a h6 t ht)).1.differentiableAt h8).inv (hno t ht)
      have hd' : DiffContOnCl ℂ (fun t : ℂ => (P (a + t • w))⁻¹) (Metric.ball 0 R) := by
        refine DifferentiableOn.diffContOnCl fun t ht => ?_
        rw [closure_ball _ hR.ne', mem_closedBall_zero_iff] at ht
        exact (hd t ht).differentiableWithinAt
      have h9 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd' (C := c⁻¹)
        (fun t ht => by
          rw [frontier_ball _ hR.ne'] at ht
          rw [norm_inv]
          exact inv_anti₀ hc (h4 t ht).le) (z := 0) (subset_closure (Metric.mem_ball_self hR))
      rw [zero_smul, add_zero, norm_inv] at h9
      have h10 : 0 < ‖P a‖ := by
        have h11 := hno 0 (by simpa using hR.le)
        rw [zero_smul, add_zero] at h11
        exact norm_pos_iff.2 h11
      exact absurd ((inv_le_inv₀ h10 hc).1 h9) (not_le.2 h5)
    obtain ⟨t, ht, hPt⟩ := h7
    obtain ⟨i, hi⟩ := (hB _ (hin a h6 t ht)).2 hPt
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h8 : t = -l i a := by
      rw [map_add, map_smul, hw, smul_eq_mul, mul_one] at hi
      exact eq_neg_of_add_eq_zero_right hi
    rw [h8, neg_smul] at hPt
    rw [sub_eq_add_neg]
    exact hPt
  have h4 : ∀ i, AnalyticAt ℂ (fun a => P (a - l i a • w)) 0 := fun i => by
    let π : V →L[ℂ] V := ContinuousLinearMap.id ℂ V - (l i).smulRight w
    have h5 : AnalyticAt ℂ (P ∘ π) 0 := AnalyticAt.comp (by simpa using hP) (π.analyticAt _)
    exact h5
  obtain ⟨i, -, hi⟩ := mc_exists_eq_zero_of_prod Finset.univ h4 h3
  refine hne i ?_
  filter_upwards [hi] with a h5 h6
  rwa [h6, zero_smul, sub_zero] at h5

end Flat

/-! ### The Jacobian is a unit times a monomial, and the log discrepancies -/

section Factor

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SncModel

/-! The chart lemmas of `Proofs.Reduction` and `Proofs.WeightedSlope` for the public local equations. -/

private theorem mc_loc_pt (𝒴 : SncModel E M) (y : 𝒴.Y) : ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i →
    𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := 𝒴.eventually_localEqn_pt y

private theorem mc_central_iff (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.Central p ↔ ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = 0 :=
  𝒴.central_iff hy hp

private theorem mc_loc_zero_iff (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i :=
  𝒴.localEqn_eq_zero_iff hy i hp

private theorem mc_loc_self (𝒴 : SncModel E M) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) :
    𝒴.localEqn y i y = 0 := 𝒴.localEqn_self hy

private theorem mc_loc_holo (𝒴 : SncModel E M) (y : 𝒴.Y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn y i) p :=
  𝒴.localEqn_contMDiffAt y i hp

private theorem mc_loc_ne (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) : 𝒴.localEqn y i p ≠ 0 :=
  𝒴.localEqn_ne_zero hy i hp hc

private theorem mc_loc_one (𝒴 : SncModel E M) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∉ 𝒴.comp i) (p : 𝒴.Y) :
    𝒴.localEqn y i p = 1 := by unfold SncModel.localEqn; exact if_neg hy

private theorem mc_pt_chart (𝒴 : SncModel E M) (y : 𝒴.Y) {q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    𝒴.pt y (𝒴.chart y q - 𝒴.chart y y) = q := 𝒴.pt_chart y hq

/-- A holomorphic function near a central point, read in the chart. -/
private theorem mc_analytic_pt (𝒴 : SncModel E M) {y : 𝒴.Y} {f : 𝒴.Y → ℂ}
    (hf : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ f p) :
    AnalyticAt ℂ (fun v => f (𝒴.pt y v)) 0 := by
  have h1 : ∀ᶠ v in 𝓝 (0 : E × ℂ), DifferentiableAt ℂ (fun v => f (𝒴.pt y v)) v := by
    filter_upwards [𝒴.eventually_pt y, (𝒴.pt_tendsto y).eventually hf] with v h2 h3
    exact (ContMDiffAt.comp v h3 h2.2.2).contDiffAt.differentiableAt (by simp)
  exact DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {v | DifferentiableAt ℂ (fun v => f (𝒴.pt y v)) v}) (fun v hv => hv.differentiableWithinAt) h1

private theorem mc_norm_localEqn (𝒴 : SncModel E M) (y : 𝒴.Y) {c : ℂ → E × ℂ} (hc : Tendsto c (𝓝 0) (𝓝 0))
    {e : 𝒴.ι → ℕ} (h : ∀ j, y ∈ 𝒴.comp j → ∀ t, 𝒴.eqn y j (c t) = t ^ e j)
    (h' : ∀ j, y ∉ 𝒴.comp j → e j = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, 𝒴.localEqn y j (𝒴.pt y (c t)) = t ^ e j := by
  filter_upwards [hc.eventually (mc_loc_pt 𝒴 y)] with t ht j
  by_cases hj : y ∈ 𝒴.comp j
  · rw [ht j hj, h j hj]
  · rw [h' j hj, pow_zero, mc_loc_one 𝒴 hj]

/-- The monomial does not vanish on the curve in a general direction. -/
private theorem mc_noncentral_curve (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {w : E × ℂ}
    (hw : ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = 1) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ¬𝒴.Central (𝒴.pt y (t • w)) := by
  classical
  have h1 := mc_norm_localEqn 𝒴 y (line_tendsto w) (e := fun j => if y ∈ 𝒴.comp j then 1 else 0)
    (fun j hj t => by rw [map_smul, hw j hj, if_pos hj, smul_eq_mul, mul_one, pow_one])
    (fun j hj => if_neg hj)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds
    ((line_tendsto w).eventually (𝒴.eventually_pt y)), self_mem_nhdsWithin] with t h2 h3 h4 h5
  rw [mc_central_iff 𝒴 hy h3.1] at h5
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h5
  rw [h2 i] at hi
  exact pow_ne_zero _ (pow_ne_zero _ h4) hi

/-- A holomorphic function without zeros off the central fibre is a unit times a monomial. -/
private theorem mc_factor (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {f : 𝒴.Y → ℂ}
    (hf : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ f p)
    (hz : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → f p ≠ 0) :
    ∃ (k : 𝒴.ι → ℕ) (u : 𝒴.Y → ℂ), (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
      ∀ᶠ p in 𝓝 y, f p = u p * 𝒴.monomial k y p := by
  classical
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun _ => 1
  have hline : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := line_tendsto w
  have hcurve : Tendsto (fun t : ℂ => 𝒴.pt y (t • w)) (𝓝 0) (𝓝 y) := (𝒴.pt_tendsto y).comp hline
  have hnc := mc_noncentral_curve 𝒴 hy hw
  have hloc := mc_norm_localEqn 𝒴 y hline (e := fun j => if y ∈ 𝒴.comp j then 1 else 0)
    (fun j hj t => by rw [map_smul, hw j hj, if_pos hj, smul_eq_mul, mul_one, pow_one])
    (fun j hj => if_neg hj)
  -- the order along the curve
  obtain ⟨N, c, hc, hN⟩ : ∃ (N : ℕ) (c : ℝ), 0 < c ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), c * ‖t‖ ^ N ≤ ‖f (𝒴.pt y (t • w))‖ := by
    have hq : AnalyticAt ℂ (fun t : ℂ => f (𝒴.pt y (t • w))) 0 := by
      have h1 : AnalyticAt ℂ (fun t : ℂ => t • w) 0 := analyticAt_id.smul analyticAt_const
      exact AnalyticAt.comp (g := fun v => f (𝒴.pt y v)) (by simpa using mc_analytic_pt 𝒴 hf) h1
    have hne : ¬∀ᶠ t in 𝓝 (0 : ℂ), f (𝒴.pt y (t • w)) = 0 := fun h0 => by
      have h0' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (𝒴.pt y (t • w)) = 0 := nhdsWithin_le_nhds h0
      have hz' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ¬𝒴.Central (𝒴.pt y (t • w)) → f (𝒴.pt y (t • w)) ≠ 0 :=
        nhdsWithin_le_nhds (hcurve.eventually hz)
      obtain ⟨t, h1, h2, h3⟩ := (h0'.and (hnc.and hz')).exists
      exact h3 h2 h1
    obtain ⟨N, g, hg, hg0, hfac⟩ := hq.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
    refine ⟨N, ‖g 0‖ / 2, by positivity, nhdsWithin_le_nhds ?_⟩
    have h1 := hg.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hg0)))
    filter_upwards [hfac, h1] with t h2 h3
    rw [h2, sub_zero, norm_smul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left h3.le (by positivity)
  induction N generalizing f c with
  | zero =>
    refine ⟨0, f, hf, fun h0 => ?_, Eventually.of_forall fun p => by simp [monomial]⟩
    have h1 : Tendsto (fun t : ℂ => ‖f (𝒴.pt y (t • w))‖) (𝓝[≠] 0) (𝓝 ‖f y‖) :=
      ((hf.self_of_nhds.continuousAt.tendsto.comp hcurve).norm).mono_left nhdsWithin_le_nhds
    have h2 := ge_of_tendsto h1 (hN.mono fun t ht => by rwa [pow_zero, mul_one] at ht)
    rw [h0, norm_zero] at h2
    exact absurd h2 (not_le.2 hc)
  | succ N ih =>
    by_cases hA : ∃ i, y ∈ 𝒴.comp i ∧ ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p = 0
    · obtain ⟨i, hyi, h0⟩ := hA
      obtain ⟨g, hg, hgf⟩ := 𝒴.exists_quotient hy (𝒴.chart_mem y).2 hyi hf h0
      replace hgf : ∀ᶠ p in 𝓝 y, f p = g p * 𝒴.localEqn y i p := hgf
      obtain ⟨k, u, hu, hu0, hfac⟩ := ih hg (by
        filter_upwards [hgf, hz] with p h1 h2 h3 h4
        exact h2 h3 (by rw [h1, h4, zero_mul])) c hc (by
        filter_upwards [hN, nhdsWithin_le_nhds (hcurve.eventually hgf), nhdsWithin_le_nhds hloc,
          self_mem_nhdsWithin] with t h1 h2 h3 h4
        have h5 : 0 < ‖t‖ := norm_pos_iff.2 h4
        rw [h2, h3 i, if_pos hyi, pow_one, norm_mul, pow_succ, ← mul_assoc] at h1
        exact le_of_mul_le_mul_right h1 h5)
      refine ⟨k + Pi.single i 1, u, hu, hu0, ?_⟩
      filter_upwards [hgf, hfac] with p h1 h2
      rw [h1, h2, mul_assoc]
      congr 1
      simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    · push Not at hA
      refine ⟨0, f, hf, ?_, Eventually.of_forall fun p => by simp [monomial]⟩
      have h1 := mc_ne_zero_of_hyperplanes (mc_analytic_pt 𝒴 hf)
        (fun i : {i | y ∈ 𝒴.comp i} => 𝒴.eqn y i) (w := w) (fun i => hw i i.2) (by
          filter_upwards [𝒴.eventually_pt y, (𝒴.pt_tendsto y).eventually hz,
            mc_loc_pt 𝒴 y] with v h2 h3 h4 h5
          have h6 : 𝒴.Central (𝒴.pt y v) := by
            by_contra h7; exact h3 h7 h5
          rw [mc_central_iff 𝒴 hy h2.1] at h6
          obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h6
          have h7 : 𝒴.localEqn y i (𝒴.pt y v) = 0 := by
            by_contra h8; exact pow_ne_zero _ h8 hi
          have h8 : y ∈ 𝒴.comp i := by
            by_contra h9; rw [mc_loc_one 𝒴 h9] at h7; exact one_ne_zero h7
          exact ⟨⟨i, h8⟩, by rw [← h4 i h8]; exact h7⟩) (fun i h2 => hA i i.2 (by
          have h3 : Tendsto (fun p => 𝒴.chart y p - 𝒴.chart y y) (𝓝 y) (𝓝 0) := by
            have h4 : Tendsto (fun p => 𝒴.chart y p - 𝒴.chart y y) (𝓝 y) (𝓝 (𝒴.chart y y - 𝒴.chart y y)) :=
              (((𝒴.chart y).continuousAt (𝒴.chart_mem y).2).tendsto).sub_const (𝒴.chart y y)
            rwa [sub_self] at h4
          refine not_frequently.1 fun h9 => ?_
          have h10 : ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p = 0 := by
            filter_upwards [h3.eventually h2, 𝒴.eventually_source y] with p h4 h5 h6
            have h7 := h4 ((𝒴.mem_comp_iff y hy i p h5).1 h6).2
            rwa [mc_pt_chart 𝒴 y h5] at h7
          obtain ⟨p, ⟨h11, h12⟩, h13⟩ := (h9.and_eventually h10).exists
          exact h12 (h13 h11)))
      rwa [𝒴.pt_zero] at h1

private theorem mc_pow_unique {A A' : ℕ} {F F' : ℂ → ℝ} {α α' : ℝ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hF : Tendsto F (𝓝[≠] 0) (𝓝 α)) (hF' : Tendsto F' (𝓝[≠] 0) (𝓝 α'))
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t * ‖t‖ ^ A = F' t * ‖t‖ ^ A') : A = A' := by
  have key : ∀ {A A' : ℕ} {F F' : ℂ → ℝ} {α α' : ℝ}, α ≠ 0 → Tendsto F (𝓝[≠] 0) (𝓝 α) →
      Tendsto F' (𝓝[≠] 0) (𝓝 α') → (∀ᶠ t in 𝓝[≠] (0 : ℂ), F t * ‖t‖ ^ A = F' t * ‖t‖ ^ A') →
        ¬A < A' := by
    intro A A' F F' α α' hα hF hF' h hlt
    have h1 : Tendsto (fun t : ℂ => F' t * ‖t‖ ^ (A' - A)) (𝓝[≠] 0) (𝓝 (α' * 0)) := by
      refine hF'.mul ?_
      have h2 : Continuous fun t : ℂ => ‖t‖ ^ (A' - A) := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [norm_zero, zero_pow (by omega)] at h3
    rw [mul_zero] at h1
    refine hα (tendsto_nhds_unique (hF.congr' ?_) h1)
    filter_upwards [h, self_mem_nhdsWithin] with t h2 h3
    have h4 : ‖t‖ ^ A ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h3)
    refine mul_right_cancel₀ h4 ?_
    rw [h2, mul_assoc, ← pow_add]
    congr 2; omega
  rcases lt_trichotomy A A' with h1 | h1 | h1
  · exact absurd h1 (key hα hF hF' h)
  · exact h1
  · exact absurd h1 (key hα' hF' hF (h.mono fun t ht => ht.symm))

/-- The exponents of a monomial at a point are determined up to units. -/
private theorem mc_exponent_unique (𝒴 : SncModel E M) {q : 𝒴.Y} (hq : 𝒴.Central q) {a a' : 𝒴.ι → ℕ}
    {U U' : 𝒴.Y → ℂ} (hU : ContinuousAt U q) (hU0 : U q ≠ 0) (hU' : ContinuousAt U' q) (hU0' : U' q ≠ 0)
    (h : ∀ᶠ p in 𝓝 q, U p * 𝒴.monomial a q p = U' p * 𝒴.monomial a' q p) {i : 𝒴.ι}
    (hi : q ∈ 𝒴.comp i) : a i = a' i := by
  classical
  have key : ∀ (e : 𝒴.ι → ℕ) (c : ℂ → E × ℂ), Tendsto c (𝓝 0) (𝓝 0) →
      (∀ j, q ∈ 𝒴.comp j → ∀ t, 𝒴.eqn q j (c t) = t ^ e j) → (∀ j, q ∉ 𝒴.comp j → e j = 0) →
        ∑ j, e j * a j = ∑ j, e j * a' j := by
    intro e c hc h1 h2
    have h3 := mc_norm_localEqn 𝒴 q hc h1 h2
    have hcurve : Tendsto (fun t => 𝒴.pt q (c t)) (𝓝 0) (𝓝 q) := (𝒴.pt_tendsto q).comp hc
    have hmon : ∀ (b : 𝒴.ι → ℕ) (t : ℂ), (∀ j, 𝒴.localEqn q j (𝒴.pt q (c t)) = t ^ e j) →
        ‖𝒴.monomial b q (𝒴.pt q (c t))‖ = ‖t‖ ^ ∑ j, e j * b j := fun b t ht => by
      simp only [monomial, ht, ← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, norm_pow]
    refine mc_pow_unique (F := fun t => ‖U (𝒴.pt q (c t))‖) (F' := fun t => ‖U' (𝒴.pt q (c t))‖)
      (norm_ne_zero_iff.2 hU0) (norm_ne_zero_iff.2 hU0')
      ((hU.tendsto.comp hcurve).norm.mono_left nhdsWithin_le_nhds)
      ((hU'.tendsto.comp hcurve).norm.mono_left nhdsWithin_le_nhds) (nhdsWithin_le_nhds ?_)
    filter_upwards [h3, hcurve.eventually h] with t h4 h5
    rw [← hmon a t h4, ← hmon a' t h4, ← norm_mul, ← norm_mul, h5]
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hq fun _ => 1
  obtain ⟨w', hw'⟩ := 𝒴.exists_dir hq fun j => if j = i then 1 else 0
  have h1 := key (fun j => if q ∈ 𝒴.comp j then 1 else 0) (fun t => t • w) (line_tendsto w)
    (fun j hj t => by rw [map_smul, hw j hj, if_pos hj, smul_eq_mul, mul_one, pow_one]) fun j hj => if_neg hj
  have h2 := key (fun j => (if q ∈ 𝒴.comp j then 1 else 0) + if j = i then 1 else 0)
    (fun t => t • w + (t ^ 2 - t) • w') (by
      have h3 : Continuous fun t : ℂ => t • w + (t ^ 2 - t) • w' := by fun_prop
      simpa using h3.tendsto 0)
    (fun j hj t => by
      rw [map_add, map_smul, map_smul, hw j hj, hw' j hj, if_pos hj]
      by_cases hji : j = i
      · rw [if_pos hji, if_pos hji]; simp only [smul_eq_mul]; ring
      · rw [if_neg hji, if_neg hji]; simp) fun j hj => by
        rw [if_neg hj, if_neg]
        rintro rfl; exact hj hi
  simp only [add_mul, Finset.sum_add_distrib] at h2
  rw [h1] at h2
  have h3 := Nat.add_left_cancel h2
  simpa using h3

/-- Holomorphic functions `f y` near the central points that differ by units have the same exponents. -/
private theorem mc_exists_exponents (𝒴 : SncModel E M) {f : 𝒴.Y → 𝒴.Y → ℂ}
    (hf : ∀ y, 𝒴.Central y → ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (f y) p)
    (hz : ∀ y, 𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → f y p ≠ 0)
    (hc : ∀ y, 𝒴.Central y → ∀ᶠ q in 𝓝 y, 𝒴.Central q → ∃ v : 𝒴.Y → ℂ, ContinuousAt v q ∧ v q ≠ 0 ∧
      ∀ᶠ p in 𝓝 q, f q p = v p * f y p) :
    ∃ m : 𝒴.ι → ℕ, ∀ y, 𝒴.Central y → ∃ u : 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
        ∀ᶠ p in 𝓝 y, f y p = u p * 𝒴.monomial m y p := by
  classical
  have h1 : ∀ y, ∃ (k : 𝒴.ι → ℕ) (u : 𝒴.Y → ℂ), 𝒴.Central y →
      (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
        ∀ᶠ p in 𝓝 y, f y p = u p * 𝒴.monomial k y p := fun y => by
    by_cases hy : 𝒴.Central y
    · obtain ⟨k, u, h⟩ := mc_factor 𝒴 hy (hf y hy) (hz y hy)
      exact ⟨k, u, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose k u hku using h1
  have hlc : ∀ i, ∀ y ∈ 𝒴.comp i, ∀ᶠ q in 𝓝 y, q ∈ 𝒴.comp i → k q i = k y i := by
    intro i y hyi
    have hy : 𝒴.Central y := 𝒴.comp_subset i y hyi
    obtain ⟨hu, hu0, hfac⟩ := hku y hy
    filter_upwards [hc y hy, hu, hu.self_of_nhds.continuousAt.eventually_ne hu0,
      eventually_eventually_nhds.2 hfac, 𝒴.eventually_source y] with q h2 h3 h4 h5 h6 hqi
    have hq : 𝒴.Central q := 𝒴.comp_subset i q hqi
    obtain ⟨v, hv, hv0, hvf⟩ := h2 hq
    obtain ⟨hu', hu0', hfac'⟩ := hku q hq
    choose x hx hx0 hxf using fun j => 𝒴.exists_unit hy hq h6 j
    replace hxf : ∀ j, ∀ᶠ p in 𝓝 q, 𝒴.localEqn y j p = x j p * 𝒴.localEqn q j p := hxf
    refine mc_exponent_unique 𝒴 hq (U := u q) (U' := fun p => v p * u y p * ∏ j, x j p ^ k y j)
      hu'.self_of_nhds.continuousAt hu0' ?_ ?_ ?_ hqi
    · refine (hv.mul h3.continuousAt).mul ?_
      exact tendsto_finsetProd _ fun j _ => ((hx j).self_of_nhds.continuousAt.pow _)
    · exact mul_ne_zero (mul_ne_zero hv0 h4) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j))
    · filter_upwards [hfac', hvf, h5, eventually_all.2 hxf] with p h7 h8 h9 h10
      rw [← h7, h8, h9]
      have h11 : 𝒴.monomial (k y) y p = (∏ j, x j p ^ k y j) * 𝒴.monomial (k y) q p := by
        simp only [monomial, h10, mul_pow, Finset.prod_mul_distrib]
      rw [h11]; ring
  have hconst : ∀ i, ∀ y ∈ 𝒴.comp i, ∀ q ∈ 𝒴.comp i, k q i = k y i := by
    intro i y hy q hq
    have : PreconnectedSpace (𝒴.comp i) := Subtype.preconnectedSpace (𝒴.comp_connected i).isPreconnected
    have h2 : IsLocallyConstant fun p : 𝒴.comp i => k p i := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
      have h3 := continuous_subtype_val.continuousAt.eventually (hlc i p p.2)
      filter_upwards [h3] with p' h4 using h4 p'.2
    exact h2.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨y, hy⟩
  choose y₀ hy₀ using fun i => (𝒴.comp_connected i).nonempty
  refine ⟨fun i => k (y₀ i) i, fun y hy => ⟨u y, (hku y hy).1, (hku y hy).2.1, ?_⟩⟩
  filter_upwards [(hku y hy).2.2] with p hp
  rw [hp]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : y ∈ 𝒴.comp i
  · rw [hconst i _ (hy₀ i) y hi]
  · rw [mc_loc_one 𝒴 hi, one_pow, one_pow]

/-- Near a point of a component there are points that lie on no other component. -/
private theorem mc_exists_regular (𝒴 : SncModel E M) (i : 𝒴.ι) : ∃ q ∈ 𝒴.regularPart i,
    q ∈ 𝒴.comp i := by
  classical
  obtain ⟨y, hyi⟩ := (𝒴.comp_connected i).nonempty
  have hy : 𝒴.Central y := 𝒴.comp_subset i y hyi
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun j => if j = i then 0 else 1
  have h1' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), _ :=
    nhdsWithin_le_nhds ((line_tendsto w).eventually (𝒴.eventually_pt y))
  have h2' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), _ :=
    nhdsWithin_le_nhds ((line_tendsto w).eventually (mc_loc_pt 𝒴 y))
  have h3' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3⟩ := (h1'.and (h2'.and h3')).exists
  have h4 : 𝒴.pt y (t • w) ∈ 𝒴.comp i := by
    rw [← mc_loc_zero_iff 𝒴 hy i h1.1, h2 i hyi, map_smul, hw i hyi, if_pos rfl, smul_zero]
  refine ⟨_, ⟨h4, fun j hj h5 => ?_⟩, h4⟩
  rw [← mc_loc_zero_iff 𝒴 hy j h1.1] at h5
  by_cases hyj : y ∈ 𝒴.comp j
  · rw [h2 j hyj, map_smul, hw j hyj, if_neg hj, smul_eq_mul, mul_one] at h5
    exact h3 h5
  · rw [mc_loc_one 𝒴 hyj] at h5; exact one_ne_zero h5

private theorem mc_monomial_regular (𝒴 : SncModel E M) {i : 𝒴.ι} {q : 𝒴.Y} (hq : q ∈ 𝒴.regularPart i)
    (a : 𝒴.ι → ℕ) (p : 𝒴.Y) : 𝒴.monomial a q p = 𝒴.localEqn q i p ^ a i := by
  unfold monomial
  refine Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)
  rw [mc_loc_one 𝒴 (hq.2 j hj), one_pow]

private theorem mc_coordZero (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : coordZero (𝒴.base p) = 𝒴.monomial 𝒴.mult y p := by
  rw [(𝒴.fibre_eq y hy p hp).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem mc_mult_pos (𝒴 : SncModel E M) (i : 𝒴.ι) : 0 < 𝒴.mult i := by
  obtain ⟨q, hq, hqi⟩ := mc_exists_regular 𝒴 i
  have hc : 𝒴.Central q := 𝒴.comp_subset i q hqi
  by_contra h
  have h0 : 𝒴.mult i = 0 := by omega
  have h1 := mc_coordZero 𝒴 hc (𝒴.chart_mem q).2
  rw [mc_monomial_regular 𝒴 hq, h0, pow_zero, show 𝒴.base q = ((0 : ℂ) : OnePoint ℂ) from hc] at h1
  exact zero_ne_one h1

private theorem mc_coordInfty_eq (b : OnePoint ℂ) : coordInfty b = (coordZero b)⁻¹ := by
  induction b using OnePoint.rec with
  | infty => simp [coordInfty, coordZero]
  | coe z => rfl

/-- The log discrepancy of a component from the exponents of the Jacobian. -/
private theorem mc_logDisc (𝒴 : SncModel E M) {f : 𝒴.Y → 𝒴.Y → ℂ} {m : 𝒴.ι → ℕ}
    (hJ : ∀ q, 𝒴.Central q → ∀ᶠ p in 𝓝 q, 𝒴.jacobian q p = ‖f q p‖)
    (hm : ∀ y, 𝒴.Central y → ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧
      u y ≠ 0 ∧ ∀ᶠ p in 𝓝 y, f y p = u p * 𝒴.monomial m y p) (i : 𝒴.ι) :
    𝒴.mult i * (𝒴.vertex i).logDisc = 1 - 𝒴.mult i + m i := by
  have hb : (0 : ℝ) < 𝒴.mult i := by exact_mod_cast mc_mult_pos 𝒴 i
  have key : ∀ q ∈ 𝒴.regularPart i, limsup (fun y => ((-Real.log (𝒴.jacobian q y) /
      Real.log ‖coordInfty (𝒴.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬𝒴.Central y}] q) =
        ((m i / 𝒴.mult i : ℝ) : EReal) := by
    intro q hq
    have hqi := hq.1
    have hc : 𝒴.Central q := 𝒴.comp_subset i q hqi
    have : (𝓝[{p | ¬𝒴.Central p}] q).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (𝒴.dense_not_central q)
    obtain ⟨u, hu, hu0, hfac⟩ := hm q hc
    refine Tendsto.limsup_eq ((continuous_coe_real_ereal.tendsto _).comp ?_)
    let L : 𝒴.Y → ℝ := fun p => Real.log ‖𝒴.localEqn q i p‖
    have hL : Tendsto L (𝓝[{p | ¬𝒴.Central p}] q) atBot := by
      have h1 : Tendsto (fun p => ‖𝒴.localEqn q i p‖) (𝓝[{p | ¬𝒴.Central p}] q) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h2 := (mc_loc_holo 𝒴 q i (𝒴.chart_mem q).2).continuousAt.norm.tendsto
          rw [mc_loc_self 𝒴 hqi, norm_zero] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (𝒴.eventually_source q)] with p h3 h4
          exact norm_pos_iff.2 (mc_loc_ne 𝒴 hc i h4 h3)
      exact Real.tendsto_log_nhdsGT_zero.comp h1
    have hlogu : Tendsto (fun p => Real.log ‖u p‖) (𝓝[{p | ¬𝒴.Central p}] q) (𝓝 (Real.log ‖u q‖)) :=
      ((hu.self_of_nhds.continuousAt.norm.log (norm_ne_zero_iff.2 hu0)).tendsto).mono_left
        nhdsWithin_le_nhds
    have h1 : Tendsto (fun p => (Real.log ‖u p‖ / L p + m i) / 𝒴.mult i)
        (𝓝[{p | ¬𝒴.Central p}] q) (𝓝 ((0 + m i) / 𝒴.mult i)) :=
      ((hlogu.div_atBot hL).add_const _).div_const _
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hJ q hc), nhdsWithin_le_nhds hfac,
      nhdsWithin_le_nhds (𝒴.eventually_source q), hL.eventually (eventually_lt_atBot 0),
      nhdsWithin_le_nhds (hu.self_of_nhds.continuousAt.eventually_ne hu0)] with p h2 h3 h4 h5 h6 h7
    have h8 : ‖𝒴.localEqn q i p‖ ≠ 0 := norm_ne_zero_iff.2 (mc_loc_ne 𝒴 hc i h5 h2)
    rw [h3, h4, mc_monomial_regular 𝒴 hq, norm_mul, norm_pow, mc_coordInfty_eq,
      mc_coordZero 𝒴 hc h5, mc_monomial_regular 𝒴 hq, norm_inv, norm_pow, Real.log_inv,
      Real.log_mul (norm_ne_zero_iff.2 h7) (pow_ne_zero _ h8), Real.log_pow, Real.log_pow]
    change (Real.log ‖u p‖ / L p + m i) / 𝒴.mult i =
      -(Real.log ‖u p‖ + m i * L p) / -(𝒴.mult i * L p)
    have h9 : L p ≠ 0 := h6.ne
    rw [neg_div_neg_eq]
    field_simp
  have h1 : (⨆ q ∈ 𝒴.regularPart i, limsup (fun y => ((-Real.log (𝒴.jacobian q y) /
      Real.log ‖coordInfty (𝒴.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬𝒴.Central y}] q)) =
        ((m i / 𝒴.mult i : ℝ) : EReal) := by
    obtain ⟨q, hq, -⟩ := mc_exists_regular 𝒴 i
    rw [biSup_congr key, biSup_const ⟨q, hq⟩]
  have h2 : (𝒴.vertex i).logDisc = (𝒴.mult i : ℝ)⁻¹ - 1 + m i / 𝒴.mult i := by
    unfold DivPoint.logDisc
    change (𝒴.mult i : ℝ)⁻¹ - 1 + EReal.toReal (⨆ q ∈ 𝒴.regularPart i,
      limsup (fun y => ((-Real.log (𝒴.jacobian q y) /
        Real.log ‖coordInfty (𝒴.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬𝒴.Central y}] q)) = _
    rw [h1, EReal.toReal_coe]
  rw [h2]
  field_simp

end Factor

/-! ### The coordinate `1/τ` is holomorphic off the central fibre -/

section Infinity

/-- The linear algebra: the vector `a` spans the kernel of `K`. -/
private theorem mc_exists_functional {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (K : V →L[ℂ] W) (hK : Function.Surjective K) (hd : finrank ℂ V = finrank ℂ W + 1) :
    ∃ κ : V →L[ℂ] ℂ, Function.Injective (K.prod κ) := by
  have h1 : finrank ℂ (LinearMap.ker (K : V →ₗ[ℂ] W)) = 1 := by
    have h2 := (K : V →ₗ[ℂ] W).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hK, finrank_top] at h2
    omega
  obtain ⟨⟨k₀, hk₀⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 h1
  have hk0 : k₀ ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hk0
  refine ⟨g, (injective_iff_map_eq_zero _).2 fun z hz => ?_⟩
  have h3 : K z = 0 := congrArg Prod.fst hz
  have h4 : g z = 0 := congrArg Prod.snd hz
  obtain ⟨c, hc⟩ := hspan ⟨z, h3⟩
  have h5 : c • k₀ = z := congrArg Subtype.val hc
  rw [← h5, map_smul, smul_eq_mul] at h4
  rw [← h5, (mul_eq_zero.1 h4).resolve_right hg, zero_smul]

private theorem mc_equiv_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (A : V →L[ℂ] V) (hA : Function.Injective A) :
    ∃ A' : V ≃L[ℂ] V, (A' : V →L[ℂ] V) = A := by
  let L : V ≃ₗ[ℂ] V := LinearEquiv.ofInjectiveEndo (A : V →ₗ[ℂ] V) hA
  exact ⟨L.toContinuousLinearEquiv, by ext v; rfl⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem mc_lam_point (𝒴 : SncModel E M) (x : M) (l : ℂ) :
    coordInfty (𝒴.base (𝒴.point x l)) = l := by
  by_cases hl : l = 0 <;> simp [𝒴.base_point, hl, coordInfty]

private theorem mc_lam_continuousAt (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ContinuousAt (fun p => coordInfty (𝒴.base p)) y :=
  ContinuousAt.comp (f := 𝒴.base) (continuousAt_coordInfty hy) 𝒴.base_continuous.continuousAt

/-- The coordinate `1/τ` is holomorphic at the fibre over `∞`. -/
private theorem mc_lam_infty (𝒴 : SncModel E M) (x : M) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordInfty (𝒴.base p)) (𝒴.point x 0) := by
  let y := 𝒴.point x 0
  have hyn : ¬𝒴.Central y := 𝒴.not_central_point x 0
  let φ := extChartAt 𝓘(ℂ, E) x
  let Φ := extChartAt 𝓘(ℂ, E × ℂ) y
  let H : E × ℂ → E × ℂ := fun v => Φ (𝒴.point (φ.symm (φ x + v.1)) v.2)
  let T : E × ℂ → E := fun z => φ (𝒴.toM (Φ.symm z))
  have hx0 : φ.symm (φ x) = x := extChartAt_to_inv x
  have hy0 : Φ.symm (Φ y) = y := extChartAt_to_inv y
  -- the point with the coordinates `v`
  let γ : E × ℂ → 𝒴.Y := fun v => 𝒴.point (φ.symm (φ x + v.1)) v.2
  have hγ0 : γ 0 = y := by simp only [γ, Prod.fst_zero, add_zero, hx0, Prod.snd_zero]; rfl
  have hγs : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ γ 0 := by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun v : E × ℂ => φ x + v.1) 0 :=
      (contDiff_const.add contDiff_fst).contDiffAt.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ.symm (φ x + (0 : E × ℂ).1) := by
      rw [Prod.fst_zero, add_zero]
      exact (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
    have h3 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun v : E × ℂ => v.2) 0 :=
      contDiff_snd.contDiffAt.contMDiffAt
    exact 𝒴.point_holomorphic.contMDiffAt.comp (0 : E × ℂ)
      ((ContMDiffAt.comp (0 : E × ℂ) h2 h1).prodMk h3)
  have hγt : Tendsto γ (𝓝 0) (𝓝 y) := by
    have h := hγs.continuousAt.tendsto
    rwa [hγ0] at h
  have hH : ContDiffAt ℂ ∞ H 0 := by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ Φ (γ 0) := by rw [hγ0]; exact contMDiffAt_extChartAt
    exact (h1.comp (0 : E × ℂ) hγs).contDiffAt
  have hH0 : H 0 = Φ y := congrArg Φ hγ0
  have hT : ContDiffAt ℂ ∞ T (Φ y) := by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ Φ.symm (Φ y) :=
      (contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds y)
    have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun p => φ (𝒴.toM p)) (Φ.symm (Φ y)) := by
      rw [hy0]
      refine ContMDiffAt.comp y (g := φ) ?_ 𝒴.toM_holomorphic.contMDiffAt
      rw [show 𝒴.toM y = x from 𝒴.toM_point x 0]
      exact contMDiffAt_extChartAt
    exact (h2.comp (Φ y) h1).contDiffAt
  have hsrc : ∀ᶠ v in 𝓝 (0 : E × ℂ), γ v ∈ Φ.source := hγt.eventually (extChartAt_source_mem_nhds y)
  have htar : ∀ᶠ v in 𝓝 (0 : E × ℂ), φ x + v.1 ∈ φ.target := by
    have h1 : ContinuousAt (fun v : E × ℂ => φ x + v.1) 0 := by fun_prop
    refine h1.eventually_mem ?_
    rw [Prod.fst_zero, add_zero]
    exact extChartAt_target_mem_nhds x
  have hTH : (fun v => T (H v)) =ᶠ[𝓝 0] fun v => φ x + v.1 := by
    filter_upwards [hsrc, htar] with v h1 h2
    change φ (𝒴.toM (Φ.symm (Φ (γ v)))) = _
    rw [Φ.left_inv h1]
    change φ (𝒴.toM (𝒴.point _ _)) = _
    rw [𝒴.toM_point, φ.right_inv h2]
  let A := fderiv ℂ H 0
  let K := fderiv ℂ T (Φ y)
  have hHd : HasFDerivAt H A 0 := (hH.differentiableAt (by simp)).hasFDerivAt
  have hTd : HasFDerivAt T K (H 0) := by
    rw [hH0]; exact (hT.differentiableAt (by simp)).hasFDerivAt
  have hKA : ∀ v, K (A v) = v.1 := fun v => by
    have h1 : HasFDerivAt (fun v => T (H v)) (K.comp A) 0 := hTd.comp 0 hHd
    have h2 : HasFDerivAt (fun v : E × ℂ => φ x + v.1) (ContinuousLinearMap.fst ℂ E ℂ) 0 :=
      (hasFDerivAt_fst).const_add _
    exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq hTH)) v
  have hK : Function.Surjective K := fun v => ⟨A (v, 0), hKA _⟩
  obtain ⟨κ, hκ⟩ := mc_exists_functional K hK (by rw [finrank_prod, finrank_self])
  -- the derivative in the direction of the base does not vanish
  have ha : A (0, 1) ≠ 0 := by
    intro ha
    let Ψ : E × ℂ → E × ℂ := fun z => (T z, κ z)
    have hΨ : ContDiffAt ℂ ∞ Ψ (Φ y) := hT.prodMk κ.contDiff.contDiffAt
    obtain ⟨B, hB⟩ := mc_equiv_of_injective (K.prod κ) hκ
    have hΨd : HasFDerivAt Ψ (B : E × ℂ →L[ℂ] E × ℂ) (Φ y) := by
      rw [hB]; exact ((hT.differentiableAt (by simp)).hasFDerivAt).prodMk κ.hasFDerivAt
    let e := hΨ.toOpenPartialHomeomorph Ψ hΨd (by simp)
    have he : Φ y ∈ e.source := hΨ.mem_toOpenPartialHomeomorph_source hΨd (by simp)
    let h : ℂ → ℂ := fun l => κ (H (0, l))
    have hline : ContDiff ℂ ∞ fun l : ℂ => ((0 : E), l) := contDiff_const.prodMk contDiff_id
    have hHl : ContDiffAt ℂ ∞ (fun l : ℂ => H (0, l)) 0 := ContDiffAt.comp (0 : ℂ) (g := H) hH hline.contDiffAt
    have hha : AnalyticAt ℂ h 0 := by
      have h1 : ContDiffAt ℂ ∞ h 0 := κ.contDiff.contDiffAt.comp (0 : ℂ) hHl
      have h2 : ∀ᶠ l in 𝓝 (0 : ℂ), DifferentiableAt ℂ h l := by
        filter_upwards [(h1.of_le (m := 1) (by simp)).eventually (by simp)] with l hl
        exact hl.differentiableAt (by simp)
      exact Complex.analyticAt_iff_eventually_differentiableAt.2 h2
    have hlt : Tendsto (fun l : ℂ => ((0 : E), l)) (𝓝 0) (𝓝 0) := hline.continuous.tendsto 0
    have hU : {l : ℂ | H (0, l) ∈ e.source ∧ γ (0, l) ∈ Φ.source} ∈ 𝓝 (0 : ℂ) := by
      have h1 : Tendsto H (𝓝 0) (𝓝 (Φ y)) := by rw [← hH0]; exact hH.continuousAt.tendsto
      filter_upwards [(h1.comp hlt).eventually (e.open_source.mem_nhds he), hlt.eventually hsrc] with l h2 h3
      exact ⟨h2, h3⟩
    have hTl : ∀ l : ℂ, γ (0, l) ∈ Φ.source → T (H (0, l)) = φ x := fun l hl => by
      change φ (𝒴.toM (Φ.symm (Φ (γ (0, l))))) = _
      rw [Φ.left_inv hl]
      change φ (𝒴.toM (𝒴.point (φ.symm (φ x + 0)) l)) = _
      rw [𝒴.toM_point, add_zero, hx0]
    refine mc_deriv_ne_zero hha hU (fun l hl l' hl' hll => ?_) ?_
    · have h1 : Ψ (H (0, l)) = Ψ (H (0, l')) := Prod.ext ((hTl l hl.2).trans (hTl l' hl'.2).symm) hll
      have h2 : H (0, l) = H (0, l') := e.injOn hl.1 hl'.1 h1
      have h3 : γ (0, l) = γ (0, l') := Φ.injOn hl.2 hl'.2 h2
      have h4 := congrArg (fun p => coordInfty (𝒴.base p)) h3
      simpa only [γ, mc_lam_point] using h4
    · have h1 : HasDerivAt (fun l : ℂ => ((0 : E), l)) ((0 : E), (1 : ℂ)) 0 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
      have h2 : HasDerivAt (fun l : ℂ => H (0, l)) (A (0, 1)) 0 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) hHd h1
      have h3 := (κ.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h2).deriv
      rw [ha, map_zero] at h3
      exact h3
  have hA : Function.Injective A := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1 = 0 := by rw [← hKA v, hv, map_zero]
    have h2 : v = v.2 • ((0 : E), (1 : ℂ)) := Prod.ext (by simp [h1]) (by simp)
    rw [h2, map_smul] at hv
    rw [h2, (smul_eq_zero.1 hv).resolve_right ha, zero_smul]
  -- the local inverse
  obtain ⟨B, hB⟩ := mc_equiv_of_injective A hA
  have hHd' : HasFDerivAt H (B : E × ℂ →L[ℂ] E × ℂ) 0 := by rw [hB]; exact hHd
  let e := hH.toOpenPartialHomeomorph H hHd' (by simp)
  have he : (0 : E × ℂ) ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hHd' (by simp)
  have hinv : ContDiffAt ℂ ∞ e.symm (H 0) := hH.to_localInverse hHd' (by simp)
  let c : 𝒴.Y → E × ℂ := fun p => (φ (𝒴.toM p) - φ x, coordInfty (𝒴.base p))
  have hc0 : c y = 0 := by
    have h1 : 𝒴.toM y = x := 𝒴.toM_point x 0
    have h2 : coordInfty (𝒴.base y) = 0 := mc_lam_point 𝒴 x 0
    exact Prod.ext (by simp only [c, h1, sub_self]; rfl) h2
  have hcc : Tendsto c (𝓝 y) (𝓝 0) := by
    rw [← hc0]
    refine ContinuousAt.prodMk ?_ (mc_lam_continuousAt 𝒴 hyn)
    refine ContinuousAt.sub ?_ continuousAt_const
    refine ContinuousAt.comp (g := φ) ?_ 𝒴.toM_holomorphic.continuous.continuousAt
    rw [show 𝒴.toM y = x from 𝒴.toM_point x 0]
    exact continuousAt_extChartAt x
  have hfin : (fun p => coordInfty (𝒴.base p)) =ᶠ[𝓝 y] fun p => (e.symm (Φ p)).2 := by
    have h1 : ∀ᶠ p in 𝓝 y, 𝒴.toM p ∈ φ.source := by
      refine 𝒴.toM_holomorphic.continuous.continuousAt.eventually_mem ?_
      rw [show 𝒴.toM y = x from 𝒴.toM_point x 0]
      exact extChartAt_source_mem_nhds x
    filter_upwards [h1, hcc.eventually (e.open_source.mem_nhds he), 𝒴.isOpen_noncentral.mem_nhds hyn]
      with p h2 h3 h4
    have h5 : H (c p) = Φ p := by
      change Φ (𝒴.point (φ.symm (φ x + (φ (𝒴.toM p) - φ x))) (coordInfty (𝒴.base p))) = Φ p
      rw [add_sub_cancel, φ.left_inv h2, 𝒴.point_eq p h4]
    have h6 : e.symm (H (c p)) = c p := e.left_inv h3
    rw [← h5, h6]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hfin
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ Φ y := contMDiffAt_extChartAt
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun z => (e.symm z).2) (Φ y) := by
    rw [← hH0]; exact (contDiff_snd.contDiffAt.comp _ hinv).contMDiffAt
  exact ContMDiffAt.comp y (g := fun z => (e.symm z).2) (f := Φ) h2 h1

private theorem mc_tau_holo (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.base y ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordZero (𝒴.base p)) y :=
  (𝒴.base_holomorphic y hy).contMDiffAt
    ((isClosed_singleton.preimage 𝒴.base_continuous).isOpen_compl.mem_nhds hy)

private theorem mc_tau_ne (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y)
    (hy' : 𝒴.base y ≠ OnePoint.infty) : coordZero (𝒴.base y) ≠ 0 := by
  unfold SncModel.Central at hy
  generalize 𝒴.base y = b at hy hy'
  induction b using OnePoint.rec with
  | infty => exact absurd rfl hy'
  | coe z => exact fun h => hy (congrArg _ h)

/-- The coordinate `1/τ` is holomorphic off the central fibre. -/
private theorem mc_lam_holo (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordInfty (𝒴.base p)) y := by
  by_cases h : 𝒴.base y = OnePoint.infty
  · have h1 : 𝒴.point (𝒴.toM y) 0 = y := by
      have h2 := 𝒴.point_eq y hy
      rwa [h] at h2
    rw [← h1]
    exact mc_lam_infty 𝒴 _
  · have h1 : (fun p => coordInfty (𝒴.base p)) = fun p => (coordZero (𝒴.base p))⁻¹ :=
      funext fun p => mc_coordInfty_eq _
    rw [h1]
    exact ContMDiffAt.comp y (g := fun z : ℂ => z⁻¹) (contDiffAt_inv ℂ (mc_tau_ne 𝒴 hy h)).contMDiffAt
      (mc_tau_holo 𝒴 h)

end Infinity

/-! ### The change of the Jacobian under a change of charts -/

section Transition

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The complex Jacobian of the change from the chart `A` to the chart `A'`. -/
private def mc_t (A A' : OpenPartialHomeomorph N F) (p : N) : ℂ := (fderiv ℂ (A' ∘ A.symm) (A p)).det

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem mc_symm_contMDiffAt {A : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) {p : N} (hp : p ∈ A.source) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ A.symm (A p) :=
  contMDiffAt_symm_of_mem_maximalAtlas hA (A.map_source hp)

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem mc_trans_contDiffAt {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) : ContDiffAt ℂ ∞ (A' ∘ A.symm) (A p) := by
  have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ A' (A.symm (A p)) := by
    rw [A.left_inv hp]; exact contMDiffAt_of_mem_maximalAtlas hA' hp'
  exact (h1.comp (A p) (mc_symm_contMDiffAt hA hp)).contDiffAt

/-- The determinant of the derivative of a holomorphic map, read at the points of the manifold. -/
private theorem mc_det_holo {A : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) {G : F → F} {p : N} (hp : p ∈ A.source)
    (hG : ContDiffAt ℂ ∞ G (A p)) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (fun q => (fderiv ℂ G (A q)).det) p := by
  have h1 : ContDiffAt ℂ ∞ (fderiv ℂ G) (A p) := hG.fderiv_right (by simp)
  have h2 : ContDiffAt ℂ ∞ (fun w => (fderiv ℂ G w).det) (A p) :=
    ContDiffAt.comp (A p) (g := fun L : F →L[ℂ] F => LinearMap.det (L : F →ₗ[ℂ] F))
      (ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := F) (r := ∞)).contDiffAt h1
  exact ContMDiffAt.comp p (g := fun w => (fderiv ℂ G w).det) h2.contMDiffAt
    (contMDiffAt_of_mem_maximalAtlas hA hp)

private theorem mc_t_holo {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (mc_t A A') p :=
  mc_det_holo hA hp (mc_trans_contDiffAt hA hA' hp hp')

omit [FiniteDimensional ℂ F] in
private theorem mc_det_comp (L L' : F →L[ℂ] F) : (L.comp L').det = L.det * L'.det :=
  LinearMap.det_comp _ _

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem mc_t_mul {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) : mc_t A A' p * mc_t A' A p = 1 := by
  have h1 : (A' ∘ A.symm) (A p) = A' p := by simp [A.left_inv hp]
  have h2 : (A ∘ A'.symm) (A' p) = A p := by simp [A'.left_inv hp']
  have d1 := ((mc_trans_contDiffAt hA hA' hp hp').differentiableAt (by simp)).hasFDerivAt
  have d2 := ((mc_trans_contDiffAt hA' hA hp' hp).differentiableAt (by simp)).hasFDerivAt
  rw [← h2] at d1
  have d3 := HasFDerivAt.comp (A' p) d1 d2
  have h3 : (A' ∘ A.symm) ∘ (A ∘ A'.symm) =ᶠ[𝓝 (A' p)] id := by
    have h4 : ∀ᶠ w in 𝓝 (A' p), A'.symm w ∈ A.source :=
      (A'.continuousAt_symm (A'.map_source hp')).eventually_mem
        (by rw [A'.left_inv hp']; exact A.open_source.mem_nhds hp)
    filter_upwards [h4, A'.open_target.mem_nhds (A'.map_source hp')] with w h5 h6
    simp [A.left_inv h5, A'.right_inv h6]
  have d4 := d3.unique ((hasFDerivAt_id (A' p)).congr_of_eventuallyEq h3)
  have h5 := congrArg ContinuousLinearMap.det d4
  rw [mc_det_comp, h2] at h5
  refine h5.trans ?_
  exact LinearMap.det_id

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem mc_t_ne {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) : mc_t A A' p ≠ 0 := fun h => by
  have h1 := mc_t_mul hA hA' hp hp'
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

end Transition

section Jacobian

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The map `(toM, σ)` in the charts `A` and `B`. -/
private def mc_W (𝒴 : SncModel E M) (A : OpenPartialHomeomorph 𝒴.Y (E × ℂ)) (B : OpenPartialHomeomorph M E)
    (σ : 𝒴.Y → ℂ) (w : E × ℂ) : E × ℂ := (B (𝒴.toM (A.symm w)), σ (A.symm w))

/-- The complex Jacobian of the map `(toM, σ)` in the charts `A` and `B`. -/
private def mc_J (𝒴 : SncModel E M) (A : OpenPartialHomeomorph 𝒴.Y (E × ℂ)) (B : OpenPartialHomeomorph M E)
    (σ : 𝒴.Y → ℂ) (p : 𝒴.Y) : ℂ := (fderiv ℂ (mc_W 𝒴 A B σ) (A p)).det

private theorem mc_det_prodMap (L : E →L[ℂ] E) (L' : ℂ →L[ℂ] ℂ) :
    (L.prodMap L').det = L.det * L'.det :=
  LinearMap.det_prodMap (L : E →ₗ[ℂ] E) (L' : ℂ →ₗ[ℂ] ℂ)

variable (𝒴 : SncModel E M) {A A' : OpenPartialHomeomorph 𝒴.Y (E × ℂ)} {B B' : OpenPartialHomeomorph M E}
  {σ : 𝒴.Y → ℂ} {p : 𝒴.Y}

private theorem mc_W_contDiffAt (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hσ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ p) : ContDiffAt ℂ ∞ (mc_W 𝒴 A B σ) (A p) := by
  have h0 := mc_symm_contMDiffAt hA hp
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun q => B (𝒴.toM q)) (A.symm (A p)) := by
    rw [A.left_inv hp]
    exact ContMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hB hpB) 𝒴.toM_holomorphic.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ (A.symm (A p)) := by rwa [A.left_inv hp]
  exact (h1.comp (A p) h0).contDiffAt.prodMk (h2.comp (A p) h0).contDiffAt

private theorem mc_J_holo (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hσ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ p) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (mc_J 𝒴 A B σ) p :=
  mc_det_holo hA hp (mc_W_contDiffAt 𝒴 hA hB hp hpB hσ)

/-- The change of the Jacobian under a change of the charts. -/
private theorem mc_J_change (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hB' : B' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hp : p ∈ A.source) (hp' : p ∈ A'.source) (hpB : 𝒴.toM p ∈ B.source) (hpB' : 𝒴.toM p ∈ B'.source)
    (hσ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ p) :
    mc_J 𝒴 A' B' σ p = mc_t B B' (𝒴.toM p) * mc_J 𝒴 A B σ p * mc_t A' A p := by
  have h1 : (A ∘ A'.symm) (A' p) = A p := by simp [A'.left_inv hp']
  have h2 : mc_W 𝒴 A B σ (A p) = (B (𝒴.toM p), σ p) := by simp [mc_W, A.left_inv hp]
  have d1 := ((mc_trans_contDiffAt hA' hA hp' hp).differentiableAt (by simp)).hasFDerivAt
  have d2 := ((mc_W_contDiffAt 𝒴 hA hB hp hpB hσ).differentiableAt (by simp)).hasFDerivAt
  have d3 := ((mc_trans_contDiffAt hB hB' hpB hpB').differentiableAt (by simp)).hasFDerivAt
  have d4 : HasFDerivAt (Prod.map (B' ∘ B.symm) (id : ℂ → ℂ))
      ((fderiv ℂ (B' ∘ B.symm) (B (𝒴.toM p))).prodMap (ContinuousLinearMap.id ℂ ℂ))
        (mc_W 𝒴 A B σ (A p)) := by
    rw [h2]; exact HasFDerivAt.prodMap (B (𝒴.toM p), σ p) d3 (hasFDerivAt_id (σ p))
  have d5 := d4.comp (A p) d2
  rw [← h1] at d5
  have d6 := HasFDerivAt.comp (A' p) d5 d1
  have h3 : mc_W 𝒴 A' B' σ =ᶠ[𝓝 (A' p)]
      (Prod.map (B' ∘ B.symm) (id : ℂ → ℂ) ∘ mc_W 𝒴 A B σ) ∘ (A ∘ A'.symm) := by
    have h4 : ContinuousAt A'.symm (A' p) := A'.continuousAt_symm (A'.map_source hp')
    have h5 : ∀ᶠ w in 𝓝 (A' p), A'.symm w ∈ A.source :=
      h4.eventually_mem (by rw [A'.left_inv hp']; exact A.open_source.mem_nhds hp)
    have h6 : ∀ᶠ w in 𝓝 (A' p), 𝒴.toM (A'.symm w) ∈ B.source := by
      refine (ContinuousAt.comp (g := 𝒴.toM) 𝒴.toM_holomorphic.continuous.continuousAt h4).eventually_mem ?_
      change B.source ∈ 𝓝 (𝒴.toM (A'.symm (A' p)))
      rw [A'.left_inv hp']; exact B.open_source.mem_nhds hpB
    filter_upwards [h5, h6] with w h7 h8
    simp [mc_W, A.left_inv h7, B.left_inv h8]
  have d7 := (d6.congr_of_eventuallyEq h3).fderiv
  unfold mc_J
  rw [d7, mc_det_comp, mc_det_comp, mc_det_prodMap, h1]
  have h4 : (ContinuousLinearMap.id ℂ ℂ).det = 1 := LinearMap.det_id
  rw [h4, mul_one]
  rfl

/-- The Jacobians for the two coordinates of the projective line. -/
private theorem mc_J_lam (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hc : ¬𝒴.Central p) (hi : 𝒴.base p ≠ OnePoint.infty) :
    mc_J 𝒴 A B (fun q => coordInfty (𝒴.base q)) p =
      -(coordZero (𝒴.base p) ^ 2)⁻¹ * mc_J 𝒴 A B (fun q => coordZero (𝒴.base q)) p := by
  have h2 : mc_W 𝒴 A B (fun q => coordZero (𝒴.base q)) (A p) = (B (𝒴.toM p), coordZero (𝒴.base p)) := by
    simp [mc_W, A.left_inv hp]
  have d2 := ((mc_W_contDiffAt 𝒴 hA hB hp hpB (mc_tau_holo 𝒴 hi)).differentiableAt (by simp)).hasFDerivAt
  have d4 : HasFDerivAt (Prod.map (id : E → E) (fun z : ℂ => z⁻¹))
      ((ContinuousLinearMap.id ℂ E).prodMap
        ((1 : ℂ →L[ℂ] ℂ).smulRight (-(coordZero (𝒴.base p) ^ 2)⁻¹)))
        (mc_W 𝒴 A B (fun q => coordZero (𝒴.base q)) (A p)) := by
    rw [h2]
    exact HasFDerivAt.prodMap (B (𝒴.toM p), coordZero (𝒴.base p)) (hasFDerivAt_id _)
      (hasDerivAt_inv (mc_tau_ne 𝒴 hc hi)).hasFDerivAt
  have d5 := d4.comp (A p) d2
  have h3 : mc_W 𝒴 A B (fun q => coordInfty (𝒴.base q)) =
      Prod.map (id : E → E) (fun z : ℂ => z⁻¹) ∘ mc_W 𝒴 A B (fun q => coordZero (𝒴.base q)) := by
    funext w; simp [mc_W, mc_coordInfty_eq]
  unfold mc_J
  rw [h3, d5.fderiv, mc_det_comp, mc_det_prodMap]
  have h4 : (ContinuousLinearMap.id ℂ E).det = 1 := LinearMap.det_id
  have h5 : ((1 : ℂ →L[ℂ] ℂ).smulRight (-(coordZero (𝒴.base p) ^ 2)⁻¹)).det =
      -(coordZero (𝒴.base p) ^ 2)⁻¹ := by
    change LinearMap.det _ = _
    rw [LinearMap.det_ring]; simp
  rw [h4, h5, one_mul]

/-- The map `(toM, 1/τ)` is a local isomorphism off the central fibre. -/
private theorem mc_J_ne (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hc : ¬𝒴.Central p) : mc_J 𝒴 A B (fun q => coordInfty (𝒴.base q)) p ≠ 0 := by
  let c : E × ℂ := (B (𝒴.toM p), coordInfty (𝒴.base p))
  let γ : E × ℂ → 𝒴.Y := fun v => 𝒴.point (B.symm v.1) v.2
  have hγc : γ c = p := by
    change 𝒴.point (B.symm (B (𝒴.toM p))) (coordInfty (𝒴.base p)) = p
    rw [B.left_inv hpB, 𝒴.point_eq p hc]
  have hγ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ γ c := by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun v : E × ℂ => B.symm v.1) c :=
      ContMDiffAt.comp c (g := B.symm) (mc_symm_contMDiffAt hB hpB) contDiff_fst.contDiffAt.contMDiffAt
    exact ContMDiffAt.comp c 𝒴.point_holomorphic.contMDiffAt
      (h1.prodMk contDiff_snd.contDiffAt.contMDiffAt)
  have hG : ContDiffAt ℂ ∞ (A ∘ γ) c := by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ A (γ c) := by
      rw [hγc]; exact contMDiffAt_of_mem_maximalAtlas hA hp
    exact (h1.comp c hγ).contDiffAt
  have hGc : (A ∘ γ) c = A p := congrArg A hγc
  have d1 := (hG.differentiableAt (by simp)).hasFDerivAt
  have d2 := ((mc_W_contDiffAt 𝒴 hA hB hp hpB (mc_lam_holo 𝒴 hc)).differentiableAt (by simp)).hasFDerivAt
  rw [← hGc] at d2
  have d3 := HasFDerivAt.comp c d2 d1
  have h3 : mc_W 𝒴 A B (fun q => coordInfty (𝒴.base q)) ∘ (A ∘ γ) =ᶠ[𝓝 c] id := by
    have h4 : ∀ᶠ v in 𝓝 c, γ v ∈ A.source :=
      hγ.continuousAt.eventually_mem (by rw [hγc]; exact A.open_source.mem_nhds hp)
    have h5 : ∀ᶠ v in 𝓝 c, v.1 ∈ B.target :=
      continuousAt_fst.eventually_mem (B.open_target.mem_nhds (B.map_source hpB))
    filter_upwards [h4, h5] with v h6 h7
    change (B (𝒴.toM (A.symm (A (γ v)))), coordInfty (𝒴.base (A.symm (A (γ v))))) = v
    rw [A.left_inv h6]
    change (B (𝒴.toM (𝒴.point _ _)), coordInfty (𝒴.base (𝒴.point _ _))) = v
    rw [𝒴.toM_point, mc_lam_point, B.right_inv h7]
  have d4 := d3.unique ((hasFDerivAt_id c).congr_of_eventuallyEq h3)
  have h5 := congrArg ContinuousLinearMap.det d4
  rw [mc_det_comp, hGc] at h5
  have h6 : (ContinuousLinearMap.id ℂ (E × ℂ)).det = 1 := LinearMap.det_id
  rw [h6] at h5
  exact left_ne_zero_of_mul_eq_one h5

private theorem mc_jacobian_eq (q p : 𝒴.Y) : 𝒴.jacobian q p =
    ‖mc_J 𝒴 (𝒴.chart q) (chartAt E (𝒴.toM q)) (fun y => coordZero (𝒴.base y)) p‖ := rfl

end Jacobian

section Class

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SncModel

private theorem mc_eventually_base (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) :
    ∀ᶠ p in 𝓝 y, 𝒴.base p ≠ OnePoint.infty := by
  filter_upwards [𝒴.eventually_source y] with p hp using (𝒴.fibre_eq y hy p hp).1

private theorem mc_eventually_toM (𝒴 : SncModel E M) (y : 𝒴.Y) :
    ∀ᶠ p in 𝓝 y, 𝒴.toM p ∈ (chartAt E (𝒴.toM y)).source :=
  𝒴.toM_holomorphic.continuous.continuousAt.eventually_mem
    ((chartAt E (𝒴.toM y)).open_source.mem_nhds (mem_chart_source E _))

/-- The exponents of the Jacobian and the log discrepancies. -/
private theorem mc_exists_orders (𝒴 : SncModel E M) : ∃ m : 𝒴.ι → ℕ,
    (∀ y, 𝒴.Central y → ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
      ∀ᶠ p in 𝓝 y, mc_J 𝒴 (𝒴.chart y) (chartAt E (𝒴.toM y)) (fun q => coordZero (𝒴.base q)) p =
        u p * 𝒴.monomial m y p) ∧
    ∀ i, 𝒴.mult i * (𝒴.vertex i).logDisc = 1 - 𝒴.mult i + m i := by
  let f : 𝒴.Y → 𝒴.Y → ℂ := fun q p =>
    mc_J 𝒴 (𝒴.chart q) (chartAt E (𝒴.toM q)) (fun y => coordZero (𝒴.base y)) p
  have hatM : ∀ x : M, chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  obtain ⟨m, hm⟩ := mc_exists_exponents 𝒴 (f := f) (fun y hy => by
      filter_upwards [𝒴.eventually_source y, mc_eventually_toM 𝒴 y, mc_eventually_base 𝒴 hy]
        with p h1 h2 h3
      exact mc_J_holo 𝒴 (𝒴.chart_mem y).1 (hatM _) h1 h2 (mc_tau_holo 𝒴 h3)) (fun y hy => by
      filter_upwards [𝒴.eventually_source y, mc_eventually_toM 𝒴 y, mc_eventually_base 𝒴 hy]
        with p h1 h2 h3 h4 h5
      have h6 := mc_J_ne 𝒴 (𝒴.chart_mem y).1 (hatM (𝒴.toM y)) h1 h2 h4
      rw [mc_J_lam 𝒴 (𝒴.chart_mem y).1 (hatM _) h1 h2 h4 h3] at h6
      exact h6 (mul_eq_zero_of_right _ h5)) fun y hy => by
      filter_upwards [𝒴.eventually_source y, mc_eventually_toM 𝒴 y] with q h1 h2 hq
      refine ⟨fun p => mc_t (chartAt E (𝒴.toM y)) (chartAt E (𝒴.toM q)) (𝒴.toM p) *
        mc_t (𝒴.chart q) (𝒴.chart y) p, ?_, ?_, ?_⟩
      · refine ContinuousAt.mul ?_ (mc_t_holo (𝒴.chart_mem q).1 (𝒴.chart_mem y).1 (𝒴.chart_mem q).2
          h1).continuousAt
        exact ContinuousAt.comp (g := mc_t (chartAt E (𝒴.toM y)) (chartAt E (𝒴.toM q)))
          (mc_t_holo (hatM _) (hatM _) h2 (mem_chart_source E _)).continuousAt
            𝒴.toM_holomorphic.continuous.continuousAt
      · exact mul_ne_zero (mc_t_ne (hatM _) (hatM _) h2 (mem_chart_source E _))
          (mc_t_ne (𝒴.chart_mem q).1 (𝒴.chart_mem y).1 (𝒴.chart_mem q).2 h1)
      · filter_upwards [𝒴.eventually_source q, mc_eventually_toM 𝒴 q, mc_eventually_base 𝒴 hq,
          (𝒴.chart y).open_source.mem_nhds h1, 𝒴.toM_holomorphic.continuous.continuousAt.eventually_mem
            ((chartAt E (𝒴.toM y)).open_source.mem_nhds h2)] with p h3 h4 h5 h6 h7
        have h8 := mc_J_change 𝒴 (𝒴.chart_mem y).1 (𝒴.chart_mem q).1 (hatM (𝒴.toM y)) (hatM (𝒴.toM q))
          h6 h3 h7 h4 (mc_tau_holo 𝒴 h5)
        change mc_J 𝒴 _ _ _ p = _ * _ * mc_J 𝒴 _ _ _ p
        rw [h8]; ring
  exact ⟨m, hm, mc_logDisc 𝒴 (f := f) (fun q _ => Eventually.of_forall fun p => rfl) hm⟩

end Class

end WeightedYTD
