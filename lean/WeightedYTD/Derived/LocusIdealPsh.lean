/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonKahler
public import WeightedYTD.Proofs.FujitaIdeal
import all WeightedYTD.Proofs.FujitaIdeal
import all WeightedYTD.Derived.GeoStrip
import Mathlib.Analysis.Complex.Harmonic.Analytic
import WeightedYTD.Library.TauCeti.Analysis.Complex.JensenFormula
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Operations on `θ`-plurisubharmonic functions

Positive multiples, constants, and the sum with a semipositive form. A sum `∑ e_i log |f_i|` with `e_i ≥ 0`
satisfies the submean inequality on discs.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

namespace LocusPsh

/-! ### The submean inequality for smooth functions with nonnegative Laplacian -/

private theorem deriv_deriv_line {k : ℂ → ℝ} {z : ℂ} (hk : ContDiffAt ℝ 2 k z) (v : ℂ) (α β γ : ℝ) :
    deriv (deriv fun s : ℝ => k (z + s • v) + (α + β * s + γ * s ^ 2)) 0 =
      fderiv ℝ (fderiv ℝ k) z v v + 2 * γ := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have hc : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
    have h := (hl 0).continuousAt.tendsto
    simpa using h
  have hq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => α + β * s + γ * s ^ 2) (β + 2 * γ * s) s := fun s => by
    have h4 := (((hasDerivAt_id s).const_mul β).const_add α).add
      (((hasDerivAt_id s).pow 2).const_mul γ)
    refine h4.congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have h1 : (deriv fun s : ℝ => k (z + s • v) + (α + β * s + γ * s ^ 2)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ k (z + s • v) v + (β + 2 * γ * s) := by
    filter_upwards [hc.eventually (hk.eventually (by simp))] with s hs
    exact (((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)).add (hq s)).deriv
  have hd : DifferentiableAt ℝ (fderiv ℝ k) (z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h5 := (hd.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)
  have h6 : HasDerivAt (fun s : ℝ => β + 2 * γ * s) (2 * γ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * γ)).const_add β
  rw [h1.deriv_eq]
  have h7 := (h5.fun_add h6).deriv
  simpa using h7

private theorem laplacian_eq (k : ℂ → ℝ) (z : ℂ) : Laplacian.laplacian k z =
    fderiv ℝ (fderiv ℝ k) z 1 1 + fderiv ℝ (fderiv ℝ k) z Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

/-- The maximum principle on the unit disc. -/
private theorem le_zero_of_disc {k : ℂ → ℝ}
    (hk : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 k z)
    (hl : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ Laplacian.laplacian k z)
    (hs : ∀ z ∈ Metric.sphere (0 : ℂ) 1, k z ≤ 0) : k 0 ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  let ε : ℝ := k 0 / 2
  have hε : 0 < ε := half_pos hpos
  let K : ℂ → ℝ := fun w => k w + ε * (w.re ^ 2 + w.im ^ 2 - 1)
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hKc : ContinuousOn K (Metric.closedBall (0 : ℂ) 1) := by
    refine ContinuousOn.add (fun z hz => (hk z hz).continuousAt.continuousWithinAt) ?_
    fun_prop
  obtain ⟨m, hmS, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hKc
  have hK0 : 0 < K 0 := by
    change 0 < k 0 + ε * ((0 : ℂ).re ^ 2 + (0 : ℂ).im ^ 2 - 1)
    simp only [Complex.zero_re, Complex.zero_im, ε]
    linarith
  have hKm : 0 < K m := hK0.trans_le (hm (by simp))
  have hmb : m ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hmS) fun h1 => ?_
    have h2 := hs m (mem_sphere_zero_iff_norm.2 h1)
    have h3 := hsq m
    rw [h1] at h3
    have h4 : K m = k m := by
      change k m + ε * (m.re ^ 2 + m.im ^ 2 - 1) = k m
      rw [← h3]; ring
    linarith
  have hloc : IsLocalMax K m :=
    hm.isLocalMax (mem_of_superset (Metric.isOpen_ball.mem_nhds hmb) Metric.ball_subset_closedBall)
  have hline : ∀ v : ℂ, IsLocalMax (fun s : ℝ => K (m + s • v)) 0 ∧
      ContinuousAt (fun s : ℝ => K (m + s • v)) 0 := fun v => by
    have hc : ContinuousAt (fun s : ℝ => m + s • v) 0 := by fun_prop
    have hc' : Tendsto (fun s : ℝ => m + s • v) (𝓝 0) (𝓝 m) := by
      simpa [ContinuousAt] using hc
    refine ⟨?_, ?_⟩
    · filter_upwards [hc'.eventually hloc] with s hs
      simpa using hs
    · refine ContinuousAt.comp (g := K) (f := fun s : ℝ => m + s • v) ?_ hc
      rw [zero_smul, add_zero]
      exact hKc.continuousAt
        (mem_of_superset (Metric.isOpen_ball.mem_nhds hmb) Metric.ball_subset_closedBall)
  have hx := GeoStrip.deriv_deriv_nonpos (hline 1).2 (hline 1).1
  have hy := GeoStrip.deriv_deriv_nonpos (hline Complex.I).2 (hline Complex.I).1
  have hx' : (fun s : ℝ => K (m + s • (1 : ℂ))) = fun s : ℝ => k (m + s • (1 : ℂ)) +
      (ε * (m.re ^ 2 + m.im ^ 2 - 1) + (2 * ε * m.re) * s + ε * s ^ 2) := by
    funext s
    simp only [K, Complex.add_re, Complex.add_im, Complex.real_smul, mul_one, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    ring
  have hy' : (fun s : ℝ => K (m + s • Complex.I)) = fun s : ℝ => k (m + s • Complex.I) +
      (ε * (m.re ^ 2 + m.im ^ 2 - 1) + (2 * ε * m.im) * s + ε * s ^ 2) := by
    funext s
    simp only [K, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hx', deriv_deriv_line (hk m hmS)] at hx
  rw [hy', deriv_deriv_line (hk m hmS)] at hy
  have h2 := hl m hmb
  rw [laplacian_eq] at h2
  linarith

private theorem exp_mem (t : ℝ) : Complex.exp (Complex.I * t) ∈ Metric.closedBall (0 : ℂ) 1 := by
  simp [Complex.norm_exp]

/-- A function with nonnegative Laplacian near the closed unit disc is at most its mean. -/
private theorem submean_smooth {h : ℂ → ℝ}
    (hh : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 h z)
    (hl : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ Laplacian.laplacian h z) :
    h 0 ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, h (Complex.exp (Complex.I * t)) := by
  have hc : Continuous fun t : ℝ => h (Complex.exp (Complex.I * t)) :=
    ContinuousOn.comp_continuous (s := Metric.closedBall (0 : ℂ) 1)
      (fun z hz => (hh z hz).continuousAt.continuousWithinAt) (by fun_prop) exp_mem
  have hper : ∀ t : ℝ, h (Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ))) =
      h (Complex.exp (Complex.I * t)) := fun t => by
    have h1 : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * t) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩
    rw [h1]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_re_bound (f := fun t : ℝ => h (Complex.exp (Complex.I * t))) hc
    hper (fun t => le_rfl) hε
  have hQa : ∀ z, AnalyticAt ℂ Q z := fun z => hQ.analyticAt z
  have hQh : ∀ z, InnerProductSpace.HarmonicAt (fun z => (Q z).re) z := fun z =>
    (hQa z).harmonicAt_re
  have h1 := le_zero_of_disc (k := h - fun z => (Q z).re) (fun z hz => (hh z hz).sub (hQh z).1)
    (fun z hz => by
      rw [ContDiffAt.laplacian_sub (hh z (Metric.ball_subset_closedBall hz)) (hQh z).1,
        (hQh z).2.self_of_nhds]
      simpa using hl z hz)
    (fun z hz => by
      have h3 : z = Complex.exp (Complex.I * Complex.arg z) := by
        have h2 := Complex.norm_mul_exp_arg_mul_I z
        rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul, mul_comm] at h2
        exact h2.symm
      have h4 := hQ1 (Complex.arg z)
      rw [← h3] at h4
      exact sub_nonpos.2 h4)
  have h2 : h 0 - (Q 0).re ≤ 0 := h1
  linarith

/-! ### Forms with a semipositive potential -/

section Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {W : Type*}
  [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W]

private theorem ddc_eval' (u : SmoothFun F W) (y : W) (a b : F) :
    (ddc u).eval₂ y a b = (Real.pi)⁻¹ * (realIDelDelBar F u).eval₂ y a b :=
  SmoothForm.eval₂_smul _ _ y a b

/-- The Hessian in a chart of a function with `dd^c G ≥ 0`. -/
private theorem hessian_nonneg (G : SmoothFun F W) (x₀ : W) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target)
    (h : ∀ v : F, 0 ≤ (ddc G).eval₂ ((extChartAt 𝓘(ℝ, F) x₀).symm z) v (Complex.I • v : F)) (v : F) :
    0 ≤ fderiv ℝ (fderiv ℝ (G ∘ (extChartAt 𝓘(ℝ, F) x₀).symm)) z v v +
      fderiv ℝ (fderiv ℝ (G ∘ (extChartAt 𝓘(ℝ, F) x₀).symm)) z (Complex.I • v) (Complex.I • v) := by
  have h1 := GeoStrip.realIDelDelBar_inChartAt G x₀ hz v (Complex.I • v)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h1
  let L : F → F := fun v => mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm
    (Set.range 𝓘(ℝ, F)) z v
  have h2 : L (Complex.I • v) = Complex.I • L v :=
    mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz Complex.I v
  have h3 := h (L v)
  rw [ddc_eval', ← h2] at h3
  have h4 : 0 ≤ (realIDelDelBar F G).eval₂ ((extChartAt 𝓘(ℝ, F) x₀).symm z) (L v)
      (L (Complex.I • v)) := by
    by_contra hneg
    exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg (inv_pos.2 Real.pi_pos) (not_le.1 hneg)))
  have h5 : RoughForm.inChartAt (realIDelDelBar F G).val x₀ z ![v, Complex.I • v] =
      (realIDelDelBar F G).eval₂ ((extChartAt 𝓘(ℝ, F) x₀).symm z) (L v) (L (Complex.I • v)) := by
    rw [RoughForm.inChartAt_apply]
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_apply (realIDelDelBar F G)
      ((extChartAt 𝓘(ℝ, F) x₀).symm z) (L v) (L (Complex.I • v))).symm
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← h5, h1] at h4
  have h6 : 0 ≤ (2 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ (G ∘ (extChartAt 𝓘(ℝ, F) x₀).symm)) z
      (Complex.I • v) (Complex.I • v) -
        -fderiv ℝ (fderiv ℝ (G ∘ (extChartAt 𝓘(ℝ, F) x₀).symm)) z v v) := h4
  linarith

/-- A smooth function with `dd^c G ≥ 0` near a point satisfies the submean inequality there. -/
private theorem submean_chart (G : SmoothFun F W) (p : W)
    (h : ∀ᶠ q in 𝓝 p, ∀ v : F, 0 ≤ (ddc G).eval₂ q v (Complex.I • v : F)) :
    ∃ r > 0, ∀ w ∈ Metric.ball (chartAt F p p) r, ∀ c : F, ‖c‖ < r →
      Continuous (fun t : ℝ => G ((chartAt F p).symm (w + Complex.exp (Complex.I * t) • c))) ∧
      G ((chartAt F p).symm w) ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        G ((chartAt F p).symm (w + Complex.exp (Complex.I * t) • c)) := by
  let e := extChartAt 𝓘(ℝ, F) p
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  have h1 : ∀ᶠ z in 𝓝 (chartAt F p p), z ∈ e.target ∧
      ∀ v : F, 0 ≤ (ddc G).eval₂ (e.symm z) v (Complex.I • v : F) := by
    have h2 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, F)) p).tendsto
      rwa [extChartAt_to_inv] at h3
    have h4 : ∀ᶠ z in 𝓝 (chartAt F p p), z ∈ e.target := hopen.mem_nhds (mem_extChartAt_target p)
    exact h4.and (h2.eventually h)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨r / 2, half_pos hr, fun w hw c hc => ?_⟩
  have hmem : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, w + ζ • c ∈ Metric.ball (chartAt F p p) r :=
    fun ζ hζ => by
      rw [mem_ball_iff_norm] at hw ⊢
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans_lt ?_
      rw [mem_closedBall_zero_iff] at hζ
      have h1 : ‖ζ • c‖ ≤ ‖c‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) hζ
      linarith
  let g : F → ℝ := G ∘ e.symm
  let A : ℂ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℂ).smulRight c
  have hA : ∀ s : ℂ, HasFDerivAt (fun s : ℂ => w + s • c) A s := fun s =>
    ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const c).const_add w
  have hAv : ∀ s : ℂ, A s = s • c := fun s => rfl
  have hg : ∀ z ∈ e.target, ContDiffAt ℝ ∞ g z := fun z hz => GeoStrip.contDiffAt_inChart G p hz
  have hsm : ∀ s : ℂ, w + s • c ∈ e.target → ContDiffAt ℝ 2 (fun s : ℂ => g (w + s • c)) s :=
    fun s hs => ContDiffAt.comp s (g := g) (f := fun s : ℂ => w + s • c)
      ((hg _ hs).of_le (by simp)) (by fun_prop)
  have hopen' : IsOpen {s : ℂ | w + s • c ∈ e.target} := hopen.preimage (by fun_prop)
  have hlap : ∀ s : ℂ, w + s • c ∈ e.target → Laplacian.laplacian (fun s : ℂ => g (w + s • c)) s =
      fderiv ℝ (fderiv ℝ g) (w + s • c) c c +
        fderiv ℝ (fderiv ℝ g) (w + s • c) (Complex.I • c) (Complex.I • c) := fun s hs => by
    have hd1 : fderiv ℝ (fun s : ℂ => g (w + s • c)) =ᶠ[𝓝 s]
        fun s => (fderiv ℝ g (w + s • c)).comp A := by
      filter_upwards [hopen'.mem_nhds hs] with y hy
      exact (((hg _ hy).differentiableAt (by simp)).hasFDerivAt.comp y (hA y)).fderiv
    have hd : DifferentiableAt ℝ (fderiv ℝ g) (w + s • c) :=
      ((hg _ hs).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hd2 : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ (fun s : ℂ => g (w + s • c))) s a b =
        fderiv ℝ (fderiv ℝ g) (w + s • c) (a • c) (b • c) := fun a b => by
      have h1 : HasFDerivAt (fun s : ℂ => fderiv ℝ g (w + s • c))
          ((fderiv ℝ (fderiv ℝ g) (w + s • c)).comp A) s := hd.hasFDerivAt.comp s (hA s)
      rw [hd1.fderiv_eq, (h1.clm_comp (hasFDerivAt_const A s)).fderiv]
      simp [hAv]
    rw [laplacian_eq, hd2, hd2, one_smul]
  have hcont : Continuous fun t : ℝ => g (w + Complex.exp (Complex.I * t) • c) :=
    ContinuousOn.comp_continuous (f := fun t : ℝ => Complex.exp (Complex.I * t))
      (g := fun s : ℂ => g (w + s • c)) (s := Metric.closedBall (0 : ℂ) 1)
      (fun z hz => (hsm z (hball _ (hmem z hz)).1).continuousAt.continuousWithinAt)
      (by fun_prop) exp_mem
  refine ⟨hcont, ?_⟩
  have h2 := submean_smooth (h := fun s : ℂ => g (w + s • c))
    (fun z hz => hsm z (hball _ (hmem z hz)).1) (fun z hz => by
      have h3 := hball _ (hmem z (Metric.ball_subset_closedBall hz))
      rw [hlap z h3.1]
      exact hessian_nonneg G p h3.1 h3.2 c)
  simp only [zero_smul, add_zero] at h2
  exact h2

/-! ### Operations -/

private theorem coe_add_le_iff (a b y : ℝ) (x : EReal) :
    ((a + b : ℝ) : EReal) + x ≤ (y : EReal) ↔ (a : EReal) + x ≤ ((y - b : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | top =>
    rw [EReal.coe_add_top, EReal.coe_add_top]
    exact ⟨fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top _),
      fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top _)⟩
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private theorem coe_add_coe_add_le_iff (a b y : ℝ) (x : EReal) :
    (a : EReal) + ((b : EReal) + x) ≤ (y : EReal) ↔ (a : EReal) + x ≤ ((y - b : ℝ) : EReal) := by
  rw [← coe_add_le_iff, ← add_assoc, EReal.coe_add]

private theorem mean_sub {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, (φ t - ψ t) =
      (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi, φ t) -
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, ψ t := by
  rw [intervalIntegral.integral_sub (hφ.intervalIntegrable _ _) (hψ.intervalIntegrable _ _), mul_sub]

private theorem mean_const (b : ℝ) : (2 * Real.pi)⁻¹ * ∫ _ in (0 : ℝ)..2 * Real.pi, b = b := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- A `θ`-plurisubharmonic function is `(θ + ρ)`-plurisubharmonic if `ρ ≥ 0` has local potentials. -/
theorem isThetaPsh_add_form {θ ρ : SmoothTwoForm 𝓘(ℝ, F) W} {u : W → EReal} (hu : IsThetaPsh θ u)
    (hρ : ∀ p, ∃ G : SmoothFun F W, ∀ᶠ q in 𝓝 p, ∀ a b : F, ρ.eval₂ q a b = (ddc G).eval₂ q a b)
    (hpos : ∀ q (v : F), 0 ≤ ρ.eval₂ q v (Complex.I • v : F)) : IsThetaPsh (θ + ρ) u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨h1, h2, h3, fun p => ?_⟩
  obtain ⟨G₁, r₁, hr₁, hG₁, hsub⟩ := h4 p
  obtain ⟨G₂, hG₂⟩ := hρ p
  obtain ⟨r₂, hr₂, hsub₂⟩ := submean_chart G₂ p (by
    filter_upwards [hG₂] with q hq v
    rw [← hq]
    exact hpos q v)
  refine ⟨G₁ + G₂, min r₁ r₂, lt_min hr₁ hr₂, ?_, fun w hw c hc φ hφ hle => ?_⟩
  · filter_upwards [hG₁, hG₂] with q hq₁ hq₂ a b
    rw [ddc_add]
    exact (SmoothBundleForm.eval₂_add θ ρ q a b).trans ((congrArg₂ (· + ·) (hq₁ a b) (hq₂ a b)).trans
      (SmoothBundleForm.eval₂_add (ddc G₁) (ddc G₂) q a b).symm)
  · obtain ⟨hc₂, hm₂⟩ := hsub₂ w (Metric.ball_subset_ball (min_le_right _ _) hw) c
      (hc.trans_le (min_le_right _ _))
    have h5 := hsub w (Metric.ball_subset_ball (min_le_left _ _) hw) c (hc.trans_le (min_le_left _ _))
      (fun t => φ t - G₂ ((chartAt F p).symm (w + Complex.exp (Complex.I * t) • c))) (hφ.sub hc₂)
      fun t => (coe_add_le_iff _ _ _ _).1 (hle t)
    refine (coe_add_le_iff _ _ _ _).2 (h5.trans (EReal.coe_le_coe_iff.2 ?_))
    rw [mean_sub hφ hc₂]
    linarith

/-- The sum of a `θ`-plurisubharmonic function and a constant. -/
theorem isThetaPsh_const_add {θ : SmoothTwoForm 𝓘(ℝ, F) W} {u : W → EReal} (hu : IsThetaPsh θ u)
    (b : ℝ) : IsThetaPsh θ fun p => (b : EReal) + u p := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨fun p => EReal.add_ne_top (EReal.coe_ne_top _) (h1 p), ?_, h3.mono fun p hp => ?_, fun p => ?_⟩
  · exact continuous_const.upperSemicontinuous.add' h2 fun p =>
      EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  · exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hp⟩
  · obtain ⟨G, r, hr, hG, hsub⟩ := h4 p
    refine ⟨G, r, hr, hG, fun w hw c hc φ hφ hle => ?_⟩
    have h5 := hsub w hw c hc (fun t => φ t - b) (hφ.sub continuous_const)
      fun t => (coe_add_coe_add_le_iff _ _ _ _).1 (hle t)
    refine (coe_add_coe_add_le_iff _ _ _ _).2 (h5.trans (EReal.coe_le_coe_iff.2 ?_))
    rw [mean_sub hφ continuous_const, mean_const]

private theorem mul_le_coe_iff {c : ℝ} (hc : 0 < c) (y : ℝ) (x : EReal) :
    (c : EReal) * x ≤ (y : EReal) ↔ x ≤ ((c⁻¹ * y : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top =>
    rw [EReal.coe_mul_top_of_pos hc]
    exact ⟨fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top _),
      fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top _)⟩
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, ← div_eq_inv_mul,
      le_div_iff₀' hc]

private theorem continuous_const_mul (c : ℝ) : Continuous fun x : EReal => (c : EReal) * x :=
  continuous_iff_continuousAt.2 fun x => EReal.Tendsto.const_mul tendsto_id
    (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))

/-- A positive multiple of a `θ`-plurisubharmonic function. -/
theorem isThetaPsh_smul {θ : SmoothTwoForm 𝓘(ℝ, F) W} {u : W → EReal} (hu : IsThetaPsh θ u)
    {c : ℝ} (hc : 0 < c) : IsThetaPsh (c • θ) fun p => (c : EReal) * u p := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hc' : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.2 hc.le
  have hdist : ∀ (a : ℝ) (x : EReal), ((c * a : ℝ) : EReal) + (c : EReal) * x =
      (c : EReal) * ((a : EReal) + x) := fun a x => by
    rw [EReal.left_distrib_of_nonneg_of_ne_top hc' (EReal.coe_ne_top c), EReal.coe_mul]
  refine ⟨fun p h => ?_, ?_, h3.mono fun p hp h => ?_, fun p => ?_⟩
  · have h5 := h1 p
    change (c : EReal) * u p = ⊤ at h
    generalize u p = x at h h5
    induction x using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hc] at h; exact bot_ne_top h
    | top => exact h5 rfl
    | coe x => rw [← EReal.coe_mul] at h; exact EReal.coe_ne_top _ h
  · exact (continuous_const_mul c).comp_upperSemicontinuous h2
      fun a b hab => mul_le_mul_of_nonneg_left hab hc'
  · have h5 : u p ≠ ⊥ := hp
    have h6 := h1 p
    change (c : EReal) * u p = ⊥ at h
    generalize u p = x at h h5 h6
    induction x using EReal.rec with
    | bot => exact h5 rfl
    | top => exact h6 rfl
    | coe x => rw [← EReal.coe_mul] at h; exact EReal.coe_ne_bot _ h
  · obtain ⟨G, r, hr, hG, hsub⟩ := h4 p
    refine ⟨c • G, r, hr, ?_, fun w hw v hv φ hφ hle => ?_⟩
    · filter_upwards [hG] with q hq a b
      rw [ddc_smul]
      exact (SmoothForm.eval₂_smul c θ q a b).trans ((congrArg (c * ·) (hq a b)).trans
        (SmoothForm.eval₂_smul c (ddc G) q a b).symm)
    · have hG' : ∀ q, (c • G : SmoothFun F W) q = c * G q := fun q => rfl
      have h5 := hsub w hw v hv (fun t => c⁻¹ * φ t) (continuous_const.mul hφ) fun t => by
        have h6 := hle t
        rw [hG', hdist] at h6
        exact (mul_le_coe_iff hc _ _).1 h6
      rw [hG', hdist]
      refine (mul_le_coe_iff hc _ _).2 (h5.trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_)))
      rw [intervalIntegral.integral_const_mul]
      ring

end Manifold

/-! ### Logarithms of holomorphic functions -/

/-- The logarithm of the absolute value, with `log 0 = -∞`. -/
def elog (z : ℂ) : EReal := ENNReal.log (ENNReal.ofReal ‖z‖)

theorem elog_zero : elog 0 = ⊥ := by simp [elog]

theorem elog_of_ne {z : ℂ} (hz : z ≠ 0) : elog z = (Real.log ‖z‖ : EReal) :=
  ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hz)

theorem elog_ne_top (z : ℂ) : elog z ≠ ⊤ := by simp [elog]

theorem continuous_elog : Continuous elog :=
  ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp continuous_norm)

/-- The function `∑ e_i log |z_i|` with values in `[-∞, ∞)`. -/
def sumLog {κ : Type*} [Fintype κ] (e : κ → ℝ) (z : κ → ℂ) : EReal := ∑ i, (e i : EReal) * elog (z i)

section SumLog

variable {κ : Type*} [Fintype κ] {e : κ → ℝ}

theorem sumLog_of_ne {z : κ → ℂ} (h : ∀ i, e i ≠ 0 → z i ≠ 0) :
    sumLog e z = ((∑ i, e i * Real.log ‖z i‖ : ℝ) : EReal) := by
  rw [sumLog, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : e i = 0
  · simp [hi]
  · rw [elog_of_ne (h i hi), EReal.coe_mul]

private theorem term_ne_top (he : ∀ i, 0 ≤ e i) (z : κ → ℂ) (i : κ) :
    (e i : EReal) * elog (z i) ≠ ⊤ := by
  by_cases hz : z i = 0
  · rcases (he i).eq_or_lt with h | h
    · simp [← h]
    · rw [hz, elog_zero, EReal.coe_mul_bot_of_pos h]
      exact bot_ne_top
  · rw [elog_of_ne hz, ← EReal.coe_mul]
    exact EReal.coe_ne_top _

private theorem sum_ne_top (he : ∀ i, 0 ≤ e i) (z : κ → ℂ) (s : Finset κ) :
    ∑ i ∈ s, (e i : EReal) * elog (z i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_top (term_ne_top he z i) ih

theorem sumLog_ne_top (he : ∀ i, 0 ≤ e i) (z : κ → ℂ) : sumLog e z ≠ ⊤ := sum_ne_top he z _

theorem sumLog_eq_bot (he : ∀ i, 0 ≤ e i) {z : κ → ℂ} {i : κ} (hi : e i ≠ 0) (hz : z i = 0) :
    sumLog e z = ⊥ := by
  classical
  rw [sumLog, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hz, elog_zero,
    EReal.coe_mul_bot_of_pos (lt_of_le_of_ne (he i) hi.symm), EReal.bot_add]

theorem continuous_sumLog (he : ∀ i, 0 ≤ e i) : Continuous (sumLog e) := by
  classical
  have h1 : ∀ i, Continuous fun z : κ → ℂ => (e i : EReal) * elog (z i) := fun i =>
    (continuous_const_mul (e i)).comp (continuous_elog.comp (continuous_apply i))
  have h2 : ∀ s : Finset κ, Continuous fun z : κ → ℂ => ∑ i ∈ s, (e i : EReal) * elog (z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine continuous_iff_continuousAt.2 fun z => ?_
      exact ContinuousAt.comp (f := fun z : κ → ℂ => ((e i : EReal) * elog (z i),
          ∑ i ∈ s, (e i : EReal) * elog (z i))) (g := fun p : EReal × EReal => p.1 + p.2)
        (EReal.continuousAt_add (.inl (term_ne_top he z i)) (.inr (sum_ne_top he z s)))
        ((h1 i).continuousAt.prodMk ih.continuousAt)
  exact h2 Finset.univ

/-- The submean inequality for `∑ e_i log |f_i|` with `e_i ≥ 0` and `f_i` holomorphic on the closed unit
disc. -/
theorem sumLog_submean (he : ∀ i, 0 ≤ e i) {f : κ → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.closedBall 0 1)) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hle : ∀ t : ℝ, sumLog e (fun i => f i (Complex.exp (Complex.I * t))) ≤ φ t) :
    sumLog e (fun i => f i 0) ≤ (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  by_cases h0 : ∃ i, e i ≠ 0 ∧ f i 0 = 0
  · obtain ⟨i, hi, hz⟩ := h0
    rw [sumLog_eq_bot he hi hz]
    exact bot_le
  push Not at h0
  rw [sumLog_of_ne h0, EReal.coe_le_coe_iff]
  have habs : |(1 : ℝ)| = 1 := abs_one
  have hf' : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.closedBall 0 |(1 : ℝ)|) := by rwa [habs]
  have hcm : ∀ t : ℝ, circleMap 0 1 t = Complex.exp (Complex.I * t) := fun t => by
    simp [circleMap, mul_comm]
  have hint : ∀ i, IntervalIntegrable (fun t => Real.log ‖f i (Complex.exp (Complex.I * t))‖) volume 0
      (2 * Real.pi) := fun i => by
    have h1 : CircleIntegrable (fun z => Real.log ‖f i z‖) 0 1 :=
      MeromorphicOn.circleIntegrable_log_norm
        ((hf' i).mono Metric.sphere_subset_closedBall).meromorphicOn
    simpa only [CircleIntegrable, hcm] using h1
  -- Jensen's inequality for each function
  have hJ : ∀ i, e i * Real.log ‖f i 0‖ ≤
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, e i * Real.log ‖f i (Complex.exp (Complex.I * t))‖ :=
    fun i => by
      by_cases hi : e i = 0
      · simp [hi]
      have h1 := AnalyticOnNhd.log_norm_le_circleAverage_log_norm (hf' i) (h0 i hi)
      rw [Real.circleAverage_def, smul_eq_mul] at h1
      simp only [hcm] at h1
      rw [intervalIntegral.integral_const_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1 (he i)
  refine (Finset.sum_le_sum fun i _ => hJ i).trans ?_
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun i _ => (hint i).const_mul (e i)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpi.le)
  -- the functions vanish at almost no point of the circle
  have hae : ∀ i, e i ≠ 0 → ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc 0 (2 * Real.pi))),
      f i (Complex.exp (Complex.I * t)) ≠ 0 := fun i hi => by
    have h1 : f i ⁻¹' {0}ᶜ ∈ codiscreteWithin (Metric.closedBall (0 : ℂ) 1) :=
      AnalyticOnNhd.preimage_zero_mem_codiscreteWithin (hf i) (h0 i hi) (by simp)
        ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
    have h2 : f i ⁻¹' {0}ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|) :=
      codiscreteWithin_mono (by rw [habs]; exact Metric.sphere_subset_closedBall) h1
    have h3 := circleMap_preimage_codiscrete (c := 0) (R := 1) one_ne_zero h2
    have h4 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) measurableSet_Icc
      (codiscreteWithin_mono (Set.subset_univ (Set.Icc 0 (2 * Real.pi))) h3)
    filter_upwards [h4] with t ht
    have h5 : f i (circleMap 0 1 t) ≠ 0 := ht
    rwa [hcm] at h5
  have hsum : IntervalIntegrable
      (fun t => ∑ i, e i * Real.log ‖f i (Complex.exp (Complex.I * t))‖) volume 0 (2 * Real.pi) := by
    have h1 := IntervalIntegrable.sum Finset.univ fun i _ => (hint i).const_mul (e i)
    rwa [Finset.sum_fn] at h1
  refine intervalIntegral.integral_mono_ae_restrict hpi.le hsum (hφ.intervalIntegrable _ _) ?_
  have hall : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc 0 (2 * Real.pi))),
      ∀ i, e i ≠ 0 → f i (Complex.exp (Complex.I * t)) ≠ 0 := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : e i = 0
    · exact Eventually.of_forall fun t h => absurd hi h
    · filter_upwards [hae i hi] with t ht _ using ht
  filter_upwards [hall] with t ht
  have h1 := hle t
  rw [sumLog_of_ne ht, EReal.coe_le_coe_iff] at h1
  exact h1

end SumLog

end LocusPsh

end WeightedYTD
