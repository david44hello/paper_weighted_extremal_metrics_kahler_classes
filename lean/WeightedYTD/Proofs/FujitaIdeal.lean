/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Proofs.TorusLift
public import WeightedYTD.Proofs.Orbit
import all WeightedYTD.Proofs.Orbit
import all WeightedYTD.Proofs.OrbitPotential
import all WeightedYTD.Proofs.TorusLift
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The ideals of the minimal potential are invariant

The complex group changes a closed form with a potential by `dd^c` of a smooth function. So it changes the
minimal potential by a bounded function, and it preserves the multiplier ideals.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Submean

open Metric
open scoped ComplexConjugate

/-! ### The submean inequality on holomorphic discs -/

/-- The mean over a circle of the real part of a holomorphic function is its value at the centre. -/
private theorem mean_re {P : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ P z) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, (P (ρ * Complex.exp (Complex.I * t))).re =
      (P 0).re := by
  have h1 : Real.circleAverage P 0 ρ = P 0 := by
    refine DiffContOnCl.circleAverage (DifferentiableOn.diffContOnCl fun z hz => ?_)
    refine (hP z ?_).differentiableWithinAt
    rw [abs_of_nonneg hρ] at hz
    exact closure_ball_subset_closedBall hz
  have h2 : Continuous fun t : ℝ => P (ρ * Complex.exp (Complex.I * t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine ContinuousAt.comp (g := P) (hP _ ?_).continuousAt (by fun_prop)
    simp [Complex.norm_exp, abs_of_nonneg hρ]
  rw [← h1, Real.circleAverage, ← Complex.reCLM_apply, map_smul, smul_eq_mul]
  congr 1
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp [circleMap, mul_comm Complex.I]
  · refine Continuous.intervalIntegrable ?_ _ _
    convert h2 using 3 with t
    simp [circleMap, mul_comm Complex.I]

/-- The local step: at a point where `v` is bounded above along a holomorphic perturbation of a line by a
strictly superharmonic function with the value of `v` at the centre, the submean inequality fails. -/
private theorem local_step {f : ℝ → ℝ} {a ε ρ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) {P : ℂ → ℂ}
    (hP : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ P z) (hP0 : (P 0).re = 0)
    (hf : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t, f t ≤ φ t) →
      a ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t)
    (h : ∀ t : ℝ, f t ≤ a + (P (ρ * Complex.exp (Complex.I * t))).re - ε) : False := by
  have h2 : Continuous fun t : ℝ => (P (ρ * Complex.exp (Complex.I * t))).re := by
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
    refine ContinuousAt.comp (g := P) (hP _ ?_).continuousAt (by fun_prop)
    simp [Complex.norm_exp, abs_of_nonneg hρ.le]
  have h3 := hf (fun t => (P (ρ * Complex.exp (Complex.I * t))).re + (a - ε))
    (h2.add continuous_const) fun t => (h t).trans (by linarith)
  rw [intervalIntegral.integral_add (h2.intervalIntegrable _ _) (by simp), mul_add,
    mean_re hρ.le hP, hP0] at h3
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_add] at h3
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h3
  linarith

/-- The maximum principle for a real function `v` with the submean inequality on complex lines, along a
holomorphic disc `γ`: if `v ∘ γ ≤ Re Q` on the unit circle, then `v (γ 0) ≤ Re Q(0)`. The proof
maximizes `v w - K ‖L (w - γ ζ)‖² - Re Q ζ + ε ‖ζ‖²` over `w` and `ζ` for a large constant `K`. -/
private theorem le_re_of_disc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {v : F → ℝ} {w₁ : F} {δ : ℝ}
    (husc : UpperSemicontinuousOn v (closedBall w₁ δ))
    (hsub : ∀ w ∈ ball w₁ δ, ∀ c : F, ‖c‖ < δ → ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ t : ℝ, v (w + Complex.exp (Complex.I * t) • c) ≤ φ t) →
        v w ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t)
    {γ : ℂ → F} (hγ : ∀ ζ ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ γ ζ)
    (hγm : ∀ ζ ∈ closedBall (0 : ℂ) 1, γ ζ ∈ ball w₁ δ) {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hle : ∀ ζ : ℂ, ‖ζ‖ = 1 → v (γ ζ) ≤ (Q ζ).re) : v (γ 0) ≤ (Q 0).re := by
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  by_contra hcon
  rw [not_le] at hcon
  let L : F ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < v (γ 0) - (Q 0).re := exists_between (sub_pos.2 hcon)
  let S : Set (F × ℂ) := closedBall w₁ δ ×ˢ closedBall (0 : ℂ) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let q : F × ℂ → ℝ := fun p => ‖L (p.1 - γ p.2)‖ ^ 2
  let k : F × ℂ → ℝ := fun p => (Q p.2).re - ε * ‖p.2‖ ^ 2 + ε
  have hγc : ContinuousOn γ (closedBall (0 : ℂ) 1) := fun ζ hζ => (hγ ζ hζ).continuousAt.continuousWithinAt
  have hq : ContinuousOn q S := by
    have h1 : ContinuousOn (fun p : F × ℂ => γ p.2) S :=
      hγc.comp continuousOn_snd fun p hp => hp.2
    exact ((L.continuous.comp_continuousOn (continuousOn_fst.sub h1)).norm).pow 2
  have hk : Continuous k := by
    have h1 : Continuous fun p : F × ℂ => (Q p.2).re :=
      Complex.continuous_re.comp (hQ.continuous.comp continuous_snd)
    fun_prop
  have hv : UpperSemicontinuousOn (fun p : F × ℂ => v p.1) S :=
    husc.comp continuousOn_fst fun p hp => hp.1
  have h0S : (γ 0, (0 : ℂ)) ∈ S := ⟨ball_subset_closedBall (hγm 0 (by simp)), by simp⟩
  let m : ℝ := v (γ 0) - (Q 0).re - ε
  have hm : 0 < m := by simp only [m]; linarith
  -- the points of the boundary where the function without the penalty is large
  let T : Set (F × ℂ) := {p ∈ S | m ≤ v p.1 - k p}
  have hvk : UpperSemicontinuousOn (fun p : F × ℂ => v p.1 - k p) S := by
    have h1 : UpperSemicontinuousOn (fun p => -k p) S :=
      hk.neg.upperSemicontinuous.upperSemicontinuousOn S
    have h2 : (fun p : F × ℂ => v p.1 - k p) = fun p => v p.1 + -k p :=
      funext fun p => sub_eq_add_neg _ _
    rw [h2]
    exact hv.add h1
  have hT : IsCompact T := hvk.isCompact_inter_preimage_Ici hS m
  have hBc : IsClosed {p : F × ℂ | ‖p.2‖ = 1 ∨ ‖p.1 - w₁‖ = δ} :=
    (isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const)
  have hB := hT.inter_right hBc
  have hpos : ∀ p ∈ T ∩ {p : F × ℂ | ‖p.2‖ = 1 ∨ ‖p.1 - w₁‖ = δ}, 0 < q p := by
    rintro ⟨w, ζ⟩ ⟨⟨hpS, hpm⟩, hpb⟩
    refine pow_pos (norm_pos_iff.2 fun h => ?_) 2
    have hw : w = γ ζ := sub_eq_zero.1 ((map_eq_zero_iff L L.injective).1 h)
    rcases hpb with hb | hb
    · have h1 := hle ζ hb
      have hb' : ‖ζ‖ = 1 := hb
      simp only [k, hb'] at hpm
      rw [hw] at hpm
      linarith
    · have h1 := hγm ζ hpS.2
      rw [← hw, mem_ball_iff_norm] at h1
      exact h1.ne hb
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, 0 < κ ∧
      ∀ p ∈ T ∩ {p : F × ℂ | ‖p.2‖ = 1 ∨ ‖p.1 - w₁‖ = δ}, κ ≤ q p := by
    rcases (T ∩ {p : F × ℂ | ‖p.2‖ = 1 ∨ ‖p.1 - w₁‖ = δ}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by simp [he] at hp⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hB.exists_isMinOn hne (hq.mono fun p hp => hp.1.1)
      exact ⟨q p₀, hpos p₀ hp₀, fun p hp => hmin hp⟩
  -- a bound from above and the penalty
  obtain ⟨p₁, hp₁, hmax₁⟩ := hvk.exists_isMaxOn ⟨_, h0S⟩ hS
  let K : ℝ := (|v p₁.1 - k p₁| + 1) / κ
  have hK : 0 < K := by positivity
  have hΦ : UpperSemicontinuousOn (fun p : F × ℂ => v p.1 - k p - K * q p) S := by
    have h1 : ContinuousOn (fun p => -(K * q p)) S := (continuousOn_const.mul hq).neg
    have h2 : (fun p : F × ℂ => v p.1 - k p - K * q p) = fun p => v p.1 - k p + -(K * q p) :=
      funext fun p => sub_eq_add_neg _ _
    rw [h2]
    exact hvk.add h1.upperSemicontinuousOn
  obtain ⟨⟨w, ζ⟩, hpS, hmax⟩ := hΦ.exists_isMaxOn ⟨_, h0S⟩ hS
  have hval : m ≤ v w - k (w, ζ) - K * q (w, ζ) := by
    have h1 := hmax h0S
    have h2 : v (γ 0) - k (γ 0, 0) - K * q (γ 0, 0) = m := by simp [k, q, m]; ring
    exact h2 ▸ h1
  have hq0 : 0 ≤ q (w, ζ) := by positivity
  have hpT : (w, ζ) ∈ T := ⟨hpS, by have := mul_nonneg hK.le hq0; linarith⟩
  have hint : ¬(‖ζ‖ = 1 ∨ ‖w - w₁‖ = δ) := by
    intro hb
    have h1 := hκ' (w, ζ) ⟨hpT, hb⟩
    have h2 : v w - k (w, ζ) ≤ v p₁.1 - k p₁ := hmax₁ hpS
    have h3 : |v p₁.1 - k p₁| + 1 ≤ K * q (w, ζ) := by
      calc |v p₁.1 - k p₁| + 1 = K * κ := by simp only [K]; field_simp
        _ ≤ K * q (w, ζ) := by gcongr
    have h4 := le_abs_self (v p₁.1 - k p₁)
    linarith
  rw [not_or] at hint
  have hζ : ‖ζ‖ < 1 := lt_of_le_of_ne (by simpa using hpS.2) hint.1
  have hw : ‖w - w₁‖ < δ := lt_of_le_of_ne (mem_closedBall_iff_norm.1 hpS.1) hint.2
  -- the comparison on small circles in the tangent direction
  let c : F := deriv γ ζ
  let R : ℂ → F := fun η => γ (ζ + η) - γ ζ - η • c
  let d : F := w - γ ζ
  let P : ℂ → ℂ := fun η => Q (ζ + η) - Q ζ - 2 * K * inner ℂ (L d) (L (R η)) - 2 * ε * (conj ζ * η)
  have hζd : DifferentiableAt ℂ γ ζ := hγ ζ (by simpa using hζ.le)
  have hR0 : R 0 = 0 := by simp [R]
  have hP0 : (P 0).re = 0 := by simp [P, hR0]
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ρ < 1 - ‖ζ‖ ∧ ρ * ‖c‖ < δ - ‖w - w₁‖ ∧
      ∀ η : ℂ, ‖η‖ = ρ → K * ‖L (R η)‖ ^ 2 ≤ ε / 2 * ρ ^ 2 := by
    have h1 : (fun η => L (R η)) =o[𝓝 0] fun η : ℂ => η :=
      (ContinuousLinearMap.isBigO_comp
        (L : F →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ F))) R (𝓝 0)).trans_isLittleO
          (hasDerivAt_iff_isLittleO_nhds_zero.1 hζd.hasDerivAt)
    obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : ℝ, 0 < θ ∧ K * θ ^ 2 ≤ ε / 2 := by
      refine ⟨Real.sqrt (ε / 2 / K), Real.sqrt_pos.2 (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      exact (mul_div_cancel₀ _ hK.ne').le
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (h1.def hθ)
    have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ * ‖c‖ < δ - ‖w - w₁‖ := by
      have h3 : Tendsto (fun ρ : ℝ => ρ * ‖c‖) (𝓝 0) (𝓝 (0 * ‖c‖)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h3
      exact nhdsWithin_le_nhds (h3.eventually_lt_const (sub_pos.2 hw))
    filter_upwards [self_mem_nhdsWithin, h2, nhdsWithin_le_nhds (gt_mem_nhds hr),
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 hζ))] with ρ h3 h4 h5 h6
    refine ⟨h3, h6, h4, fun η hη => ?_⟩
    have h7 : ‖L (R η)‖ ≤ θ * ‖η‖ := hr' (by rwa [dist_zero_right, hη])
    calc K * ‖L (R η)‖ ^ 2 ≤ K * (θ * ‖η‖) ^ 2 := by gcongr
      _ = K * θ ^ 2 * ρ ^ 2 := by rw [hη]; ring
      _ ≤ ε / 2 * ρ ^ 2 := by gcongr
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3⟩ := hsmall.exists
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hw
  have hin : ∀ η : ℂ, ‖η‖ ≤ ρ → ζ + η ∈ closedBall (0 : ℂ) 1 := fun η hη => by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith)
  refine local_step (f := fun t => v (w + Complex.exp (Complex.I * t) • ((ρ : ℂ) • c)))
    (a := v w) (ε := ε / 2 * ρ ^ 2) hρ (by positivity) (P := P) (fun η hη => ?_) hP0
    (hsub w (by rwa [mem_ball_iff_norm]) _ ?_) fun t => ?_
  · have h1 : DifferentiableAt ℂ (fun η => γ (ζ + η)) η :=
      DifferentiableAt.comp (g := γ) η (hγ _ (hin η (by simpa using hη))) (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun η => L (R η)) η :=
      L.differentiableAt.comp η ((h1.sub_const _).sub (differentiableAt_id.smul_const c))
    have h3 : DifferentiableAt ℂ (fun η => inner ℂ (L d) (L (R η))) η :=
      ((innerSL ℂ (L d)).differentiableAt).comp η h2
    have h4 : DifferentiableAt ℂ (fun η => Q (ζ + η)) η := (hQ _).comp η (by fun_prop)
    fun_prop
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    linarith [norm_nonneg (w - w₁)]
  · set η : ℂ := ρ * Complex.exp (Complex.I * t) with hη
    have hηn : ‖η‖ = ρ := by simp [hη, Complex.norm_exp, abs_of_nonneg hρ.le]
    have hs : Complex.exp (Complex.I * t) • ((ρ : ℂ) • c) = η • c := by
      rw [smul_smul, hη, mul_comm]
    rw [hs]
    have hmem : (w + η • c, ζ + η) ∈ S := by
      refine ⟨?_, hin η hηn.le⟩
      rw [mem_closedBall_iff_norm, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hηn]
      linarith
    have h1 : v (w + η • c) - k (w + η • c, ζ + η) - K * q (w + η • c, ζ + η) ≤
      v w - k (w, ζ) - K * q (w, ζ) := hmax hmem
    have h2 : q (w + η • c, ζ + η) = q (w, ζ) - 2 * (inner ℂ (L d) (L (R η))).re + ‖L (R η)‖ ^ 2 := by
      have h3 : w + η • c - γ (ζ + η) = d - R η := by simp only [d, R]; abel
      change ‖L (w + η • c - γ (ζ + η))‖ ^ 2 = ‖L d‖ ^ 2 - _ + _
      rw [h3, map_sub L]
      exact norm_sub_sq (𝕜 := ℂ) (L d) (L (R η))
    have h4 : ‖ζ + η‖ ^ 2 = ‖ζ‖ ^ 2 + 2 * (conj ζ * η).re + ρ ^ 2 := by
      have h5 := norm_add_sq (𝕜 := ℂ) ζ η
      rw [hηn] at h5
      simpa [mul_comm] using h5
    have h5 : (P η).re = (Q (ζ + η)).re - (Q ζ).re - 2 * K * (inner ℂ (L d) (L (R η))).re -
        2 * ε * (conj ζ * η).re := by
      have h6 : ∀ (x : ℝ) (y : ℂ), (2 * (x : ℂ) * y).re = 2 * x * y.re := fun x y => by
        rw [show (2 * (x : ℂ) * y) = ((2 * x : ℝ) : ℂ) * y by push_cast; ring, Complex.re_ofReal_mul]
      simp only [P, Complex.sub_re, h6]
    have h7 := hρ3 η hηn
    rw [h2] at h1
    simp only [k, h4] at h1
    rw [h5]
    nlinarith

/-- A trigonometric polynomial is a sum of an entire function and the conjugate of an entire function on
the unit circle. -/
private theorem exists_entire {q : C(AddCircle (2 * Real.pi), ℂ)}
    (hq : q ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (2 * Real.pi)))) :
    ∃ Q₁ Q₂ : ℂ → ℂ, Differentiable ℂ Q₁ ∧ Differentiable ℂ Q₂ ∧
      ∀ t : ℝ, q t = Q₁ (Complex.exp (Complex.I * t)) + conj (Q₂ (Complex.exp (Complex.I * t))) := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    have h1 : ∀ t : ℝ, AddCircle.fourier n (t : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * t) ^ n := by
      intro t
      rw [AddCircle.fourier_coe_apply, ← Complex.exp_int_mul]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
    · refine ⟨fun z => z ^ j, 0, by fun_prop, by fun_prop, fun t => ?_⟩
      rw [h1]
      simp
    · refine ⟨0, fun z => z ^ j, by fun_prop, by fun_prop, fun t => ?_⟩
      rw [h1, zpow_neg, zpow_natCast, Pi.zero_apply, zero_add, map_pow, ← inv_pow, ← Complex.exp_neg,
        ← Complex.exp_conj]
      simp
  | zero => exact ⟨0, 0, by fun_prop, by fun_prop, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P₁, P₂, h1, h2, h3⟩ := hx
    obtain ⟨Q₁, Q₂, h4, h5, h6⟩ := hy
    refine ⟨P₁ + Q₁, P₂ + Q₂, h1.add h4, h2.add h5, fun t => ?_⟩
    simp only [ContinuousMap.add_apply, h3, h6, Pi.add_apply, map_add]
    ring
  | smul c x _ hx =>
    obtain ⟨P₁, P₂, h1, h2, h3⟩ := hx
    refine ⟨c • P₁, conj c • P₂, h1.const_smul c, h2.const_smul _, fun t => ?_⟩
    simp only [ContinuousMap.smul_apply, h3, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj]
    ring

/-- A continuous function on `[0, 2π]` is, up to a small error in the mean, bounded below by the real
part of an entire function on the unit circle, if it bounds a function on the circle from above. -/
private theorem exists_re_bound {f φ : ℝ → ℝ} (hφ : Continuous φ) (hf : ∀ t, f (t + 2 * Real.pi) = f t)
    (hfφ : ∀ t, f t ≤ φ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ t : ℝ, f t ≤ (Q (Complex.exp (Complex.I * t))).re) ∧
      (Q 0).re ≤ (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi, φ t) + ε := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨hpi⟩
  -- a periodic function between `f` and `φ`
  let A : ℝ := (|φ 0 - φ (-(2 * Real.pi))| + |φ (2 * Real.pi) - φ (2 * Real.pi + 2 * Real.pi)|) /
    (2 * Real.pi)
  have hA : 0 ≤ A := by positivity
  let ψ : ℝ → ℝ := fun t => min (φ t)
    (min (φ (t + 2 * Real.pi) + A * t) (φ (t - 2 * Real.pi) + A * (2 * Real.pi - t)))
  have hψ : Continuous ψ := by fun_prop
  have hψ0 : ψ 0 = ψ (0 + 2 * Real.pi) := by
    have h1 : A * (2 * Real.pi) = |φ 0 - φ (-(2 * Real.pi))| +
      |φ (2 * Real.pi) - φ (2 * Real.pi + 2 * Real.pi)| := div_mul_cancel₀ _ hpi.ne'
    have h2 := le_abs_self (φ 0 - φ (-(2 * Real.pi)))
    have h3 := le_abs_self (φ (2 * Real.pi) - φ (2 * Real.pi + 2 * Real.pi))
    have h4 := abs_nonneg (φ 0 - φ (-(2 * Real.pi)))
    have h5 := abs_nonneg (φ (2 * Real.pi) - φ (2 * Real.pi + 2 * Real.pi))
    simp only [ψ, zero_add, mul_zero, add_zero, zero_sub, sub_zero, sub_self, h1]
    rw [← min_assoc, min_eq_left ((min_le_left _ _).trans (by linarith)), min_left_comm,
      min_eq_right ((min_le_left _ _).trans (by linarith)), min_comm]
  have hψf : ∀ t ∈ Set.Icc 0 (2 * Real.pi), f t ≤ ψ t := by
    intro t ht
    refine le_min (hfφ t) (le_min ?_ ?_)
    · have h1 := hfφ (t + 2 * Real.pi)
      rw [hf] at h1
      have := mul_nonneg hA ht.1
      linarith
    · have h1 := hfφ (t - 2 * Real.pi)
      rw [← hf, sub_add_cancel] at h1
      have := mul_nonneg hA (sub_nonneg.2 ht.2)
      linarith
  let ψ' : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x => ((AddCircle.liftIco (2 * Real.pi) 0 ψ x : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (AddCircle.liftIco_continuous hψ0 hψ.continuousOn)⟩
  have hψ' : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ψ' t = ψ t := by
    intro t ht
    change ((AddCircle.liftIco (2 * Real.pi) 0 ψ t : ℝ) : ℂ) = ψ t
    rcases ht.2.lt_or_eq with h1 | rfl
    · rw [AddCircle.liftIco_coe_apply ⟨ht.1, by rwa [zero_add]⟩]
    · rw [AddCircle.coe_period, ← AddCircle.coe_zero,
        AddCircle.liftIco_coe_apply ⟨le_rfl, by rwa [zero_add]⟩, hψ0, zero_add]
  have h1 : ψ' ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier (2 * Real.pi)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 h1 (ε / 2) (by positivity)
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ⟩ := exists_entire hq
  have hre : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      |ψ t - ((Q₁ + Q₂) (Complex.exp (Complex.I * t))).re| ≤ ε / 2 := by
    intro t ht
    have h2 : ‖ψ' t - q t‖ ≤ ε / 2 := by
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist _).trans hd.le
    have h3 := (Complex.abs_re_le_norm _).trans h2
    rw [hψ' t ht, hQ] at h3
    simpa using h3
  have hQd : Differentiable ℂ (Q₁ + Q₂) := hQ₁.add hQ₂
  refine ⟨fun z => (Q₁ + Q₂) z + ((ε / 2 : ℝ) : ℂ), hQd.add_const _, fun t => ?_, ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, t - n * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) := by
      obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hpi t 0
      exact ⟨n, by simpa using hn⟩
    set t' := t - n * (2 * Real.pi) with ht'
    have h2 : f t = f t' := by
      have h3 : Function.Periodic f (2 * Real.pi) := hf
      exact (h3.sub_int_mul_eq n).symm
    have h3 : Complex.exp (Complex.I * t) = Complex.exp (Complex.I * t') := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by simp only [ht']; push_cast; ring⟩
    have h4 := hψf t' ⟨hn.1, hn.2.le⟩
    have h5 := abs_le.1 (hre t' ⟨hn.1, hn.2.le⟩)
    rw [h2, h3, Complex.add_re, Complex.ofReal_re]
    linarith [h5.2]
  · have h2 := mean_re (P := Q₁ + Q₂) zero_le_one fun z _ => hQd z
    have hc : Continuous fun t : ℝ => ((Q₁ + Q₂) (Complex.exp (Complex.I * t))).re :=
      Complex.continuous_re.comp (hQd.continuous.comp (by fun_prop))
    have h3 : ∫ t in (0 : ℝ)..2 * Real.pi, ((Q₁ + Q₂) (Complex.exp (Complex.I * t))).re ≤
        ∫ t in (0 : ℝ)..2 * Real.pi, (φ t + ε / 2) := by
      refine intervalIntegral.integral_mono_on hpi.le (hc.intervalIntegrable _ _)
        ((hφ.add continuous_const).intervalIntegrable _ _) fun t ht => ?_
      have h4 := abs_le.1 (hre t ht)
      have h5 : ψ t ≤ φ t := min_le_left _ _
      linarith [h4.1]
    rw [intervalIntegral.integral_add (hφ.intervalIntegrable _ _) (by simp)] at h3
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
    simp only [Complex.ofReal_one, one_mul] at h2
    rw [Complex.add_re, Complex.ofReal_re, ← h2]
    have h6 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpi.le)
    rw [mul_add, ← mul_assoc _ (2 * Real.pi) (ε / 2), inv_mul_cancel₀ hpi.ne', one_mul] at h6
    linarith

/-- The submean inequality of a function with values in `[-∞, ∞)` on a holomorphic disc. -/
private theorem submean_disc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {v : F → EReal} {w₁ : F} {δ : ℝ} (htop : ∀ w, v w ≠ ⊤)
    (husc : UpperSemicontinuousOn v (closedBall w₁ δ))
    (hsub : ∀ w ∈ ball w₁ δ, ∀ c : F, ‖c‖ < δ → ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ t : ℝ, v (w + Complex.exp (Complex.I * t) • c) ≤ φ t) →
        v w ≤ (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal))
    {γ : ℂ → F} (hγ : ∀ ζ ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ γ ζ)
    (hγm : ∀ ζ ∈ closedBall (0 : ℂ) 1, γ ζ ∈ ball w₁ δ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hle : ∀ t : ℝ, v (γ (Complex.exp (Complex.I * t))) ≤ φ t) :
    v (γ 0) ≤ (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  rw [EReal.coe_lt_coe_iff] at hx1
  -- a lower bound of `φ` on `[0, 2π]`
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ t ∈ Set.Icc 0 (2 * Real.pi), N ≤ φ t := by
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddBelow_image
      hφ.continuousOn
    exact ⟨N, fun t ht => hN ⟨t, ht, rfl⟩⟩
  let vN : F → ℝ := fun w => (max (v w) (N : EReal)).toReal
  have hvN : ∀ w, ((vN w : ℝ) : EReal) = max (v w) (N : EReal) := fun w =>
    EReal.coe_toReal (max_lt (htop w).lt_top (EReal.coe_lt_top N)).ne
      ((EReal.bot_lt_coe N).trans_le (le_max_right _ _)).ne'
  have hvN' : ∀ w (y : ℝ), vN w ≤ y ↔ v w ≤ y ∧ N ≤ y := fun w y => by
    rw [← EReal.coe_le_coe_iff, hvN, max_le_iff, EReal.coe_le_coe_iff]
  let φ' : ℝ → ℝ := fun t => max (φ t) N
  have hφ' : Continuous φ' := hφ.max continuous_const
  have hint : ∫ t in (0 : ℝ)..2 * Real.pi, φ' t = ∫ t in (0 : ℝ)..2 * Real.pi, φ t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hpi.le] at ht
    exact max_eq_left (hN t ht)
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_re_bound (f := fun t => vN (γ (Complex.exp (Complex.I * t))))
    hφ' (fun t => by
      have h1 : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * t) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨1, by push_cast; ring⟩
      simp only [h1])
    (fun t => (hvN' _ _).2 ⟨(hle t).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)),
      le_max_right _ _⟩) (sub_pos.2 hx1)
  rw [hint, add_sub_cancel] at hQ2
  have husc' : UpperSemicontinuousOn vN (closedBall w₁ δ) := by
    intro w hw y hy
    have h1 : max (v w) (N : EReal) < y := by
      rw [← hvN]; exact EReal.coe_lt_coe_iff.2 hy
    filter_upwards [husc w hw y (lt_of_le_of_lt (le_max_left _ _) h1)] with w' hw'
    have h2 : ((vN w' : ℝ) : EReal) < y := by
      rw [hvN]; exact max_lt hw' (lt_of_le_of_lt (le_max_right _ _) h1)
    exact EReal.coe_lt_coe_iff.1 h2
  have h := le_re_of_disc husc' (fun w hw c hc χ hχ hχ' => (hvN' _ _).2
    ⟨hsub w hw c hc χ hχ fun t => ((hvN' _ _).1 (hχ' t)).1, by
      have h1 : ∫ _ in (0 : ℝ)..2 * Real.pi, N ≤ ∫ t in (0 : ℝ)..2 * Real.pi, χ t :=
        intervalIntegral.integral_mono_on hpi.le (by simp) (hχ.intervalIntegrable _ _)
          fun t _ => ((hvN' _ _).1 (hχ' t)).2
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpi.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul] at h2⟩) hγ hγm hQ fun ζ hζ => by
    have h1 : ζ = Complex.exp (Complex.I * Complex.arg ζ) := by
      have h2 := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul, mul_comm] at h2
      exact h2.symm
    have h2 := hQ1 (Complex.arg ζ)
    rwa [← h1] at h2
  exact absurd (((hvN' _ _).1 (h.trans hQ2)).1) (not_le.2 hx2)

end Submean

/-! ### Pullback of `dd^c` along holomorphic maps -/

section Forms

variable {F F' W W' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [TopologicalSpace W'] [ChartedSpace F' W'] [IsManifold 𝓘(ℂ, F') ∞ W']

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ W] [FiniteDimensional ℂ F']
  [IsManifold 𝓘(ℂ, F') ∞ W'] in
private theorem real_of_hol {T : W → W'} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ T) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ T := by
  simpa only [modelWithCornersSelf_restrictScalars] using hT.restrictScalars ℝ

/-- A smooth function after a holomorphic map. -/
private def pull {T : W → W'} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ T) (φ : SmoothFun F' W') :
    SmoothFun F W :=
  φ.comp ⟨T, real_of_hol hT⟩

omit [FiniteDimensional ℂ F'] in
private theorem ddc_pull {T : W → W'} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ T) (φ : SmoothFun F' W') :
    SmoothForm.mpullback T (real_of_hol hT) (ddc φ) = ddc (pull hT φ) := by
  rw [ddc, ddc, map_smul, realIDelDelBar_comp hT]
  rfl

omit [FiniteDimensional ℂ F] in
private theorem ddc_add (φ ψ : SmoothFun F W) : ddc (φ + ψ) = ddc φ + ddc ψ := by
  simp only [ddc, map_add, smul_add]

omit [FiniteDimensional ℂ F] in
private theorem ddc_sub (φ ψ : SmoothFun F W) : ddc (φ - ψ) = ddc φ - ddc ψ := by
  simp only [ddc, map_sub, smul_sub]

omit [FiniteDimensional ℂ F] in
private theorem ddc_smul (c : ℝ) (φ : SmoothFun F W) : ddc (c • φ) = c • ddc φ := by
  simp only [ddc, map_smul, smul_comm c]

omit [FiniteDimensional ℂ F] in
/-- The form `dd^c φ` depends only on the germ of `φ`. -/
private theorem ddc_val_congr {φ ψ : SmoothFun F W} {x : W} (h : φ =ᶠ[𝓝 x] ψ) :
    (ddc φ).val x = (ddc ψ).val x := by
  have h1 : ∀ᶠ y in 𝓝 x, (realHalfDC F φ).val y = (realHalfDC F ψ).val y := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, realHalfDC_apply, realHalfDC_apply, hy.mvfderiv_eq]
  have h2 : (realIDelDelBar F φ).val x = (realIDelDelBar F ψ).val x := by
    rw [coe_realIDelDelBar, coe_realIDelDelBar, mextDeriv_congr_of_eventuallyEq h1]
  change Real.pi⁻¹ • (realIDelDelBar F φ).val x = Real.pi⁻¹ • (realIDelDelBar F ψ).val x
  rw [h2]

omit [FiniteDimensional ℂ F] in
private theorem ddc_congr {φ ψ : SmoothFun F W} {x : W} (h : φ =ᶠ[𝓝 x] ψ) (a b : F) :
    (ddc φ).eval₂ x a b = (ddc ψ).eval₂ x a b := by
  refine (SmoothBundleForm.eval₂_apply (ddc φ) x a b).trans
    (Eq.trans ?_ (SmoothBundleForm.eval₂_apply (ddc ψ) x a b).symm)
  rw [ddc_val_congr h]

omit [NormedSpace ℂ F] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ W] in
/-- A function on a dense open set that agrees near each point with a smooth function extends to a smooth
function. -/
private theorem exists_smooth_extension [NormedSpace ℝ F] {A : Set W} (hA : Dense A) {f₀ : W → ℝ}
    (h : ∀ y, ∃ H : W → ℝ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ H p) ∧
      ∀ᶠ p in 𝓝 y, p ∈ A → f₀ p = H p) :
    ∃ f : C^∞⟮𝓘(ℝ, F), W; 𝓘(ℝ, ℝ), ℝ⟯, ∀ p ∈ A, f p = f₀ p := by
  have key : ∀ (H : W → ℝ) (p : W), ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ H p →
      (∀ᶠ q in 𝓝 p, q ∈ A → f₀ q = H q) → extendFrom A f₀ p = H p := by
    intro H p hH hp
    refine extendFrom_eq (hA p) ?_
    refine (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hp] with q h1 h2
    exact (h2 h1).symm
  refine ⟨⟨extendFrom A f₀, fun y => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨H, h1, h2⟩ := h y
    refine h1.self_of_nhds.congr_of_eventuallyEq ?_
    filter_upwards [h1, eventually_eventually_nhds.2 h2] with p h3 h4
    exact key H p h3 h4
  · obtain ⟨H, h1, h2⟩ := h p
    exact (key H p h1.self_of_nhds h2).trans (h2.self_of_nhds hp).symm

end Forms

/-! ### `θ`-plurisubharmonic functions and biholomorphic maps -/

section Biholomorphic

open Metric

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W]

/-- A map in the charts at `p` and at `T p`. -/
private def inCharts (T : W → W) (p : W) (w : F) : F :=
  chartAt F (T p) (T ((chartAt F p).symm w))

omit [NormedSpace ℂ F] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ W] in
private theorem inCharts_self (T : W → W) (p : W) :
    inCharts T p (chartAt F p p) = chartAt F (T p) (T p) := by
  rw [inCharts, (chartAt F p).left_inv (mem_chart_source F p)]

omit [FiniteDimensional ℂ F] in
private theorem eventually_inCharts {T : W → W} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ T) (p : W) :
    ∀ᶠ w in 𝓝 (chartAt F p p), w ∈ (chartAt F p).target ∧
      T ((chartAt F p).symm w) ∈ (chartAt F (T p)).source ∧ ContDiffAt ℂ ∞ (inCharts T p) w := by
  have h1 : (chartAt F p).target ∈ 𝓝 (chartAt F p p) :=
    (chartAt F p).open_target.mem_nhds (mem_chart_target F p)
  have h2 : ContinuousAt (fun w => T ((chartAt F p).symm w)) (chartAt F p p) :=
    ContinuousAt.comp hT.continuous.continuousAt
      ((chartAt F p).continuousAt_symm (mem_chart_target F p))
  have h3 : T ((chartAt F p).symm (chartAt F p p)) ∈ (chartAt F (T p)).source := by
    rw [(chartAt F p).left_inv (mem_chart_source F p)]
    exact mem_chart_source F _
  filter_upwards [h1, h2.eventually_mem ((chartAt F (T p)).open_source.mem_nhds h3)] with w h4 h5
  refine ⟨h4, h5, ?_⟩
  have h6 := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas p) h4
  have h7 := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas (T p)) h5
  exact (ContMDiffAt.comp w h7 (ContMDiffAt.comp w hT.contMDiffAt h6)).contDiffAt

private theorem coe_sub_add (a b : ℝ) (x : EReal) :
    ((a - b : ℝ) : EReal) + ((b : EReal) + x) = a + x := by
  rw [← add_assoc, ← EReal.coe_add, sub_add_cancel]

/-- A biholomorphic map that changes `θ` by `dd^c f` moves a `θ`-plurisubharmonic function `u` to the
`θ`-plurisubharmonic function `f + u ∘ T`. -/
private theorem isThetaPsh_pullback {T S : W → W} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ T)
    (hS : Continuous S) (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x)
    {θ : SmoothTwoForm 𝓘(ℝ, F) W} {f : SmoothFun F W}
    (hf : SmoothForm.mpullback T (real_of_hol hT) θ = θ + ddc f) {u : W → EReal}
    (hu : IsThetaPsh θ u) : IsThetaPsh θ fun p => (f p : EReal) + u (T p) := by
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  have hfc : Continuous fun p => (f p : EReal) :=
    continuous_coe_real_ereal.comp f.contMDiff.continuous
  refine ⟨fun p => EReal.add_ne_top (EReal.coe_ne_top _) (hu1 _), ?_, ?_, fun p => ?_⟩
  · exact hfc.upperSemicontinuous.add' (hu2.comp hT.continuous) fun p =>
      EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  · let e : W ≃ₜ W := ⟨⟨T, S, hST, hTS⟩, hT.continuous, hS⟩
    refine (hu3.preimage e.isOpenMap).mono fun p hp h => ?_
    rcases EReal.add_eq_bot_iff.1 h with h1 | h1
    · exact EReal.coe_ne_bot _ h1
    · exact hp h1
  · obtain ⟨G₁, ρ₁, hρ₁, hG₁, hsub⟩ := hu4 (T p)
    let v : F → EReal := fun w =>
      (G₁ ((chartAt F (T p)).symm w) : EReal) + u ((chartAt F (T p)).symm w)
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, closedBall (chartAt F (T p) (T p)) δ ⊆ (chartAt F (T p)).target :=
      nhds_basis_closedBall.mem_iff.1
        ((chartAt F (T p)).open_target.mem_nhds (mem_chart_target F (T p)))
    let δ₁ : ℝ := min δ ρ₁
    have hδ₁ : 0 < δ₁ := lt_min hδ hρ₁
    have hsymm : ContinuousOn (chartAt F (T p)).symm (closedBall (chartAt F (T p) (T p)) δ₁) :=
      (chartAt F (T p)).continuousOn_symm.mono
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hδ')
    have hvusc : UpperSemicontinuousOn v (closedBall (chartAt F (T p) (T p)) δ₁) := by
      have h1 : ContinuousOn (fun w => (G₁ ((chartAt F (T p)).symm w) : EReal))
          (closedBall (chartAt F (T p) (T p)) δ₁) :=
        (continuous_coe_real_ereal.comp G₁.contMDiff.continuous).comp_continuousOn hsymm
      exact h1.upperSemicontinuousOn.add' ((hu2.upperSemicontinuousOn Set.univ).comp hsymm fun _ _ =>
        Set.mem_univ _) fun w _ =>
        EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
    have hball : ∀ᶠ w in 𝓝 (chartAt F p p), inCharts T p w ∈ ball (chartAt F (T p) (T p)) δ₁ := by
      have h1 := (eventually_inCharts hT p).self_of_nhds.2.2.continuousAt
      refine h1.eventually_mem ?_
      rw [inCharts_self]
      exact ball_mem_nhds _ hδ₁
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_inCharts hT p).and hball)
    refine ⟨pull hT G₁ - f, ρ / 2, half_pos hρ, ?_, fun w hw c hc φ hφ hle => ?_⟩
    · filter_upwards [(hT.continuous.tendsto p).eventually hG₁] with q hq a b
      have h1 : θ.eval₂ q a b + (ddc f).eval₂ q a b = (ddc (pull hT G₁)).eval₂ q a b := by
        refine (SmoothBundleForm.eval₂_add θ (ddc f) q a b).symm.trans ?_
        rw [← hf, ← ddc_pull hT]
        exact (SmoothForm.eval₂_mpullback T (real_of_hol hT) θ q a b).trans ((hq _ _).trans
          (SmoothForm.eval₂_mpullback T (real_of_hol hT) (ddc G₁) q a b).symm)
      rw [ddc_sub]
      refine Eq.trans ?_ (SmoothBundleForm.eval₂_sub _ _ q a b).symm
      exact eq_sub_of_add_eq h1
    · have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, w + ζ • c ∈ ball (chartAt F p p) ρ := fun ζ hζ => by
        rw [mem_ball_iff_norm] at hw ⊢
        rw [add_sub_right_comm]
        refine (norm_add_le _ _).trans_lt ?_
        rw [mem_closedBall_zero_iff] at hζ
        have h1 : ‖ζ • c‖ ≤ ‖c‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) hζ
        linarith
      have hval : ∀ w' ∈ ball (chartAt F p p) ρ,
          (((pull hT G₁ - f : SmoothFun F W) ((chartAt F p).symm w') : ℝ) : EReal) +
            ((f ((chartAt F p).symm w') : EReal) + u (T ((chartAt F p).symm w'))) =
              v (inCharts T p w') := fun w' hw' => by
        have h1 := (chartAt F (T p)).left_inv (hρ' w' hw').1.2.1
        refine (coe_sub_add (G₁ (T ((chartAt F p).symm w'))) _ _).trans ?_
        simp only [v, inCharts, h1]
      have h0 := hmem 0 (by simp)
      rw [zero_smul, add_zero] at h0
      rw [hval w h0]
      have hmain := submean_disc (v := v) (w₁ := chartAt F (T p) (T p)) (δ := δ₁)
        (fun w => EReal.add_ne_top (EReal.coe_ne_top _) (hu1 _)) hvusc
        (fun w hw c hc χ hχ hχ' => hsub w (ball_subset_ball (min_le_right _ _) hw) c
          (hc.trans_le (min_le_right _ _)) χ hχ hχ')
        (γ := fun ζ => inCharts T p (w + ζ • c)) (fun ζ hζ => ?_) (fun ζ hζ => (hρ' _ (hmem ζ hζ)).2)
        hφ (fun t => ?_)
      · simpa using hmain
      · exact DifferentiableAt.comp (g := inCharts T p) ζ
          ((hρ' _ (hmem ζ hζ)).1.2.2.differentiableAt (by simp)) (by fun_prop)
      · have h1 := hmem (Complex.exp (Complex.I * t)) (by simp [Complex.norm_exp])
        rw [← hval _ h1]
        exact hle t

/-- The minimal potential changes by a bounded function. -/
private theorem minimalPotential_le {T S : W → W} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ T)
    (hS : Continuous S) (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x)
    {θ : SmoothTwoForm 𝓘(ℝ, F) W} {f : SmoothFun F W}
    (hf : SmoothForm.mpullback T (real_of_hol hT) θ = θ + ddc f) {B : ℝ} (hB : ∀ p, |f p| ≤ B)
    (p : W) : minimalPotential θ (T p) ≤ minimalPotential θ p + ((2 * B : ℝ) : EReal) := by
  refine sSup_le ?_
  rintro _ ⟨u, hu, hu0, rfl⟩
  let f' : SmoothFun F W := f - ContMDiffMap.const B
  have hf' : SmoothForm.mpullback T (real_of_hol hT) θ = θ + ddc f' := by
    have h1 : ddc (ContMDiffMap.const B : SmoothFun F W) = 0 := by
      rw [ddc, realIDelDelBar_const, smul_zero]
    rw [hf, ddc_sub, h1, sub_zero]
  have hfv : ∀ q, f' q = f q - B := fun q => rfl
  have h1 : (f' p : EReal) + u (T p) ≤ minimalPotential θ p := by
    refine le_sSup ⟨_, isThetaPsh_pullback hT hS hST hTS hf' hu, fun q => ?_, rfl⟩
    refine add_nonpos (EReal.coe_nonpos.2 ?_) (hu0 _)
    rw [hfv]
    linarith [(abs_le.1 (hB q)).2]
  have h2 : u (T p) = ((-f' p : ℝ) : EReal) + ((f' p : EReal) + u (T p)) := by
    rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  rw [h2, add_comm (minimalPotential θ p)]
  refine add_le_add (EReal.coe_le_coe_iff.2 ?_) h1
  rw [hfv]
  linarith [(abs_le.1 (hB p)).1]

private theorem exp_weight_le (k : ℕ) {B : ℝ} {a b : EReal} (h : a ≤ b + (B : EReal)) :
    EReal.exp (-((2 * k : ℝ) : EReal) * b) ≤
      ENNReal.ofReal (Real.exp (2 * k * B)) * EReal.exp (-((2 * k : ℝ) : EReal) * a) := by
  rw [← EReal.exp_coe, ← EReal.exp_add, EReal.exp_le_exp_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < 2 * k := by positivity
  rw [← EReal.coe_neg]
  induction b using EReal.rec with
  | bot =>
    rw [EReal.bot_add, le_bot_iff] at h
    rw [h, EReal.coe_mul_bot_of_neg (neg_neg_of_pos hk'), EReal.coe_add_top]
  | top =>
    rw [EReal.coe_mul_top_of_neg (neg_neg_of_pos hk')]
    exact bot_le
  | coe b =>
    induction a using EReal.rec with
    | bot =>
      rw [EReal.coe_mul_bot_of_neg (neg_neg_of_pos hk'), EReal.coe_add_top]
      exact le_top
    | top =>
      rw [← EReal.coe_add, top_le_iff] at h
      exact absurd h (EReal.coe_ne_top _)
    | coe a =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith

/-- A biholomorphic map with `V ∘ T ≤ V + C` preserves the local integrability of `|f|² e^{-2 k V}`. -/
private theorem weightIntegral_pullback {T S : W → W} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ T)
    (hS : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ S) (hST : ∀ x, S (T x) = x) {V : W → EReal} {C : ℝ}
    (hV : ∀ q, V (T q) ≤ V q + (C : EReal)) (k : ℕ) (p : W) (f : W → ℂ) {N : Set F}
    (hN : N ∈ 𝓝 (chartAt F (T p) (T p))) (hint : weightIntegral V k (T p) f N < ⊤) :
    ∃ N' ∈ 𝓝 (chartAt F p p), weightIntegral V k p (f ∘ T) N' < ⊤ := by
  letI : MeasurableSpace F := borel _
  haveI : BorelSpace F := ⟨rfl⟩
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  haveI : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hgood := eventually_inCharts hT p
  have hleft : ∀ w, w ∈ (chartAt F p).target → T ((chartAt F p).symm w) ∈ (chartAt F (T p)).source →
      inCharts S (T p) (inCharts T p w) = w := fun w h1 h2 => by
    simp only [inCharts, (chartAt F (T p)).left_inv h2, hST, (chartAt F p).right_inv h1]
  have hreal : ∀ {Γ : F → F} {w : F}, ContDiffAt ℂ ∞ Γ w → ContDiffAt ℝ ∞ Γ w := fun h =>
    h.restrict_scalars ℝ
  -- the Jacobian does not vanish
  have hdet : (fderiv ℝ (inCharts T p) (chartAt F p p)).det ≠ 0 := by
    have h1 := (hreal hgood.self_of_nhds.2.2).differentiableAt (by simp)
    have h2 := (hreal (eventually_inCharts hS (T p)).self_of_nhds.2.2).differentiableAt (by simp)
    rw [← inCharts_self T p] at h2
    have h3 : (inCharts S (T p) ∘ inCharts T p) =ᶠ[𝓝 (chartAt F p p)] id := by
      filter_upwards [hgood] with w hw
      exact hleft w hw.1 hw.2.1
    have h4 := (h2.hasFDerivAt.comp _ h1.hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℝ) (chartAt F p p)).congr_of_eventuallyEq h3)
    have h5 := congrArg ContinuousLinearMap.det h4
    intro h6
    have h7 : (fderiv ℝ (inCharts S (T p)) (inCharts T p (chartAt F p p))).det *
        (fderiv ℝ (inCharts T p) (chartAt F p p)).det = 1 := by
      refine Eq.trans (LinearMap.det_comp _ _).symm (h5.trans ?_)
      exact LinearMap.det_id
    rw [h6, mul_zero] at h7
    exact zero_ne_one h7
  let c : ℝ := |(fderiv ℝ (inCharts T p) (chartAt F p p)).det| / 2
  have hc : 0 < c := half_pos (abs_pos.2 hdet)
  have hdet' : ∀ᶠ w in 𝓝 (chartAt F p p), c < |(fderiv ℝ (inCharts T p) w).det| := by
    have h1 : ContinuousAt (fderiv ℝ (inCharts T p)) (chartAt F p p) :=
      ((hreal hgood.self_of_nhds.2.2).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 := ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := F)).abs.continuousAt.comp h1)
    exact h2.eventually_const_lt (half_lt_self (abs_pos.2 hdet))
  have hN' : ∀ᶠ w in 𝓝 (chartAt F p p), inCharts T p w ∈ N := by
    refine hgood.self_of_nhds.2.2.continuousAt.eventually_mem ?_
    rwa [inCharts_self]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hgood.and hdet').and hN')
  refine ⟨ball (chartAt F p p) r, ball_mem_nhds _ hr, ?_⟩
  let μ : Measure F := (Module.finBasis ℝ F).addHaar
  let hh : F → ENNReal := fun w => ENNReal.ofReal (‖f ((chartAt F (T p)).symm w)‖ ^ 2) *
    EReal.exp (-((2 * k : ℝ) : EReal) * V ((chartAt F (T p)).symm w))
  let K : ENNReal := ENNReal.ofReal (Real.exp (2 * k * C)) * (ENNReal.ofReal c)⁻¹
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hc0)
  have hinj : Set.InjOn (inCharts T p) (ball (chartAt F p p) r) := fun w hw w' hw' h => by
    rw [← hleft w (hball w hw).1.1.1 (hball w hw).1.1.2.1,
      ← hleft w' (hball w' hw').1.1.1 (hball w' hw').1.1.2.1, h]
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (s := ball (chartAt F p p) r) isOpen_ball.measurableSet
    (fun w hw => ((hreal (hball w hw).1.1.2.2).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj hh
  have hpt : ∀ w ∈ ball (chartAt F p p) r,
      ENNReal.ofReal (‖(f ∘ T) ((chartAt F p).symm w)‖ ^ 2) *
        EReal.exp (-((2 * k : ℝ) : EReal) * V ((chartAt F p).symm w)) ≤
      K * (ENNReal.ofReal |(fderiv ℝ (inCharts T p) w).det| * hh (inCharts T p w)) := fun w hw => by
    have h1 : (chartAt F (T p)).symm (inCharts T p w) = T ((chartAt F p).symm w) :=
      (chartAt F (T p)).left_inv (hball w hw).1.1.2.1
    have h2 := exp_weight_le k (hV ((chartAt F p).symm w))
    have h3 : 1 ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal |(fderiv ℝ (inCharts T p) w).det| := by
      rw [← ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top]
      gcongr
      exact (hball w hw).1.2.le
    simp only [hh, h1, Function.comp_apply]
    refine (mul_le_mul_right h2 _).trans ?_
    refine (le_mul_of_one_le_left zero_le h3).trans (le_of_eq ?_)
    simp only [K]
    ring
  calc weightIntegral V k p (f ∘ T) (ball (chartAt F p p) r)
      ≤ ∫⁻ w in ball (chartAt F p p) r,
          K * (ENNReal.ofReal |(fderiv ℝ (inCharts T p) w).det| * hh (inCharts T p w)) ∂μ :=
        setLIntegral_mono' isOpen_ball.measurableSet hpt
    _ = K * ∫⁻ w in inCharts T p '' ball (chartAt F p p) r, hh w ∂μ := by
        rw [lintegral_const_mul' K _ hK, hchange]
    _ ≤ K * ∫⁻ w in N, hh w ∂μ := by
        gcongr
        rintro _ ⟨w, hw, rfl⟩
        exact (hball w hw).2
    _ < ⊤ := ENNReal.mul_lt_top hK.lt_top hint

end Biholomorphic

/-! ### The pullback of the reference form -/

section Reference

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ}

/-- An element of the complex torus changes the reference form by `dd^c` of a smooth function. -/
private theorem exists_pullback_ref (D : KahlerTorus E M r) (z : Fin r → ℂ) :
    ∃ h : SmoothFun E M, ∀ hz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.T.act z),
      SmoothForm.mpullback (D.T.act z) hz D.ω₀ = D.ω₀ + ddc h := by
  have := D.connected
  obtain ⟨u, -, -, hu, -⟩ := KahlerTorus.exists_orbitPotential D fun i => (z i).im
  let a : Fin r → ℝ := fun i => (z i).re
  let b : Fin r → ℝ := (1 : ℝ) • fun i => (z i).im
  have hs : D.T.act z = D.T.real a ∘ D.T.imag b := by
    funext x
    rw [Function.comp_apply, TorusAction.real, TorusAction.imag, ← D.T.act_add]
    congr 1
    funext i
    simp only [a, b, Pi.add_apply, one_smul]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (z i)).symm
  have ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.T.real a) := D.T.contMDiff_act_real _
  have hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.T.imag b) := D.T.contMDiff_act_real _
  refine ⟨u 1, fun hz => ?_⟩
  have key : ∀ (S : M → M) (hS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ S), S = D.T.real a ∘ D.T.imag b →
      SmoothForm.mpullback S hS D.ω₀ = D.ω₀ + ddc (u 1) := by
    rintro _ hS rfl
    refine SmoothBundleForm.ext_eval₂ fun x v w => ?_
    rw [SmoothForm.eval₂_mpullback]
    have hc : ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a ∘ D.T.imag b) x v =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real a) (D.T.imag b x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag b) x v) := fun v =>
      mfderiv_comp_apply x (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) v
    refine Eq.trans ?_ ((D.preserves a (D.T.imag b x) _ _).trans (hu 1 x v w).symm)
    exact congrArg₂ (fun v w => D.ω₀.eval₂ (D.T.real a (D.T.imag b x)) v w) (hc v) (hc w)
  exact key _ hz hs

end Reference

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-! ### The lift of the complex group -/

namespace Model

omit [T2Space M] [CompactSpace M]

variable (𝒴 : Model D)

private theorem hol_lift (z : Fin r → ℂ) (s : ℂ) :
    ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.lift z s) :=
  𝒴.lift_holomorphic.comp
    ((contMDiff_const (c := ((z, s) : (Fin r → ℂ) × ℂ))).prodMk contMDiff_id)

private theorem lift_zero (y : 𝒴.Y) : 𝒴.lift 0 0 y = y := by
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central (𝒴.hol_lift 0 0).continuous
    continuous_id fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  simp [𝒴.lift_point, D.T.act_zero]

private theorem lift_add (z z' : Fin r → ℂ) (s s' : ℂ) (y : 𝒴.Y) :
    𝒴.lift (z + z') (s + s') y = 𝒴.lift z s (𝒴.lift z' s' y) := by
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central (𝒴.hol_lift (z + z') (s + s')).continuous
    ((𝒴.hol_lift z s).continuous.comp (𝒴.hol_lift z' s').continuous) fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  simp only [Function.comp_apply, 𝒴.lift_point, D.T.act_add]
  rw [← mul_assoc, ← Complex.exp_add, neg_add]

private theorem lift_neg_lift (z : Fin r → ℂ) (s : ℂ) (y : 𝒴.Y) :
    𝒴.lift (-z) (-s) (𝒴.lift z s y) = y := by
  rw [← lift_add, neg_add_cancel, neg_add_cancel, lift_zero]

private theorem lift_lift_neg (z : Fin r → ℂ) (s : ℂ) (y : 𝒴.Y) :
    𝒴.lift z s (𝒴.lift (-z) (-s) y) = y := by
  rw [← lift_add, add_neg_cancel, add_neg_cancel, lift_zero]

private theorem not_central_point (x : M) (l : ℂ) : ¬𝒴.Central (𝒴.point x l) := by
  by_cases hl : l = 0 <;> simp [SncModel.Central, 𝒴.base_point, hl]

private theorem not_central_lift {y : 𝒴.Y} (hy : ¬𝒴.Central y) (z : Fin r → ℂ) (s : ℂ) :
    ¬𝒴.Central (𝒴.lift z s y) := by
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  rw [𝒴.lift_point]
  exact 𝒴.not_central_point _ _

private theorem central_lift {y : 𝒴.Y} (hy : 𝒴.Central y) (z : Fin r → ℂ) (s : ℂ) :
    𝒴.Central (𝒴.lift z s y) := by
  by_contra h
  have h1 := 𝒴.not_central_lift h (-z) (-s)
  rw [lift_neg_lift] at h1
  exact h1 hy

/-- The one-parameter group `t ↦ (t z, e^{t σ})`. -/
private def flow (z : Fin r → ℂ) (σ t : ℂ) (y : 𝒴.Y) : 𝒴.Y := 𝒴.lift (t • z) (t * σ) y

private theorem flow_zero (z : Fin r → ℂ) (σ : ℂ) (y : 𝒴.Y) : 𝒴.flow z σ 0 y = y := by
  simp [flow, lift_zero]

private theorem flow_add (z : Fin r → ℂ) (σ t t' : ℂ) (y : 𝒴.Y) :
    𝒴.flow z σ (t + t') y = 𝒴.flow z σ t (𝒴.flow z σ t' y) := by
  simp only [flow, ← lift_add, add_smul, add_mul]

private theorem flow_holomorphic (z : Fin r → ℂ) (σ : ℂ) :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞ fun p : ℂ × 𝒴.Y => 𝒴.flow z σ p.1 p.2 := by
  have h1 : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, Fin r → ℂ) ∞ fun p : ℂ × 𝒴.Y => p.1 • z :=
    ContMDiff.comp (g := fun t : ℂ => t • z) (I' := 𝓘(ℂ, ℂ))
      (contDiff_id.smul contDiff_const).contMDiff contMDiff_fst
  have h2 : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ fun p : ℂ × 𝒴.Y => p.1 * σ :=
    ContMDiff.comp (g := fun t : ℂ => t * σ) (I' := 𝓘(ℂ, ℂ))
      (contDiff_id.mul contDiff_const).contMDiff contMDiff_fst
  exact 𝒴.lift_holomorphic.comp ((h1.prodMk h2).prodMk contMDiff_snd)

private theorem central_flow {y : 𝒴.Y} (hy : 𝒴.Central y) (z : Fin r → ℂ) (σ t : ℂ) :
    𝒴.Central (𝒴.flow z σ t y) := 𝒴.central_lift hy _ _

private theorem flow_differentiableAt (y : 𝒴.Y) (i : 𝒴.ι) (z : Fin r → ℂ) (σ : ℂ) (q : 𝒴.Y) {t : ℂ}
    (ht : 𝒴.flow z σ t q ∈ (𝒴.chart y).source) :
    DifferentiableAt ℂ (fun t : ℂ => 𝒴.localEqn y i (𝒴.flow z σ t q)) t := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞ (fun t : ℂ => (t, q)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h2 := (𝒴.toSncModel.localEqn_contMDiffAt y i ht).comp t
    (ContMDiffAt.comp t ((𝒴.flow_holomorphic z σ).contMDiffAt (x := (t, q))) h1)
  exact h2.contDiffAt.differentiableAt (by simp)

open SncModel in
/-- A point of a component stays in the component for small times. The proof is the one of
`eventually_mem_comp` in `TorusLift`. -/
private theorem eventually_flow_mem_comp (z : Fin r → ℂ) (σ : ℂ) {i : 𝒴.ι} {y : 𝒴.Y}
    (hy : y ∈ 𝒴.comp i) : ∀ᶠ s : ℂ in 𝓝 0, 𝒴.flow z σ s y ∈ 𝒴.comp i := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hcont : Tendsto (fun p : ℂ × (E × ℂ) => 𝒴.flow z σ p.1 (𝒴.pt y p.2)) (𝓝 (0, 0)) (𝓝 y) := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => (p.1, 𝒴.pt y p.2)) (𝓝 (0, 0)) (𝓝 (0, y)) :=
      (continuous_fst.tendsto _).prodMk_nhds ((𝒴.pt_tendsto y).comp (continuous_snd.tendsto _))
    have h4 := ((𝒴.flow_holomorphic z σ).continuous.tendsto (0, y)).comp h1
    rw [𝒴.flow_zero] at h4
    exact h4
  have hsrc : ∀ᶠ p : ℂ × (E × ℂ) in 𝓝 (0, 0),
      𝒴.flow z σ p.1 (𝒴.pt y p.2) ∈ (𝒴.chart y).source ∧ 𝒴.pt y p.2 ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y p.2) = 𝒴.eqn y i p.2 := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => p.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hcont.eventually ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2),
      h1.eventually (𝒴.eventually_pt y), h1.eventually (𝒴.eventually_localEqn_pt y)] with p h2 h3 h4
    exact ⟨h2, h3.1, h4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsrc
  have hball' : ∀ s ∈ Metric.ball (0 : ℂ) δ, ∀ v ∈ Metric.ball (0 : E × ℂ) δ,
      𝒴.flow z σ s (𝒴.pt y v) ∈ (𝒴.chart y).source ∧ 𝒴.pt y v ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := fun s hs v hv =>
    hball (s, v) (by rw [← ball_prod_same]; exact ⟨hs, hv⟩)
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun k => if k = i then 0 else 1
  have key : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ s ∈ Metric.ball (0 : ℂ) δ,
      𝒴.localEqn y i (𝒴.flow z σ s (𝒴.pt y (t • w))) = 0 := by
    have h1 := ((line_tendsto w).eventually (Metric.ball_mem_nhds 0 hδ)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    obtain ⟨-, hq, heq⟩ := hball' 0 (Metric.mem_ball_self hδ) _ ht
    set q := 𝒴.pt y (t • w) with hqdef
    have hqi : q ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_eq_zero_iff hc i hq, heq i hy, map_smul, hw i hy]
      simp
    have hqc : 𝒴.Central q := 𝒴.comp_subset i q hqi
    have hs1 : ∀ s ∈ Metric.ball (0 : ℂ) δ, 𝒴.flow z σ s q ∈ (𝒴.chart y).source :=
      fun s hs => (hball' s hs _ ht).1
    have hne : ∀ᶠ s : ℂ in 𝓝 0, ∀ k, k ≠ i → 𝒴.localEqn y k (𝒴.flow z σ s q) ≠ 0 := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k = i
      · exact Eventually.of_forall fun s h => absurd hk h
      have h2 := (𝒴.flow_differentiableAt y k z σ q (hs1 0 (Metric.mem_ball_self hδ))).continuousAt
      have h3 : 𝒴.localEqn y k (𝒴.flow z σ 0 q) ≠ 0 := by
        rw [𝒴.flow_zero]
        by_cases hyk : y ∈ 𝒴.comp k
        · rw [heq k hyk, map_smul, hw k hyk]
          simpa [hk] using ht0'
        · simp [SncModel.localEqn, hyk]
      exact (h2.eventually_ne h3).mono fun s hs _ => hs
    have hzero : (fun s : ℂ => 𝒴.localEqn y i (𝒴.flow z σ s q)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hne, Metric.ball_mem_nhds 0 hδ] with s h2 hs
      have h3 := (𝒴.central_iff hc (hs1 s hs)).1 (𝒴.central_flow hqc _ _ _)
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h3
      have h4 : 𝒴.localEqn y k (𝒴.flow z σ s q) = 0 := by
        by_contra h5
        exact pow_ne_zero _ h5 hk
      by_cases hki : k = i
      · subst hki; exact h4
      · exact absurd h4 (h2 k hki)
    have han : AnalyticOnNhd ℂ (fun s : ℂ => 𝒴.localEqn y i (𝒴.flow z σ s q))
        (Metric.ball 0 δ) :=
      DifferentiableOn.analyticOnNhd (fun s hs =>
        (𝒴.flow_differentiableAt y i z σ q (hs1 s hs)).differentiableWithinAt) Metric.isOpen_ball
    intro s hs
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ) hzero hs
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  have hs0 : 𝒴.flow z σ s y ∈ (𝒴.chart y).source := by
    simpa [pt_zero] using (hball' s hs 0 (Metric.mem_ball_self hδ)).1
  rw [← 𝒴.localEqn_eq_zero_iff hc i hs0]
  have hlim : Tendsto (fun t : ℂ => 𝒴.localEqn y i (𝒴.flow z σ s (𝒴.pt y (t • w)))) (𝓝[≠] 0)
      (𝓝 (𝒴.localEqn y i (𝒴.flow z σ s y))) :=
    ((𝒴.localEqn_contMDiffAt y i hs0).continuousAt.tendsto.comp
      (((𝒴.hol_lift _ _).continuous.tendsto y).comp
        ((𝒴.pt_tendsto y).comp (line_tendsto w)))).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (key.mono fun t ht => (ht s hs).symm))

/-- The complex group preserves each component of the central fibre. -/
private theorem lift_mem_comp (z : Fin r → ℂ) (σ : ℂ) {i : 𝒴.ι} {y : 𝒴.Y} (hy : y ∈ 𝒴.comp i) :
    𝒴.lift z σ y ∈ 𝒴.comp i := by
  have hT : IsClopen {s : ℂ | 𝒴.flow z σ s y ∈ 𝒴.comp i} := by
    have hline : Continuous fun s : ℂ => 𝒴.flow z σ s y :=
      (𝒴.flow_holomorphic z σ).continuous.comp (continuous_id.prodMk continuous_const)
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      have hc := 𝒴.central_flow (𝒴.comp_subset i y hy) z σ s
      have h1 : ∀ᶠ s' in 𝓝 s, 𝒴.flow z σ s' y ∈ (𝒴.chart (𝒴.flow z σ s y)).source :=
        hline.continuousAt.eventually_mem
          ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
      filter_upwards [h1] with s' hs' hmem
      exact hs ((𝒴.mem_comp_iff _ hc i _ hs').1 hmem).1
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      have h2 : Tendsto (fun s' : ℂ => s' - s) (𝓝 s) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (f := fun s' : ℂ => s' - s) s
      filter_upwards [h2.eventually (𝒴.eventually_flow_mem_comp z σ hs)] with s' hs'
      rwa [← flow_add, sub_add_cancel] at hs'
  have h1 : (1 : ℂ) ∈ {s : ℂ | 𝒴.flow z σ s y ∈ 𝒴.comp i} := by
    rw [hT.eq_univ ⟨0, by simpa [flow_zero] using hy⟩]
    trivial
  simpa [flow] using h1

open SncModel in
/-- The complex group multiplies the local equation of a component by a holomorphic function. -/
private theorem exists_factor_lift (z : Fin r → ℂ) (σ : ℂ) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) :
    ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧
      ∀ᶠ p in 𝓝 y, 𝒴.localEqn (𝒴.lift z σ y) i (𝒴.lift z σ p) = u p * 𝒴.localEqn y i p := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hc1 := 𝒴.central_lift hc z σ
  let P : E × ℂ → ℂ := fun v => 𝒴.localEqn (𝒴.lift z σ y) i (𝒴.lift z σ (𝒴.pt y v))
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have hsrc : ∀ᶠ p in 𝓝 y, 𝒴.lift z σ p ∈ (𝒴.chart (𝒴.lift z σ y)).source :=
    ((𝒴.hol_lift z σ).continuous.tendsto y).eventually
      ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
  have hP : ∀ᶠ v in 𝓝 (0 : E × ℂ), DifferentiableAt ℂ P v := by
    filter_upwards [(𝒴.pt_tendsto y).eventually hsrc, 𝒴.eventually_pt y] with v h1 h2
    have h4 := ContMDiffAt.comp v ((𝒴.hol_lift z σ).contMDiffAt (x := 𝒴.pt y v)) h2.2.2
    exact (ContMDiffAt.comp v (𝒴.localEqn_contMDiffAt (𝒴.lift z σ y) i h1)
      h4).contDiffAt.differentiableAt (by simp)
  have hPa : AnalyticAt ℂ P 0 := DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {a | DifferentiableAt ℂ P a}) (fun a ha => ha.differentiableWithinAt) hP
  have h0 : ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.eqn y i v = 0 → P v = 0 := by
    filter_upwards [(𝒴.pt_tendsto y).eventually hsrc, 𝒴.eventually_pt y,
      𝒴.eventually_localEqn_pt y] with v h1 h2 h3 h4
    have h5 : 𝒴.pt y v ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_eq_zero_iff hc i h2.1, h3 i hy]
      exact h4
    exact (𝒴.localEqn_eq_zero_iff hc1 i h1).2 (𝒴.lift_mem_comp _ _ h5)
  obtain ⟨g, hg, hfac⟩ := exists_division (l := 𝒴.eqn y i) (v₁ := w) (hw i hy) (map_zero _) hPa h0
  let κ : 𝒴.Y → E × ℂ := fun p => 𝒴.chart y p - 𝒴.chart y y
  have hκ : ∀ᶠ p in 𝓝 y, p ∈ (𝒴.chart y).source :=
    (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2
  have hκs : ∀ p ∈ (𝒴.chart y).source, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ κ p := fun p hp =>
    ContMDiffAt.comp p (I' := 𝓘(ℂ, E × ℂ)) (g := fun v : E × ℂ => v - 𝒴.chart y y)
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
      (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem y).1 hp)
  have hκt : Tendsto κ (𝓝 y) (𝓝 0) := by
    have h1 := (hκs y (𝒴.chart_mem y).2).continuousAt.tendsto
    simpa [κ] using h1
  refine ⟨g ∘ κ, ?_, ?_⟩
  · filter_upwards [hκ, hκt.eventually hg.eventually_analyticAt] with p h1 h2
    exact ContMDiffAt.comp p h2.contDiffAt.contMDiffAt (hκs p h1)
  · filter_upwards [hκ, hκt.eventually hfac] with p h1 h2
    have h3 : P (κ p) = 𝒴.localEqn (𝒴.lift z σ y) i (𝒴.lift z σ p) := by
      simp only [P, κ]
      rw [𝒴.pt_chart y h1]
    rw [← h3, h2]
    simp [κ, SncModel.localEqn, hy]

open SncModel in
/-- The complex group multiplies the local equation of a component by a nonvanishing holomorphic
function. -/
private theorem exists_unit_lift (z : Fin r → ℂ) (σ : ℂ) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) :
    ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
      ∀ᶠ p in 𝓝 y, 𝒴.localEqn (𝒴.lift z σ y) i (𝒴.lift z σ p) = u p * 𝒴.localEqn y i p := by
  by_cases hyi : y ∈ 𝒴.comp i
  swap
  · have h1 : 𝒴.lift z σ y ∉ 𝒴.comp i := fun h => hyi (by
      simpa [lift_neg_lift] using 𝒴.lift_mem_comp (-z) (-σ) h)
    exact ⟨fun _ => 1, Eventually.of_forall fun p => contMDiffAt_const, one_ne_zero,
      Eventually.of_forall fun p => by simp [SncModel.localEqn, hyi, h1]⟩
  obtain ⟨u, hu, hfac⟩ := 𝒴.exists_factor_lift z σ hyi
  obtain ⟨v, hv, hvfac⟩ := 𝒴.exists_factor_lift (-z) (-σ) (𝒴.lift_mem_comp z σ hyi)
  rw [lift_neg_lift] at hvfac
  refine ⟨u, hu, ?_, hfac⟩
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun _ => 1
  have hl : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 0) :=
    (SncModel.line_tendsto w).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℂ => 𝒴.pt y (t • w)) (𝓝[≠] 0) (𝓝 y) := (𝒴.pt_tendsto y).comp hl
  have h2 : Tendsto (fun t : ℂ => 𝒴.lift z σ (𝒴.pt y (t • w))) (𝓝[≠] 0) (𝓝 (𝒴.lift z σ y)) :=
    ((𝒴.hol_lift z σ).continuous.tendsto y).comp h1
  have h3 : Tendsto (fun t : ℂ => v (𝒴.lift z σ (𝒴.pt y (t • w))) * u (𝒴.pt y (t • w)))
      (𝓝[≠] 0) (𝓝 (v (𝒴.lift z σ y) * u y)) :=
    (hv.self_of_nhds.continuousAt.tendsto.comp h2).mul
      (hu.self_of_nhds.continuousAt.tendsto.comp h1)
  have h4 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      1 = v (𝒴.lift z σ (𝒴.pt y (t • w))) * u (𝒴.pt y (t • w)) := by
    filter_upwards [h1.eventually hfac, h2.eventually hvfac,
      hl.eventually (𝒴.eventually_localEqn_pt y), self_mem_nhdsWithin] with t a1 a2 a3 a4
    have a5 : 𝒴.localEqn y i (𝒴.pt y (t • w)) = t := by
      rw [a3 i hyi, map_smul, hw i hyi]
      simp
    rw [lift_neg_lift, a5, a1, a5] at a2
    have a6 : t ≠ 0 := a4
    refine mul_right_cancel₀ a6 ?_
    rw [one_mul, mul_assoc]
    exact a2
  have h5 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' h4)
  intro h6
  rw [h6, mul_zero] at h5
  exact zero_ne_one h5

end Model

omit [CompactSpace M] in
private theorem Model.toM_lift (𝒴 : Model D) (z : Fin r → ℂ) (s : ℂ) :
    𝒴.toM ∘ 𝒴.lift z s = D.T.act z ∘ 𝒴.toM := by
  refine Continuous.ext_on 𝒴.dense_not_central
    (𝒴.toM_holomorphic.continuous.comp (𝒴.hol_lift z s).continuous)
    ((D.T.contMDiff_act z).continuous.comp 𝒴.toM_holomorphic.continuous) fun y hy => ?_
  obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hy
  simp [𝒴.lift_point, 𝒴.toM_point]

omit [T2Space M] [CompactSpace M] in
private theorem Model.isOpen_not_central (𝒴 : Model D) : IsOpen {y | ¬𝒴.Central y} :=
  isOpen_compl_singleton.preimage 𝒴.base_continuous

omit [T2Space M] [CompactSpace M] in
private theorem Model.logDiv_eq (𝒴 : Model D) (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : y ∈ 𝒴.comp i <;> simp [SncModel.localEqn, hi]

omit [T2Space M] [CompactSpace M] in
/-- The complex group changes the logarithm of a vertical divisor by a smooth function. -/
private theorem Model.exists_logDiv_lift (𝒴 : Model D) (d : 𝒴.ι → ℝ) (z : Fin r → ℂ) (s : ℂ)
    {y : 𝒴.Y} (hy : 𝒴.Central y) :
    ∃ H : 𝒴.Y → ℝ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ H p) ∧
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p →
        𝒴.logDiv d (𝒴.lift z s y) (𝒴.lift z s p) = 𝒴.logDiv d y p + H p := by
  choose u hu hu0 hfac using 𝒴.exists_unit_lift z s hy
  have hne : ∀ᶠ p in 𝓝 y, ∀ i, u i p ≠ 0 :=
    eventually_all.2 fun i => (hu i).self_of_nhds.continuousAt.eventually_ne (hu0 i)
  refine ⟨fun p => ∑ i, d i * Real.log ‖u i p‖, ?_, ?_⟩
  · filter_upwards [eventually_all.2 hu, hne] with p h1 h2
    refine ContMDiffAt.sum fun i _ => ?_
    have h3 : ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℂ) ∞ (u i) p := by
      simpa only [modelWithCornersSelf_restrictScalars] using (h1 i).restrictScalars ℝ
    have h4 : ContDiffAt ℝ ∞ (fun c : ℂ => d i * Real.log ‖c‖) (u i p) :=
      contDiffAt_const.mul ((contDiffAt_norm ℝ (h2 i)).log (norm_ne_zero_iff.2 (h2 i)))
    exact ContMDiffAt.comp (g := fun c : ℂ => d i * Real.log ‖c‖) p h4.contMDiffAt h3
  · filter_upwards [eventually_all.2 hfac, hne,
      (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2] with p h1 h2 h3 h4
    rw [𝒴.logDiv_eq, 𝒴.logDiv_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : 𝒴.localEqn y i p ≠ 0 := fun h0 =>
      h4 (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hy i h3).1 h0))
    rw [h1 i, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h2 i)) (norm_ne_zero_iff.2 hm)]
    ring

/-- An element of the complex group changes a closed form with a potential relative to a multiple of `ω`
by `dd^c` of a smooth function. -/
theorem Model.exists_pullback_eq (𝒴 : Model D) {a : ℝ} {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential (a • D.ω₀) Θ g d) (z : Fin r → ℂ) (s : ℂ) :
    ∃ f : SmoothFun (E × ℂ) 𝒴.Y, ∀ y (p q : E × ℂ),
      Θ.eval₂ (𝒴.lift z s y) (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (𝒴.lift z s) y p)
        (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (𝒴.lift z s) y q) = (Θ + ddc f).eval₂ y p q := by
  have hG := 𝒴.hol_lift z s
  have hGR := real_of_hol hG
  obtain ⟨h₀, hh₀⟩ := exists_pullback_ref D z
  -- the function off the central fibre
  let f₀ : 𝒴.Y → ℝ := fun p => a * h₀ (𝒴.toM p) + g (𝒴.lift z s p) - g p
  have hloc : ∀ y, ∃ H : 𝒴.Y → ℝ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ H p) ∧
      ∀ᶠ p in 𝓝 y, p ∈ {y | ¬𝒴.Central y} → f₀ p = H p := by
    intro y
    by_cases hy : 𝒴.Central y
    · obtain ⟨G₁, hG₁⟩ := h.near_centre _ (𝒴.central_lift hy z s)
      obtain ⟨G₂, hG₂⟩ := h.near_centre y hy
      obtain ⟨H, hH, hH'⟩ := 𝒴.exists_logDiv_lift d z s hy
      refine ⟨fun p => (a • pull 𝒴.toM_holomorphic h₀ + pull hG G₁ - G₂ :
        SmoothFun (E × ℂ) 𝒴.Y) p - H p, ?_, ?_⟩
      · filter_upwards [hH] with p hp
        exact (ContMDiff.contMDiffAt (ContMDiffMap.contMDiff _)).sub hp
      · filter_upwards [(hG.continuous.tendsto y).eventually hG₁, hG₂, hH'] with p h1 h2 h3 h4
        change a * h₀ (𝒴.toM p) + g (𝒴.lift z s p) - g p =
          (a * h₀ (𝒴.toM p) + G₁ (𝒴.lift z s p) - G₂ p) - H p
        rw [h1 (𝒴.not_central_lift h4 z s), h2 h4, h3 h4]
        ring
    · obtain ⟨G₁, hG₁, -⟩ := h.off_centre _ (𝒴.not_central_lift hy z s)
      obtain ⟨G₂, hG₂, -⟩ := h.off_centre y hy
      refine ⟨(a • pull 𝒴.toM_holomorphic h₀ + pull hG G₁ - G₂ : SmoothFun (E × ℂ) 𝒴.Y),
        Eventually.of_forall fun p => (ContMDiffMap.contMDiff _).contMDiffAt, ?_⟩
      filter_upwards [(hG.continuous.tendsto y).eventually hG₁, hG₂] with p h1 h2 _
      change a * h₀ (𝒴.toM p) + g (𝒴.lift z s p) - g p =
        a * h₀ (𝒴.toM p) + G₁ (𝒴.lift z s p) - G₂ p
      rw [h1, h2]
  obtain ⟨f, hf⟩ := exists_smooth_extension 𝒴.dense_not_central hloc
  refine ⟨f, ?_⟩
  -- the pullback of the reference form
  have hactR := D.T.contMDiff_act_real z
  have href : SmoothForm.mpullback (𝒴.lift z s) hGR
      (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real (a • D.ω₀)) =
      SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real (a • D.ω₀) +
        ddc (a • pull 𝒴.toM_holomorphic h₀) := by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq hGR 𝒴.toM_contMDiff_real 𝒴.toM_contMDiff_real
      hactR (𝒴.toM_lift z s), map_smul, map_smul, map_smul, hh₀ hactR, map_add, smul_add, ddc_smul,
      ← ddc_pull 𝒴.toM_holomorphic]
  have hform : SmoothForm.mpullback (𝒴.lift z s) hGR Θ = Θ + ddc f := by
    refine SmoothBundleForm.eq_of_forall_mem_dense 𝒴.dense_not_central fun y hy => ?_
    refine SmoothBundleForm.apply_eq_of_eval₂_eq fun p q => ?_
    obtain ⟨G₁, hG₁, hΘ₁⟩ := h.off_centre _ (𝒴.not_central_lift hy z s)
    obtain ⟨G₂, hG₂, hΘ₂⟩ := h.off_centre y hy
    have hfy : f =ᶠ[𝓝 y] (a • pull 𝒴.toM_holomorphic h₀ + pull hG G₁ - G₂ :
        SmoothFun (E × ℂ) 𝒴.Y) := by
      filter_upwards [(hG.continuous.tendsto y).eventually hG₁, hG₂,
        𝒴.isOpen_not_central.mem_nhds hy] with p h1 h2 h3
      rw [hf p h3]
      change a * h₀ (𝒴.toM p) + g (𝒴.lift z s p) - g p =
        a * h₀ (𝒴.toM p) + G₁ (𝒴.lift z s p) - G₂ p
      rw [h1, h2]
    have e1 : (SmoothForm.mpullback (𝒴.lift z s) hGR Θ).eval₂ y p q =
        (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real (a • D.ω₀) +
          ddc (a • pull 𝒴.toM_holomorphic h₀) + ddc (pull hG G₁)).eval₂ y p q := by
      rw [← href, ← ddc_pull hG, ← map_add, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]
      exact hΘ₁ _ _
    have e2 := (SmoothBundleForm.eval₂_add Θ (ddc f) y p q).trans
      (congrArg₂ (· + ·) (hΘ₂ p q) (ddc_congr hfy p q))
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_add _ _ y p q)
    congr 1
    rw [ddc_sub, ddc_add]
    abel
  intro y p q
  rw [← hform]
  exact (SmoothForm.eval₂_mpullback (𝒴.lift z s) hGR Θ y p q).symm

/-- The multiplier ideals of the minimal potential are preserved by the complex group. -/
theorem Model.preserved_minimalIdeal (𝒴 : Model D) {a : ℝ} {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential (a • D.ω₀) Θ g d) {k : ℕ}
    {I : HolIdeal (E × ℂ) 𝒴.Y} (hI : IsMinimalIdeal Θ k I) (z : Fin r → ℂ) (s : ℂ) :
    I.Preserved (𝒴.lift z s) := by
  have hG := 𝒴.hol_lift z s
  obtain ⟨f, hf⟩ := 𝒴.exists_pullback_eq h z s
  have hform : SmoothForm.mpullback (𝒴.lift z s) (real_of_hol hG) Θ = Θ + ddc f :=
    SmoothBundleForm.ext_eval₂ fun y p q =>
      (SmoothForm.eval₂_mpullback (𝒴.lift z s) (real_of_hol hG) Θ y p q).trans (hf y p q)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    f.contMDiff.continuous.continuousOn
  have hV := minimalPotential_le hG (𝒴.hol_lift (-z) (-s)).continuous (𝒴.lift_neg_lift z s)
    (𝒴.lift_lift_neg z s) hform fun y => hB y (Set.mem_univ y)
  intro y F hF
  obtain ⟨hhol, N, hN, hint⟩ := (hI _ _).1 hF
  refine (hI _ _).2 ⟨?_, weightIntegral_pullback hG (𝒴.hol_lift (-z) (-s)) (𝒴.lift_neg_lift z s) hV k
    y F hN hint⟩
  filter_upwards [(hG.continuous.tendsto y).eventually hhol] with q hq
  exact ContMDiffAt.comp q hq hG.contMDiffAt

end WeightedYTD
