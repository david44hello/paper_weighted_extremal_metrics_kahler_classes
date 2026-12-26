/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonKahler
import all WeightedYTD.Proofs.FujitaIdeal
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Submean inequalities and removable singularities

A function on a ball of a complex vector space that satisfies the submean inequality on small circles
satisfies it on all holomorphic discs in the ball. If the inequality is known only off the zeros of a
holomorphic function `τ`, and the value at a zero of `τ` is a limit of values off the zeros, then it holds on
all circles in complex lines.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff TauCeti.ComplexManifold ComplexConjugate

namespace WeightedYTD

universe u

section Submean

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The submean inequality at `w` on small circles in complex lines. -/
def LocSub (v : F → EReal) (w : F) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ c : F, ‖c‖ < r → ∀ φ : ℝ → ℝ, Continuous φ →
    (∀ t : ℝ, v (w + Complex.exp (Complex.I * t) • c) ≤ φ t) →
      v w ≤ (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal)

/-- The mean of `log |m|` over a circle around which `m` has no zeros. -/
private theorem mean_log {m : ℂ → ℂ} (hm : AnalyticOnNhd ℂ m (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, m ζ ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, Real.log ‖m (Complex.exp (Complex.I * t))‖ =
      Real.log ‖m 0‖ := by
  have h1 := AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (R := 1) (c := 0) (g := m)
    (by simpa using hm) (by simpa using h0)
  rw [← h1, Real.circleAverage, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [circleMap, mul_comm Complex.I]

/-- Adding a multiple of the logarithm of a holomorphic function without zeros. -/
theorem LocSub.add_log {v : F → EReal} {w : F} (h : LocSub v w) {m : F → ℂ}
    (hm : ∀ᶠ x in 𝓝 w, DifferentiableAt ℂ m x) (hm0 : m w ≠ 0) (s : ℝ) :
    LocSub (fun x => ((s * Real.log ‖m x‖ : ℝ) : EReal) + v x) w := by
  obtain ⟨r, hr, hsub⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hm.and (hm.self_of_nhds.continuousAt.eventually_ne hm0))
  refine ⟨min r δ, lt_min hr hδ, fun c hc φ hφ hle => ?_⟩
  have hmem : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → w + ζ • c ∈ ball w δ := fun ζ hζ => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hζ).trans_lt (hc.trans_le (min_le_right _ _))
  have hexp : ∀ t : ℝ, ‖Complex.exp (Complex.I * t)‖ ≤ 1 := fun t => by simp [Complex.norm_exp]
  have hd : ∀ ζ ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ (fun ζ : ℂ => m (w + ζ • c)) ζ :=
    fun ζ hζ => DifferentiableAt.comp (g := m) ζ (hball _ (hmem ζ (by simpa using hζ))).1 (by fun_prop)
  have hopen : IsOpen {ζ : ℂ | w + ζ • c ∈ ball w δ} :=
    isOpen_ball.preimage (by fun_prop : Continuous fun ζ : ℂ => w + ζ • c)
  have han : AnalyticOnNhd ℂ (fun ζ : ℂ => m (w + ζ • c)) (closedBall 0 1) := fun ζ hζ => by
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ => m (w + ζ • c)) {ζ : ℂ | w + ζ • c ∈ ball w δ} :=
      fun η hη => (DifferentiableAt.comp (g := m) η (hball _ hη).1
        (by fun_prop)).differentiableWithinAt
    exact h1.analyticAt (hopen.mem_nhds (hmem ζ (by simpa using hζ)))
  have hmean := mean_log han fun ζ hζ => (hball _ (hmem ζ (by simpa using hζ))).2
  simp only [zero_smul, add_zero] at hmean
  have hlog : Continuous fun t : ℝ => Real.log ‖m (w + Complex.exp (Complex.I * t) • c)‖ := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 := hball _ (hmem _ (hexp t))
    refine (ContinuousAt.norm ?_).log (norm_ne_zero_iff.2 h1.2)
    exact ContinuousAt.comp (g := m) (f := fun t : ℝ => w + Complex.exp (Complex.I * t) • c)
      h1.1.continuousAt (by fun_prop)
  have h2 := hsub c (hc.trans_le (min_le_left _ _))
    (fun t => φ t - s * Real.log ‖m (w + Complex.exp (Complex.I * t) • c)‖)
    (hφ.sub (continuous_const.mul hlog)) fun t => by
      have h3 := hle t
      rw [EReal.coe_sub]
      refine EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)) |>.2 ?_
      rwa [add_comm]
  have h5 : ∫ t in (0 : ℝ)..2 * Real.pi,
      (φ t - s * Real.log ‖m (w + Complex.exp (Complex.I * t) • c)‖) =
        (∫ t in (0 : ℝ)..2 * Real.pi, φ t) -
          s * ∫ t in (0 : ℝ)..2 * Real.pi, Real.log ‖m (w + Complex.exp (Complex.I * t) • c)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_sub (hφ.intervalIntegrable _ _)
      ((continuous_const.mul hlog).intervalIntegrable _ _)
  rw [h5, mul_sub, mul_left_comm, hmean, EReal.coe_sub] at h2
  have h4 := EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)) |>.1 h2
  rwa [add_comm] at h4

theorem LocSub.congr {v v' : F → EReal} {w : F} (h : LocSub v w) (hv : v =ᶠ[𝓝 w] v') : LocSub v' w := by
  obtain ⟨r, hr, hsub⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hv
  refine ⟨min r δ, lt_min hr hδ, fun c hc φ hφ hle => ?_⟩
  rw [← hball w (mem_ball_self hδ)]
  refine hsub c (hc.trans_le (min_le_left _ _)) φ hφ fun t => ?_
  rw [hball _ ?_]
  · exact hle t
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    have h1 : ‖Complex.exp (Complex.I * t)‖ = 1 := by simp [Complex.norm_exp]
    rw [h1, one_mul]
    exact hc.trans_le (min_le_right _ _)

variable [FiniteDimensional ℂ F]

/-- The maximum principle of `le_re_of_disc` for a function with the submean inequality on small circles,
whose radius depends on the centre. -/
private theorem le_re_of_disc_loc {v : F → ℝ} {w₁ : F} {δ : ℝ}
    (husc : UpperSemicontinuousOn v (closedBall w₁ δ))
    (hsub : ∀ w ∈ ball w₁ δ, ∃ r : ℝ, 0 < r ∧ ∀ c : F, ‖c‖ < r → ∀ φ : ℝ → ℝ, Continuous φ →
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
  obtain ⟨r₀, hr₀, hsub₀⟩ := hsub w (by rwa [mem_ball_iff_norm])
  let c : F := deriv γ ζ
  let R : ℂ → F := fun η => γ (ζ + η) - γ ζ - η • c
  let d : F := w - γ ζ
  let P : ℂ → ℂ := fun η => Q (ζ + η) - Q ζ - 2 * K * inner ℂ (L d) (L (R η)) - 2 * ε * (conj ζ * η)
  have hζd : DifferentiableAt ℂ γ ζ := hγ ζ (by simpa using hζ.le)
  have hR0 : R 0 = 0 := by simp [R]
  have hP0 : (P 0).re = 0 := by simp [P, hR0]
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ρ < 1 - ‖ζ‖ ∧ ρ * ‖c‖ < δ - ‖w - w₁‖ ∧ ρ * ‖c‖ < r₀ ∧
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
    have h2 : ∀ a : ℝ, 0 < a → ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ * ‖c‖ < a := fun a ha => by
      have h3 : Tendsto (fun ρ : ℝ => ρ * ‖c‖) (𝓝 0) (𝓝 (0 * ‖c‖)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h3
      exact nhdsWithin_le_nhds (h3.eventually_lt_const ha)
    filter_upwards [self_mem_nhdsWithin, h2 _ (sub_pos.2 hw), h2 _ hr₀,
      nhdsWithin_le_nhds (gt_mem_nhds hr),
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 hζ))] with ρ h3 h4 h40 h5 h6
    refine ⟨h3, h6, h4, h40, fun η hη => ?_⟩
    have h7 : ‖L (R η)‖ ≤ θ * ‖η‖ := hr' (by rwa [dist_zero_right, hη])
    calc K * ‖L (R η)‖ ^ 2 ≤ K * (θ * ‖η‖) ^ 2 := by gcongr
      _ = K * θ ^ 2 * ρ ^ 2 := by rw [hη]; ring
      _ ≤ ε / 2 * ρ ^ 2 := by gcongr
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ4, hρ3⟩ := hsmall.exists
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hw
  have hin : ∀ η : ℂ, ‖η‖ ≤ ρ → ζ + η ∈ closedBall (0 : ℂ) 1 := fun η hη => by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith)
  refine local_step (f := fun t => v (w + Complex.exp (Complex.I * t) • ((ρ : ℂ) • c)))
    (a := v w) (ε := ε / 2 * ρ ^ 2) hρ (by positivity) (P := P) (fun η hη => ?_) hP0
    (hsub₀ _ ?_) fun t => ?_
  · have h1 : DifferentiableAt ℂ (fun η => γ (ζ + η)) η :=
      DifferentiableAt.comp (g := γ) η (hγ _ (hin η (by simpa using hη))) (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun η => L (R η)) η :=
      L.differentiableAt.comp η ((h1.sub_const _).sub (differentiableAt_id.smul_const c))
    have h3 : DifferentiableAt ℂ (fun η => inner ℂ (L d) (L (R η))) η :=
      ((innerSL ℂ (L d)).differentiableAt).comp η h2
    have h4 : DifferentiableAt ℂ (fun η => Q (ζ + η)) η := (hQ _).comp η (by fun_prop)
    fun_prop
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact hρ4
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

/-- An upper bound near one period extends to an upper bound on the line with the same mean. -/
private theorem exists_extend_bound {f : ℝ → EReal} {φ : ℝ → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ t, f t ≤ B) (hf : ∀ t ∈ Set.Icc (-1) (2 * Real.pi + 1), f t ≤ φ t) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ t, f t ≤ χ t) ∧
      ∫ t in (0 : ℝ)..2 * Real.pi, χ t = ∫ t in (0 : ℝ)..2 * Real.pi, φ t := by
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ t ∈ Set.Icc (-1) (2 * Real.pi + 1), m ≤ φ t := by
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2 * Real.pi + 1)).bddBelow_image
      hφ.continuousOn
    exact ⟨m, fun t ht => hm ⟨t, ht, rfl⟩⟩
  let N : ℝ := max 0 (B - m)
  let κ : ℝ → ℝ := fun t => max (-1) (min (2 * Real.pi + 1) t)
  let ρ : ℝ → ℝ := fun t => max 0 (max (-t) (t - 2 * Real.pi))
  have hκ : ∀ t, κ t ∈ Set.Icc (-1) (2 * Real.pi + 1) := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hκ' : ∀ t ∈ Set.Icc (-1) (2 * Real.pi + 1), κ t = t := fun t ht => by
    simp only [κ]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hN : 0 ≤ N := le_max_left _ _
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => le_max_left _ _
  refine ⟨fun t => φ (κ t) + N * ρ t, by fun_prop, fun t => ?_, ?_⟩
  · by_cases ht : t ∈ Set.Icc (-1) (2 * Real.pi + 1)
    · refine (hf t ht).trans (EReal.coe_le_coe_iff.2 ?_)
      change φ t ≤ φ (κ t) + N * ρ t
      rw [hκ' t ht]
      linarith [mul_nonneg hN (hρ0 t)]
    · refine (hB t).trans (EReal.coe_le_coe_iff.2 ?_)
      have h1 : 1 ≤ ρ t := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · exact le_trans (by linarith) ((le_max_left (-t) (t - 2 * Real.pi)).trans (le_max_right _ _))
        · exact le_trans (by linarith) ((le_max_right (-t) (t - 2 * Real.pi)).trans (le_max_right _ _))
      have h2 : N ≤ N * ρ t := le_mul_of_one_le_right hN h1
      linarith [hm _ (hκ t), le_max_right 0 (B - m)]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hpi.le] at ht
    have h1 : ρ t = 0 := max_eq_left (max_le (by linarith [ht.1]) (by linarith [ht.2]))
    change φ (κ t) + N * ρ t = φ t
    rw [h1, hκ' t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_zero, add_zero]

/-- The submean inequality on holomorphic discs from the inequality on small circles. -/
theorem submean_disc_loc {v : F → EReal} {w₁ : F} {δ : ℝ} (htop : ∀ w, v w ≠ ⊤)
    (husc : UpperSemicontinuousOn v (closedBall w₁ δ))
    (hsub : ∀ w ∈ ball w₁ δ, v w ≠ ⊥ → LocSub v w)
    {γ : ℂ → F} (hγ : ∀ ζ ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ γ ζ)
    (hγm : ∀ ζ ∈ closedBall (0 : ℂ) 1, γ ζ ∈ ball w₁ δ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hle : ∀ t : ℝ, v (γ (Complex.exp (Complex.I * t))) ≤ φ t) :
    v (γ 0) ≤ (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  rw [EReal.coe_lt_coe_iff] at hx1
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
  have hN' : ∀ (w c : F) (χ : ℝ → ℝ), Continuous χ →
      (∀ t : ℝ, vN (w + Complex.exp (Complex.I * t) • c) ≤ χ t) →
        N ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, χ t := fun w c χ hχ hχ' => by
    have h1 : ∫ _ in (0 : ℝ)..2 * Real.pi, N ≤ ∫ t in (0 : ℝ)..2 * Real.pi, χ t :=
      intervalIntegral.integral_mono_on hpi.le (by simp) (hχ.intervalIntegrable _ _)
        fun t _ => ((hvN' _ _).1 (hχ' t)).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpi.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul] at h2
  have h := le_re_of_disc_loc husc' (fun w hw => by
    by_cases hb : v w = ⊥
    · exact ⟨1, one_pos, fun c _ χ hχ hχ' => (hvN' _ _).2 ⟨by rw [hb]; exact bot_le, hN' w c χ hχ hχ'⟩⟩
    · obtain ⟨r, hr, hr'⟩ := hsub w hw hb
      exact ⟨r, hr, fun c hc χ hχ hχ' => (hvN' _ _).2
        ⟨hr' c hc χ hχ fun t => ((hvN' _ _).1 (hχ' t)).1, hN' w c χ hχ hχ'⟩⟩)
    hγ hγm hQ fun ζ hζ => by
    have h1 : ζ = Complex.exp (Complex.I * Complex.arg ζ) := by
      have h2 := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul, mul_comm] at h2
      exact h2.symm
    have h2 := hQ1 (Complex.arg ζ)
    rwa [← h1] at h2
  exact absurd (((hvN' _ _).1 (h.trans hQ2)).1) (not_le.2 hx2)

/-- The submean inequality on circles whose centre is not a zero of `τ`. -/
private theorem submean_off {v : F → EReal} {τ : F → ℂ} {w₁ : F} {δ B : ℝ} (hB : ∀ w, v w ≤ B)
    (husc : UpperSemicontinuousOn v (closedBall w₁ δ))
    (hτ : ∀ w ∈ closedBall w₁ δ, DifferentiableAt ℂ τ w) (hτ1 : ∀ w ∈ closedBall w₁ δ, ‖τ w‖ ≤ 1)
    (hsub : ∀ w ∈ ball w₁ δ, τ w ≠ 0 → LocSub v w) {w c : F}
    (hm : ∀ ζ ∈ closedBall (0 : ℂ) 1, w + ζ • c ∈ ball w₁ δ) (h0 : τ w ≠ 0) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hle : ∀ t : ℝ, v (w + Complex.exp (Complex.I * t) • c) ≤ φ t) :
    v w ≤ (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal) := by
  classical
  have htop : ∀ x, v x ≠ ⊤ := fun x => ((hB x).trans_lt (EReal.coe_lt_top B)).ne
  have key : ∀ ε : ℝ, 0 < ε → ((ε * Real.log ‖τ w‖ : ℝ) : EReal) + v w ≤
      (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal) := by
    intro ε hε
    let V : F → EReal := fun x => if τ x = 0 then ⊥ else ((ε * Real.log ‖τ x‖ : ℝ) : EReal) + v x
    have hV : ∀ x, τ x ≠ 0 → V x = ((ε * Real.log ‖τ x‖ : ℝ) : EReal) + v x := fun x hx => if_neg hx
    have hV0 : ∀ x, τ x = 0 → V x = ⊥ := fun x hx => if_pos hx
    have hVtop : ∀ x, V x ≠ ⊤ := fun x => by
      by_cases hx : τ x = 0
      · rw [hV0 x hx]; exact bot_ne_top
      · rw [hV x hx]; exact EReal.add_ne_top (EReal.coe_ne_top _) (htop x)
    have hVe : ∀ x ∈ closedBall w₁ δ, τ x ≠ 0 →
        (fun x => ((ε * Real.log ‖τ x‖ : ℝ) : EReal) + v x) =ᶠ[𝓝 x] V := fun x hx h => by
      filter_upwards [(hτ x hx).continuousAt.eventually_ne h] with x' hx'
      exact (hV x' hx').symm
    have hVusc : UpperSemicontinuousOn V (closedBall w₁ δ) := by
      intro x hx
      by_cases h : τ x = 0
      · intro y hy
        rw [hV0 x h] at hy
        obtain ⟨a, -, ha⟩ := EReal.lt_iff_exists_real_btwn.1 hy
        have h1 : Tendsto (fun x' => ‖τ x'‖) (𝓝 x) (𝓝 0) := by
          have := (hτ x hx).continuousAt.norm.tendsto
          rwa [h, norm_zero] at this
        have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, ε * Real.log s < a - B :=
          (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hε).eventually_lt_atBot _
        obtain ⟨η, hη, hη'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h2
        refine nhdsWithin_le_nhds ?_
        filter_upwards [h1.eventually (gt_mem_nhds hη)] with x' hx'
        by_cases h3 : τ x' = 0
        · rw [hV0 x' h3]; exact hy
        · rw [hV x' h3]
          refine lt_of_le_of_lt (add_le_add le_rfl (hB x')) (lt_trans ?_ ha)
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
          linarith [hη' ⟨norm_pos_iff.2 h3, hx'⟩]
      · have h1 : UpperSemicontinuousWithinAt
            (fun x => ((ε * Real.log ‖τ x‖ : ℝ) : EReal) + v x) (closedBall w₁ δ) x := by
          have h2 : ContinuousAt (fun x => ((ε * Real.log ‖τ x‖ : ℝ) : EReal)) x :=
            continuous_coe_real_ereal.continuousAt.comp (continuousAt_const.mul
              ((hτ x hx).continuousAt.norm.log (norm_ne_zero_iff.2 h)))
          exact h2.continuousWithinAt.upperSemicontinuousWithinAt.add' (husc x hx)
            (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)))
        intro y hy
        rw [← (hVe x hx h).self_of_nhds] at hy
        filter_upwards [h1 y hy, nhdsWithin_le_nhds (hVe x hx h)] with x' h3 h4
        rwa [← h4]
    have h1 := submean_disc_loc (v := V) (w₁ := w₁) (δ := δ) hVtop hVusc (fun x hx hxb => by
        have h2 : τ x ≠ 0 := fun h => hxb (hV0 x h)
        have hx' := ball_subset_closedBall hx
        refine ((hsub x hx h2).add_log ?_ h2 ε).congr (hVe x hx' h2)
        filter_upwards [isOpen_ball.mem_nhds hx] with x' hx1 using hτ x' (ball_subset_closedBall hx1))
      (γ := fun ζ => w + ζ • c) (fun ζ _ => by fun_prop) hm hφ fun t => by
        have h3 := hm (Complex.exp (Complex.I * t)) (by simp [Complex.norm_exp])
        by_cases h2 : τ (w + Complex.exp (Complex.I * t) • c) = 0
        · rw [hV0 _ h2]; exact bot_le
        · rw [hV _ h2]
          refine le_trans ?_ (hle t)
          have h4 : ε * Real.log ‖τ (w + Complex.exp (Complex.I * t) • c)‖ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hε.le
              (Real.log_nonpos (norm_nonneg _) (hτ1 _ (ball_subset_closedBall h3)))
          exact (add_le_add (EReal.coe_le_coe_iff.2 h4) le_rfl).trans_eq (by simp)
    simp only [zero_smul, add_zero] at h1
    rwa [hV w h0] at h1
  set I : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t
  by_cases hb : v w = ⊥
  · rw [hb]; exact bot_le
  obtain ⟨x, hx⟩ : ∃ x : ℝ, v w = x := ⟨_, (EReal.coe_toReal (htop w) hb).symm⟩
  rw [hx] at key ⊢
  rw [EReal.coe_le_coe_iff]
  have h1 : Tendsto (fun ε : ℝ => ε * Real.log ‖τ w‖ + x) (𝓝[>] 0) (𝓝 (0 * Real.log ‖τ w‖ + x)) :=
    ((continuous_id.mul continuous_const).add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rw [zero_mul, zero_add] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h2 := key ε hε
  rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h2

/-- **Removable singularities.** The submean inequality extends over the zeros of a holomorphic function `τ`
for a function that is bounded above and whose values at the zeros are upper limits of the other values. -/
theorem submean_removable {v : F → EReal} {τ : F → ℂ} {w₁ : F} {δ B : ℝ} (hB : ∀ w, v w ≤ B)
    (husc : UpperSemicontinuousOn v (closedBall w₁ δ))
    (hτ : ∀ w ∈ closedBall w₁ δ, DifferentiableAt ℂ τ w) (hτ1 : ∀ w ∈ closedBall w₁ δ, ‖τ w‖ ≤ 1)
    (hsub : ∀ w ∈ ball w₁ δ, τ w ≠ 0 → LocSub v w)
    (hlim : ∀ w ∈ ball w₁ δ, τ w = 0 → ∀ y : EReal, y < v w → ∃ᶠ w' in 𝓝 w, τ w' ≠ 0 ∧ y < v w')
    {w : F} (hw : w ∈ ball w₁ (δ / 2)) {c : F} (hc : ‖c‖ < δ / 2) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hle : ∀ t : ℝ, v (w + Complex.exp (Complex.I * t) • c) ≤ φ t) :
    v w ≤ (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmem : ∀ w' ∈ ball w₁ (δ / 2), ∀ ζ ∈ closedBall (0 : ℂ) 1, w' + ζ • c ∈ ball w₁ δ := by
    intro w' hw' ζ hζ
    rw [mem_ball_iff_norm] at hw' ⊢
    rw [mem_closedBall_zero_iff] at hζ
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    have h1 : ‖ζ • c‖ ≤ ‖c‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hζ
    linarith
  by_cases h0 : τ w = 0
  swap
  · exact submean_off hB husc hτ hτ1 hsub (hmem w hw) h0 hφ hle
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  rw [EReal.coe_lt_coe_iff] at hy1
  set I : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t with hI
  let η : ℝ := y - I
  have hη : 0 < η := sub_pos.2 hy1
  have hcirc : ∀ t : ℝ, Complex.exp (Complex.I * t) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp]
  have hev : ∀ᶠ w' in 𝓝 w, ∀ t ∈ Set.Icc (-1) (2 * Real.pi + 1),
      v (w' + Complex.exp (Complex.I * t) • c) ≤ ((φ t + η : ℝ) : EReal) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : closedBall w₁ δ ∈ 𝓝 (w + Complex.exp (Complex.I * t) • c) :=
      mem_of_superset (isOpen_ball.mem_nhds (hmem w hw _ (hcirc t))) ball_subset_closedBall
    have h2 := husc _ (mem_of_mem_nhds h1) ((φ t + η / 2 : ℝ) : EReal)
      ((hle t).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
    rw [nhdsWithin_eq_nhds.2 h1] at h2
    have h3 : Tendsto (fun z : F × ℝ => z.1 + Complex.exp (Complex.I * z.2) • c) (𝓝 (w, t))
        (𝓝 (w + Complex.exp (Complex.I * t) • c)) := by
      have h4 : Continuous fun z : F × ℝ => z.1 + Complex.exp (Complex.I * z.2) • c := by fun_prop
      exact h4.tendsto (w, t)
    have h4 : ∀ᶠ z : F × ℝ in 𝓝 (w, t), φ t - η / 2 < φ z.2 :=
      ((hφ.comp continuous_snd).tendsto (w, t)).eventually (lt_mem_nhds (by
        change φ t - η / 2 < φ t; linarith))
    filter_upwards [h3.eventually h2, h4] with z h5 h6
    exact h5.le.trans (EReal.coe_le_coe_iff.2 (by linarith))
  have hwδ : w ∈ ball w₁ δ := by simpa using hmem w hw 0 (by simp)
  obtain ⟨w', ⟨hw1, hw2⟩, hw3, hw4⟩ := ((hlim w hwδ h0 y hy2).and_eventually
    (hev.and (isOpen_ball.mem_nhds hw))).exists
  obtain ⟨χ, hχ, hχ1, hχ2⟩ := exists_extend_bound
    (f := fun t : ℝ => v (w' + Complex.exp (Complex.I * t) • c)) (φ := fun t => φ t + η)
    (hφ.add continuous_const) (fun t => hB _) hw3
  have h1 := submean_off hB husc hτ hτ1 hsub (hmem w' hw4) hw1 hχ hχ1
  rw [hχ2, intervalIntegral.integral_add (hφ.intervalIntegrable _ _) (by simp), mul_add, ← hI] at h1
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  rw [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul, add_sub_cancel] at h1
  exact absurd hw2 (not_lt.2 h1)

end Submean

end WeightedYTD
