/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushPd
public import WeightedYTD.Derived.PushBase
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tools for the weighted energy on curves: integration by parts in the plane

The Laplacian of a test function against a radial function that is smooth away from the origin and
continuous at the origin.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff Manifold

namespace WeightedYTD.Push

/-- The Laplacian in the plane. -/
def lapC (F : ℂ → ℝ) (l : ℂ) : ℝ := pd 1 (pd 1 F) l + pd Complex.I (pd Complex.I F) l

theorem lapC_eq {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (l : ℂ) :
    iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I] = lapC F l := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, lapC,
    pd_pd isOpen_univ hF.contDiffOn (Set.mem_univ l), pd_pd isOpen_univ hF.contDiffOn (Set.mem_univ l)]
  rfl

theorem pd_smooth {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (v : ℂ) : ContDiff ℝ ∞ (pd v F) :=
  contDiffOn_univ.1 (smooth_pd isOpen_univ hF.contDiffOn v)

theorem pd_compact {F : ℂ → ℝ} (hc : HasCompactSupport F) (v : ℂ) : HasCompactSupport (pd v F) :=
  hc.fderiv_apply ℝ v

theorem lapC_cont {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) : Continuous (lapC F) :=
  (pd_smooth (pd_smooth hF 1) 1).continuous.add (pd_smooth (pd_smooth hF _) _).continuous

theorem lapC_compact {F : ℂ → ℝ} (hc : HasCompactSupport F) : HasCompactSupport (lapC F) :=
  (pd_compact (pd_compact hc 1) 1).add (pd_compact (pd_compact hc _) _)

/-- Integration by parts for one derivative. -/
theorem ibp {u F : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (v : ℂ) :
    ∫ l, u l * pd v F l = -∫ l, pd v u l * F l :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((pd_smooth hu v).continuous.mul hF.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul (pd_smooth hF v).continuous).integrable_of_hasCompactSupport (pd_compact hc v).mul_left)
    ((hu.continuous.mul hF.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (hu.differentiable (by simp)) x) (fun x _ => (hF.differentiable (by simp)) x)

theorem ibp_lap {u F : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∫ l, u l * lapC F l = ∫ l, lapC u l * F l := by
  have h (v : ℂ) : ∫ l, u l * pd v (pd v F) l = ∫ l, pd v (pd v u) l * F l := by
    rw [ibp hu (pd_smooth hF v) (pd_compact hc v) v, ibp (pd_smooth hu v) hF hc v, neg_neg]
  have i1 (v : ℂ) : Integrable fun l => u l * pd v (pd v F) l :=
    (hu.continuous.mul (pd_smooth (pd_smooth hF v) v).continuous).integrable_of_hasCompactSupport
      (pd_compact (pd_compact hc v) v).mul_left
  have i2 (v : ℂ) : Integrable fun l => pd v (pd v u) l * F l :=
    ((pd_smooth (pd_smooth hu v) v).continuous.mul hF.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [lapC, mul_add, add_mul]
  rw [integral_add (i1 1) (i1 _), integral_add (i2 1) (i2 _), h, h]

/-- The formula for test functions that vanish near the origin. -/
theorem plane_away {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (h0 : (0 : ℂ) ∉ tsupport F) :
    ∫ l : ℂ, A (Real.log ‖l‖) * lapC F l = ∫ l : ℂ, F l * (deriv (deriv A) (Real.log ‖l‖) * (‖l‖ ^ 2)⁻¹) := by
  -- a cut-off that is one near the support and zero near the origin
  have hK : IsClosed (tsupport F) := isClosed_tsupport F
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ) hK
    (t := {l : ℂ | l ∉ Metric.closedBall (0 : ℂ) (Metric.infDist 0 (tsupport F) / 2)}) (by
      by_cases hne : (tsupport F).Nonempty
      · have hd : 0 < Metric.infDist (0 : ℂ) (tsupport F) := (hK.notMem_iff_infDist_pos hne).1 h0
        rw [show {l : ℂ | l ∉ Metric.closedBall (0 : ℂ) (Metric.infDist 0 (tsupport F) / 2)} =
          (Metric.closedBall (0 : ℂ) (Metric.infDist 0 (tsupport F) / 2))ᶜ from rfl,
          Metric.isClosed_closedBall.isOpen_compl.interior_eq]
        intro l hl hl2
        have h2 := Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hl
        rw [Metric.mem_closedBall, dist_comm] at hl2
        linarith
      · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.empty_subset _)
  let u : ℂ → ℝ := fun l => χ l * A (Real.log ‖l‖)
  have hχs : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contMDiff.contDiff
  by_cases hne : (tsupport F).Nonempty
  swap
  · have hz : F = fun _ => 0 := by
      have := Set.not_nonempty_iff_eq_empty.1 hne
      exact funext fun l => by
        by_contra hl
        have : l ∈ tsupport F := subset_tsupport F hl
        rw [Set.not_nonempty_iff_eq_empty.1 hne] at this
        exact this
    have hl : lapC F = fun _ => 0 := by
      funext l; rw [hz]
      have (v : ℂ) : pd v (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := funext fun l => pd_const 0 v
      simp [lapC, this]
    rw [hl, hz]; simp
  have hd : 0 < Metric.infDist (0 : ℂ) (tsupport F) := (hK.notMem_iff_infDist_pos hne).1 h0
  have hu : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro l
    by_cases hl : l = 0
    · subst hl
      have h2 : u =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (half_pos hd)] with l hl
        simp only [u]
        rw [hχ0 l (fun h => h hl), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h2
    · exact hχs.contDiffAt.mul (hA.contDiffAt.comp l ((contDiffAt_norm ℝ hl).log (norm_ne_zero_iff.2 hl)))
  obtain ⟨O, hO, hKO, hχO⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have huO : ∀ l ∈ O, u l = A (Real.log ‖l‖) := fun l hl => by simp only [u]; rw [hχO l hl, one_mul]
  have e1 : ∀ l, A (Real.log ‖l‖) * lapC F l = u l * lapC F l := fun l => by
    by_cases hl : l ∈ tsupport F
    · rw [huO l (hKO hl)]
    · have h2 (v : ℂ) : pd v (pd v F) l = 0 := by
        have h3 : l ∉ tsupport (pd v (pd v F)) := fun h => hl
          ((tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v) h)
        exact image_eq_zero_of_notMem_tsupport h3
      simp [lapC, h2]
  have e2 : ∀ l, lapC u l * F l = F l * (deriv (deriv A) (Real.log ‖l‖) * (‖l‖ ^ 2)⁻¹) := fun l => by
    by_cases hl : l ∈ tsupport F
    · have hl0 : l ≠ 0 := fun h => h0 (h ▸ hl)
      have h2 := laplacian_radial hA hl0
      let w : ℂ → ℝ := fun l => A (Real.log ‖l‖)
      have hw : ContDiffOn ℝ ∞ w {0}ᶜ := fun y hy =>
        (hA.contDiffAt.comp y ((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy))).contDiffWithinAt
      have hop : IsOpen (O ∩ {0}ᶜ : Set ℂ) := hO.inter isOpen_compl_singleton
      have hm : l ∈ O ∩ ({0}ᶜ : Set ℂ) := ⟨hKO hl, hl0⟩
      have h3 (v : ℂ) : pd v (pd v u) l = pd v (pd v w) l :=
        pd_congr hop (pd_congr hop (fun y hy => huO y hy.1) v) v hm
      have h4 (v : ℂ) : pd v (pd v w) l = iteratedFDeriv ℝ 2 w l ![v, v] := by
        rw [iteratedFDeriv_two_apply]
        exact pd_pd isOpen_compl_singleton hw hl0 v v
      rw [lapC, h3, h3, h4, h4, h2]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hl]; ring
  rw [integral_congr_ae (Eventually.of_forall e1), ibp_lap hu hF hc, integral_congr_ae (Eventually.of_forall e2)]

theorem pd_scale {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (v l : ℂ) :
    pd v (fun l => g (c • l)) l = c * pd v g (c • l) := by
  have h1 : HasFDerivAt (fun l : ℂ => c • l) (c • ContinuousLinearMap.id ℝ ℂ) l :=
    (hasFDerivAt_id l).const_smul c
  have h2 := ((hg.differentiable (by simp)) (c • l)).hasFDerivAt.comp l h1
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h2.fderiv).trans ?_
  simp [pd_apply]

theorem scale_smooth {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) : ContDiff ℝ ∞ fun l => g (c • l) :=
  hg.comp (contDiff_const_smul c)

theorem lapC_scale_mul {χ F : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hF : ContDiff ℝ ∞ F) (c : ℝ) (l : ℂ) :
    lapC (fun l => χ (c • l) * F l) l = c ^ 2 * lapC χ (c • l) * F l +
      2 * c * (pd 1 χ (c • l) * pd 1 F l + pd Complex.I χ (c • l) * pd Complex.I F l) + χ (c • l) * lapC F l := by
  have hs := scale_smooth hχ c
  have h2 (v : ℂ) : pd v (pd v fun l => χ (c • l)) l = c ^ 2 * pd v (pd v χ) (c • l) := by
    have h3 : pd v (fun l => χ (c • l)) = fun l => c * pd v χ (c • l) := funext fun l => pd_scale hχ c v l
    rw [h3, pd_const_mul isOpen_univ (scale_smooth (pd_smooth hχ v) c).contDiffOn _ _ (Set.mem_univ l),
      pd_scale (pd_smooth hχ v)]
    ring
  rw [lapC, pd_pd_mul isOpen_univ hs.contDiffOn hF.contDiffOn _ _ (Set.mem_univ l),
    pd_pd_mul isOpen_univ hs.contDiffOn hF.contDiffOn _ _ (Set.mem_univ l), h2, h2, pd_scale hχ, pd_scale hχ,
    lapC, lapC]
  ring

/-- The formula for all test functions. -/
theorem plane_ibp {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) {B G : ℂ → ℝ} (hB : Continuous B)
    (hBA : ∀ l, l ≠ 0 → B l = A (Real.log ‖l‖)) (hG : Continuous G)
    (hGA : ∀ l, l ≠ 0 → G l = deriv (deriv A) (Real.log ‖l‖) * (‖l‖ ^ 2)⁻¹) {F : ℂ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∫ l : ℂ, A (Real.log ‖l‖) * lapC F l = ∫ l : ℂ, F l * G l := by
  have hae : ∀ᵐ l : ℂ, l ≠ 0 := by simp [ae_iff]
  have hB1 (H : ℂ → ℝ) : ∫ l : ℂ, A (Real.log ‖l‖) * H l = ∫ l, B l * H l :=
    integral_congr_ae (by filter_upwards [hae] with l hl; rw [hBA l hl])
  have hG1 (H : ℂ → ℝ) : ∫ l : ℂ, H l * (deriv (deriv A) (Real.log ‖l‖) * (‖l‖ ^ 2)⁻¹) = ∫ l, H l * G l :=
    integral_congr_ae (by filter_upwards [hae] with l hl; rw [hGA l hl])
  let bump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ℂ → ℝ := bump
  have hχ : ContDiff ℝ ∞ χ := bump.contDiff
  have hχc : HasCompactSupport χ := bump.hasCompactSupport
  have hχ1 : ∀ l : ℂ, ‖l‖ ≤ 1 → χ l = 1 := fun l hl => bump.one_of_mem_closedBall (by simpa using hl)
  have hχ2 : ∀ l : ℂ, l ∉ Metric.closedBall (0 : ℂ) 2 → l ∉ tsupport χ := fun l hl h => hl (by
    have := bump.tsupport_eq
    rw [show tsupport χ = Metric.closedBall (0 : ℂ) 2 from this] at h; exact h)
  -- the integrand after the substitution
  let H : ℝ → ℂ → ℝ := fun ε m => B (ε • m) * (lapC χ m * F (ε • m) + 2 * ε * (pd 1 χ m * pd 1 F (ε • m) +
    pd Complex.I χ m * pd Complex.I F (ε • m)) + ε ^ 2 * (χ m * lapC F (ε • m))) -
      ε ^ 2 * (χ m * F (ε • m) * G (ε • m))
  have cs : Continuous fun p : ℝ × ℂ => p.1 • p.2 := continuous_fst.smul continuous_snd
  have hH : Continuous fun p : ℝ × ℂ => H p.1 p.2 := by
    have c1 := hB.comp cs
    have c2 := hF.continuous.comp cs
    have c3 := (pd_smooth hF 1).continuous.comp cs
    have c4 := (pd_smooth hF Complex.I).continuous.comp cs
    have c5 := (lapC_cont hF).comp cs
    have c6 := hG.comp cs
    have d1 := (lapC_cont hχ).comp (continuous_snd (X := ℝ))
    have d2 := (pd_smooth hχ 1).continuous.comp (continuous_snd (X := ℝ))
    have d3 := (pd_smooth hχ Complex.I).continuous.comp (continuous_snd (X := ℝ))
    have d4 := hχ.continuous.comp (continuous_snd (X := ℝ))
    have hf := continuous_fst (X := ℝ) (Y := ℂ)
    exact (c1.mul (((d1.mul c2).add ((continuous_const.mul hf).mul ((d2.mul c3).add (d3.mul c4)))).add
      ((hf.pow 2).mul (d4.mul c5)))).sub ((hf.pow 2).mul ((d4.mul c2).mul c6))
  have hpχ (v m : ℂ) (hm : m ∉ tsupport χ) : pd v χ m = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hm (tsupport_fderiv_apply_subset ℝ v h)
  have hppχ (v m : ℂ) (hm : m ∉ tsupport χ) : pd v (pd v χ) m = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hm
      ((tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v) h)
  have hH0 : ∀ (ε : ℝ) (m : ℂ), ε ∈ (Set.univ : Set ℝ) → m ∉ Metric.closedBall (0 : ℂ) 2 → H ε m = 0 := by
    intro ε m _ hm
    have h2 := hχ2 m hm
    simp only [H, lapC]
    rw [hpχ _ m h2, hpχ _ m h2, hppχ _ m h2, hppχ _ m h2, image_eq_zero_of_notMem_tsupport h2]
    ring
  have hJ : Continuous fun ε => ∫ m, H ε m := continuousOn_univ.1
    (continuousOn_integral_of_compact_support (isCompact_closedBall (0 : ℂ) 2) hH.continuousOn hH0)
  have hJ0 : ∫ m, H 0 m = 0 := by
    have h2 : (fun m => H 0 m) = fun m => (B 0 * F 0) * (1 * lapC χ m) := funext fun m => by
      simp only [H, zero_smul]; ring
    have h3 := ibp_lap (u := fun _ => (1 : ℝ)) contDiff_const hχ hχc
    have h4 : lapC (fun _ : ℂ => (1 : ℝ)) = fun _ => 0 := funext fun l => by
      have (v : ℂ) : pd v (fun _ : ℂ => (1 : ℝ)) = fun _ => 0 := funext fun l => pd_const 1 v
      have h5 (v : ℂ) : pd v (fun _ : ℂ => (0 : ℝ)) l = 0 := pd_const 0 v
      rw [lapC, this, this, h5, h5]; ring
    rw [h2, integral_const_mul, h3, h4]
    simp
  have hD : ∀ ε : ℝ, 0 < ε → ∫ m, H ε m = (∫ l, B l * lapC F l) - ∫ l, F l * G l := by
    intro ε hε
    let c := ε⁻¹
    have hcF : ContDiff ℝ ∞ fun l => χ (c • l) * F l := (scale_smooth hχ c).mul hF
    have hcc : HasCompactSupport fun l => χ (c • l) * F l := hc.mul_left
    have hR : ContDiff ℝ ∞ fun l => F l - χ (c • l) * F l := hF.sub hcF
    have hRc : HasCompactSupport fun l => F l - χ (c • l) * F l := hc.sub hcc
    have h0 : (0 : ℂ) ∉ tsupport fun l => F l - χ (c • l) * F l := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with l hl
      have hl2 : ‖c • l‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε, mul_one]
        exact (mem_ball_zero_iff.1 hl).le
      rw [hχ1 _ hl2]; simp
    have h2 := plane_away hA hR hRc h0
    rw [hB1, hG1] at h2
    have h3 : ∀ l, lapC (fun l => F l - χ (c • l) * F l) l = lapC F l - lapC (fun l => χ (c • l) * F l) l :=
      fun l => by
        rw [lapC, pd_pd_sub isOpen_univ hF.contDiffOn hcF.contDiffOn _ _ (Set.mem_univ l),
          pd_pd_sub isOpen_univ hF.contDiffOn hcF.contDiffOn _ _ (Set.mem_univ l), lapC, lapC]
        ring
    have i1 : Integrable fun l => B l * lapC F l :=
      (hB.mul (lapC_cont hF)).integrable_of_hasCompactSupport (lapC_compact hc).mul_left
    have i2 : Integrable fun l => B l * lapC (fun l => χ (c • l) * F l) l :=
      (hB.mul (lapC_cont hcF)).integrable_of_hasCompactSupport (lapC_compact hcc).mul_left
    have i3 : Integrable fun l => F l * G l :=
      (hF.continuous.mul hG).integrable_of_hasCompactSupport hc.mul_right
    have i4 : Integrable fun l => χ (c • l) * F l * G l :=
      (hcF.continuous.mul hG).integrable_of_hasCompactSupport hcc.mul_right
    simp only [h3, mul_sub, sub_mul] at h2
    rw [integral_sub i1 i2, integral_sub i3 i4] at h2
    have h4 := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun l => B l * lapC (fun l => χ (c • l) * F l) l - χ (c • l) * F l * G l) ε
    rw [integral_sub i2 i4] at h4
    have h5 : (fun m => H ε m) = fun m => ε ^ 2 * (fun l => B l * lapC (fun l => χ (c • l) * F l) l -
        χ (c • l) * F l * G l) (ε • m) := funext fun m => by
      have h6 : c • (ε • m) = m := by rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      simp only
      rw [lapC_scale_mul hχ hF, h6]
      simp only [H, c]
      field_simp
    rw [h5, integral_const_mul, h4, Complex.finrank_real_complex, smul_eq_mul, abs_of_pos (by positivity),
      mul_inv_cancel_left₀ (by positivity)]
    linarith
  have h2 : Tendsto (fun ε => ∫ m, H ε m) (𝓝[>] 0) (𝓝 (∫ m, H 0 m)) := (hJ.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun ε => ∫ m, H ε m) (𝓝[>] 0) (𝓝 ((∫ l, B l * lapC F l) - ∫ l, F l * G l)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using (hD ε hε).symm)
  have h4 := tendsto_nhds_unique h2 h3
  rw [hB1]
  linarith

end WeightedYTD.Push
