/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushFub

/-!
# Tools for the weighted energy on curves: the theorem of Fubini

The density of the total space against the curve and the plane is continuous and positive, also at
infinity, and integrals over the total space are iterated integrals.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

/-- The values of a form on an open subset depend continuously on the point. -/
theorem open_eval_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : TopologicalSpace.Opens F} (β : SmoothTwoForm 𝓘(ℝ, F) U) (a b : F) : Continuous fun ζ : U => β.eval₂ ζ a b := by
  refine continuous_iff_continuousAt.2 fun ζ₀ => ?_
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) ζ₀
  have h1 : ContinuousAt (fun z => RoughForm.inChartAt (I := 𝓘(ℝ, F)) β.val ζ₀ z ![a, b])
      (extChartAt 𝓘(ℝ, F) ζ₀ ζ₀) :=
    ((contDiffOn_inChart_pair β ζ₀ a b).continuousOn.continuousAt ((isOpen_extChartAt_target ζ₀).mem_nhds hz))
  have h2 := h1.comp (f := extChartAt 𝓘(ℝ, F) ζ₀) (continuousAt_extChartAt ζ₀)
  refine h2.congr ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, F)) ζ₀).mem_nhds (mem_extChartAt_source ζ₀)] with ζ hζ
  have hζt := (extChartAt 𝓘(ℝ, F) ζ₀).map_source hζ
  rw [Function.comp_apply, inChartAt_eval β ζ₀ hζt, open_symmDeriv ζ₀ hζt, open_symmDeriv ζ₀ hζt,
    (extChartAt 𝓘(ℝ, F) ζ₀).left_inv hζ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r} (𝒳 : Test D)

open KahlerTorus Published

open scoped Classical in
/-- A test function on the plane as a function on the total space. -/
def pl (F : ℂ → ℝ) (y : 𝒳.Y) : ℝ := if 𝒳.Central y then 0 else F (coordInfty (𝒳.base y))

theorem continuous_pl {F : ℂ → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Continuous (pl 𝒳 F) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : 𝒳.Central y
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    set ε : ℝ := (max R 0 + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hU : IsOpen ((fun z : ℂ => (z : OnePoint ℂ)) '' Metric.ball 0 ε) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have h1 : ∀ᶠ p in 𝓝 y, 𝒳.base p ∈ (fun z : ℂ => (z : OnePoint ℂ)) '' Metric.ball 0 ε :=
      𝒳.base_continuous.continuousAt.eventually_mem (hU.mem_nhds
        (by rw [show 𝒳.base y = ((0 : ℂ) : OnePoint ℂ) from hy]
            exact ⟨0, Metric.mem_ball_self hε, rfl⟩))
    have h2 : pl 𝒳 F =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h1] with p hp
      unfold pl
      split_ifs with hpc
      · rfl
      obtain ⟨z, hz, hzp⟩ := hp
      have hz0 : z ≠ 0 := fun h =>
        hpc (hzp.symm.trans (congrArg (fun z : ℂ => (z : OnePoint ℂ)) h))
      rw [← hzp]
      change F z⁻¹ = 0
      by_contra hne
      have h3 := hR (subset_tsupport F hne)
      rw [mem_closedBall_zero_iff, norm_inv] at h3
      rw [mem_ball_zero_iff] at hz
      have h4 : max R 0 + 1 < ‖z‖⁻¹ := by
        rw [← inv_inv (max R 0 + 1)]
        exact inv_strictAnti₀ (norm_pos_iff.2 hz0) hz
      linarith [le_max_left R 0]
    exact continuousAt_const.congr h2.symm
  · have h1 : ∀ᶠ p in 𝓝 y, ¬𝒳.Central p := 𝒳.isClosed_central.isOpen_compl.mem_nhds hy
    have h2 : pl 𝒳 F =ᶠ[𝓝 y] fun p => F (coordInfty (𝒳.base p)) := by
      filter_upwards [h1] with p hp
      simp [pl, hp]
    refine ContinuousAt.congr ?_ h2.symm
    exact hF.continuousAt.comp ((continuousAt_coordInfty hy).comp 𝒳.base_continuous.continuousAt)

section Density

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0)

theorem dfr_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N) (u t : F) (c : ℂ) :
    dfr β x u (c • t) = (c.re ^ 2 + c.im ^ 2) * dfr β x u t := by
  have h2 : (c • t : F) = c.re • t + c.im • (Complex.I • t) := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hII : (Complex.I • (Complex.I • t) : F) = -t := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h3 : (Complex.I • (c • t) : F) = (-c.im) • t + c.re • (Complex.I • t) := by
    rw [h2, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, hII, smul_neg, neg_smul]
    abel
  have e1 : β.eval₂ x u (c • t : F) = c.re * β.eval₂ x u t + c.im * β.eval₂ x u (Complex.I • t : F) := by
    refine (congrArg (fun w : F => β.eval₂ x u w) h2).trans ?_
    refine (SmoothBundleForm.eval₂_add_right β x u (c.re • t : F) (c.im • (Complex.I • t) : F)).trans ?_
    exact congrArg₂ (· + ·) (SmoothBundleForm.eval₂_smul_right β x _ u t)
      (SmoothBundleForm.eval₂_smul_right β x _ u (Complex.I • t : F))
  have e2 : β.eval₂ x u (Complex.I • (c • t) : F) =
      -c.im * β.eval₂ x u t + c.re * β.eval₂ x u (Complex.I • t : F) := by
    refine (congrArg (fun w : F => β.eval₂ x u w) h3).trans ?_
    refine (SmoothBundleForm.eval₂_add_right β x u ((-c.im) • t : F) (c.re • (Complex.I • t) : F)).trans ?_
    exact congrArg₂ (· + ·) (SmoothBundleForm.eval₂_smul_right β x _ u t)
      (SmoothBundleForm.eval₂_smul_right β x _ u (Complex.I • t : F))
  unfold dfr
  rw [sq_eval (kahler_I_I hβ) x c t, e1, e2]
  ring

omit [T2Space M] [CompactSpace M] in
/-- The two kinds of coordinates. -/
theorem dP_dS (x₀ : M) (ζ : UU E x₀) (a : E × ℂ) :
    dP 𝒳 x₀ ζ a = dS 𝒳 x₀ (ζ.val.1, Complex.exp ζ.val.2) (a.1, Complex.exp ζ.val.2 * a.2) := by
  let κ : E × ℂ → E × ℂ := fun y => (y.1, Complex.exp y.2)
  have hy : (κ ζ.val).1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target := mem_UU ζ
  have hκ : HasFDerivAt (𝕜 := ℂ) κ ((ContinuousLinearMap.fst ℂ E ℂ).prod
      (Complex.exp ζ.val.2 • ContinuousLinearMap.snd ℂ E ℂ)) ζ.val := hasFDerivAt_fst.prodMk hasFDerivAt_snd.cexp
  have hκm : MDifferentiableAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) κ ζ.val := hκ.differentiableAt.mdifferentiableAt
  have hv : MDifferentiableAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Subtype.val : UU E x₀ → E × ℂ) ζ :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _
  have h2 := mfderiv_comp_apply (x := ζ) (f := κ ∘ Subtype.val) (g := Psi 𝒳 x₀)
    ((Psi_holo 𝒳 x₀ hy).mdifferentiableAt (by simp)) (hκm.comp ζ hv) a
  have h3 := mfderiv_comp_apply (x := ζ) hκm hv a
  have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℂ, E × ℂ)) ζ a
  have h5 : (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) κ ζ.val a : E × ℂ) = (a.1, Complex.exp ζ.val.2 * a.2) := by
    rw [mfderiv_eq_fderiv, hκ.fderiv]; rfl
  rw [dP_complex, dS_complex 𝒳 x₀ hy]
  refine h2.trans ?_
  refine congrArg (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) (κ ζ.val)) ?_
  exact h3.trans ((congrArg (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) κ ζ.val) h4).trans h5)

variable (hrot : ∀ x l, 𝒳.pot (𝒳.point x l) = 𝒳.pot (𝒳.point x (‖l‖ : ℂ)))

include hrot h1 he in
omit [CompactSpace M] in
/-- The density away from the fibre at infinity. -/
theorem dT_value (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) {l : ℂ} (hl : l ≠ 0) :
    dT 𝒳 e x₀ (z, l) = dens D.ω₀ e x₀ z * ((‖l‖ ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ *
      (rhoF 𝒳 (Real.log ‖l‖) ((extChartAt 𝓘(ℝ, E) x₀).symm z) *
        kapF 𝒳 e (Real.log ‖l‖) ((extChartAt 𝓘(ℝ, E) x₀).symm z)))) := by
  let ζ : UU E x₀ := ⟨(z, Complex.log l), hz, trivial⟩
  have hexp : Complex.exp ζ.val.2 = l := Complex.exp_log hl
  have hre : ζ.val.2.re = Real.log ‖l‖ := Complex.log_re l
  have hy : ((z, l) : E × ℂ).1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hz
  have h2 := dfr_value 𝒳 h1 he hrot x₀ ζ
  have hP : Phi 𝒳 x₀ ζ = Psi 𝒳 x₀ (z, l) := congrArg (𝒳.point ((extChartAt 𝓘(ℝ, E) x₀).symm z)) hexp
  have e1 : dP 𝒳 x₀ ζ (e, 0) = dS 𝒳 x₀ (z, l) (e, 0) := by
    rw [dP_dS, hexp, mul_zero]
  have e2 : dP 𝒳 x₀ ζ (0, 1) = l • dS 𝒳 x₀ (z, l) (0, 1) := by
    rw [dP_dS, hexp, mul_one, ← dS_smul 𝒳 x₀ hy]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [e1, e2, hP, dfr_smul 𝒳.kahler, ← rho_kap 𝒳 h1 he hrot, hre] at h2
  have hn : l.re ^ 2 + l.im ^ 2 = ‖l‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn0 : ‖l‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hl)
  rw [hn] at h2
  have h3 : dT 𝒳 e x₀ (z, l) = (‖l‖ ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * (dens D.ω₀ e x₀ z *
      (rhoF 𝒳 (Real.log ‖l‖) (bpt x₀ ζ) * kapF 𝒳 e (Real.log ‖l‖) (bpt x₀ ζ)))) := by
    rw [← h2, inv_mul_cancel_left₀ hn0]; rfl
  rw [h3, bpt]
  ring

omit [T2Space M] [CompactSpace M] in
/-- The density is continuous in the coordinates. -/
theorem dT_cont (x₀ : M) : ContinuousOn (dT 𝒳 e x₀) ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ) := by
  have hc : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ fun ζ : UU E x₀ => Psi 𝒳 x₀ ζ.val := by
    refine contMDiff_real_of_complex fun ζ => ?_
    exact (Psi_holo 𝒳 x₀ ζ.2.1).comp ζ (contMDiff_subtypeVal ζ)
  let γ : SmoothTwoForm 𝓘(ℝ, E × ℂ) (UU E x₀) := SmoothForm.mpullback _ hc 𝒳.Ω
  have hγ (ζ : UU E x₀) (a b : E × ℂ) : γ.eval₂ ζ a b =
      𝒳.Ω.eval₂ (Psi 𝒳 x₀ ζ.val) (dS 𝒳 x₀ ζ.val a) (dS 𝒳 x₀ ζ.val b) := by
    have h2 (a : E × ℂ) : (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (fun ζ : UU E x₀ => Psi 𝒳 x₀ ζ.val) ζ a : E × ℂ) =
        dS 𝒳 x₀ ζ.val a := by
      have hv : MDifferentiableAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Subtype.val : UU E x₀ → E × ℂ) ζ :=
        (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _
      have h3 := mfderiv_comp_apply (x := ζ) (dS_real 𝒳 x₀ ζ.2.1) hv a
      have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E × ℂ)) ζ a
      exact h3.trans (congrArg (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Psi 𝒳 x₀) ζ.val) h4)
    refine (SmoothForm.eval₂_mpullback _ hc 𝒳.Ω ζ a b).trans ?_
    exact congrArg₂ (fun v w : E × ℂ => 𝒳.Ω.eval₂ (Psi 𝒳 x₀ ζ.val) v w) (h2 a) (h2 b)
  have hg : Continuous fun ζ : UU E x₀ =>
      γ.eval₂ ζ ((e, 0) : E × ℂ) (Complex.I • ((e, 0) : E × ℂ)) *
        γ.eval₂ ζ ((0, 1) : E × ℂ) (Complex.I • ((0, 1) : E × ℂ)) -
          γ.eval₂ ζ ((e, 0) : E × ℂ) (Complex.I • ((0, 1) : E × ℂ)) ^ 2 -
            γ.eval₂ ζ ((e, 0) : E × ℂ) ((0, 1) : E × ℂ) ^ 2 :=
    (((open_eval_cont γ _ _).mul (open_eval_cont γ _ _)).sub ((open_eval_cont γ _ _).pow 2)).sub
      ((open_eval_cont γ _ _).pow 2)
  have h5 : ∀ ζ : UU E x₀, γ.eval₂ ζ ((e, 0) : E × ℂ) (Complex.I • ((e, 0) : E × ℂ)) *
        γ.eval₂ ζ ((0, 1) : E × ℂ) (Complex.I • ((0, 1) : E × ℂ)) -
          γ.eval₂ ζ ((e, 0) : E × ℂ) (Complex.I • ((0, 1) : E × ℂ)) ^ 2 -
            γ.eval₂ ζ ((e, 0) : E × ℂ) ((0, 1) : E × ℂ) ^ 2 = dT 𝒳 e x₀ ζ.val := fun ζ => by
    rw [hγ, hγ, hγ, hγ, dS_smul 𝒳 x₀ ζ.2.1, dS_smul 𝒳 x₀ ζ.2.1]; rfl
  exact continuousOn_iff_continuous_domRestrict.2 (hg.congr h5)

omit [T2Space M] [CompactSpace M] in
include he in
theorem dT_pos (x₀ : M) {y : E × ℂ} (hy : y.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) : 0 < dT 𝒳 e x₀ y := by
  refine dfr_pos 𝒳.kahler _ fun a b h => ?_
  have h2 : dS 𝒳 x₀ y (a • ((e, 0) : E × ℂ) + b • ((0, 1) : E × ℂ)) = 0 := by
    refine (map_add (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Psi 𝒳 x₀) y) _ _).trans ?_
    exact (congrArg₂ (· + ·) (dS_smul 𝒳 x₀ hy a _) (dS_smul 𝒳 x₀ hy b _)).trans h
  have h3 := dS_inj 𝒳 x₀ hy h2
  have h4 : a • e = 0 := by simpa using congrArg Prod.fst h3
  have h5 : b = 0 := by simpa using congrArg Prod.snd h3
  exact ⟨(smul_eq_zero.1 h4).resolve_right he, h5⟩

/-- The density of the total space against the curve and the plane. -/
def DG (e : E) (l : ℂ) (x : M) : ℝ := dT 𝒳 e x (extChartAt 𝓘(ℝ, E) x x, l) / dens D.ω₀ e x (extChartAt 𝓘(ℝ, E) x x)

include he in
theorem DG_pos (l : ℂ) (x : M) : 0 < DG 𝒳 e l x :=
  div_pos (dT_pos 𝒳 he x (mem_extChartAt_target x)) (dens_pos D.kahler he x (mem_extChartAt_target x))

include hrot h1 he in
theorem DG_value {l : ℂ} (hl : l ≠ 0) (x : M) : DG 𝒳 e l x = (‖l‖ ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ *
    (rhoF 𝒳 (Real.log ‖l‖) x * kapF 𝒳 e (Real.log ‖l‖) x)) := by
  have h2 := dT_value 𝒳 h1 he hrot x (mem_extChartAt_target x) hl
  have h0 := (dens_pos D.kahler he x (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)).ne'
  rw [extChartAt_to_inv] at h2
  rw [DG, h2, mul_div_cancel_left₀ _ h0]

include hrot h1 he in
/-- The density does not depend on the chart. -/
theorem dT_DG (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (l : ℂ) :
    dT 𝒳 e x₀ (z, l) = DG 𝒳 e l ((extChartAt 𝓘(ℝ, E) x₀).symm z) * dens D.ω₀ e x₀ z := by
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hc (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) : Continuous fun l => dT 𝒳 e x₀ (z, l) :=
    continuousOn_univ.1 ((dT_cont 𝒳 x₀).comp (Continuous.prodMk_right z).continuousOn fun l _ => ⟨hz, trivial⟩)
  have h2 : Continuous fun l => DG 𝒳 e l x := (hc x (mem_extChartAt_target x)).div_const _
  have h3 := (hc x₀ hz).ext_on (dense_compl_singleton (0 : ℂ)) (h2.mul_const (dens D.ω₀ e x₀ z)) fun l hl => by
    dsimp only
    rw [dT_value 𝒳 h1 he hrot x₀ hz hl, DG_value 𝒳 h1 he hrot hl, mul_comm]
  exact congrFun h3 l

include hrot h1 he in
/-- The density is continuous. -/
theorem DG_cont : Continuous fun p : ℂ × M => DG 𝒳 e p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨l₀, x₀⟩ := p₀
  have hs := (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀).mem_nhds (mem_extChartAt_source x₀)
  have h2 : ∀ᶠ p : ℂ × M in 𝓝 (l₀, x₀), p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).source :=
    continuous_snd.continuousAt.eventually_mem hs
  have hc : ContinuousAt (fun p : ℂ × M => ((extChartAt 𝓘(ℝ, E) x₀ p.2, p.1) : E × ℂ)) (l₀, x₀) :=
    (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) x₀) (f := fun p : ℂ × M => p.2) (continuousAt_extChartAt x₀)
      continuous_snd.continuousAt).prodMk continuous_fst.continuousAt
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, E)) x₀
  have h3 : ContinuousAt (dT 𝒳 e x₀) (extChartAt 𝓘(ℝ, E) x₀ x₀, l₀) :=
    (dT_cont 𝒳 x₀).continuousAt (((isOpen_extChartAt_target x₀).prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)
  have h4 : ContinuousAt (fun y : E × ℂ => dens D.ω₀ e x₀ y.1) (extChartAt 𝓘(ℝ, E) x₀ x₀, l₀) :=
    ContinuousAt.comp (g := dens D.ω₀ e x₀) (f := Prod.fst)
      ((dens_smooth D.ω₀ e x₀).continuousOn.continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hz))
        continuous_fst.continuousAt
  have h5 := ContinuousAt.comp (x := ((l₀, x₀) : ℂ × M)) (f := fun p : ℂ × M =>
    ((extChartAt 𝓘(ℝ, E) x₀ p.2, p.1) : E × ℂ)) (h3.div h4 (dens_pos D.kahler he x₀ hz).ne') hc
  refine h5.congr ?_
  filter_upwards [h2] with p hp
  have h6 := (extChartAt 𝓘(ℝ, E) x₀).map_source hp
  simp only [Function.comp, Pi.div_apply]
  rw [dT_DG 𝒳 h1 he hrot x₀ h6, (extChartAt 𝓘(ℝ, E) x₀).left_inv hp,
    mul_div_cancel_right₀ _ (dens_pos D.kahler he x₀ h6).ne']

end Density

end WeightedYTD.Push
