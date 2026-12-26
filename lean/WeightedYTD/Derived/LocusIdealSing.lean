/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.LocusIdealPsh
public import WeightedYTD.Proofs.WeightedSlope
import all WeightedYTD.Proofs.WeightedSlope
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Topology.FiberBundle.Separation

/-!
# The potential of an effective vertical divisor

A closed form in the class of a vertical divisor with nonnegative coefficients has a plurisubharmonic potential
that is locally bounded away from the central fibre.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

namespace LocusSing

section Forms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : Type*} [TopologicalSpace N]
  [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- Two forms that agree on a dense part of an open set agree on the open set. -/
theorem eval₂_eq_of_dense [T2Space N] {S U : Set N} (hS : Dense S) (hU : IsOpen U)
    {φ ψ : SmoothTwoForm 𝓘(ℝ, F) N}
    (h : ∀ x ∈ U, x ∈ S → ∀ a b : F, φ.eval₂ x a b = ψ.eval₂ x a b) {x : N} (hx : x ∈ U) (a b : F) :
    φ.eval₂ x a b = ψ.eval₂ x a b := by
  have hcont (φ : SmoothTwoForm 𝓘(ℝ, F) N) :
      Continuous fun x ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ) x (φ.val x) :=
    ((isSmoothBundleForm_def ∞ φ.val).mp (mem_smoothBundleForms.mp φ.property)).continuous
  have hcl : IsClosed {x | TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ) x (φ.val x) =
      TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ) x (ψ.val x)} := isClosed_eq (hcont φ) (hcont ψ)
  have h1 : x ∈ closure (U ∩ S) := hS.open_subset_closure_inter hU hx
  have h2 := closure_minimal (fun y (hy : y ∈ U ∩ S) => by
    have h3 : φ.val y = ψ.val y := SmoothBundleForm.apply_eq_of_eval₂_eq (h y hy.1 hy.2)
    simp only [Set.mem_ofPred_eq, h3]) hcl h1
  have h3 : φ.val x = ψ.val x := by simpa using h2
  exact (SmoothBundleForm.eval₂_apply φ x a b).trans
    ((congrArg (fun A => A ![a, b]) h3).trans (SmoothBundleForm.eval₂_apply ψ x a b).symm)

end Forms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem exists_isDivisorForm (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y, 𝒴.IsDivisorForm θ d := 𝒴.exists_isDivisorForm' d

variable {𝒴 : SncModel E M}

private theorem logDiv_noncentral (e : 𝒴.ι → ℝ) {y : 𝒴.Y} (hy : ¬𝒴.Central y) (p : 𝒴.Y) :
    𝒴.logDiv e y p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : y ∉ 𝒴.comp i := fun h => hy (𝒴.comp_subset i y h)
  simp [h]

private theorem eventually_noncentral {y : 𝒴.Y} (hy : ¬𝒴.Central y) : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p :=
  𝒴.isClosed_central.isOpen_compl.mem_nhds hy

/-- Near every point the form is `dd^c` of the smooth part of the potential. -/
theorem exists_local_potential {Ξ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {e : 𝒴.ι → ℝ}
    (h : 𝒴.IsDivisorForm Ξ e) : ∃ g : 𝒴.Y → ℝ, ∀ y, ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      (∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv e y p) ∧
        ∀ᶠ p in 𝓝 y, ∀ a b : E × ℂ, Ξ.eval₂ p a b = (ddc G).eval₂ p a b := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨g, fun y => ?_⟩
  by_cases hy : 𝒴.Central y
  · obtain ⟨G, hG⟩ := h2 y hy
    refine ⟨G, hG, ?_⟩
    obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.1
      (hG.and ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2))
    filter_upwards [hUo.mem_nhds hyU] with p hp
    refine eval₂_eq_of_dense 𝒴.dense_not_central hUo (fun q hq hqc a b => ?_) hp
    obtain ⟨G', hG', hΞ⟩ := h1 q hqc
    obtain ⟨L, hL, hL0⟩ := 𝒴.logDiv_pluriharmonic e hy hqc (hU hq).2
    have h3 : (G' : 𝒴.Y → ℝ) =ᶠ[𝓝 q] (G + (-1 : ℝ) • L : SmoothFun (E × ℂ) 𝒴.Y) := by
      filter_upwards [hG', hL, hUo.mem_nhds hq, eventually_noncentral hqc] with x h4 h5 h6 h7
      have h8 := (hU h6).1 h7
      rw [h4, h5] at h8
      change G' x = G x + (-1 : ℝ) * L x
      linarith
    rw [hΞ, ddc_congr h3, ddc_add_eval, ddc_smul_eval, hL0, mul_zero, add_zero]
  · obtain ⟨G, hG, -⟩ := h1 y hy
    refine ⟨G, ?_, ?_⟩
    · filter_upwards [hG] with p hp _
      rw [logDiv_noncentral e hy, sub_zero, hp]
    · filter_upwards [hG.eventuallyEq_nhds, eventually_noncentral hy] with p hp hpc a b
      obtain ⟨G', hG', hΞ⟩ := h1 p hpc
      rw [hΞ]
      exact ddc_congr (hG'.symm.trans hp) a b

open LocusPsh

private theorem eventually_localEqn_ne (y : 𝒴.Y) :
    ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → ∀ i, 𝒴.localEqn y i p ≠ 0 := by
  by_cases hy : 𝒴.Central y
  · filter_upwards [(𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2] with p hp hc i h
    exact hc (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hy i hp).1 h))
  · refine Eventually.of_forall fun p _ i => ?_
    have h : y ∉ 𝒴.comp i := fun h => hy (𝒴.comp_subset i y h)
    simp [SncModel.localEqn, h]

/-- The local equations in the preferred chart. -/
private theorem eventually_differentiableAt (y : 𝒴.Y) :
    ∀ᶠ w in 𝓝 (chartAt (E × ℂ) y y), ∀ i,
      DifferentiableAt ℂ (fun w => 𝒴.localEqn y i ((chartAt (E × ℂ) y).symm w)) w := by
  have h1 : (chartAt (E × ℂ) y).target ∈ 𝓝 (chartAt (E × ℂ) y y) :=
    (chartAt (E × ℂ) y).open_target.mem_nhds (mem_chart_target (E × ℂ) y)
  have h2 : Tendsto (chartAt (E × ℂ) y).symm (𝓝 (chartAt (E × ℂ) y y)) (𝓝 y) := by
    have h3 := ((chartAt (E × ℂ) y).continuousAt_symm (mem_chart_target (E × ℂ) y)).tendsto
    rwa [(chartAt (E × ℂ) y).left_inv (mem_chart_source (E × ℂ) y)] at h3
  filter_upwards [h1, h2.eventually ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2)] with w h4 h5 i
  have h6 := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, E × ℂ)) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas y) h4
  exact ((𝒴.localEqn_contMDiffAt y i h5).comp w h6).contDiffAt.differentiableAt (by simp)

/-- **The potential of an effective divisor.** -/
theorem exists_isThetaPsh {Ξ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {e : 𝒴.ι → ℝ}
    (h : 𝒴.IsDivisorForm Ξ e) (he : ∀ i, 0 ≤ e i) : ∃ u : 𝒴.Y → EReal, IsThetaPsh Ξ u ∧
      ∀ q, ¬𝒴.Central q → ∃ B : ℝ, ∀ᶠ p in 𝓝 q, (B : EReal) ≤ u p := by
  obtain ⟨g, hg⟩ := exists_local_potential h
  choose G hG hΞ using hg
  let S : Set 𝒴.Y := {y | ¬𝒴.Central y}
  have hS : Dense S := 𝒴.dense_not_central
  let u : 𝒴.Y → EReal := extendFrom S fun p => ((-g p : ℝ) : EReal)
  let L : 𝒴.Y → 𝒴.Y → EReal := fun y p => sumLog e fun i => 𝒴.localEqn y i p
  have hcont : ∀ y, ∀ p ∈ (𝒴.chart y).source,
      ContinuousAt (fun q => ((-(G y q) : ℝ) : EReal) + L y q) p := fun y p hp => by
    have h1 : ContinuousAt (fun q => ((-(G y q) : ℝ) : EReal)) p :=
      (continuous_coe_real_ereal.comp (G y).contMDiff.continuous.neg).continuousAt
    have h2 : ContinuousAt (L y) p := (continuous_sumLog he).continuousAt.comp
      (continuousAt_pi.2 fun i => (𝒴.localEqn_contMDiffAt y i hp).continuousAt)
    exact ContinuousAt.comp (f := fun q => (((-(G y q) : ℝ) : EReal), L y q))
      (g := fun p : EReal × EReal => p.1 + p.2)
      (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))) (h1.prodMk h2)
  have hsrc : ∀ y, ∀ᶠ p in 𝓝 y, p ∈ (𝒴.chart y).source := fun y =>
    (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2
  have key : ∀ y, ∀ᶠ p in 𝓝 y, u p = ((-(G y p) : ℝ) : EReal) + L y p := fun y => by
    filter_upwards [(hG y).eventually_nhds, (eventually_localEqn_ne y).eventually_nhds, hsrc y]
      with p h1 h2 h3
    refine extendFrom_eq (hS p) (((hcont y p h3).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with q hq h4 h5
    change ((-(G y q) : ℝ) : EReal) + sumLog e (fun i => 𝒴.localEqn y i q) = _
    have h6 : 𝒴.logDiv e y q = ∑ i, e i * Real.log ‖𝒴.localEqn y i q‖ := 𝒴.logDiv_eq e y q
    rw [sumLog_of_ne fun i _ => h5 hq i, ← EReal.coe_add, h4 hq, h6]
    congr 1
    ring
  have hucont : Continuous u := continuous_iff_continuousAt.2 fun y =>
    (hcont y y (𝒴.chart_mem y).2).congr ((key y).mono fun p hp => hp.symm)
  have hreal : ∀ q, ¬𝒴.Central q → ∃ x : ℝ, u q = x := fun q hq => by
    refine ⟨-(G q q) + ∑ i, e i * Real.log ‖𝒴.localEqn q i q‖, ?_⟩
    rw [(key q).self_of_nhds, EReal.coe_add]
    exact congrArg _ (sumLog_of_ne fun i _ => (eventually_localEqn_ne q).self_of_nhds hq i)
  refine ⟨u, ⟨fun p => ?_, hucont.upperSemicontinuous, hS.mono fun q hq => ?_, fun p => ?_⟩,
    fun q hq => ?_⟩
  · rw [(key p).self_of_nhds]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (sumLog_ne_top he _)
  · obtain ⟨x, hx⟩ := hreal q hq
    change u q ≠ ⊥
    rw [hx]
    exact EReal.coe_ne_bot x
  · have h2 : Tendsto (chartAt (E × ℂ) p).symm (𝓝 (chartAt (E × ℂ) p p)) (𝓝 p) := by
      have h3 := ((chartAt (E × ℂ) p).continuousAt_symm (mem_chart_target (E × ℂ) p)).tendsto
      rwa [(chartAt (E × ℂ) p).left_inv (mem_chart_source (E × ℂ) p)] at h3
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((h2.eventually (key p)).and (eventually_differentiableAt p))
    refine ⟨G p, r / 2, half_pos hr, hΞ p, fun w hw c hc φ hφ hle => ?_⟩
    have hmem : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, w + ζ • c ∈ Metric.ball (chartAt (E × ℂ) p p) r :=
      fun ζ hζ => by
        rw [mem_ball_iff_norm] at hw ⊢
        rw [add_sub_right_comm]
        refine (norm_add_le _ _).trans_lt ?_
        rw [mem_closedBall_zero_iff] at hζ
        have h1 : ‖ζ • c‖ ≤ ‖c‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) hζ
        linarith
    have hval : ∀ w' ∈ Metric.ball (chartAt (E × ℂ) p p) r,
        (G p ((chartAt (E × ℂ) p).symm w') : EReal) + u ((chartAt (E × ℂ) p).symm w') =
          L p ((chartAt (E × ℂ) p).symm w') := fun w' hw' => by
      rw [(hball w' hw').1, ← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
    have hO : IsOpen {ζ : ℂ | w + ζ • c ∈ Metric.ball (chartAt (E × ℂ) p p) r} :=
      Metric.isOpen_ball.preimage (by fun_prop)
    have h0 := hmem 0 (by simp)
    have hmain := sumLog_submean he
      (f := fun i ζ => 𝒴.localEqn p i ((chartAt (E × ℂ) p).symm (w + ζ • c))) (fun i ζ hζ => by
        refine DifferentiableOn.analyticAt (s := {ζ : ℂ | w + ζ • c ∈ Metric.ball (chartAt (E × ℂ) p p) r})
          (fun ξ hξ => ?_) (hO.mem_nhds (hmem ζ hζ))
        exact (DifferentiableAt.comp ξ
          (g := fun w => 𝒴.localEqn p i ((chartAt (E × ℂ) p).symm w)) (f := fun ξ : ℂ => w + ξ • c)
          ((hball _ hξ).2 i) (by fun_prop)).differentiableWithinAt) hφ fun t => by
        have h1 := hle t
        rwa [hval _ (hmem _ (by simp [Complex.norm_exp]))] at h1
    simp only [zero_smul, add_zero] at hmain h0
    rw [hval w h0]
    exact hmain
  · obtain ⟨x, hx⟩ := hreal q hq
    have h1 : ((x - 1 : ℝ) : EReal) < u q := by
      rw [hx, EReal.coe_lt_coe_iff]
      linarith
    exact ⟨x - 1, (hucont.continuousAt.eventually (lt_mem_nhds h1)).mono fun p hp => le_of_lt hp⟩

end LocusSing

end WeightedYTD
