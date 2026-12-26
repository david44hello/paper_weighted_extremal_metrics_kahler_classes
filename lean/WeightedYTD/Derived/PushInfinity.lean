/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushCurve
import WeightedYTD.Derived.PushInfinityBase
import WeightedYTD.Derived.PushInfinityCut
import WeightedYTD.Proofs.WeightedSlope
import all WeightedYTD.Proofs.WeightedSlope
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# The weighted energy on the base at infinity

The formula for test functions with support off the special fibres extends over the fibre at infinity, because the
energy is continuous there.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
/-- The map `(t, x) ↦ point x t` for real `t`. -/
private theorem contMDiff_point_ofReal :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℂ) ∞ fun p : ℝ × M => 𝒳.point p.2 (p.1 : ℂ) := by
  have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E × ℂ) ∞
      fun p : M × ℂ => 𝒳.point p.1 p.2 := by
    have h := 𝒳.point_holomorphic
    rw [← modelWithCornersSelf_prod] at h ⊢
    simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars ℝ
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff.contMDiff
  exact h1.comp (contMDiff_snd.prodMk (h2.comp contMDiff_fst))

omit [T2Space M] [CompactSpace M] in
/-- The potentials of the slices over the real line are a smooth family, also at infinity. -/
private theorem contMDiff_slice_ofReal :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 𝒳.slice (p.1 : ℂ) p.2 := by
  intro p
  obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point p.2 (p.1 : ℂ))
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => G (𝒳.point p.2 (p.1 : ℂ))) p :=
    (G.contMDiff.comp 𝒳.contMDiff_point_ofReal) p
  refine h1.congr_of_eventuallyEq ?_
  exact (𝒳.contMDiff_point_ofReal.continuous.tendsto p).eventually hG

omit [T2Space M] in
/-- Integrals of continuous families over the slices are continuous, also at infinity. -/
private theorem continuous_intDiv_slice_ofReal {g : ℝ → M → ℝ}
    (hg : Continuous fun p : ℝ × M => g p.1 p.2) :
    Continuous fun t : ℝ => intDiv (D.form (𝒳.slice (t : ℂ))) (g t) := by
  refine continuous_const.mul ?_
  refine continuous_integralTopForm_family D.kahler (Θ := fun t =>
    ((D.form (𝒳.slice (t : ℂ))).wedgePow (finrank ℂ E)).val) (fun p => ?_) hg
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)) 0
      (fun q : ℝ × M => Bundle.TotalSpace.mk' (E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
        (E := fun y : M => TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] Bundle.Trivial M ℝ y)
        q.2 (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x (q.1 : ℂ))
          (𝒳.Ω.wedgePow (finrank ℂ E)).val q.2)) p := by
    refine ContMDiffAt.mpullback_form_family (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (n := 1)
      (f := fun (q : ℝ × M) x => 𝒳.point x (q.1 : ℂ)) (g := Prod.snd) (p₀ := p)
      (((𝒳.Ω.wedgePow (finrank ℂ E)).isSmoothForm.of_le (by simp)).contMDiff _) ?_
      contMDiffAt_snd (by simp)
    have h2 : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℂ) ∞
        fun q : (ℝ × M) × M => 𝒳.point q.2 (q.1.1 : ℂ) :=
      𝒳.contMDiff_point_ofReal.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
    exact (h2.of_le (by simp)) _
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact congrArg (Bundle.TotalSpace.mk' (E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
    (E := fun y : M => TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] Bundle.Trivial M ℝ y)
    q.2) (𝒳.wedgePow_slice _ _ q.2)

/-- The energy of the slices is continuous, also at infinity, by the first variation along the slices. -/
private theorem continuous_mabuchi_slice (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) :
    Continuous fun t : ℝ => D.mabuchi v q (𝒳.slice (t : ℂ)) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  let γ : D.SmoothPath (𝒳.slicePot ((t₀ - 1 : ℝ) : ℂ)) (𝒳.slicePot ((t₀ + 1 : ℝ) : ℂ)) :=
    { toFun := fun t => 𝒳.slice ((t₀ - 1 + 2 * t : ℝ) : ℂ)
      smooth := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
            fun p : ℝ × M => (t₀ - 1 + 2 * p.1, p.2) :=
          (contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd
        exact 𝒳.contMDiff_slice_ofReal.comp h1
      mem := fun t _ => ⟨𝒳.isKahlerForm_slice _, 𝒳.slice_invariant _⟩
      source := by
        change 𝒳.slice _ = 𝒳.slice _
        congr 2; ring
      target := by
        change 𝒳.slice _ = 𝒳.slice _
        congr 2; ring }
  have h1 := (hV v q hv hq _ _ γ (1 / 2) ⟨by norm_num, by norm_num⟩).continuousWithinAt
  have h2 : ContinuousAt (fun t : ℝ => D.mabuchi v q (𝒳.slice ((t₀ - 1 + 2 * t : ℝ) : ℂ))) (1 / 2) :=
    h1.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have h3 : ContinuousAt (fun s : ℝ => (s - (t₀ - 1)) / 2) t₀ := by fun_prop
  have h4 : (t₀ - (t₀ - 1)) / 2 = 1 / 2 := by ring
  have h5 := ContinuousAt.comp (f := fun s : ℝ => (s - (t₀ - 1)) / 2) (x := t₀)
    (by rw [h4]; exact h2) h3
  refine h5.congr (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  congr 3
  ring

/-- The modified energy extends to a continuous function on the base near infinity. -/
private theorem exists_energy_extension (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    ∃ B : ℝ → ℝ, Continuous B ∧
      ∀ l : ℂ, l ≠ 0 → 𝒳.modifiedMabuchi v q P (Real.log ‖l‖) = B ‖l‖ := by
  obtain ⟨T, hT0, hTc, hT⟩ := 𝒳.exists_trace_extension
  refine ⟨fun t => (2 * Real.pi)⁻¹ * D.mabuchi v q (𝒳.slice (t : ℂ)) -
    intDiv (D.form (𝒳.slice (t : ℂ))) fun x => Real.log (T (𝒳.point x (t : ℂ))) *
      v fun i => 𝒳.mom i (𝒳.point x (t : ℂ)), ?_, fun l hl => ?_⟩
  · refine (continuous_const.mul (𝒳.continuous_mabuchi_slice hV hv hq)).sub
      (𝒳.continuous_intDiv_slice_ofReal (Continuous.mul ?_ ?_))
    · refine continuous_iff_continuousAt.2 fun p => ContinuousAt.log ?_ (hT0 p.2 _).ne'
      exact ContinuousAt.comp (f := fun p : ℝ × M => 𝒳.point p.2 (p.1 : ℂ)) (x := p) (hTc p.2 _)
        𝒳.contMDiff_point_ofReal.continuous.continuousAt
    · exact (𝒳.continuous_weight hV hv.1).comp 𝒳.contMDiff_point_ofReal.continuous
  · have h0 : 0 < ‖l‖ := norm_pos_iff.2 hl
    have h1 : ((‖l‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    unfold modifiedMabuchi
    simp only [hP.mom_eq]
    rw [hP.val_eq, Real.exp_log h0]
    simp only [hT _ _ h1]

end Test

/-- The formula extends over the fibre at infinity. -/
theorem lahdiliPush_of_punctured (hV : FirstVariation D) (hn : 2 ≤ finrank ℂ E) (h : LahdiliPunctured D) :
    LahdiliPush D := by
  intro 𝒳 v q hred hv hq P hP F hF hFc
  let _ : MeasurableSpace (E × ℂ) := borel (E × ℂ)
  have : BorelSpace (E × ℂ) := ⟨rfl⟩
  obtain ⟨B, hB, hAB⟩ := 𝒳.exists_energy_extension hV hv hq hP
  obtain ⟨G, hG, hGF, hGl, hGint⟩ := exists_cut_origin hF hFc
  have hae : ∀ᵐ l : ℂ, l ≠ 0 := by simp [ae_iff]
  -- the left side, with the continuous extension of the energy
  have hleft : ∀ F' : ℂ → ℝ, ∫ l : ℂ, 𝒳.modifiedMabuchi v q P (Real.log ‖l‖) *
      (iteratedFDeriv ℝ 2 F' l ![1, 1] + iteratedFDeriv ℝ 2 F' l ![Complex.I, Complex.I]) =
        ∫ l : ℂ, B ‖l‖ * planeLap F' l := fun F' => by
    refine integral_congr_ae ?_
    filter_upwards [hae] with l hl
    rw [hAB l hl]
    rfl
  let Ψ : 𝒳.Y → ℝ := fun y => q (fun i => 𝒳.mom i y) - scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y +
    laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y
  have hΨ : Continuous Ψ := ((𝒳.continuous_weight hV hq).sub (𝒳.continuous_scalV hV hv.1)).add
    (continuous_laplacian 𝒳.kahler ((𝒳.contMDiff_weight hV hv.1).of_le (by simp)))
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ.continuousOn
  obtain ⟨K', hK'⟩ := hF.continuous.bounded_above_of_compact_support hFc
  have hK0 : 0 ≤ K' := (norm_nonneg _).trans (hK' 0)
  have hGK : ∀ j l, |G j l| ≤ K' := fun j l => (hGF j l).trans (hK' l)
  -- the first integral on the right side
  have h1 : Tendsto (fun j => intDiv 𝒳.Ω fun y => 𝒳.pull (G j) y * Ψ y) atTop
      (𝓝 (intDiv 𝒳.Ω fun y => 𝒳.pull F y * Ψ y)) := by
    refine (tendsto_intPow 𝒳.Ω (C := K' * K)
      (fun j => (𝒳.continuous_pull (hG j).1.continuous (hG j).2.1).mul hΨ)
      ((𝒳.continuous_pull hF.continuous hFc).mul hΨ) (fun j y => ?_)
      𝒳.isNullSet_infty fun y hy => ?_).const_mul _
    · change |𝒳.pull (G j) y * Ψ y| ≤ K' * K
      rw [abs_mul]
      refine mul_le_mul ?_ (hK y trivial) (abs_nonneg _) hK0
      unfold Test.pull
      split_ifs
      · simpa using hK0
      · exact hGK j _
    · refine Tendsto.mul_const _ ?_
      unfold Test.pull
      split_ifs with hyc
      · exact tendsto_const_nhds
      · refine hGl _ fun h0 => hy ?_
        have h2 := 𝒳.point_eq y hyc
        rw [h0] at h2
        change 𝒳.base y = OnePoint.infty
        rw [← h2, 𝒳.base_point]
        simp
  -- the second integral on the right side
  have h2 : Tendsto (fun j => ∫ l : ℂ, G j l * (4 / (1 + ‖l‖ ^ 2) ^ 2)) atTop
      (𝓝 (∫ l : ℂ, F l * (4 / (1 + ‖l‖ ^ 2) ^ 2))) := by
    refine tendsto_integral_of_dominated_convergence (fun l : ℂ => K' * ((4 : ℝ) / (1 + ‖l‖ ^ 2) ^ 2))
      (fun j => ?_) (integrable_round.const_mul K') (fun j => Eventually.of_forall fun l => ?_) ?_
    · exact ((hG j).1.continuous.aestronglyMeasurable).mul integrable_round.aestronglyMeasurable
    · have h1 : (0 : ℝ) ≤ 4 / (1 + ‖l‖ ^ 2) ^ 2 := by positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_right (hGK j l) h1
    · filter_upwards [hae] with l hl
      exact (hGl l hl).mul_const _
  rw [hleft]
  refine tendsto_nhds_unique (hGint (fun l => B ‖l‖) (hB.comp continuous_norm)) ?_
  refine (h1.add (h2.const_mul (2 * intDiv D.ω₀ fun x => v fun i => D.m i x))).congr fun j => ?_
  rw [← hleft (G j)]
  exact (h hn 𝒳 v q hred hv hq P hP (G j) (hG j).1 (hG j).2.1 (hG j).2.2).symm

/-- The formula for all dimensions. -/
theorem lahdiliPush (hV : FirstVariation D) (h : LahdiliPunctured D) : LahdiliPush D := by
  have hpos := D.dim_pos
  by_cases hn : finrank ℂ E = 1
  · exact lahdiliPush_curve hV hn
  · exact lahdiliPush_of_punctured hV (by omega) h

end WeightedYTD
