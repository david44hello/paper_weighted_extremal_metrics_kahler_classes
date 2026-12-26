/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Proofs.TorusLift
public import WeightedYTD.Proofs.Reduction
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
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.Orientation
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The slope of the ordinary energy as an integral

The number `M^NA` of a test configuration is the integral of the log discrepancy against the Monge–Ampère
measure plus multiples of the energies, and this measure is nonnegative.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Positivity of the intersection numbers of the components -/

section Trace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The mixed integral is the integral of the trace, and the trace is continuous. -/
private theorem fs_exists_trace [CompactSpace N] (hF : 0 < finrank ℂ F)
    {β κ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    (hκ : κ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F N)) :
    ∃ τ : N → ℝ, Continuous τ ∧ (∀ x, ∃ e : Basis (Fin (finrank ℂ F)) ℂ F,
        (∀ i, β.eval₂ x (e i) (Complex.I • e i : F) = 1) ∧
          τ x = ∑ i, κ.eval₂ x (e i) (Complex.I • e i : F)) ∧
      intMixed β κ = (finrank ℂ F : ℝ)⁻¹ * intPow β τ := by
  have hnR : finrank ℝ F = 2 * finrank ℂ F := finrank_real_of_complex F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  obtain ⟨C, hC1, hC2⟩ := exists_intMixed_coeff hF β 0 κ
  have h1 : intMixed β κ = (finrank ℂ F : ℝ)⁻¹ *
      integralTopForm (complexManifoldOrientation F N) (C 0).val := by
    have h := hC1 0
    rw [zero_smul, add_zero] at h
    rw [h, Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul]
    · intro j _ hj; rw [zero_pow hj, zero_mul]
    · intro hn; simp at hn
  let b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F := Module.finBasisOfFinrankEq ℝ F hnR
  let σ : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) := (β.wedgePow (finrank ℂ F)).val
  let Θ : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) := (C 0).val
  have hσ : IsSmoothForm 𝓘(ℝ, F) ∞ σ := (β.wedgePow _).isSmoothForm
  have hΘ : IsSmoothForm 𝓘(ℝ, F) ∞ Θ := (C 0).isSmoothForm
  let τ : N → ℝ := fun x => (Θ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b /
    (σ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b
  have hprop : ∀ x, (Θ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) =
      τ x • (σ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) := fun x =>
    top_form_eq_smul _ _ b (wedgePow_basis_ne_zero hβ x b)
  refine ⟨τ, ?_, fun x => ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    let e := extChartAt 𝓘(ℝ, F) p
    have hne : ∀ x ∈ e.source, σ.inChartAt p (e x) b ≠ 0 := fun x hx =>
      inChartAt_basis_ne_zero σ hx b fun h0 => wedgePow_basis_ne_zero hβ x b (by
        change (σ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b = 0
        rw [h0]; rfl)
    have hrat : τ =ᶠ[𝓝 p] fun q => Θ.inChartAt p (e q) b / σ.inChartAt p (e q) b := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, F)) p] with q hq
      rw [eq_div_iff (hne _ hq), RoughForm.inChartAt_apply, RoughForm.inChartAt_apply,
        e.left_inv hq]
      exact (DFunLike.congr_fun (hprop q) _).symm
    refine ContinuousAt.congr ?_ hrat.symm
    have hchart : ContinuousAt (fun q : N => e q) p := continuousAt_extChartAt p
    have h4 : ∀ {η : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F)}, IsSmoothForm 𝓘(ℝ, F) ∞ η →
        ContinuousAt (fun q : N => η.inChartAt p (e q)) p := fun {η} hη =>
      ContinuousAt.comp (f := fun q : N => e q) (x := p)
        ((hη.continuousOn_inChartAt p).continuousAt
          ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))) hchart
    have hev : Continuous fun A : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ => A b :=
      continuous_eval_const (b : Fin (2 * finrank ℂ F) → F)
    exact (hev.continuousAt.comp (h4 hΘ)).div (hev.continuousAt.comp (h4 hσ))
      (hne _ (mem_extChartAt_source p))
  · obtain ⟨e, μ, -, he2, he3, he4⟩ := exists_frame hβ hκ x
    refine ⟨e, fun i => by simpa using he2 i i, ?_⟩
    rw [Finset.sum_congr rfl fun i _ => he3 i]
    have h3 : HasDerivAt (fun t : ℝ => (∏ i, (1 + t * μ i)) * (β.val x).wedgePow (finrank ℂ F) b)
        ((∑ i, μ i) * (β.val x).wedgePow (finrank ℂ F) b) 0 := by
      refine HasDerivAt.mul_const ?_ _
      have h4 := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i (t : ℝ) => 1 + t * μ i)
        (f' := μ) (x := 0) fun i _ => by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (μ i)).const_add 1
      simpa using h4
    have h5 : (fun t : ℝ => ((β + t • κ).val x).wedgePow (finrank ℂ F) b) =
        fun t => (∏ i, (1 + t * μ i)) * (β.val x).wedgePow (finrank ℂ F) b := by
      funext t; rw [he4 t]; rfl
    have h6 := hC2 x b
    rw [h5] at h6
    have h7 := h6.unique h3
    have h8 : (σ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b = (β.val x).wedgePow (finrank ℂ F) b := by
      change ((β.wedgePow (finrank ℂ F)).val x) b = _
      rw [SmoothForm.wedgePow_apply]
    have h9 := wedgePow_basis_ne_zero hβ x b
    change (Θ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b / (σ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b = _
    rw [div_eq_iff h9, h8]
    exact h7
  · rw [h1]
    congr 1
    unfold intPow
    refine congrArg _ (funext fun x => ?_)
    exact hprop x

/-- A lower bound of the form on a dense set gives a lower bound of the mixed integral. -/
private theorem fs_intMixed_ge [CompactSpace N] (hF : 0 < finrank ℂ F)
    {β κ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    (hκ : κ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F N)) {S : Set N} (hS : Dense S)
    {f : N → ℝ} (hf : Continuous f) (h : ∀ x ∈ S, ∀ v : F,
      f x * β.eval₂ x v (Complex.I • v : F) ≤ κ.eval₂ x v (Complex.I • v : F)) :
    intPow β f ≤ intMixed β κ := by
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := fs_exists_trace hF hβ hκ
  have hn : (0 : ℝ) < finrank ℂ F := by exact_mod_cast hF
  have h1 : ∀ x ∈ S, (finrank ℂ F : ℝ) * f x ≤ τ x := fun x hx => by
    obtain ⟨e, he1, he2⟩ := hτ1 x
    have h2 : ∑ _i : Fin (finrank ℂ F), f x ≤ ∑ i, κ.eval₂ x (e i) (Complex.I • e i : F) :=
      Finset.sum_le_sum fun i _ => by
        have h3 := h x hx (e i)
        rwa [he1 i, mul_one] at h3
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [he2]; exact h2
  have hc : Continuous fun x => (finrank ℂ F : ℝ) * f x := continuous_const.mul hf
  have h2 : ∀ x, (finrank ℂ F : ℝ) * f x ≤ τ x := fun x =>
    closure_minimal (t := {x | (finrank ℂ F : ℝ) * f x ≤ τ x}) h1 (isClosed_le hc hτ) (hS x)
  have h3 : intPow β (fun x => (finrank ℂ F : ℝ) * f x) ≤ intPow β τ := intPow_mono' hF hβ hc hτ h2
  rw [intPow_const_mul'] at h3
  rw [hτ2, inv_mul_eq_div, le_div_iff₀ hn, mul_comm]
  exact h3

end Trace

section Chain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

private theorem fs_second_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → ℝ} {χ : ℝ → ℝ}
    {z : V} (hφ : ContDiffAt ℝ ∞ φ z) (hχ : ContDiff ℝ ∞ χ) (w : V) :
    fderiv ℝ (fderiv ℝ (χ ∘ φ)) z w w = deriv (deriv χ) (φ z) * (fderiv ℝ φ z w) ^ 2 +
      deriv χ (φ z) * fderiv ℝ (fderiv ℝ φ) z w w := by
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  have h1 : fderiv ℝ (χ ∘ φ) =ᶠ[𝓝 z] fun y => deriv χ (φ y) • fderiv ℝ φ y := by
    filter_upwards [(hφ.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact (((hχ.differentiable (by simp)) (φ y)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h2 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun y => deriv χ (φ y) • fderiv ℝ φ y) _ z :=
    ((((hχ'.differentiable (by simp)) (φ z)).hasDerivAt.comp_hasFDerivAt z
      (hφ.differentiableAt (by simp)).hasFDerivAt)).smul h2.hasFDerivAt
  rw [h1.fderiv_eq, h3.fderiv]
  simp
  ring

/-- The operator `dd^c` of a convex function of a function, on a complex line. -/
private theorem fs_ddc_comp_ge {G u : SmoothFun F N} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {x : N}
    (h : u =ᶠ[𝓝 x] fun y => χ (G y)) (h2 : 0 ≤ deriv (deriv χ) (G x)) (v : F) :
    deriv χ (G x) * (ddc G).eval₂ x v (Complex.I • v : F) ≤ (ddc u).eval₂ x v (Complex.I • v : F) := by
  let z := extChartAt 𝓘(ℝ, F) x x
  have hz : z ∈ (extChartAt 𝓘(ℝ, F) x).target := mem_extChartAt_target x
  have hG : ContDiffAt ℝ ∞ (flat G x) z := contDiffAt_inChart G x hz
  have hGz : flat G x z = G x := by
    change G ((extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x)) = _
    rw [extChartAt_to_inv]
  have h1 : flat u x =ᶠ[𝓝 z] χ ∘ flat G x := by
    have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, F)) x).tendsto
    rw [extChartAt_to_inv] at h3
    exact h3.eventually h
  have hII : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hπ : 0 < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
  have hval : ∀ w : SmoothFun F N, (ddc w).eval₂ x v (Complex.I • v : F) = Real.pi⁻¹ * (2⁻¹ *
      (fderiv ℝ (fderiv ℝ (flat w x)) z (Complex.I • v) (Complex.I • v) +
        fderiv ℝ (fderiv ℝ (flat w x)) z v v)) := fun w => by
    rw [ddc_eval, realIDelDelBar_eval_flat, hII, map_neg, sub_neg_eq_add]
  rw [hval, hval, h1.fderiv.fderiv_eq, fs_second_comp hG hχ, fs_second_comp hG hχ, hGz]
  have h5 : 0 ≤ Real.pi⁻¹ * (2⁻¹ * (deriv (deriv χ) (G x) * (fderiv ℝ (flat G x) z (Complex.I • v)) ^ 2 +
      deriv (deriv χ) (G x) * (fderiv ℝ (flat G x) z v) ^ 2)) := by positivity
  linarith

end Chain

section Positive

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SncModel

/-- The square of the norm of the canonical section of an effective divisor is a smooth function. -/
private theorem fs_exists_section (𝒴 : SncModel E M) {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℕ}
    (hg : 𝒴.HasSing g fun i => (d i : ℝ)) : ∃ S : SmoothFun (E × ℂ) 𝒴.Y,
      (∀ y, 0 ≤ S y) ∧ ∀ y, ¬𝒴.Central y → S y = Real.exp (-2 * g y) := by
  obtain ⟨S, hS, hS1⟩ := exists_contMDiff_extension 𝓘(ℝ, E × ℂ) 𝒴.dense_not_central
    (f := fun p => Real.exp (-2 * g p)) fun y => by
      have hexp : ∀ G : SmoothFun (E × ℂ) 𝒴.Y,
          ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ fun p => Real.exp (-2 * G p) := fun G =>
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp G.contMDiff
      by_cases hy : 𝒴.Central y
      · obtain ⟨G, hG⟩ := hg.near y hy
        refine ⟨fun p => Real.exp (-2 * G p) * ‖𝒴.monomial d y p‖ ^ 2, ?_, ?_⟩
        · filter_upwards [𝒴.eventually_source y] with p hp
          refine (hexp G).contMDiffAt.mul ?_
          have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.monomial d y) p := by
            unfold monomial
            exact contMDiffAt_finsetProd fun i _ => (𝒴.localEqn_contMDiffAt y i hp).pow _
          have h2 : ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℂ) ∞ (𝒴.monomial d y) p := by
            simpa only [modelWithCornersSelf_restrictScalars] using h1.restrictScalars ℝ
          exact (contDiff_norm_sq ℝ).contMDiff.contMDiffAt.comp p h2
        · filter_upwards [hG, 𝒴.eventually_source y] with p h1 h2 h3
          have h4 : ∀ i, 0 < ‖𝒴.localEqn y i p‖ := fun i =>
            norm_pos_iff.2 (𝒴.localEqn_ne_zero hy i h2 h3)
          have h5 : ‖𝒴.monomial d y p‖ ^ 2 = Real.exp (2 * 𝒴.logDiv (fun i => (d i : ℝ)) y p) := by
            rw [logDiv_eq, two_mul, Real.exp_add, ← sq, Real.exp_sum]
            congr 1
            unfold monomial
            rw [norm_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [norm_pow, ← Real.log_pow]
            exact (Real.exp_log (pow_pos (h4 i) _)).symm
          rw [h5, ← Real.exp_add, h1 h3]
          congr 1
          ring
      · obtain ⟨G, hG⟩ := hg.off y hy
        exact ⟨_, Eventually.of_forall fun p => (hexp G).contMDiffAt, hG.mono fun p hp _ => by rw [hp]⟩
  refine ⟨⟨S, hS⟩, fun y => ?_, hS1⟩
  exact closure_minimal (s := {y | ¬𝒴.Central y}) (t := {y | 0 ≤ S y})
    (fun p hp => by change 0 ≤ S p; rw [hS1 p hp]; exact (Real.exp_pos _).le)
    (isClosed_le continuous_const hS.continuous) (𝒴.dense_not_central y)

/-- The intersection number of an effective vertical divisor with the powers of a Kähler class is
nonnegative. -/
private theorem fs_intMixed_nonneg [T2Space M] [CompactSpace M] (𝒴 : SncModel E M)
    {Ω θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} (hΩ : Ω.IsKahlerForm (E × ℂ)) {d : 𝒴.ι → ℕ}
    (hθ : 𝒴.IsDivisorForm θ fun i => (d i : ℝ)) : 0 ≤ intMixed Ω θ := by
  have hF : 0 < finrank ℂ (E × ℂ) := by rw [finrank_prod, finrank_self]; omega
  let _ : MeasurableSpace (E × ℂ) := borel (E × ℂ)
  have : BorelSpace (E × ℂ) := ⟨rfl⟩
  obtain ⟨g, hg, hgθ⟩ := exists_isDdc hθ
  obtain ⟨hcl, hinv⟩ := IsDdc.closed_invariant hg hgθ
  obtain ⟨S, hS0, hS1⟩ := fs_exists_section 𝒴 hg
  have hpos : ∀ y (w : E × ℂ), w ≠ 0 → 0 < Ω.eval₂ y w (Complex.I • w : E × ℂ) := fun y w hw => by
    have h := SmoothTwoForm.tames_iff.mp hΩ.tames y w hw
    simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h
  have hnn : ∀ y (w : E × ℂ), 0 ≤ Ω.eval₂ y w (Complex.I • w : E × ℂ) := fun y w => by
    by_cases hw : w = 0
    · rw [hw]; exact (SmoothBundleForm.eval₂_zero_left Ω y _).ge
    · exact (hpos y w hw).le
  -- a lower bound of `θ`
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ y (w : E × ℂ),
      -C * Ω.eval₂ y w (Complex.I • w : E × ℂ) ≤ θ.eval₂ y w (Complex.I • w : E × ℂ) := by
    obtain ⟨ε, hε, h⟩ := exists_pos_perturbation Ω θ hnn fun y w hw h0 => absurd h0 (hpos y w hw).ne'
    refine ⟨(ε / 2)⁻¹, by positivity, fun y w => ?_⟩
    by_cases hw : w = 0
    · rw [hw]
      have h1 : Ω.eval₂ y (0 : E × ℂ) (Complex.I • (0 : E × ℂ) : E × ℂ) = 0 :=
        SmoothBundleForm.eval₂_zero_left Ω y _
      have h2 : θ.eval₂ y (0 : E × ℂ) (Complex.I • (0 : E × ℂ) : E × ℂ) = 0 :=
        SmoothBundleForm.eval₂_zero_left θ y _
      rw [h1, h2, mul_zero]
    · have h1 := h (ε / 2) (half_pos hε) (half_lt_self hε) y w hw
      have h2 : 0 < (ε / 2)⁻¹ := by positivity
      have h3 := mul_pos h2 h1
      rw [mul_add, inv_mul_cancel_left₀ (half_pos hε).ne'] at h3
      linarith
  -- the regularized potentials
  have key : ∀ ε : ℝ, 0 < ε → -C * intPow Ω (fun y => ε / (S y + ε)) ≤ intMixed Ω θ := by
    intro ε hε
    have hSε : ∀ y, 0 < S y + ε := fun y => add_pos_of_nonneg_of_pos (hS0 y) hε
    let u : SmoothFun (E × ℂ) 𝒴.Y := ⟨fun y => 2⁻¹ * Real.log (S y + ε), fun y =>
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (g := fun t : ℝ => 2⁻¹ * Real.log (t + ε)) y
        (contDiffAt_const.mul ((contDiffAt_id.add contDiffAt_const).log (hSε y).ne')).contMDiffAt
          S.contMDiff.contMDiffAt⟩
    let χ : ℝ → ℝ := fun t => 2⁻¹ * Real.log (Real.exp (-2 * t) + ε)
    have hpe : ∀ t : ℝ, 0 < Real.exp (-2 * t) + ε := fun t => add_pos (Real.exp_pos _) hε
    have hχ : ContDiff ℝ ∞ χ := contDiff_const.mul
      (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add contDiff_const).log
        fun t => (hpe t).ne')
    have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-2 * t) + ε) (-2 * Real.exp (-2 * t)) t :=
      fun t => by
        have h := (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).add_const ε
        convert h using 1; ring
    have hχ1 : deriv χ = fun t => ε / (Real.exp (-2 * t) + ε) - 1 := funext fun t => by
      have h := (((he t).log (hpe t).ne').const_mul (2⁻¹ : ℝ)).deriv
      refine h.trans ?_
      have := (hpe t).ne'
      field_simp
      ring
    have hχ2 : ∀ t, 0 ≤ deriv (deriv χ) t := fun t => by
      have h : HasDerivAt (fun t : ℝ => ε / (Real.exp (-2 * t) + ε) - 1)
          ((0 * (Real.exp (-2 * t) + ε) - ε * (-2 * Real.exp (-2 * t))) / (Real.exp (-2 * t) + ε) ^ 2) t :=
        ((hasDerivAt_const t ε).div (he t) (hpe t).ne').sub_const 1
      rw [hχ1, h.deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have := Real.exp_pos (-2 * t)
      nlinarith [mul_pos hε this]
    have hinv' : (θ + ddc u).Invariant (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y) :=
      invariant_of_dense dense_univ _ fun y _ v w => by
        have h := SmoothTwoForm.invariant_iff.mp hinv y v w
        simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
        have h1 := ev_add θ (ddc u) y (Complex.I • v) (Complex.I • w)
        have h2 := ev_add θ (ddc u) y v w
        rw [h1, h2, ddc_I]
        exact congrArg (· + _) h
    have hcont : Continuous fun y => -C * (ε / (S y + ε)) :=
      continuous_const.mul (continuous_const.div (S.contMDiff.continuous.add continuous_const)
        fun y => (hSε y).ne')
    have h1 := fs_intMixed_ge hF hΩ hinv' 𝒴.dense_not_central hcont fun y hy v => by
      have hy' : ¬𝒴.Central y := hy
      obtain ⟨G, hG⟩ := hg.off y hy'
      have h2 : u =ᶠ[𝓝 y] fun p => χ (G p) := by
        filter_upwards [hG, 𝒴.isOpen_noncentral.mem_nhds hy'] with p h3 h4
        change 2⁻¹ * Real.log (S p + ε) = _
        rw [hS1 p h4, h3]
      have h3 := fs_ddc_comp_ge hχ h2 (hχ2 _) v
      have h4 := hgθ y hy' G hG v (Complex.I • v)
      have h5 : S y = Real.exp (-2 * G y) := by rw [hS1 y hy', hG.self_of_nhds]
      rw [ev_add, h4]
      have h9 : deriv χ (G y) = ε / (S y + ε) - 1 := by rw [hχ1, h5]
      rw [h9] at h3
      have h6 := hC y v
      rw [h4] at h6
      have h7 : 0 < ε / (S y + ε) := div_pos hε (hSε y)
      have h8 := mul_le_mul_of_nonneg_left h6 h7.le
      linarith
    rw [intPow_const_mul'] at h1
    refine h1.trans (le_of_eq ?_)
    have h2 : θ + ddc u = θ + realIDelDelBar (E × ℂ) ((Real.pi)⁻¹ • u) := by
      rw [map_smul]; rfl
    rw [h2, intMixed_add_realIDelDelBar hF hΩ.isClosed hcl]
  -- the limit
  have hlim : Tendsto (fun j : ℕ => intPow Ω fun y => (1 / ((j : ℝ) + 1)) / (S y + 1 / ((j : ℝ) + 1)))
      atTop (𝓝 (intPow Ω fun _ => 0)) := by
    have hε : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
    refine tendsto_intPow Ω (C := 1) (fun j => ?_) continuous_const (fun j y => ?_)
      𝒴.isNullSet_central fun y hy => ?_
    · exact continuous_const.div (S.contMDiff.continuous.add continuous_const)
        fun y => (add_pos_of_nonneg_of_pos (hS0 y) (hε j)).ne'
    · have h1 := add_pos_of_nonneg_of_pos (hS0 y) (hε j)
      rw [abs_of_pos (div_pos (hε j) h1), div_le_one h1]
      linarith [hS0 y]
    · have h1 : S y ≠ 0 := by rw [hS1 y hy]; exact (Real.exp_pos _).ne'
      have h2 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) / (S y + 1 / ((j : ℝ) + 1))) atTop
          (𝓝 (0 / (S y + 0))) := h2.div (h2.const_add (S y)) (by simpa using h1)
      rwa [zero_div] at h3
  have h0 : (intPow Ω fun _ => (0 : ℝ)) = 0 := by
    have h := intPow_const_mul' Ω 0 fun _ => 0
    simpa using h
  rw [h0] at hlim
  have h1 := hlim.const_mul (-C)
  rw [mul_zero] at h1
  exact le_of_tendsto' h1 fun j => key _ (by positivity)

end Positive

/-! ### The mixed integral as a linear function of the divisor, and the final computation -/

section Linear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

private theorem fs_intMixed_add [CompactSpace N] (β κ κ' : SmoothTwoForm 𝓘(ℝ, F) N) :
    intMixed β (κ + κ') = intMixed β κ + intMixed β κ' := by
  obtain ⟨C, hC⟩ := exists_wedgePow_coeff β κ κ' (finrank ℂ F)
  let c : ℕ → ℕ → ℝ := fun j k => integralTopForm (complexManifoldOrientation F N) (C j k).val
  have h1 : ∀ s t : ℝ, (intPow (β + s • κ + t • κ') fun _ => 1) =
      ∑ j ∈ Finset.range (finrank ℂ F + 1), ∑ k ∈ Finset.range (finrank ℂ F + 1),
        s ^ j * t ^ k * c j k := fun s t => by
    simp only [intPow, one_smul]
    change integralTopForm _ ((β + s • κ + t • κ').wedgePow (finrank ℂ F)).val = _
    rw [hC, ← SmoothForm.integralTopFormₗ_apply]
    simp only [map_sum, map_smul, SmoothForm.integralTopFormₗ_apply, smul_eq_mul]
    rfl
  have hd : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => intPow (β + (a * t) • κ + (b * t) • κ') fun _ => 1)
      (∑ j ∈ Finset.range (finrank ℂ F + 1), ∑ k ∈ Finset.range (finrank ℂ F + 1),
        (a * (if j = 1 ∧ k = 0 then c j k else 0) + b * (if j = 0 ∧ k = 1 then c j k else 0))) 0 := by
    intro a b
    simp only [h1]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
    have h2 := (((((hasDerivAt_id' (0 : ℝ)).const_mul a).pow j).mul
      (((hasDerivAt_id' (0 : ℝ)).const_mul b).pow k)).mul_const (c j k))
    refine h2.congr_deriv ?_
    rcases j with _ | _ | j <;> rcases k with _ | _ | k <;> simp
  have h2 := (hd 1 1).deriv
  have h3 := (hd 1 0).deriv
  have h4 := (hd 0 1).deriv
  simp only [one_mul, zero_mul, zero_smul, add_zero, zero_add] at h2 h3 h4
  unfold intMixed
  have h5 : (fun t : ℝ => intPow (β + t • (κ + κ')) fun _ => 1) =
      fun t : ℝ => intPow (β + t • κ + t • κ') fun _ => 1 := by
    funext t; rw [smul_add, add_assoc]
  rw [h5, h2, h3, h4]
  simp only [Finset.sum_add_distrib]
  ring

private theorem fs_intMixed_sum [CompactSpace N] {ι : Type*} (s : Finset ι) (β : SmoothTwoForm 𝓘(ℝ, F) N)
    (κ : ι → SmoothTwoForm 𝓘(ℝ, F) N) (c : ι → ℝ) :
    intMixed β (∑ i ∈ s, c i • κ i) = ∑ i ∈ s, c i * intMixed β (κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := intMixed_smul β 0 0
    rwa [zero_smul, zero_mul] at h
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fs_intMixed_add, intMixed_smul, ih]

end Linear

section Divisor

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SncModel

private theorem fs_isDivisorForm {𝒴 : SncModel E M} {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ}
    {d : 𝒴.ι → ℝ} (hg : 𝒴.HasSing g d) (h : IsDdc θ g) : 𝒴.IsDivisorForm θ d := by
  refine ⟨g, fun y hy => ?_, hg.near⟩
  obtain ⟨G, hG⟩ := hg.off y hy
  exact ⟨G, hG, h y hy G hG⟩

private theorem fs_isDivisorForm_add {𝒴 : SncModel E M} {θ θ' : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {d d' : 𝒴.ι → ℝ} (h : 𝒴.IsDivisorForm θ d) (h' : 𝒴.IsDivisorForm θ' d') :
    𝒴.IsDivisorForm (θ + θ') fun i => d i + d' i := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h1', h2'⟩ := h'
  refine ⟨fun y => g y + g' y, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨G, hG, h3⟩ := h1 y hy
    obtain ⟨G', hG', h3'⟩ := h1' y hy
    refine ⟨G + G', ?_, fun a b => ?_⟩
    · filter_upwards [hG, hG'] with p h4 h5
      rw [h4, h5]; rfl
    · rw [ev_add, ddc_add, ev_add, h3, h3']
  · obtain ⟨G, hG⟩ := h2 y hy
    obtain ⟨G', hG'⟩ := h2' y hy
    refine ⟨G + G', ?_⟩
    filter_upwards [hG, hG'] with p h4 h5 h6
    rw [h4 h6, h5 h6]
    change _ = G p + G' p - _
    rw [logDiv_eq, logDiv_eq, logDiv_eq]
    simp only [add_mul, Finset.sum_add_distrib]
    ring

private theorem fs_isDivisorForm_smul {𝒴 : SncModel E M} {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {d : 𝒴.ι → ℝ} (h : 𝒴.IsDivisorForm θ d) (c : ℝ) : 𝒴.IsDivisorForm (c • θ) fun i => c * d i := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨fun y => c * g y, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨G, hG, h3⟩ := h1 y hy
    refine ⟨c • G, ?_, fun a b => ?_⟩
    · filter_upwards [hG] with p h4
      rw [h4]; rfl
    · rw [ev_smul, ddc_smul, ev_smul, h3]
  · obtain ⟨G, hG⟩ := h2 y hy
    refine ⟨c • G, ?_⟩
    filter_upwards [hG] with p h4 h6
    rw [h4 h6]
    change _ = c * G p - _
    rw [logDiv_eq, logDiv_eq, mul_sub, Finset.mul_sum]
    simp only [mul_assoc]

private theorem fs_isDivisorForm_sum {𝒴 : SncModel E M} {κ : Type*} (s : Finset κ)
    {θ : κ → SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {d : κ → 𝒴.ι → ℝ} (h : ∀ k, 𝒴.IsDivisorForm (θ k) (d k)) :
    𝒴.IsDivisorForm (∑ k ∈ s, θ k) fun i => ∑ k ∈ s, d k i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun y _ => ⟨0, Eventually.of_forall fun _ => rfl, fun a b => ?_⟩, fun y _ =>
      ⟨0, Eventually.of_forall fun p _ => ?_⟩⟩
    · have h1 : ddc (0 : SmoothFun (E × ℂ) 𝒴.Y) = 0 := by simp [ddc]
      rw [h1]; rfl
    · rw [logDiv_eq]; simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact fs_isDivisorForm_add (h i) ih

/-- The mixed integral depends only on the class of the divisor. -/
private theorem fs_intMixed_congr [T2Space M] [CompactSpace M] {𝒴 : SncModel E M}
    {Ω θ θ' : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} (hΩ : Ω.IsClosed) {d : 𝒴.ι → ℝ}
    (h : 𝒴.IsDivisorForm θ d) (h' : 𝒴.IsDivisorForm θ' d) : intMixed Ω θ = intMixed Ω θ' := by
  have hF : 0 < finrank ℂ (E × ℂ) := by rw [finrank_prod, finrank_self]; omega
  obtain ⟨g, hg, hgθ⟩ := exists_isDdc h
  obtain ⟨g', hg', hgθ'⟩ := exists_isDdc h'
  obtain ⟨u, hu, hu1⟩ := exists_contMDiff_extension 𝓘(ℝ, E × ℂ) 𝒴.dense_not_central
    (f := fun p => g p - g' p) fun y => by
      by_cases hy : 𝒴.Central y
      · obtain ⟨G, hG⟩ := hg.near y hy
        obtain ⟨G', hG'⟩ := hg'.near y hy
        refine ⟨(G - G' : SmoothFun (E × ℂ) 𝒴.Y), Eventually.of_forall fun p => (G - G').contMDiff p, ?_⟩
        filter_upwards [hG, hG'] with p h1 h2 h3
        rw [h1 h3, h2 h3]
        change _ = G p - G' p
        ring
      · obtain ⟨G, hG⟩ := hg.off y hy
        obtain ⟨G', hG'⟩ := hg'.off y hy
        refine ⟨(G - G' : SmoothFun (E × ℂ) 𝒴.Y), Eventually.of_forall fun p => (G - G').contMDiff p, ?_⟩
        filter_upwards [hG, hG'] with p h1 h2 _
        rw [h1, h2]; rfl
  let U : SmoothFun (E × ℂ) 𝒴.Y := ⟨u, hu⟩
  have h1 : θ = θ' + ddc U := form_ext_dense 𝒴.dense_not_central fun y hy v w => by
    have hy' : ¬𝒴.Central y := hy
    obtain ⟨G', hG'⟩ := hg'.off y hy'
    have h2 : g =ᶠ[𝓝 y] (G' + U : SmoothFun (E × ℂ) 𝒴.Y) := by
      filter_upwards [hG', 𝒴.isOpen_noncentral.mem_nhds hy'] with p h3 h4
      change _ = G' p + u p
      rw [hu1 p h4, ← h3]; ring
    rw [hgθ y hy' _ h2, ev_add, hgθ' y hy' G' hG', ddc_add, ev_add]
  have h2 : θ' + ddc U = θ' + realIDelDelBar (E × ℂ) ((Real.pi)⁻¹ • U) := by rw [map_smul]; rfl
  rw [h1, h2, intMixed_add_realIDelDelBar hF hΩ (IsDdc.closed_invariant hg' hgθ').1]

private theorem fs_divForm (𝒴 : SncModel E M) [T2Space M] [CompactSpace M] (d : 𝒴.ι → ℝ) :
    𝒴.IsDivisorForm (𝒴.divForm d) d :=
  Classical.epsilon_spec (𝒴.exists_isDivisorForm' d)

/-- The mixed integral with a divisor is the sum over the components. -/
private theorem fs_intMixed_eq_sum [T2Space M] [CompactSpace M] {𝒴 : SncModel E M}
    {Ω θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} (hΩ : Ω.IsClosed) {d : 𝒴.ι → ℝ}
    (h : 𝒴.IsDivisorForm θ d) :
    intMixed Ω θ = ∑ i, d i * intMixed Ω (𝒴.divForm (Pi.single i 1)) := by
  rw [← fs_intMixed_sum]
  refine fs_intMixed_congr hΩ h ?_
  have h1 := fs_isDivisorForm_sum Finset.univ fun i =>
    fs_isDivisorForm_smul (fs_divForm 𝒴 (Pi.single i 1)) (d i)
  convert h1 using 1
  funext j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
  · simp

end Divisor

section Assembly

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- The formula, from the class of the Ricci form, the log discrepancies and the degree of the fibre. -/
private theorem fs_mabuchiNA_eq_of (𝒳 : Test D) {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒳.Y}
    (hθ : 𝒳.IsDivisorForm θ fun i => 1 - (𝒳.mult i : ℝ)) (m : 𝒳.ι → ℝ)
    (hRic : 𝒳.IsDivisorForm (-(2 * Real.pi)⁻¹ • 𝒳.kahler.ricciForm -
      SmoothForm.mpullback 𝒳.toM 𝒳.toM_contMDiff_real (-(2 * Real.pi)⁻¹ • D.kahler.ricciForm))
        fun i => m i - 2 * 𝒳.mult i)
    (hm : ∀ i, 𝒳.mult i * (𝒳.toSncModel.vertex i).logDisc = 1 - 𝒳.mult i + m i)
    (hV : intMixed 𝒳.Ω (𝒳.toSncModel.divForm fun i => 𝒳.mult i) = D.vol) :
    let f : D.NAKahler := ⟨𝒳.toSncModel, 𝒳.Ω, 𝒳.kahler, 𝒳.pot, 𝒳.div, 𝒳.isPotential, 0⟩
    𝒳.mabuchiNA θ = 4 * Real.pi * D.vol / (finrank ℂ E).factorial *
      (f.integralMA (fun v => v.logDisc) + D.scalAverage / (4 * Real.pi) * f.energy + f.twist) := by
  intro f
  have hF : 0 < finrank ℂ (E × ℂ) := by rw [finrank_prod, finrank_self]; omega
  have hfr : finrank ℂ (E × ℂ) = finrank ℂ E + 1 := by rw [finrank_prod, finrank_self]
  have hcl := 𝒳.kahler.isClosed
  have hVpos : 0 < D.vol := vol_pos'
  let e : 𝒳.ι → ℝ := fun i => intMixed 𝒳.Ω (𝒳.toSncModel.divForm (Pi.single i 1))
  let T := intMixed 𝒳.Ω
    (SmoothForm.mpullback 𝒳.toM 𝒳.toM_contMDiff_real (-(2 * Real.pi)⁻¹ • D.kahler.ricciForm))
  -- the scalar curvature
  have h1 : intDiv 𝒳.Ω (scal 𝒳.Ω) =
      2 * ((finrank ℂ E).factorial : ℝ)⁻¹ * intMixed 𝒳.Ω 𝒳.kahler.ricciForm := by
    rw [intDiv_scal hF 𝒳.kahler, hfr, Nat.add_sub_cancel]
  have h2 : -(2 * Real.pi)⁻¹ * intMixed 𝒳.Ω 𝒳.kahler.ricciForm = ∑ i, (m i - 2 * 𝒳.mult i) * e i + T := by
    rw [← intMixed_smul, ← fs_intMixed_eq_sum hcl hRic, ← fs_intMixed_add]
    congr 1
    abel
  have h3 : intMixed 𝒳.Ω θ = ∑ i, (1 - (𝒳.mult i : ℝ)) * e i := fs_intMixed_eq_sum hcl hθ
  have h4 : D.vol = ∑ i, (𝒳.mult i : ℝ) * e i := by
    rw [← hV]; exact fs_intMixed_eq_sum hcl (fs_divForm 𝒳.toSncModel _)
  have h5 : f.integralMA (fun v => v.logDisc) = D.vol⁻¹ * ∑ i, (1 - 𝒳.mult i + m i) * e i := by
    unfold KahlerTorus.NAKahler.integralMA
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hm i]
    change (𝒳.mult i : ℝ) * e i * (𝒳.toSncModel.vertex i).logDisc = _
    ring
  have h6 : f.twist = D.vol⁻¹ * T := by
    unfold KahlerTorus.NAKahler.twist
    change D.vol⁻¹ * T + 0 * _ = _
    ring
  have h7 : f.energy = ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω (fun _ => 1) := by
    unfold KahlerTorus.NAKahler.energy
    exact sub_zero _
  have h8 : ∑ i, (1 - (𝒳.mult i : ℝ) + m i) * e i =
      ∑ i, (m i - 2 * 𝒳.mult i) * e i + ∑ i, (1 - (𝒳.mult i : ℝ)) * e i + 2 * D.vol := by
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h9 : intDiv D.ω₀ (fun _ => 1) = ((finrank ℂ E).factorial : ℝ)⁻¹ * D.vol := rfl
  have h10 : intDiv 𝒳.Ω (fun _ => 1) =
      ((finrank ℂ E + 1 : ℝ) * (finrank ℂ E).factorial)⁻¹ * intPow 𝒳.Ω (fun _ => 1) := by
    unfold intDiv
    rw [hfr, Nat.factorial_succ]
    push_cast
    rfl
  have hπ := Real.pi_pos.ne'
  have hfac : ((finrank ℂ E).factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (finrank ℂ E + 1 : ℝ) ≠ 0 := by positivity
  have h11 : intMixed 𝒳.Ω 𝒳.kahler.ricciForm =
      -(2 * Real.pi) * (∑ i, (m i - 2 * 𝒳.mult i) * e i + T) := by
    rw [← h2]; field_simp
  unfold Test.mabuchiNA
  rw [h1, h3, h5, h6, h7, h8, h9, h10, h11]
  field_simp
  ring

end Assembly

/-! ### Holomorphic functions with zeros in coordinate hyperplanes -/

section Flat

/-- An injective holomorphic function of one variable has a nonzero derivative. -/
private theorem fs_deriv_ne_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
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

private theorem fs_eq_zero_of_mul {f g : V → ℂ} {x : V} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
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

private theorem fs_exists_eq_zero_of_prod {κ : Type*} (s : Finset κ) {f : κ → V → ℂ} {x : V}
    (hf : ∀ i, AnalyticAt ℂ (f i) x) (h : ∀ᶠ v in 𝓝 x, ∏ i ∈ s, f i v = 0) :
    ∃ i ∈ s, ∀ᶠ v in 𝓝 x, f i v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd h.self_of_nhds (by simp)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi] at h
    have h1 : AnalyticAt ℂ (fun v => ∏ j ∈ s, f j v) x := Finset.analyticAt_fun_prod s fun j _ => hf j
    rcases fs_eq_zero_of_mul (hf i) h1 h with h2 | h2
    · exact ⟨i, Finset.mem_insert_self _ _, h2⟩
    · obtain ⟨j, hj, h3⟩ := ih h2
      exact ⟨j, Finset.mem_insert_of_mem hj, h3⟩

/-- A holomorphic function with zeros in some hyperplanes through the origin that vanishes on none of the
hyperplanes does not vanish at the origin. -/
private theorem fs_ne_zero_of_hyperplanes [FiniteDimensional ℂ V] {κ : Type*} [Fintype κ]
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
  obtain ⟨i, -, hi⟩ := fs_exists_eq_zero_of_prod Finset.univ h4 h3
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

private theorem fs_loc_pt (𝒴 : SncModel E M) (y : 𝒴.Y) : ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i →
    𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := 𝒴.eventually_localEqn_pt y

private theorem fs_central_iff (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.Central p ↔ ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = 0 :=
  𝒴.central_iff hy hp

private theorem fs_loc_zero_iff (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i :=
  𝒴.localEqn_eq_zero_iff hy i hp

private theorem fs_loc_self (𝒴 : SncModel E M) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) :
    𝒴.localEqn y i y = 0 := 𝒴.localEqn_self hy

private theorem fs_loc_holo (𝒴 : SncModel E M) (y : 𝒴.Y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn y i) p :=
  𝒴.localEqn_contMDiffAt y i hp

private theorem fs_loc_ne (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) : 𝒴.localEqn y i p ≠ 0 :=
  𝒴.localEqn_ne_zero hy i hp hc

private theorem fs_loc_one (𝒴 : SncModel E M) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∉ 𝒴.comp i) (p : 𝒴.Y) :
    𝒴.localEqn y i p = 1 := by unfold SncModel.localEqn; exact if_neg hy

private theorem fs_pt_chart (𝒴 : SncModel E M) (y : 𝒴.Y) {q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    𝒴.pt y (𝒴.chart y q - 𝒴.chart y y) = q := 𝒴.pt_chart y hq

/-- A holomorphic function near a central point, read in the chart. -/
private theorem fs_analytic_pt (𝒴 : SncModel E M) {y : 𝒴.Y} {f : 𝒴.Y → ℂ}
    (hf : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ f p) :
    AnalyticAt ℂ (fun v => f (𝒴.pt y v)) 0 := by
  have h1 : ∀ᶠ v in 𝓝 (0 : E × ℂ), DifferentiableAt ℂ (fun v => f (𝒴.pt y v)) v := by
    filter_upwards [𝒴.eventually_pt y, (𝒴.pt_tendsto y).eventually hf] with v h2 h3
    exact (ContMDiffAt.comp v h3 h2.2.2).contDiffAt.differentiableAt (by simp)
  exact DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {v | DifferentiableAt ℂ (fun v => f (𝒴.pt y v)) v}) (fun v hv => hv.differentiableWithinAt) h1

private theorem fs_norm_localEqn (𝒴 : SncModel E M) (y : 𝒴.Y) {c : ℂ → E × ℂ} (hc : Tendsto c (𝓝 0) (𝓝 0))
    {e : 𝒴.ι → ℕ} (h : ∀ j, y ∈ 𝒴.comp j → ∀ t, 𝒴.eqn y j (c t) = t ^ e j)
    (h' : ∀ j, y ∉ 𝒴.comp j → e j = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, 𝒴.localEqn y j (𝒴.pt y (c t)) = t ^ e j := by
  filter_upwards [hc.eventually (fs_loc_pt 𝒴 y)] with t ht j
  by_cases hj : y ∈ 𝒴.comp j
  · rw [ht j hj, h j hj]
  · rw [h' j hj, pow_zero, fs_loc_one 𝒴 hj]

/-- The monomial does not vanish on the curve in a general direction. -/
private theorem fs_noncentral_curve (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {w : E × ℂ}
    (hw : ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = 1) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ¬𝒴.Central (𝒴.pt y (t • w)) := by
  classical
  have h1 := fs_norm_localEqn 𝒴 y (line_tendsto w) (e := fun j => if y ∈ 𝒴.comp j then 1 else 0)
    (fun j hj t => by rw [map_smul, hw j hj, if_pos hj, smul_eq_mul, mul_one, pow_one])
    (fun j hj => if_neg hj)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds
    ((line_tendsto w).eventually (𝒴.eventually_pt y)), self_mem_nhdsWithin] with t h2 h3 h4 h5
  rw [fs_central_iff 𝒴 hy h3.1] at h5
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h5
  rw [h2 i] at hi
  exact pow_ne_zero _ (pow_ne_zero _ h4) hi

/-- A holomorphic function without zeros off the central fibre is a unit times a monomial. -/
private theorem fs_factor (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {f : 𝒴.Y → ℂ}
    (hf : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ f p)
    (hz : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → f p ≠ 0) :
    ∃ (k : 𝒴.ι → ℕ) (u : 𝒴.Y → ℂ), (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
      ∀ᶠ p in 𝓝 y, f p = u p * 𝒴.monomial k y p := by
  classical
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun _ => 1
  have hline : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := line_tendsto w
  have hcurve : Tendsto (fun t : ℂ => 𝒴.pt y (t • w)) (𝓝 0) (𝓝 y) := (𝒴.pt_tendsto y).comp hline
  have hnc := fs_noncentral_curve 𝒴 hy hw
  have hloc := fs_norm_localEqn 𝒴 y hline (e := fun j => if y ∈ 𝒴.comp j then 1 else 0)
    (fun j hj t => by rw [map_smul, hw j hj, if_pos hj, smul_eq_mul, mul_one, pow_one])
    (fun j hj => if_neg hj)
  -- the order along the curve
  obtain ⟨N, c, hc, hN⟩ : ∃ (N : ℕ) (c : ℝ), 0 < c ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), c * ‖t‖ ^ N ≤ ‖f (𝒴.pt y (t • w))‖ := by
    have hq : AnalyticAt ℂ (fun t : ℂ => f (𝒴.pt y (t • w))) 0 := by
      have h1 : AnalyticAt ℂ (fun t : ℂ => t • w) 0 := analyticAt_id.smul analyticAt_const
      exact AnalyticAt.comp (g := fun v => f (𝒴.pt y v)) (by simpa using fs_analytic_pt 𝒴 hf) h1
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
      have h1 := fs_ne_zero_of_hyperplanes (fs_analytic_pt 𝒴 hf)
        (fun i : {i | y ∈ 𝒴.comp i} => 𝒴.eqn y i) (w := w) (fun i => hw i i.2) (by
          filter_upwards [𝒴.eventually_pt y, (𝒴.pt_tendsto y).eventually hz,
            fs_loc_pt 𝒴 y] with v h2 h3 h4 h5
          have h6 : 𝒴.Central (𝒴.pt y v) := by
            by_contra h7; exact h3 h7 h5
          rw [fs_central_iff 𝒴 hy h2.1] at h6
          obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h6
          have h7 : 𝒴.localEqn y i (𝒴.pt y v) = 0 := by
            by_contra h8; exact pow_ne_zero _ h8 hi
          have h8 : y ∈ 𝒴.comp i := by
            by_contra h9; rw [fs_loc_one 𝒴 h9] at h7; exact one_ne_zero h7
          exact ⟨⟨i, h8⟩, by rw [← h4 i h8]; exact h7⟩) (fun i h2 => hA i i.2 (by
          have h3 : Tendsto (fun p => 𝒴.chart y p - 𝒴.chart y y) (𝓝 y) (𝓝 0) := by
            have h4 : Tendsto (fun p => 𝒴.chart y p - 𝒴.chart y y) (𝓝 y) (𝓝 (𝒴.chart y y - 𝒴.chart y y)) :=
              (((𝒴.chart y).continuousAt (𝒴.chart_mem y).2).tendsto).sub_const (𝒴.chart y y)
            rwa [sub_self] at h4
          refine not_frequently.1 fun h9 => ?_
          have h10 : ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p = 0 := by
            filter_upwards [h3.eventually h2, 𝒴.eventually_source y] with p h4 h5 h6
            have h7 := h4 ((𝒴.mem_comp_iff y hy i p h5).1 h6).2
            rwa [fs_pt_chart 𝒴 y h5] at h7
          obtain ⟨p, ⟨h11, h12⟩, h13⟩ := (h9.and_eventually h10).exists
          exact h12 (h13 h11)))
      rwa [𝒴.pt_zero] at h1

private theorem fs_pow_unique {A A' : ℕ} {F F' : ℂ → ℝ} {α α' : ℝ} (hα : α ≠ 0) (hα' : α' ≠ 0)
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
private theorem fs_exponent_unique (𝒴 : SncModel E M) {q : 𝒴.Y} (hq : 𝒴.Central q) {a a' : 𝒴.ι → ℕ}
    {U U' : 𝒴.Y → ℂ} (hU : ContinuousAt U q) (hU0 : U q ≠ 0) (hU' : ContinuousAt U' q) (hU0' : U' q ≠ 0)
    (h : ∀ᶠ p in 𝓝 q, U p * 𝒴.monomial a q p = U' p * 𝒴.monomial a' q p) {i : 𝒴.ι}
    (hi : q ∈ 𝒴.comp i) : a i = a' i := by
  classical
  have key : ∀ (e : 𝒴.ι → ℕ) (c : ℂ → E × ℂ), Tendsto c (𝓝 0) (𝓝 0) →
      (∀ j, q ∈ 𝒴.comp j → ∀ t, 𝒴.eqn q j (c t) = t ^ e j) → (∀ j, q ∉ 𝒴.comp j → e j = 0) →
        ∑ j, e j * a j = ∑ j, e j * a' j := by
    intro e c hc h1 h2
    have h3 := fs_norm_localEqn 𝒴 q hc h1 h2
    have hcurve : Tendsto (fun t => 𝒴.pt q (c t)) (𝓝 0) (𝓝 q) := (𝒴.pt_tendsto q).comp hc
    have hmon : ∀ (b : 𝒴.ι → ℕ) (t : ℂ), (∀ j, 𝒴.localEqn q j (𝒴.pt q (c t)) = t ^ e j) →
        ‖𝒴.monomial b q (𝒴.pt q (c t))‖ = ‖t‖ ^ ∑ j, e j * b j := fun b t ht => by
      simp only [monomial, ht, ← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, norm_pow]
    refine fs_pow_unique (F := fun t => ‖U (𝒴.pt q (c t))‖) (F' := fun t => ‖U' (𝒴.pt q (c t))‖)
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
private theorem fs_exists_exponents (𝒴 : SncModel E M) {f : 𝒴.Y → 𝒴.Y → ℂ}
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
    · obtain ⟨k, u, h⟩ := fs_factor 𝒴 hy (hf y hy) (hz y hy)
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
    refine fs_exponent_unique 𝒴 hq (U := u q) (U' := fun p => v p * u y p * ∏ j, x j p ^ k y j)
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
  · rw [fs_loc_one 𝒴 hi, one_pow, one_pow]

/-- Near a point of a component there are points that lie on no other component. -/
private theorem fs_exists_regular (𝒴 : SncModel E M) (i : 𝒴.ι) : ∃ q ∈ 𝒴.regularPart i,
    q ∈ 𝒴.comp i := by
  classical
  obtain ⟨y, hyi⟩ := (𝒴.comp_connected i).nonempty
  have hy : 𝒴.Central y := 𝒴.comp_subset i y hyi
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun j => if j = i then 0 else 1
  have h1' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), _ :=
    nhdsWithin_le_nhds ((line_tendsto w).eventually (𝒴.eventually_pt y))
  have h2' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), _ :=
    nhdsWithin_le_nhds ((line_tendsto w).eventually (fs_loc_pt 𝒴 y))
  have h3' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3⟩ := (h1'.and (h2'.and h3')).exists
  have h4 : 𝒴.pt y (t • w) ∈ 𝒴.comp i := by
    rw [← fs_loc_zero_iff 𝒴 hy i h1.1, h2 i hyi, map_smul, hw i hyi, if_pos rfl, smul_zero]
  refine ⟨_, ⟨h4, fun j hj h5 => ?_⟩, h4⟩
  rw [← fs_loc_zero_iff 𝒴 hy j h1.1] at h5
  by_cases hyj : y ∈ 𝒴.comp j
  · rw [h2 j hyj, map_smul, hw j hyj, if_neg hj, smul_eq_mul, mul_one] at h5
    exact h3 h5
  · rw [fs_loc_one 𝒴 hyj] at h5; exact one_ne_zero h5

private theorem fs_monomial_regular (𝒴 : SncModel E M) {i : 𝒴.ι} {q : 𝒴.Y} (hq : q ∈ 𝒴.regularPart i)
    (a : 𝒴.ι → ℕ) (p : 𝒴.Y) : 𝒴.monomial a q p = 𝒴.localEqn q i p ^ a i := by
  unfold monomial
  refine Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)
  rw [fs_loc_one 𝒴 (hq.2 j hj), one_pow]

private theorem fs_coordZero (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : coordZero (𝒴.base p) = 𝒴.monomial 𝒴.mult y p := by
  rw [(𝒴.fibre_eq y hy p hp).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem fs_mult_pos (𝒴 : SncModel E M) (i : 𝒴.ι) : 0 < 𝒴.mult i := by
  obtain ⟨q, hq, hqi⟩ := fs_exists_regular 𝒴 i
  have hc : 𝒴.Central q := 𝒴.comp_subset i q hqi
  by_contra h
  have h0 : 𝒴.mult i = 0 := by omega
  have h1 := fs_coordZero 𝒴 hc (𝒴.chart_mem q).2
  rw [fs_monomial_regular 𝒴 hq, h0, pow_zero, show 𝒴.base q = ((0 : ℂ) : OnePoint ℂ) from hc] at h1
  exact zero_ne_one h1

private theorem fs_coordInfty_eq (b : OnePoint ℂ) : coordInfty b = (coordZero b)⁻¹ := by
  induction b using OnePoint.rec with
  | infty => simp [coordInfty, coordZero]
  | coe z => rfl

/-- The log discrepancy of a component from the exponents of the Jacobian. -/
private theorem fs_logDisc (𝒴 : SncModel E M) {f : 𝒴.Y → 𝒴.Y → ℂ} {m : 𝒴.ι → ℕ}
    (hJ : ∀ q, 𝒴.Central q → ∀ᶠ p in 𝓝 q, 𝒴.jacobian q p = ‖f q p‖)
    (hm : ∀ y, 𝒴.Central y → ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧
      u y ≠ 0 ∧ ∀ᶠ p in 𝓝 y, f y p = u p * 𝒴.monomial m y p) (i : 𝒴.ι) :
    𝒴.mult i * (𝒴.vertex i).logDisc = 1 - 𝒴.mult i + m i := by
  have hb : (0 : ℝ) < 𝒴.mult i := by exact_mod_cast fs_mult_pos 𝒴 i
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
        · have h2 := (fs_loc_holo 𝒴 q i (𝒴.chart_mem q).2).continuousAt.norm.tendsto
          rw [fs_loc_self 𝒴 hqi, norm_zero] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (𝒴.eventually_source q)] with p h3 h4
          exact norm_pos_iff.2 (fs_loc_ne 𝒴 hc i h4 h3)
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
    have h8 : ‖𝒴.localEqn q i p‖ ≠ 0 := norm_ne_zero_iff.2 (fs_loc_ne 𝒴 hc i h5 h2)
    rw [h3, h4, fs_monomial_regular 𝒴 hq, norm_mul, norm_pow, fs_coordInfty_eq,
      fs_coordZero 𝒴 hc h5, fs_monomial_regular 𝒴 hq, norm_inv, norm_pow, Real.log_inv,
      Real.log_mul (norm_ne_zero_iff.2 h7) (pow_ne_zero _ h8), Real.log_pow, Real.log_pow]
    change (Real.log ‖u p‖ / L p + m i) / 𝒴.mult i =
      -(Real.log ‖u p‖ + m i * L p) / -(𝒴.mult i * L p)
    have h9 : L p ≠ 0 := h6.ne
    rw [neg_div_neg_eq]
    field_simp
  have h1 : (⨆ q ∈ 𝒴.regularPart i, limsup (fun y => ((-Real.log (𝒴.jacobian q y) /
      Real.log ‖coordInfty (𝒴.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬𝒴.Central y}] q)) =
        ((m i / 𝒴.mult i : ℝ) : EReal) := by
    obtain ⟨q, hq, -⟩ := fs_exists_regular 𝒴 i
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
private theorem fs_exists_functional {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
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

private theorem fs_equiv_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (A : V →L[ℂ] V) (hA : Function.Injective A) :
    ∃ A' : V ≃L[ℂ] V, (A' : V →L[ℂ] V) = A := by
  let L : V ≃ₗ[ℂ] V := LinearEquiv.ofInjectiveEndo (A : V →ₗ[ℂ] V) hA
  exact ⟨L.toContinuousLinearEquiv, by ext v; rfl⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem fs_lam_point (𝒴 : SncModel E M) (x : M) (l : ℂ) :
    coordInfty (𝒴.base (𝒴.point x l)) = l := by
  by_cases hl : l = 0 <;> simp [𝒴.base_point, hl, coordInfty]

private theorem fs_lam_continuousAt (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ContinuousAt (fun p => coordInfty (𝒴.base p)) y :=
  ContinuousAt.comp (f := 𝒴.base) (continuousAt_coordInfty hy) 𝒴.base_continuous.continuousAt

/-- The coordinate `1/τ` is holomorphic at the fibre over `∞`. -/
private theorem fs_lam_infty (𝒴 : SncModel E M) (x : M) :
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
  obtain ⟨κ, hκ⟩ := fs_exists_functional K hK (by rw [finrank_prod, finrank_self])
  -- the derivative in the direction of the base does not vanish
  have ha : A (0, 1) ≠ 0 := by
    intro ha
    let Ψ : E × ℂ → E × ℂ := fun z => (T z, κ z)
    have hΨ : ContDiffAt ℂ ∞ Ψ (Φ y) := hT.prodMk κ.contDiff.contDiffAt
    obtain ⟨B, hB⟩ := fs_equiv_of_injective (K.prod κ) hκ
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
    refine fs_deriv_ne_zero hha hU (fun l hl l' hl' hll => ?_) ?_
    · have h1 : Ψ (H (0, l)) = Ψ (H (0, l')) := Prod.ext ((hTl l hl.2).trans (hTl l' hl'.2).symm) hll
      have h2 : H (0, l) = H (0, l') := e.injOn hl.1 hl'.1 h1
      have h3 : γ (0, l) = γ (0, l') := Φ.injOn hl.2 hl'.2 h2
      have h4 := congrArg (fun p => coordInfty (𝒴.base p)) h3
      simpa only [γ, fs_lam_point] using h4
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
  obtain ⟨B, hB⟩ := fs_equiv_of_injective A hA
  have hHd' : HasFDerivAt H (B : E × ℂ →L[ℂ] E × ℂ) 0 := by rw [hB]; exact hHd
  let e := hH.toOpenPartialHomeomorph H hHd' (by simp)
  have he : (0 : E × ℂ) ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hHd' (by simp)
  have hinv : ContDiffAt ℂ ∞ e.symm (H 0) := hH.to_localInverse hHd' (by simp)
  let c : 𝒴.Y → E × ℂ := fun p => (φ (𝒴.toM p) - φ x, coordInfty (𝒴.base p))
  have hc0 : c y = 0 := by
    have h1 : 𝒴.toM y = x := 𝒴.toM_point x 0
    have h2 : coordInfty (𝒴.base y) = 0 := fs_lam_point 𝒴 x 0
    exact Prod.ext (by simp only [c, h1, sub_self]; rfl) h2
  have hcc : Tendsto c (𝓝 y) (𝓝 0) := by
    rw [← hc0]
    refine ContinuousAt.prodMk ?_ (fs_lam_continuousAt 𝒴 hyn)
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

private theorem fs_tau_holo (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.base y ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordZero (𝒴.base p)) y :=
  (𝒴.base_holomorphic y hy).contMDiffAt
    ((isClosed_singleton.preimage 𝒴.base_continuous).isOpen_compl.mem_nhds hy)

private theorem fs_tau_ne (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y)
    (hy' : 𝒴.base y ≠ OnePoint.infty) : coordZero (𝒴.base y) ≠ 0 := by
  unfold SncModel.Central at hy
  generalize 𝒴.base y = b at hy hy'
  induction b using OnePoint.rec with
  | infty => exact absurd rfl hy'
  | coe z => exact fun h => hy (congrArg _ h)

/-- The coordinate `1/τ` is holomorphic off the central fibre. -/
private theorem fs_lam_holo (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordInfty (𝒴.base p)) y := by
  by_cases h : 𝒴.base y = OnePoint.infty
  · have h1 : 𝒴.point (𝒴.toM y) 0 = y := by
      have h2 := 𝒴.point_eq y hy
      rwa [h] at h2
    rw [← h1]
    exact fs_lam_infty 𝒴 _
  · have h1 : (fun p => coordInfty (𝒴.base p)) = fun p => (coordZero (𝒴.base p))⁻¹ :=
      funext fun p => fs_coordInfty_eq _
    rw [h1]
    exact ContMDiffAt.comp y (g := fun z : ℂ => z⁻¹) (contDiffAt_inv ℂ (fs_tau_ne 𝒴 hy h)).contMDiffAt
      (fs_tau_holo 𝒴 h)

end Infinity

/-! ### The change of the Jacobian under a change of charts -/

section Transition

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The complex Jacobian of the change from the chart `A` to the chart `A'`. -/
private def fs_t (A A' : OpenPartialHomeomorph N F) (p : N) : ℂ := (fderiv ℂ (A' ∘ A.symm) (A p)).det

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem fs_symm_contMDiffAt {A : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) {p : N} (hp : p ∈ A.source) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ A.symm (A p) :=
  contMDiffAt_symm_of_mem_maximalAtlas hA (A.map_source hp)

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem fs_trans_contDiffAt {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) : ContDiffAt ℂ ∞ (A' ∘ A.symm) (A p) := by
  have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ A' (A.symm (A p)) := by
    rw [A.left_inv hp]; exact contMDiffAt_of_mem_maximalAtlas hA' hp'
  exact (h1.comp (A p) (fs_symm_contMDiffAt hA hp)).contDiffAt

/-- The determinant of the derivative of a holomorphic map, read at the points of the manifold. -/
private theorem fs_det_holo {A : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) {G : F → F} {p : N} (hp : p ∈ A.source)
    (hG : ContDiffAt ℂ ∞ G (A p)) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (fun q => (fderiv ℂ G (A q)).det) p := by
  have h1 : ContDiffAt ℂ ∞ (fderiv ℂ G) (A p) := hG.fderiv_right (by simp)
  have h2 : ContDiffAt ℂ ∞ (fun w => (fderiv ℂ G w).det) (A p) :=
    ContDiffAt.comp (A p) (g := fun L : F →L[ℂ] F => LinearMap.det (L : F →ₗ[ℂ] F))
      (ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := F) (r := ∞)).contDiffAt h1
  exact ContMDiffAt.comp p (g := fun w => (fderiv ℂ G w).det) h2.contMDiffAt
    (contMDiffAt_of_mem_maximalAtlas hA hp)

private theorem fs_t_holo {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (fs_t A A') p :=
  fs_det_holo hA hp (fs_trans_contDiffAt hA hA' hp hp')

omit [FiniteDimensional ℂ F] in
private theorem fs_det_comp (L L' : F →L[ℂ] F) : (L.comp L').det = L.det * L'.det :=
  LinearMap.det_comp _ _

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem fs_t_mul {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) : fs_t A A' p * fs_t A' A p = 1 := by
  have h1 : (A' ∘ A.symm) (A p) = A' p := by simp [A.left_inv hp]
  have h2 : (A ∘ A'.symm) (A' p) = A p := by simp [A'.left_inv hp']
  have d1 := ((fs_trans_contDiffAt hA hA' hp hp').differentiableAt (by simp)).hasFDerivAt
  have d2 := ((fs_trans_contDiffAt hA' hA hp' hp).differentiableAt (by simp)).hasFDerivAt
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
  rw [fs_det_comp, h2] at h5
  refine h5.trans ?_
  exact LinearMap.det_id

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem fs_t_ne {A A' : OpenPartialHomeomorph N F}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N)
    {p : N} (hp : p ∈ A.source) (hp' : p ∈ A'.source) : fs_t A A' p ≠ 0 := fun h => by
  have h1 := fs_t_mul hA hA' hp hp'
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

end Transition

section Jacobian

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The map `(toM, σ)` in the charts `A` and `B`. -/
private def fs_W (𝒴 : SncModel E M) (A : OpenPartialHomeomorph 𝒴.Y (E × ℂ)) (B : OpenPartialHomeomorph M E)
    (σ : 𝒴.Y → ℂ) (w : E × ℂ) : E × ℂ := (B (𝒴.toM (A.symm w)), σ (A.symm w))

/-- The complex Jacobian of the map `(toM, σ)` in the charts `A` and `B`. -/
private def fs_J (𝒴 : SncModel E M) (A : OpenPartialHomeomorph 𝒴.Y (E × ℂ)) (B : OpenPartialHomeomorph M E)
    (σ : 𝒴.Y → ℂ) (p : 𝒴.Y) : ℂ := (fderiv ℂ (fs_W 𝒴 A B σ) (A p)).det

private theorem fs_det_prodMap (L : E →L[ℂ] E) (L' : ℂ →L[ℂ] ℂ) :
    (L.prodMap L').det = L.det * L'.det :=
  LinearMap.det_prodMap (L : E →ₗ[ℂ] E) (L' : ℂ →ₗ[ℂ] ℂ)

variable (𝒴 : SncModel E M) {A A' : OpenPartialHomeomorph 𝒴.Y (E × ℂ)} {B B' : OpenPartialHomeomorph M E}
  {σ : 𝒴.Y → ℂ} {p : 𝒴.Y}

private theorem fs_W_contDiffAt (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hσ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ p) : ContDiffAt ℂ ∞ (fs_W 𝒴 A B σ) (A p) := by
  have h0 := fs_symm_contMDiffAt hA hp
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun q => B (𝒴.toM q)) (A.symm (A p)) := by
    rw [A.left_inv hp]
    exact ContMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hB hpB) 𝒴.toM_holomorphic.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ (A.symm (A p)) := by rwa [A.left_inv hp]
  exact (h1.comp (A p) h0).contDiffAt.prodMk (h2.comp (A p) h0).contDiffAt

private theorem fs_J_holo (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hσ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ p) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fs_J 𝒴 A B σ) p :=
  fs_det_holo hA hp (fs_W_contDiffAt 𝒴 hA hB hp hpB hσ)

/-- The change of the Jacobian under a change of the charts. -/
private theorem fs_J_change (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hB' : B' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hp : p ∈ A.source) (hp' : p ∈ A'.source) (hpB : 𝒴.toM p ∈ B.source) (hpB' : 𝒴.toM p ∈ B'.source)
    (hσ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ σ p) :
    fs_J 𝒴 A' B' σ p = fs_t B B' (𝒴.toM p) * fs_J 𝒴 A B σ p * fs_t A' A p := by
  have h1 : (A ∘ A'.symm) (A' p) = A p := by simp [A'.left_inv hp']
  have h2 : fs_W 𝒴 A B σ (A p) = (B (𝒴.toM p), σ p) := by simp [fs_W, A.left_inv hp]
  have d1 := ((fs_trans_contDiffAt hA' hA hp' hp).differentiableAt (by simp)).hasFDerivAt
  have d2 := ((fs_W_contDiffAt 𝒴 hA hB hp hpB hσ).differentiableAt (by simp)).hasFDerivAt
  have d3 := ((fs_trans_contDiffAt hB hB' hpB hpB').differentiableAt (by simp)).hasFDerivAt
  have d4 : HasFDerivAt (Prod.map (B' ∘ B.symm) (id : ℂ → ℂ))
      ((fderiv ℂ (B' ∘ B.symm) (B (𝒴.toM p))).prodMap (ContinuousLinearMap.id ℂ ℂ))
        (fs_W 𝒴 A B σ (A p)) := by
    rw [h2]; exact HasFDerivAt.prodMap (B (𝒴.toM p), σ p) d3 (hasFDerivAt_id (σ p))
  have d5 := d4.comp (A p) d2
  rw [← h1] at d5
  have d6 := HasFDerivAt.comp (A' p) d5 d1
  have h3 : fs_W 𝒴 A' B' σ =ᶠ[𝓝 (A' p)]
      (Prod.map (B' ∘ B.symm) (id : ℂ → ℂ) ∘ fs_W 𝒴 A B σ) ∘ (A ∘ A'.symm) := by
    have h4 : ContinuousAt A'.symm (A' p) := A'.continuousAt_symm (A'.map_source hp')
    have h5 : ∀ᶠ w in 𝓝 (A' p), A'.symm w ∈ A.source :=
      h4.eventually_mem (by rw [A'.left_inv hp']; exact A.open_source.mem_nhds hp)
    have h6 : ∀ᶠ w in 𝓝 (A' p), 𝒴.toM (A'.symm w) ∈ B.source := by
      refine (ContinuousAt.comp (g := 𝒴.toM) 𝒴.toM_holomorphic.continuous.continuousAt h4).eventually_mem ?_
      change B.source ∈ 𝓝 (𝒴.toM (A'.symm (A' p)))
      rw [A'.left_inv hp']; exact B.open_source.mem_nhds hpB
    filter_upwards [h5, h6] with w h7 h8
    simp [fs_W, A.left_inv h7, B.left_inv h8]
  have d7 := (d6.congr_of_eventuallyEq h3).fderiv
  unfold fs_J
  rw [d7, fs_det_comp, fs_det_comp, fs_det_prodMap, h1]
  have h4 : (ContinuousLinearMap.id ℂ ℂ).det = 1 := LinearMap.det_id
  rw [h4, mul_one]
  rfl

/-- The Jacobians for the two coordinates of the projective line. -/
private theorem fs_J_lam (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hc : ¬𝒴.Central p) (hi : 𝒴.base p ≠ OnePoint.infty) :
    fs_J 𝒴 A B (fun q => coordInfty (𝒴.base q)) p =
      -(coordZero (𝒴.base p) ^ 2)⁻¹ * fs_J 𝒴 A B (fun q => coordZero (𝒴.base q)) p := by
  have h2 : fs_W 𝒴 A B (fun q => coordZero (𝒴.base q)) (A p) = (B (𝒴.toM p), coordZero (𝒴.base p)) := by
    simp [fs_W, A.left_inv hp]
  have d2 := ((fs_W_contDiffAt 𝒴 hA hB hp hpB (fs_tau_holo 𝒴 hi)).differentiableAt (by simp)).hasFDerivAt
  have d4 : HasFDerivAt (Prod.map (id : E → E) (fun z : ℂ => z⁻¹))
      ((ContinuousLinearMap.id ℂ E).prodMap
        ((1 : ℂ →L[ℂ] ℂ).smulRight (-(coordZero (𝒴.base p) ^ 2)⁻¹)))
        (fs_W 𝒴 A B (fun q => coordZero (𝒴.base q)) (A p)) := by
    rw [h2]
    exact HasFDerivAt.prodMap (B (𝒴.toM p), coordZero (𝒴.base p)) (hasFDerivAt_id _)
      (hasDerivAt_inv (fs_tau_ne 𝒴 hc hi)).hasFDerivAt
  have d5 := d4.comp (A p) d2
  have h3 : fs_W 𝒴 A B (fun q => coordInfty (𝒴.base q)) =
      Prod.map (id : E → E) (fun z : ℂ => z⁻¹) ∘ fs_W 𝒴 A B (fun q => coordZero (𝒴.base q)) := by
    funext w; simp [fs_W, fs_coordInfty_eq]
  unfold fs_J
  rw [h3, d5.fderiv, fs_det_comp, fs_det_prodMap]
  have h4 : (ContinuousLinearMap.id ℂ E).det = 1 := LinearMap.det_id
  have h5 : ((1 : ℂ →L[ℂ] ℂ).smulRight (-(coordZero (𝒴.base p) ^ 2)⁻¹)).det =
      -(coordZero (𝒴.base p) ^ 2)⁻¹ := by
    change LinearMap.det _ = _
    rw [LinearMap.det_ring]; simp
  rw [h4, h5, one_mul]

/-- The map `(toM, 1/τ)` is a local isomorphism off the central fibre. -/
private theorem fs_J_ne (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hp : p ∈ A.source) (hpB : 𝒴.toM p ∈ B.source)
    (hc : ¬𝒴.Central p) : fs_J 𝒴 A B (fun q => coordInfty (𝒴.base q)) p ≠ 0 := by
  let c : E × ℂ := (B (𝒴.toM p), coordInfty (𝒴.base p))
  let γ : E × ℂ → 𝒴.Y := fun v => 𝒴.point (B.symm v.1) v.2
  have hγc : γ c = p := by
    change 𝒴.point (B.symm (B (𝒴.toM p))) (coordInfty (𝒴.base p)) = p
    rw [B.left_inv hpB, 𝒴.point_eq p hc]
  have hγ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ γ c := by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun v : E × ℂ => B.symm v.1) c :=
      ContMDiffAt.comp c (g := B.symm) (fs_symm_contMDiffAt hB hpB) contDiff_fst.contDiffAt.contMDiffAt
    exact ContMDiffAt.comp c 𝒴.point_holomorphic.contMDiffAt
      (h1.prodMk contDiff_snd.contDiffAt.contMDiffAt)
  have hG : ContDiffAt ℂ ∞ (A ∘ γ) c := by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ A (γ c) := by
      rw [hγc]; exact contMDiffAt_of_mem_maximalAtlas hA hp
    exact (h1.comp c hγ).contDiffAt
  have hGc : (A ∘ γ) c = A p := congrArg A hγc
  have d1 := (hG.differentiableAt (by simp)).hasFDerivAt
  have d2 := ((fs_W_contDiffAt 𝒴 hA hB hp hpB (fs_lam_holo 𝒴 hc)).differentiableAt (by simp)).hasFDerivAt
  rw [← hGc] at d2
  have d3 := HasFDerivAt.comp c d2 d1
  have h3 : fs_W 𝒴 A B (fun q => coordInfty (𝒴.base q)) ∘ (A ∘ γ) =ᶠ[𝓝 c] id := by
    have h4 : ∀ᶠ v in 𝓝 c, γ v ∈ A.source :=
      hγ.continuousAt.eventually_mem (by rw [hγc]; exact A.open_source.mem_nhds hp)
    have h5 : ∀ᶠ v in 𝓝 c, v.1 ∈ B.target :=
      continuousAt_fst.eventually_mem (B.open_target.mem_nhds (B.map_source hpB))
    filter_upwards [h4, h5] with v h6 h7
    change (B (𝒴.toM (A.symm (A (γ v)))), coordInfty (𝒴.base (A.symm (A (γ v))))) = v
    rw [A.left_inv h6]
    change (B (𝒴.toM (𝒴.point _ _)), coordInfty (𝒴.base (𝒴.point _ _))) = v
    rw [𝒴.toM_point, fs_lam_point, B.right_inv h7]
  have d4 := d3.unique ((hasFDerivAt_id c).congr_of_eventuallyEq h3)
  have h5 := congrArg ContinuousLinearMap.det d4
  rw [fs_det_comp, hGc] at h5
  have h6 : (ContinuousLinearMap.id ℂ (E × ℂ)).det = 1 := LinearMap.det_id
  rw [h6] at h5
  exact left_ne_zero_of_mul_eq_one h5

private theorem fs_jacobian_eq (q p : 𝒴.Y) : 𝒴.jacobian q p =
    ‖fs_J 𝒴 (𝒴.chart q) (chartAt E (𝒴.toM q)) (fun y => coordZero (𝒴.base y)) p‖ := rfl

end Jacobian

/-! ### Local potentials of the Ricci form -/

section Ricci

open scoped ComplexOrder

open TauCeti.SmoothTwoForm.IsKahler in
/-- The logarithm of the determinant of a Kähler form in a chart is a potential of minus the Ricci form. -/
private theorem fs_ricci_potential {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x₀ : N) :
    ∃ u : SmoothFun F N,
      u =ᶠ[𝓝 x₀] (fun x => Real.log (chartHerm b β x₀ (extChartAt 𝓘(ℝ, F) x₀ x)).det.re) ∧
      ∀ v w : F, hβ.ricciForm.eval₂ x₀ v w = -(realIDelDelBar F u).eval₂ x₀ v w := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  let φ := extChartAt 𝓘(ℝ, F) x₀
  have htar : φ.target ∈ 𝓝 (φ x₀) := extChartAt_target_mem_nhds x₀
  -- the determinant is smooth
  have hdet_c : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b β x₀ w).det) φ.target := by
    have hdet_fn : (fun w ↦ (chartHerm b β x₀ w).det) =
        fun w ↦ ∑ p : Equiv.Perm κ, (Equiv.Perm.sign p : ℂ) * ∏ i, chartHerm b β x₀ w (p i) i := by
      funext w; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet_fn]
    refine ContDiffOn.sum fun p _ ↦ ContDiffOn.mul contDiffOn_const ?_
    exact contDiffOn_prod fun i _ => contDiffOn_chartHerm_entry b β x₀ (p i) i
  have hlog : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ (fun w ↦ Real.log (chartHerm b β x₀ w).det.re) z := by
    intro z hz
    have hre : ContDiffAt ℝ ∞ (fun w ↦ (chartHerm b β x₀ w).det.re) z :=
      (Complex.reCLM.contDiff.comp_contDiffOn hdet_c).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
    exact hre.log (Complex.pos_iff.mp (chartHerm_posDef b hβ x₀ hz).det_pos).1.ne'
  obtain ⟨u, hu⟩ := exists_smoothFun_eventuallyEq (E := F) (M := N) (y := x₀)
    (u := fun x => Real.log (chartHerm b β x₀ (φ x)).det.re) (by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, F)) x₀] with p hp
      exact ContMDiffAt.comp p (g := fun w ↦ Real.log (chartHerm b β x₀ w).det.re)
        (hlog _ (φ.map_source hp)).contMDiffAt (contMDiffAt_extChartAt' (by simpa [φ] using hp)))
  refine ⟨u, hu, fun v w => ?_⟩
  let z := φ x₀
  have hz : z ∈ φ.target := mem_extChartAt_target x₀
  have huz : (fun w ↦ (u (φ.symm w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (Real.log (chartHerm b β x₀ w).det.re : ℂ) := by
    have h1 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, F)) x₀).tendsto
    rw [extChartAt_to_inv] at h1
    filter_upwards [h1.eventually hu, htar] with y h2 h3
    rw [h2, φ.right_inv h3]
  have hinv_L : ∀ v₁ v₂ : F, (hβ.ricciForm.val x₀) ![Complex.I • v₁, Complex.I • v₂] =
      (hβ.ricciForm.val x₀) ![v₁, v₂] := eval_I_smul_eq_of_invariant hβ.invariant_ricciForm x₀
  have hinv_R : ∀ v₁ v₂ : F, ((-(realIDelDelBar F u)).val x₀) ![Complex.I • v₁, Complex.I • v₂] =
      ((-(realIDelDelBar F u)).val x₀) ![v₁, v₂] := fun v₁ v₂ => by
    rw [SmoothForm.neg_toRoughForm]
    change -((realIDelDelBar F u).val x₀ ![Complex.I • v₁, Complex.I • v₂]) =
      -((realIDelDelBar F u).val x₀ ![v₁, v₂])
    rw [eval_I_smul_eq_of_invariant (invariant_realIDelDelBar u)]
  have key : hβ.ricciForm.val x₀ = (-(realIDelDelBar F u)).val x₀ := by
    refine eq_of_hermMatrixOfForm_eq b hinv_L hinv_R ?_
    ext γ δ
    have hch (η : SmoothTwoForm 𝓘(ℝ, F) N) : hermMatrixOfForm b (η.val x₀) γ δ = chartHerm b η x₀ z γ δ := by
      rw [chartHerm_self]
    have hch_neg (η : SmoothTwoForm 𝓘(ℝ, F) N) : chartHerm b (-η) x₀ z γ δ = -(chartHerm b η x₀ z γ δ) := by
      have h := congrArg (fun M : Matrix _ _ ℂ ↦ M γ δ) (chartHerm_smul b (-1 : ℝ) η x₀ z)
      simpa using h
    have hbar : wirtingerDelBar b δ (fun w ↦ (u (φ.symm w) : ℂ)) =ᶠ[𝓝 z]
        wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b β x₀ w).det.re : ℂ)) := by
      filter_upwards [huz.eventuallyEq_nhds] with w hw
      simp only [wirtingerDelBar_def, hw.fderiv_eq]
    rw [hch, hch, hch_neg, chartHerm_ricciForm b hβ x₀ hz, chartHerm_realIDelDelBar b u x₀ hz]
    have h1 : wirtingerDel b γ (wirtingerDelBar b δ (fun w ↦ (u (φ.symm w) : ℂ))) z =
        wirtingerDel b γ (wirtingerDelBar b δ
          (fun w ↦ (Real.log (chartHerm b β x₀ w).det.re : ℂ))) z := by
      simp only [wirtingerDel_def, hbar.fderiv_eq]
    rw [← h1]
    ring
  refine (SmoothBundleForm.eval₂_apply hβ.ricciForm x₀ v w).trans ?_
  refine (DFunLike.congr_fun key ![v, w]).trans ?_
  rw [SmoothForm.neg_toRoughForm]
  exact congrArg Neg.neg (SmoothBundleForm.eval₂_apply (realIDelDelBar F u) x₀ v w).symm

/-- The determinant of a form in a chart in terms of the determinant at the point. -/
private theorem fs_det_chartHerm {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x₀ : N) {x : N}
    (hx : x ∈ (chartAt F x₀).source) :
    let t := (fderiv ℂ (chartAt F x ∘ (chartAt F x₀).symm) (chartAt F x₀ x)).det
    t ≠ 0 ∧ 0 < (hermMatrixOfForm b (β.val x)).det.re ∧
      (chartHerm b β x₀ (extChartAt 𝓘(ℝ, F) x₀ x)).det.re =
        ‖t‖ ^ 2 * (hermMatrixOfForm b (β.val x)).det.re := by
  intro t
  have hxs : x ∈ (extChartAt 𝓘(ℝ, F) x₀).source := by simpa using hx
  have hz := (extChartAt 𝓘(ℝ, F) x₀).map_source hxs
  have hinv := (extChartAt 𝓘(ℝ, F) x₀).left_inv hxs
  obtain ⟨h1, h2⟩ := chartHerm_coordChange b hβ.invariant hz (x₁ := x) (by
    rw [hinv]; exact mem_extChartAt_source x)
  rw [hinv, chartHerm_self] at h1
  have h3 : (LinearMap.toMatrix b b (fderiv ℂ (extChartAt 𝓘(ℂ, F) x ∘ (extChartAt 𝓘(ℂ, F) x₀).symm)
      (extChartAt 𝓘(ℝ, F) x₀ x)).toLinearMap).det = t := by
    rw [LinearMap.det_toMatrix]
    have h4 : (extChartAt 𝓘(ℂ, F) x ∘ (extChartAt 𝓘(ℂ, F) x₀).symm : F → F) =
        chartAt F x ∘ (chartAt F x₀).symm := by funext w; simp
    rw [h4]
    simp [t, ContinuousLinearMap.det]
  have ht : t ≠ 0 := by rw [← h3]; exact ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero
  have hpos : 0 < (hermMatrixOfForm b (β.val x)).det := by
    have h5 := (chartHerm_posDef b hβ x (mem_extChartAt_target x)).det_pos
    rwa [chartHerm_self] at h5
  refine ⟨ht, (Complex.pos_iff.1 hpos).1, ?_⟩
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h3]
  have h6 : ((LinearMap.toMatrix b b (fderiv ℂ (extChartAt 𝓘(ℂ, F) x ∘ (extChartAt 𝓘(ℂ, F) x₀).symm)
      (extChartAt 𝓘(ℝ, F) x₀ x)).toLinearMap).map star).det = star t := by
    rw [← h3]
    exact (RingHom.map_det (starRingEnd ℂ) (LinearMap.toMatrix b b (fderiv ℂ (extChartAt 𝓘(ℂ, F) x ∘
      (extChartAt 𝓘(ℂ, F) x₀).symm) (extChartAt 𝓘(ℝ, F) x₀ x)).toLinearMap)).symm
  rw [h6]
  have h7 : t * (hermMatrixOfForm b (β.val x)).det * star t =
      ((‖t‖ ^ 2 : ℝ) : ℂ) * (hermMatrixOfForm b (β.val x)).det := by
    have h8 : t * star t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← h8]; ring
  rw [h7, Complex.re_ofReal_mul]

end Ricci

/-! ### The class of the Ricci form on the total space -/

section Class

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SncModel

private theorem fs_logDiv_eq (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := 𝒴.logDiv_eq d y p

private theorem fs_log_monomial (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) (a : 𝒴.ι → ℕ) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) :
    𝒴.monomial a y p ≠ 0 ∧ Real.log ‖𝒴.monomial a y p‖ = 𝒴.logDiv (fun i => (a i : ℝ)) y p := by
  have h1 : ∀ i, 𝒴.localEqn y i p ≠ 0 := fun i => fs_loc_ne 𝒴 hy i hp hc
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h1 i), ?_⟩
  rw [fs_logDiv_eq]
  unfold monomial
  rw [norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.2 (pow_ne_zero _ (h1 i))]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_pow, Real.log_pow]

private theorem fs_eventually_base (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) :
    ∀ᶠ p in 𝓝 y, 𝒴.base p ≠ OnePoint.infty := by
  filter_upwards [𝒴.eventually_source y] with p hp using (𝒴.fibre_eq y hy p hp).1

private theorem fs_eventually_toM (𝒴 : SncModel E M) (y : 𝒴.Y) :
    ∀ᶠ p in 𝓝 y, 𝒴.toM p ∈ (chartAt E (𝒴.toM y)).source :=
  𝒴.toM_holomorphic.continuous.continuousAt.eventually_mem
    ((chartAt E (𝒴.toM y)).open_source.mem_nhds (mem_chart_source E _))

/-- The exponents of the Jacobian and the log discrepancies. -/
private theorem fs_exists_orders (𝒴 : SncModel E M) : ∃ m : 𝒴.ι → ℕ,
    (∀ y, 𝒴.Central y → ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
      ∀ᶠ p in 𝓝 y, fs_J 𝒴 (𝒴.chart y) (chartAt E (𝒴.toM y)) (fun q => coordZero (𝒴.base q)) p =
        u p * 𝒴.monomial m y p) ∧
    ∀ i, 𝒴.mult i * (𝒴.vertex i).logDisc = 1 - 𝒴.mult i + m i := by
  let f : 𝒴.Y → 𝒴.Y → ℂ := fun q p =>
    fs_J 𝒴 (𝒴.chart q) (chartAt E (𝒴.toM q)) (fun y => coordZero (𝒴.base y)) p
  have hatM : ∀ x : M, chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  obtain ⟨m, hm⟩ := fs_exists_exponents 𝒴 (f := f) (fun y hy => by
      filter_upwards [𝒴.eventually_source y, fs_eventually_toM 𝒴 y, fs_eventually_base 𝒴 hy]
        with p h1 h2 h3
      exact fs_J_holo 𝒴 (𝒴.chart_mem y).1 (hatM _) h1 h2 (fs_tau_holo 𝒴 h3)) (fun y hy => by
      filter_upwards [𝒴.eventually_source y, fs_eventually_toM 𝒴 y, fs_eventually_base 𝒴 hy]
        with p h1 h2 h3 h4 h5
      have h6 := fs_J_ne 𝒴 (𝒴.chart_mem y).1 (hatM (𝒴.toM y)) h1 h2 h4
      rw [fs_J_lam 𝒴 (𝒴.chart_mem y).1 (hatM _) h1 h2 h4 h3] at h6
      exact h6 (mul_eq_zero_of_right _ h5)) fun y hy => by
      filter_upwards [𝒴.eventually_source y, fs_eventually_toM 𝒴 y] with q h1 h2 hq
      refine ⟨fun p => fs_t (chartAt E (𝒴.toM y)) (chartAt E (𝒴.toM q)) (𝒴.toM p) *
        fs_t (𝒴.chart q) (𝒴.chart y) p, ?_, ?_, ?_⟩
      · refine ContinuousAt.mul ?_ (fs_t_holo (𝒴.chart_mem q).1 (𝒴.chart_mem y).1 (𝒴.chart_mem q).2
          h1).continuousAt
        exact ContinuousAt.comp (g := fs_t (chartAt E (𝒴.toM y)) (chartAt E (𝒴.toM q)))
          (fs_t_holo (hatM _) (hatM _) h2 (mem_chart_source E _)).continuousAt
            𝒴.toM_holomorphic.continuous.continuousAt
      · exact mul_ne_zero (fs_t_ne (hatM _) (hatM _) h2 (mem_chart_source E _))
          (fs_t_ne (𝒴.chart_mem q).1 (𝒴.chart_mem y).1 (𝒴.chart_mem q).2 h1)
      · filter_upwards [𝒴.eventually_source q, fs_eventually_toM 𝒴 q, fs_eventually_base 𝒴 hq,
          (𝒴.chart y).open_source.mem_nhds h1, 𝒴.toM_holomorphic.continuous.continuousAt.eventually_mem
            ((chartAt E (𝒴.toM y)).open_source.mem_nhds h2)] with p h3 h4 h5 h6 h7
        have h8 := fs_J_change 𝒴 (𝒴.chart_mem y).1 (𝒴.chart_mem q).1 (hatM (𝒴.toM y)) (hatM (𝒴.toM q))
          h6 h3 h7 h4 (fs_tau_holo 𝒴 h5)
        change fs_J 𝒴 _ _ _ p = _ * _ * fs_J 𝒴 _ _ _ p
        rw [h8]; ring
  exact ⟨m, hm, fs_logDisc 𝒴 (f := f) (fun q _ => Eventually.of_forall fun p => rfl) hm⟩

variable [T2Space M] [CompactSpace M] {r : ℕ}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E] [T2Space M] [CompactSpace M] in
private theorem fs_log_sq_mul {a b : ℝ} {t : ℂ} (h : a = ‖t‖ ^ 2 * b) (ht : t ≠ 0) (hb : 0 < b) :
    Real.log a = 2 * Real.log ‖t‖ + Real.log b := by
  rw [h, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 ht)) hb.ne', Real.log_pow]
  push_cast; rfl

/-- The potential of the Ricci class off the central fibre: the logarithm of the ratio of the volume form of
`Ω` and the volume form of the product. -/
private def fs_P (𝒴 : SncModel E M) (Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (p : 𝒴.Y) : ℝ :=
  2⁻¹ * Real.log (hermMatrixOfForm (finBasis ℂ (E × ℂ)) (Ω.val p)).det.re -
    2⁻¹ * Real.log (hermMatrixOfForm (finBasis ℂ E) (ω₀.val (𝒴.toM p))).det.re -
      Real.log ‖fs_J 𝒴 (chartAt (E × ℂ) p) (chartAt E (𝒴.toM p)) (fun q => coordInfty (𝒴.base q)) p‖

private theorem fs_P_local (𝒴 : SncModel E M) {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hΩ : Ω.IsKahlerForm (E × ℂ)) (hω : ω₀.IsKahlerForm E) (y : 𝒴.Y) :
    ∃ (a : SmoothFun (E × ℂ) 𝒴.Y) (c : SmoothFun E M),
      (∀ v w : E × ℂ, hΩ.ricciForm.eval₂ y v w = -(realIDelDelBar (E × ℂ) a).eval₂ y v w) ∧
      (∀ v w : E, hω.ricciForm.eval₂ (𝒴.toM y) v w = -(realIDelDelBar E c).eval₂ (𝒴.toM y) v w) ∧
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → fs_P 𝒴 Ω ω₀ p = 2⁻¹ * a p - 2⁻¹ * c (𝒴.toM p) -
        Real.log ‖fs_J 𝒴 (chartAt (E × ℂ) y) (chartAt E (𝒴.toM y)) (fun q => coordInfty (𝒴.base q)) p‖ := by
  obtain ⟨a, ha, ha'⟩ := fs_ricci_potential (finBasis ℂ (E × ℂ)) hΩ y
  obtain ⟨c, hc, hc'⟩ := fs_ricci_potential (finBasis ℂ E) hω (𝒴.toM y)
  have hatM : ∀ x : M, chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  have hatY : ∀ x : 𝒴.Y, chartAt (E × ℂ) x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  refine ⟨a, c, ha', hc', ?_⟩
  have htoM : Tendsto 𝒴.toM (𝓝 y) (𝓝 (𝒴.toM y)) := 𝒴.toM_holomorphic.continuous.tendsto y
  filter_upwards [ha, htoM.eventually hc, fs_eventually_toM 𝒴 y,
    (chartAt (E × ℂ) y).open_source.mem_nhds (mem_chart_source (E × ℂ) y)] with p h1 h2 h3 h4 h5
  obtain ⟨t1, t2, t3⟩ := fs_det_chartHerm (finBasis ℂ (E × ℂ)) hΩ y h4
  obtain ⟨s1, s2, s3⟩ := fs_det_chartHerm (finBasis ℂ E) hω (𝒴.toM y) h3
  have h6 := fs_J_change 𝒴 (hatY y) (hatY p) (hatM (𝒴.toM y)) (hatM (𝒴.toM p)) h4
    (mem_chart_source (E × ℂ) p) h3 (mem_chart_source E _) (fs_lam_holo 𝒴 h5)
  have h7 := fs_J_ne 𝒴 (hatY y) (hatM (𝒴.toM y)) h4 h3 h5
  have h8 := fs_t_mul (hatY y) (hatY p) h4 (mem_chart_source (E × ℂ) p)
  change fs_t (chartAt (E × ℂ) y) (chartAt (E × ℂ) p) p ≠ 0 at t1
  change fs_t (chartAt E (𝒴.toM y)) (chartAt E (𝒴.toM p)) (𝒴.toM p) ≠ 0 at s1
  have h9 : fs_t (chartAt (E × ℂ) p) (chartAt (E × ℂ) y) p ≠ 0 := right_ne_zero_of_mul_eq_one h8
  have h10 : Real.log ‖fs_t (chartAt (E × ℂ) y) (chartAt (E × ℂ) p) p‖ +
      Real.log ‖fs_t (chartAt (E × ℂ) p) (chartAt (E × ℂ) y) p‖ = 0 := by
    rw [← Real.log_mul (norm_ne_zero_iff.2 t1) (norm_ne_zero_iff.2 h9), ← norm_mul, h8, norm_one,
      Real.log_one]
  have h11 : a p = 2 * Real.log ‖fs_t (chartAt (E × ℂ) y) (chartAt (E × ℂ) p) p‖ +
      Real.log (hermMatrixOfForm (finBasis ℂ (E × ℂ)) (Ω.val p)).det.re :=
    h1.trans (fs_log_sq_mul t3 t1 t2)
  have h12 : c (𝒴.toM p) = 2 * Real.log ‖fs_t (chartAt E (𝒴.toM y)) (chartAt E (𝒴.toM p)) (𝒴.toM p)‖ +
      Real.log (hermMatrixOfForm (finBasis ℂ E) (ω₀.val (𝒴.toM p))).det.re :=
    h2.trans (fs_log_sq_mul s3 s1 s2)
  unfold fs_P
  rw [h6, norm_mul, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 s1) (norm_ne_zero_iff.2 h7))
    (norm_ne_zero_iff.2 h9), Real.log_mul (norm_ne_zero_iff.2 s1) (norm_ne_zero_iff.2 h7), h11, h12]
  linarith

/-- The class of the Ricci form of a Kähler form on the total space. -/
private theorem fs_ricci_class (𝒴 : SncModel E M) {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hΩ : Ω.IsKahlerForm (E × ℂ)) (hω : ω₀.IsKahlerForm E) :
    ∃ m : 𝒴.ι → ℕ, 𝒴.IsDivisorForm (-(2 * Real.pi)⁻¹ • hΩ.ricciForm -
        SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real (-(2 * Real.pi)⁻¹ • hω.ricciForm))
          (fun i => (m i : ℝ) - 2 * 𝒴.mult i) ∧
      ∀ i, 𝒴.mult i * (𝒴.vertex i).logDisc = 1 - 𝒴.mult i + m i := by
  obtain ⟨m, hm, hdisc⟩ := fs_exists_orders 𝒴
  refine ⟨m, ?_, hdisc⟩
  have hatM : ∀ x : M, chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  have hatY : ∀ x : 𝒴.Y, chartAt (E × ℂ) x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  let pull : SmoothFun E M → SmoothFun (E × ℂ) 𝒴.Y := fun c => c.comp ⟨𝒴.toM, 𝒴.toM_contMDiff_real⟩
  refine ⟨fs_P 𝒴 Ω ω₀, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨a, c, ha, hc, hP⟩ := fs_P_local 𝒴 hΩ hω y
    have hnc : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p := 𝒴.isOpen_noncentral.mem_nhds hy
    obtain ⟨L, hL, hL0⟩ := isPluriharmonicAt_log_norm (F := E × ℂ) (N := 𝒴.Y) (x := y)
      (u := fs_J 𝒴 (chartAt (E × ℂ) y) (chartAt E (𝒴.toM y)) fun q => coordInfty (𝒴.base q)) (by
        filter_upwards [hnc, fs_eventually_toM 𝒴 y,
          (chartAt (E × ℂ) y).open_source.mem_nhds (mem_chart_source (E × ℂ) y)] with p h1 h2 h3
        exact fs_J_holo 𝒴 (hatY y) (hatM _) h3 h2 (fs_lam_holo 𝒴 h1))
      (fs_J_ne 𝒴 (hatY y) (hatM _) (mem_chart_source _ _) (mem_chart_source _ _) hy)
    refine ⟨(2⁻¹ : ℝ) • a - (2⁻¹ : ℝ) • pull c - L, ?_, fun v w => ?_⟩
    · filter_upwards [hP, hnc, hL] with p h1 h2 h3
      rw [h1 h2, h3]
      rfl
    · have h1 : (ddc (pull c)).eval₂ y v w = (ddc c).eval₂ (𝒴.toM y) (rd (E × ℂ) E 𝒴.toM y v)
          (rd (E × ℂ) E 𝒴.toM y w) :=
        ddc_comp 𝒴.toM_holomorphic 𝒴.toM_contMDiff_real c y v w
      have h2 : (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real
          (-(2 * Real.pi)⁻¹ • hω.ricciForm)).eval₂ y v w = -(2 * Real.pi)⁻¹ *
            hω.ricciForm.eval₂ (𝒴.toM y) (rd (E × ℂ) E 𝒴.toM y v) (rd (E × ℂ) E 𝒴.toM y w) := by
        rw [eval₂_mpullback_rd, ev_smul]
      have h3 : (-(2 * Real.pi)⁻¹ • hΩ.ricciForm - SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real
          (-(2 * Real.pi)⁻¹ • hω.ricciForm)).eval₂ y v w = -(2 * Real.pi)⁻¹ * hΩ.ricciForm.eval₂ y v w -
            -(2 * Real.pi)⁻¹ * hω.ricciForm.eval₂ (𝒴.toM y) (rd (E × ℂ) E 𝒴.toM y v)
              (rd (E × ℂ) E 𝒴.toM y w) :=
        (ev_sub _ _ y v w).trans (congrArg₂ (· - ·) (ev_smul _ _ y v w) h2)
      have h4 : (ddc ((2⁻¹ : ℝ) • a - (2⁻¹ : ℝ) • pull c - L)).eval₂ y v w =
          2⁻¹ * (ddc a).eval₂ y v w - 2⁻¹ * (ddc c).eval₂ (𝒴.toM y) (rd (E × ℂ) E 𝒴.toM y v)
            (rd (E × ℂ) E 𝒴.toM y w) := by
        rw [ddc_sub, ddc_sub, ddc_smul, ddc_smul]
        refine (ev_sub _ _ y v w).trans ?_
        rw [hL0, sub_zero]
        refine (ev_sub _ _ y v w).trans (congrArg₂ (· - ·) (ev_smul _ _ y v w) ?_)
        exact (ev_smul _ _ y v w).trans (congrArg (2⁻¹ * ·) h1)
      rw [h3, h4, ha, hc, ddc_eval, ddc_eval]
      have hπ := Real.pi_pos.ne'
      field_simp
  · obtain ⟨a, c, -, -, hP⟩ := fs_P_local 𝒴 hΩ hω y
    obtain ⟨u, hu, hu0, hfac⟩ := hm y hy
    obtain ⟨Lu, hLu, -⟩ := isPluriharmonicAt_log_norm (F := E × ℂ) (N := 𝒴.Y) hu hu0
    obtain ⟨Lt, hLt, -⟩ := isPluriharmonicAt_log_norm (F := E × ℂ) (N := 𝒴.Y) (x := y)
      (u := fs_t (chartAt (E × ℂ) y) (𝒴.chart y)) (by
        filter_upwards [𝒴.eventually_source y,
          (chartAt (E × ℂ) y).open_source.mem_nhds (mem_chart_source (E × ℂ) y)] with p h1 h2
        exact fs_t_holo (hatY y) (𝒴.chart_mem y).1 h2 h1)
      (fs_t_ne (hatY y) (𝒴.chart_mem y).1 (mem_chart_source _ _) (𝒴.chart_mem y).2)
    refine ⟨(2⁻¹ : ℝ) • a - (2⁻¹ : ℝ) • pull c - Lu - Lt, ?_⟩
    filter_upwards [hP, hfac, hLu, hLt, 𝒴.eventually_source y, fs_eventually_toM 𝒴 y,
      fs_eventually_base 𝒴 hy, (chartAt (E × ℂ) y).open_source.mem_nhds (mem_chart_source (E × ℂ) y),
      hu.self_of_nhds.continuousAt.eventually_ne hu0] with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨n1, n2⟩ := fs_log_monomial 𝒴 hy m h5 h10
    obtain ⟨n3, n4⟩ := fs_log_monomial 𝒴 hy 𝒴.mult h5 h10
    have h11 := fs_J_change 𝒴 (𝒴.chart_mem y).1 (hatY y) (hatM (𝒴.toM y)) (hatM (𝒴.toM y)) h5 h8 h6 h6
      (fs_tau_holo 𝒴 h7)
    have h12 : ‖fs_t (chartAt E (𝒴.toM y)) (chartAt E (𝒴.toM y)) (𝒴.toM p)‖ = 1 := by
      have h13 := congrArg norm (fs_t_mul (hatM (𝒴.toM y)) (hatM (𝒴.toM y)) h6 h6)
      rw [norm_mul, norm_one, ← sq] at h13
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h13
    have h14 := fs_t_ne (hatY y) (𝒴.chart_mem y).1 h8 h5
    have h15 : Real.log ‖fs_J 𝒴 (chartAt (E × ℂ) y) (chartAt E (𝒴.toM y))
        (fun q => coordInfty (𝒴.base q)) p‖ = -2 * 𝒴.logDiv (fun i => (𝒴.mult i : ℝ)) y p +
          (Real.log ‖u p‖ + 𝒴.logDiv (fun i => (m i : ℝ)) y p +
            Real.log ‖fs_t (chartAt (E × ℂ) y) (𝒴.chart y) p‖) := by
      rw [fs_J_lam 𝒴 (hatY y) (hatM _) h8 h6 h10 h7, h11, h2, fs_coordZero 𝒴 hy h5, norm_mul, norm_neg,
        norm_inv, norm_pow, norm_mul, norm_mul, norm_mul, h12, one_mul, ← n2, ← n4,
        Real.log_mul (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 n3)))
          (mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.2 h9) (norm_ne_zero_iff.2 n1))
            (norm_ne_zero_iff.2 h14)), Real.log_inv, Real.log_pow,
        Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 h9) (norm_ne_zero_iff.2 n1))
          (norm_ne_zero_iff.2 h14), Real.log_mul (norm_ne_zero_iff.2 h9) (norm_ne_zero_iff.2 n1)]
      push_cast; ring
    have h16 : 𝒴.logDiv (fun i => (m i : ℝ) - 2 * 𝒴.mult i) y p =
        𝒴.logDiv (fun i => (m i : ℝ)) y p - 2 * 𝒴.logDiv (fun i => (𝒴.mult i : ℝ)) y p := by
      rw [fs_logDiv_eq, fs_logDiv_eq, fs_logDiv_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1 h10, h15, h16, h3, h4]
    change _ = 2⁻¹ * a p - 2⁻¹ * c (𝒴.toM p) - Lu p - Lt p - _
    ring

end Class

/-! ### A form in the class of the central fibre that vanishes near the central fibre -/

section Radial

/-- A smooth function of `s` that is `0` for `s ≤ 1` and has slope `1` for `s ≥ 3`. -/
private def fs_f (s : ℝ) : ℝ := ∫ t in (1 : ℝ)..s, cdf 2 1 one_pos t

private theorem fs_cdf_contDiff : ContDiff ℝ ∞ (cdf 2 1 one_pos) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (hasDerivAt_cdf 2 1 one_pos s).differentiableAt, ?_⟩
  have h : deriv (cdf 2 1 one_pos) = dens 2 1 one_pos := funext fun s => (hasDerivAt_cdf 2 1 one_pos s).deriv
  rw [h]; exact dens_smooth 2 1 one_pos

private theorem fs_hasDerivAt_f (s : ℝ) : HasDerivAt fs_f (cdf 2 1 one_pos s) s :=
  intervalIntegral.integral_hasDerivAt_right (fs_cdf_contDiff.continuous.intervalIntegrable _ _)
    (fs_cdf_contDiff.continuous.stronglyMeasurableAtFilter _ _) fs_cdf_contDiff.continuous.continuousAt

private theorem fs_deriv_f : deriv fs_f = cdf 2 1 one_pos := funext fun s => (fs_hasDerivAt_f s).deriv

private theorem fs_f_contDiff : ContDiff ℝ ∞ fs_f := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (fs_hasDerivAt_f s).differentiableAt, ?_⟩
  rw [fs_deriv_f]; exact fs_cdf_contDiff

private theorem fs_f_le {s : ℝ} (hs : s ≤ 1) : fs_f s = 0 := by
  unfold fs_f
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
  · simp
  · rw [Set.uIcc_of_ge hs] at ht
    exact cdf_eq_zero 2 1 one_pos (by linarith [ht.2])

private theorem fs_f_ge {s : ℝ} (hs : 3 ≤ s) : fs_f s = fs_f 3 - 3 + s := by
  unfold fs_f
  have hi : ∀ a b : ℝ, IntervalIntegrable (cdf 2 1 one_pos) volume a b := fun a b =>
    fs_cdf_contDiff.continuous.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 3) (hi 3 s),
    intervalIntegral.integral_congr (a := 3) (b := s) (g := fun _ => 1) fun t ht => ?_]
  · simp; ring
  · rw [Set.uIcc_of_le hs] at ht
    exact cdf_eq_one 2 1 one_pos (by linarith [ht.1])

/-- The function `β = f(log |l|)` on the plane. -/
private def fs_beta : SmoothFun ℂ ℂ :=
  ⟨fun z => fs_f (Real.log ‖z‖), (contDiff_radial fs_f_contDiff fun s hs => by
    rw [fs_f_le hs, fs_f_le le_rfl]).contMDiff⟩

/-- The density of `dd^c β`. -/
private def fs_rho (l : ℂ) : ℝ := (ddc fs_beta).eval₂ l (1 : ℂ) (Complex.I : ℂ)

private theorem fs_rho_eq (l : ℂ) : fs_rho l = (2 * Real.pi)⁻¹ *
    (1 * (iteratedFDeriv ℝ 2 (fun z : ℂ => fs_f (Real.log ‖z‖)) l ![1, 1] +
      iteratedFDeriv ℝ 2 (fun z : ℂ => fs_f (Real.log ‖z‖)) l ![Complex.I, Complex.I])) := by
  have h1 : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
  unfold fs_rho
  refine (ddc_eval fs_beta l (1 : ℂ) (Complex.I : ℂ)).trans ?_
  rw [realIDelDelBar_eval_flat]
  have h2 : flat fs_beta l = fun z : ℂ => fs_f (Real.log ‖z‖) := by
    funext z; simp [flat, extChartAt_model_space_eq_id]; rfl
  have h3 : extChartAt 𝓘(ℝ, ℂ) l l = l := by simp [extChartAt_model_space_eq_id]
  have h4 : Complex.I • (Complex.I : ℂ) = -1 := by simp
  have h5 : Complex.I • (1 : ℂ) = Complex.I := by simp
  rw [h2, h3, h4, h5, map_neg, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_inv]
  ring

private theorem fs_integral_rho : ∫ l : ℂ, fs_rho l = 1 := by
  simp only [fs_rho_eq]
  rw [integral_const_mul, integral_laplacian_radial (fun _ => 1) fs_f_contDiff, fs_deriv_f]
  have h : deriv (cdf 2 1 one_pos) = dens 2 1 one_pos := funext fun s => (hasDerivAt_cdf 2 1 one_pos s).deriv
  simp only [h, one_mul]
  rw [dens_integral, mul_one]
  have := Real.pi_pos.ne'
  field_simp

end Radial

section Theta

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

open SncModel

/-- A neighbourhood of the central fibre. -/
private def fs_O (𝒴 : SncModel E M) : Set 𝒴.Y :=
  {y | 𝒴.base y ≠ OnePoint.infty ∧ ‖coordZero (𝒴.base y)‖ < Real.exp (-3)}

omit [T2Space M] [CompactSpace M] in
private theorem fs_isOpen_O (𝒴 : SncModel E M) : IsOpen (fs_O 𝒴) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨h1, h2⟩
  have h3 : ∀ᶠ p in 𝓝 y, 𝒴.base p ≠ OnePoint.infty :=
    (isClosed_singleton.preimage 𝒴.base_continuous).isOpen_compl.mem_nhds h1
  filter_upwards [h3, (fs_tau_holo 𝒴 h1).continuousAt.norm.eventually (gt_mem_nhds h2)] with p h4 h5
    using ⟨h4, h5⟩

omit [T2Space M] [CompactSpace M] in
private theorem fs_central_O (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) : y ∈ fs_O 𝒴 := by
  have h : 𝒴.base y = ((0 : ℂ) : OnePoint ℂ) := hy
  refine ⟨by rw [h]; exact OnePoint.coe_ne_infty 0, ?_⟩
  rw [h]
  change ‖(0 : ℂ)‖ < _
  rw [norm_zero]; exact Real.exp_pos _

omit [T2Space M] [CompactSpace M] in
private theorem fs_log_lam (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : y ∈ fs_O 𝒴) (hc : ¬𝒴.Central y) :
    3 ≤ Real.log ‖coordInfty (𝒴.base y)‖ := by
  have h1 := fs_tau_ne 𝒴 hc hy.1
  rw [fs_coordInfty_eq, norm_inv, Real.log_inv]
  have h2 := Real.log_le_log (norm_pos_iff.2 h1) hy.2.le
  rw [Real.log_exp] at h2
  linarith

/-- The central fibre is represented by the pullback of `dd^c β`, which vanishes near the central fibre. -/
private theorem fs_exists_theta (𝒴 : SncModel E M) : ∃ Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y,
    𝒴.IsDivisorForm Θ (fun i => (𝒴.mult i : ℝ)) ∧ (∀ y ∈ fs_O 𝒴, Θ.val y = 0) ∧
      ∀ y, ¬𝒴.Central y → ∀ G : SmoothFun (E × ℂ) 𝒴.Y,
        G =ᶠ[𝓝 y] (fun p => fs_beta (coordInfty (𝒴.base p))) →
          ∀ a b : E × ℂ, Θ.eval₂ y a b = (ddc G).eval₂ y a b := by
  let g : 𝒴.Y → ℝ := fun p => fs_beta (coordInfty (𝒴.base p))
  have hnc : ∀ {y}, ¬𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p := fun hy => 𝒴.isOpen_noncentral.mem_nhds hy
  have hsm : ∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G := fun y hy => by
    obtain ⟨G, hG⟩ := exists_smoothFun_eventuallyEq (E := E × ℂ) (M := 𝒴.Y) (u := g) (y := y) (by
      filter_upwards [hnc hy] with p hp
      have h1 := (fs_lam_holo 𝒴 hp).restrictScalars ℝ
      simp only [modelWithCornersSelf_restrictScalars] at h1
      exact fs_beta.contMDiff.contMDiffAt.comp p h1)
    exact ⟨G, hG.symm⟩
  -- near the central fibre the function is pluriharmonic
  have hph : ∀ y ∈ fs_O 𝒴, ¬𝒴.Central y → IsPluriharmonicAt (F := E × ℂ) g y := fun y hy hc => by
    let κ : ℂ := ((Real.exp (fs_f 3 - 3) : ℝ) : ℂ)
    have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hl : ∀ p, ¬𝒴.Central p → p ∈ fs_O 𝒴 → coordInfty (𝒴.base p) ≠ 0 := fun p hp hpO => by
      rw [fs_coordInfty_eq]; exact inv_ne_zero (fs_tau_ne 𝒴 hp hpO.1)
    obtain ⟨L, hL, hL0⟩ := isPluriharmonicAt_log_norm (F := E × ℂ) (N := 𝒴.Y) (x := y)
      (u := fun p => κ * coordInfty (𝒴.base p)) (by
        filter_upwards [hnc hc] with p hp
        exact ContMDiffAt.comp p (g := fun z : ℂ => κ * z)
          (contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt (fs_lam_holo 𝒴 hp))
      (mul_ne_zero hκ (hl y hc hy))
    refine ⟨L, ?_, hL0⟩
    filter_upwards [hL, hnc hc, (fs_isOpen_O 𝒴).mem_nhds hy] with p h1 h2 h3
    rw [← h1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hκ) (norm_ne_zero_iff.2 (hl p h2 h3))]
    have h4 : Real.log ‖κ‖ = fs_f 3 - 3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
    rw [h4]
    exact fs_f_ge (fs_log_lam 𝒴 h3 h2)
  have hG : ∀ y, ∃ G : SmoothFun (E × ℂ) 𝒴.Y, (¬𝒴.Central y → g =ᶠ[𝓝 y] G) ∧
      (y ∈ fs_O 𝒴 → ∀ a b : E × ℂ, (ddc G).eval₂ y a b = 0) := fun y => by
    by_cases hy : 𝒴.Central y
    · refine ⟨0, fun h => absurd hy h, fun _ a b => ddc_zero_eval y a b⟩
    · by_cases hO : y ∈ fs_O 𝒴
      · obtain ⟨L, hL, hL0⟩ := hph y hO hy
        exact ⟨L, fun _ => hL, fun _ => hL0⟩
      · obtain ⟨G, hG⟩ := hsm y hy
        exact ⟨G, fun _ => hG, fun h => absurd h hO⟩
  choose G hGn hGO using hG
  have key : ∀ y₀, ∃ H : SmoothFun (E × ℂ) 𝒴.Y, ∀ᶠ p in 𝓝 y₀, ∀ a b : E × ℂ,
      (ddc (G p)).eval₂ p a b = (ddc H).eval₂ p a b := fun y₀ => by
    by_cases hO : y₀ ∈ fs_O 𝒴
    · refine ⟨0, ?_⟩
      filter_upwards [(fs_isOpen_O 𝒴).mem_nhds hO] with p hp a b
      rw [hGO p hp a b, ddc_zero_eval]
    · have hy : ¬𝒴.Central y₀ := fun h => hO (fs_central_O 𝒴 h)
      refine ⟨G y₀, ?_⟩
      filter_upwards [(hGn y₀ hy).eventuallyEq_nhds, hnc hy] with p h1 h2 a b
      exact ddc_congr ((hGn p h2).symm.trans h1) a b
  let Θ : RoughForm 𝓘(ℝ, E × ℂ) 𝒴.Y ℝ 2 := fun y => (ddc (G y)).val y
  have hsmooth : IsSmoothForm 𝓘(ℝ, E × ℂ) ∞ Θ := by
    rw [isSmoothForm_def]
    intro y₀
    obtain ⟨H, hH⟩ := key y₀
    refine ((ddc H).isSmoothForm.contMDiff y₀).congr_of_eventuallyEq ?_
    filter_upwards [hH] with p hp
    have h1 : Θ p = (ddc H).val p := SmoothBundleForm.apply_eq_of_eval₂_eq hp
    rw [h1]
  let Ψ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y := ⟨Θ, hsmooth.mem_smoothBundleForms⟩
  have hev : ∀ y (a b : E × ℂ), Ψ.eval₂ y a b = (ddc (G y)).eval₂ y a b := fun y a b =>
    (SmoothBundleForm.eval₂_apply _ _ _ _).trans (SmoothBundleForm.eval₂_apply (ddc (G y)) y a b).symm
  refine ⟨Ψ, ⟨g, fun y hy => ⟨G y, hGn y hy, hev y⟩, fun y hy => ?_⟩, fun y hy => ?_, fun y hy H hH a b => ?_⟩
  · refine ⟨⟨fun _ => fs_f 3 - 3, contMDiff_const⟩, ?_⟩
    filter_upwards [𝒴.eventually_source y, (fs_isOpen_O 𝒴).mem_nhds (fs_central_O 𝒴 hy)] with p h1 h2 h3
    have h4 : g p = fs_f 3 - 3 + Real.log ‖coordInfty (𝒴.base p)‖ := fs_f_ge (fs_log_lam 𝒴 h2 h3)
    have h5 : ∀ i, 𝒴.localEqn y i p ≠ 0 := fun i => fs_loc_ne 𝒴 hy i h1 h3
    have h6 : 𝒴.logDiv (fun i => (𝒴.mult i : ℝ)) y p = ∑ i, (𝒴.mult i : ℝ) * Real.log ‖𝒴.localEqn y i p‖ :=
      𝒴.logDiv_eq _ y p
    rw [h4, h6, fs_coordInfty_eq, fs_coordZero 𝒴 hy h1, norm_inv, Real.log_inv]
    unfold monomial
    rw [norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.2 (pow_ne_zero _ (h5 i))]
    simp only [norm_pow, Real.log_pow]
    rfl
  · have h1 : Ψ.val y = (ddc (0 : SmoothFun (E × ℂ) 𝒴.Y)).val y :=
      SmoothBundleForm.apply_eq_of_eval₂_eq fun a b =>
        (hev y a b).trans ((hGO y hy a b).trans (ddc_zero_eval (F := E × ℂ) y a b).symm)
    have h2 : ddc (0 : SmoothFun (E × ℂ) 𝒴.Y) = 0 := by simp [ddc]
    rw [h2] at h1
    exact h1
  · rw [hev]
    exact ddc_congr ((hGn y hy).symm.trans hH.symm) a b

end Theta

/-! ### Top forms in holomorphic parametrizations -/

section Variables

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The real basis `(c₀, I c₀, c₁, I c₁, …)`. -/
private def fs_R {m : ℕ} (c : Basis (Fin m) ℂ V) : Basis (Fin (2 * m)) ℝ V :=
  c.complexToReal.reindex (complexRealIndexEquiv m)

omit [FiniteDimensional ℂ V] in
private theorem fs_R_apply {m : ℕ} (c : Basis (Fin m) ℂ V) (k : Fin (2 * m)) : fs_R c k =
    (if (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) k)).2 = 0 then
      c (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) k)).1 else
        Complex.I • c (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) k)).1) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (complexRealIndexEquiv m).surjective k
  have h1 : fs_R c (complexRealIndexEquiv m (i, j)) = c.complexToReal (i, j) := by simp [fs_R]
  have h2 : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) (complexRealIndexEquiv m (i, j))) = (i, j) := by
    rw [complexRealIndexEquiv_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  rw [h1, h2, Basis.complexToReal_apply]
  fin_cases j <;> simp

/-- The top power of an invariant form on the real basis is the determinant of its Hermitian matrix. -/
private theorem fs_wedge_det {m : ℕ} (c : Basis (Fin m) ℂ V) {η : V [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) :
    η.wedgePow m (fs_R c) = m.factorial * (hermMatrixOfForm c η).det.re := by
  have htame : ∀ v : V, v ≠ 0 → 0 < stdFormOfBasis c (fun _ => 1) ![v, Complex.I • v] := fun v hv => by
    rw [stdFormOfBasis_apply]
    have h1 : ∀ k, (1 : ℝ) * ((c.repr v k).re * (c.repr (Complex.I • v) k).im -
        (c.repr v k).im * (c.repr (Complex.I • v) k).re) = Complex.normSq (c.repr v k) := fun k => by
      simp [Complex.normSq_apply]
    simp only [h1]
    obtain ⟨k, hk⟩ : ∃ k, c.repr v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (c.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _) ⟨k, Finset.mem_univ _, Complex.normSq_pos.2 hk⟩
  have h1 := wedgePow_eq_det_smul c (stdFormOfBasis_invariant c fun _ => 1) htame hη
  have h2 : hermMatrixOfForm c (stdFormOfBasis c fun _ => 1) = 1 := by
    rw [hermMatrixOfForm_stdFormOfBasis]; simp
  have h3 := stdFormOfBasis_one_wedgePow_apply_finProdFinEquiv c
  have h4 : (fs_R c : Fin (2 * m) → V) = fun k => (fun ik : Fin m × Fin 2 => if ik.2 = 0 then c ik.1 else
      Complex.I • c ik.1) (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) k)) :=
    funext fun k => fs_R_apply c k
  rw [h2, inv_one, one_mul] at h1
  rw [h1, _root_.smul_apply, smul_eq_mul, h4]
  dsimp only at h3 ⊢
  rw [h3, mul_comm]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℂ, V) ∞ N]

open scoped Classical in
/-- The integral of a top form with support in the image of a holomorphic parametrization. -/
private theorem fs_integral_param [MeasurableSpace V] [BorelSpace V]
    (e : OpenPartialHomeomorph V N) (h1 : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ e e.source)
    (h2 : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ e.symm e.target)
    {φ : RoughForm 𝓘(ℝ, V) N ℝ (2 * finrank ℂ V)} (hφ : IntegrableTopForm φ)
    (hs : tsupport (α := V [⋀^Fin (2 * finrank ℂ V)]→L[ℝ] ℝ) φ ⊆ e.target)
    (c : Basis (Fin (finrank ℂ V)) ℂ V) :
    integralTopForm (complexManifoldOrientation V N) φ =
      ∫ z, (if z ∈ e.source then
        (φ (e z) : V [⋀^Fin (2 * finrank ℂ V)]→L[ℝ] ℝ) (fun j => rd V V e z (fs_R c j)) else 0)
          ∂c.complexToReal.addHaar := by
  have hfin : FiniteDimensional ℝ V := .trans ℝ ℂ V
  let ψ : RoughForm 𝓘(ℝ, V) V ℝ (2 * finrank ℂ V) := fun z =>
    if z ∈ e.source then mpullback 𝓘(ℝ, V) 𝓘(ℝ, V) e φ z else 0
  have hψφ : ∀ z ∈ e.source, ψ z = mpullback 𝓘(ℝ, V) 𝓘(ℝ, V) e φ z := fun z hz => if_pos hz
  have hψs : tsupport (α := V [⋀^Fin (2 * finrank ℂ V)]→L[ℝ] ℝ) ψ ⊆ e.source := by
    have hK : IsCompact (e.symm '' tsupport (α := V [⋀^Fin (2 * finrank ℂ V)]→L[ℝ] ℝ) φ) :=
      hφ.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hs)
    refine (closure_minimal ?_ hK.isClosed).trans ?_
    · intro z hz
      by_cases hze : z ∈ e.source
      · refine ⟨e z, subset_tsupport (α := V [⋀^Fin (2 * finrank ℂ V)]→L[ℝ] ℝ) φ fun h0 => hz ?_,
          e.left_inv hze⟩
        rw [hψφ z hze]
        ext v
        rw [TauCeti.mpullback_apply]
        have h3 : (φ (e z) : V [⋀^Fin (2 * finrank ℂ V)]→L[ℝ] ℝ) = 0 := h0
        exact DFunLike.congr_fun h3 _
      · exact absurd (if_neg hze) hz
    · rintro _ ⟨p, hp, rfl⟩
      exact e.map_target (hs hp)
  have hor : ∀ z ∈ e.source, Manifold.Orientation.IsOrientationPreservingAt (complexManifoldOrientation V V)
      (complexManifoldOrientation V N) e z := fun z hz => by
    refine IsLocalDiffeomorphAt.isOrientationPreservingAt_complexManifoldOrientation (n := ∞) ?_
    let Φ : PartialDiffeomorph 𝓘(ℂ, V) 𝓘(ℂ, V) V N ∞ :=
      PartialDiffeomorph.mk e.toPartialEquiv e.open_source e.open_target h1 h2
    exact Φ.isLocalDiffeomorphAt _ _ _ (x := z) hz
  have hmd : ∀ z ∈ e.source, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e z := fun z hz => by
    have h3 := ((h1 z hz).contMDiffAt (e.open_source.mem_nhds hz)).restrictScalars ℝ
    simp only [modelWithCornersSelf_restrictScalars] at h3
    exact h3.mdifferentiableAt (by simp)
  have hψi : IntegrableTopForm ψ :=
    e.integrableTopForm_of_eq_mpullback (fun _ _ => rfl) hmd rfl hφ hs hψs hψφ
  have h3 := e.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt (fun _ _ => rfl) hor hφ hs hψs hψφ
  have h4 : complexManifoldOrientation V V =
      Manifold.Orientation.model (I := 𝓘(ℝ, V)) (complexOrientation V) card_fin_two_mul_finrank_complex := by
    refine Manifold.Orientation.ext fun x => ?_
    rw [orientationAt_complexManifoldOrientation_eq_complexOrientation]
    exact (Manifold.Orientation.orientationAt_model _ _ x).symm
  have hb : (fs_R c).orientation = complexOrientation V := by
    rw [c.complexOrientation_eq]; exact Basis.orientation_reindex _ _
  rw [← h3, h4, integralTopForm_model_eq_integral_of_integrableTopForm _ _ hψi (fs_R c) hb]
  have h5 : (fs_R c).addHaar = c.complexToReal.addHaar := Basis.addHaar_reindex _ _
  rw [h5]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ e.source
  · simp only [if_pos hz]
    rw [hψφ z hz]
    exact TauCeti.mpullback_apply _ _ _ _
  · simp only [if_neg hz]
    have h6 : (ψ z : V [⋀^Fin (2 * finrank ℂ V)]→L[ℝ] ℝ) = 0 := if_neg hz
    exact DFunLike.congr_fun h6 _

end Variables

/-! ### The reference form instead of the Kähler form -/

section Cut

/-- The mixed integral only depends on the first form where the second one does not vanish. -/
private theorem fs_intMixed_local {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
    [CompactSpace N] (hF : 0 < finrank ℂ F) {β β' κ : SmoothTwoForm 𝓘(ℝ, F) N}
    (h : ∀ x, κ.val x = 0 ∨ β.val x = β'.val x) : intMixed β κ = intMixed β' κ := by
  obtain ⟨C, hC1, hC2⟩ := exists_intMixed_coeff hF β 0 κ
  obtain ⟨C', hC1', hC2'⟩ := exists_intMixed_coeff hF β' 0 κ
  have key : ∀ (γ : SmoothTwoForm 𝓘(ℝ, F) N) (c : ℕ → SmoothForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F)),
      (∀ s : ℝ, intMixed (γ + s • 0) κ = (finrank ℂ F : ℝ)⁻¹ * ∑ j ∈ Finset.range (finrank ℂ F + 1),
        s ^ j * integralTopForm (complexManifoldOrientation F N) (c j).val) →
          intMixed γ κ = (finrank ℂ F : ℝ)⁻¹ *
            integralTopForm (complexManifoldOrientation F N) (c 0).val := fun γ c hc => by
    have h1 := hc 0
    rw [zero_smul, add_zero] at h1
    rw [h1, Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul]
    · intro j _ hj; rw [zero_pow hj, zero_mul]
    · intro hn; simp at hn
  have h0 : (C 0).val = (C' 0).val := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 := hC2 x v
    have h2 := hC2' x v
    rcases h x with hx | hx
    · have h3 : ∀ (γ : SmoothTwoForm 𝓘(ℝ, F) N), (fun t : ℝ => ((γ + t • κ).val x).wedgePow (finrank ℂ F) v) =
          fun _ => (γ.val x).wedgePow (finrank ℂ F) v := fun γ => by
        funext t
        have h4 : (γ + t • κ).val x = γ.val x := by
          change γ.val x + t • κ.val x = _
          rw [hx, smul_zero, add_zero]
        rw [h4]
      rw [h3] at h1 h2
      exact (h1.unique (hasDerivAt_const _ _)).trans ((h2.unique (hasDerivAt_const _ _)).symm)
    · have h3 : (fun t : ℝ => ((β + t • κ).val x).wedgePow (finrank ℂ F) v) =
          fun t : ℝ => ((β' + t • κ).val x).wedgePow (finrank ℂ F) v := by
        funext t
        have h4 : (β + t • κ).val x = (β' + t • κ).val x := by
          change β.val x + t • κ.val x = β'.val x + t • κ.val x
          rw [hx]
        rw [h4]
      rw [h3] at h1
      exact h1.unique h2
  rw [key β C hC1, key β' C' hC1', h0]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

open SncModel

/-- The degree of the central fibre may be computed with the pullback of the reference form. -/
private theorem fs_intMixed_pull (𝒴 : SncModel E M) {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω : ω₀.IsClosed)
    {Ω Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {pot : 𝒴.Y → ℝ} {d d' : 𝒴.ι → ℝ}
    (hpot : 𝒴.IsPotential ω₀ Ω pot d) (hΘ : 𝒴.IsDivisorForm Θ d') (hO : ∀ y ∈ fs_O 𝒴, Θ.val y = 0) :
    intMixed Ω Θ = intMixed (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀) Θ := by
  have hF : 0 < finrank ℂ (E × ℂ) := by rw [finrank_prod, finrank_self]; omega
  have : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
  let A := SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀
  have hA : A.IsClosed := hω.mpullback _ _
  obtain ⟨g, hg, hgΘ⟩ := exists_isDdc hΘ
  have hΘc : Θ.IsClosed := (IsDdc.closed_invariant hg hgΘ).1
  -- a cutoff function
  have hcc : IsClosed {y | 𝒴.Central y} := isClosed_singleton.preimage 𝒴.base_continuous
  have hdis : Disjoint {y | 𝒴.Central y} (fs_O 𝒴)ᶜ :=
    Set.disjoint_left.2 fun y hy hy' => hy' (fs_central_O 𝒴 hy)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E × ℂ) hcc
    (fs_isOpen_O 𝒴).isClosed_compl hdis
  -- the potential, cut off near the central fibre
  have hw : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ fun p => χ p * pot p := fun y => by
    by_cases hy : 𝒴.Central y
    · have h1 : (fun p => χ p * pot p) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hy)] with p hp
        rw [hp, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h1
    · obtain ⟨G, hG, -⟩ := hpot.off_centre y hy
      have h1 : (fun p => χ p * pot p) =ᶠ[𝓝 y] fun p => χ p * G p := by
        filter_upwards [hG] with p hp
        rw [hp]
      exact ((χ.contMDiff y).mul (G.contMDiff y)).congr_of_eventuallyEq h1
  let w : SmoothFun (E × ℂ) 𝒴.Y := ⟨fun p => χ p * pot p, hw⟩
  have h1 : intMixed Ω Θ = intMixed (A + ddc w) Θ := by
    refine fs_intMixed_local hF fun y => ?_
    by_cases hy : y ∈ fs_O 𝒴
    · exact Or.inl (hO y hy)
    · right
      have hyc : ¬𝒴.Central y := fun h => hy (fs_central_O 𝒴 h)
      obtain ⟨G, hG, h2⟩ := hpot.off_centre y hyc
      have h3 : w =ᶠ[𝓝 y] G := by
        filter_upwards [hG, hχ1.filter_mono (nhds_le_nhdsSet (s := (fs_O 𝒴)ᶜ) hy)] with p h4 h5
        change χ p * pot p = _
        rw [h5, h4, one_mul]
      refine SmoothBundleForm.apply_eq_of_eval₂_eq fun (a b : E × ℂ) => ?_
      refine (h2 a b).trans ?_
      refine (ev_add _ _ y a b).trans (Eq.trans ?_ (ev_add A (ddc w) y a b).symm)
      exact congrArg _ (ddc_congr h3.symm a b)
  rw [h1]
  unfold intMixed
  congr 2
  funext t
  have h2 : A + ddc w + t • Θ = A + t • Θ + realIDelDelBar (E × ℂ) ((Real.pi)⁻¹ • w) := by
    rw [map_smul]
    change A + ddc w + t • Θ = A + t • Θ + ddc w
    abel
  rw [h2]
  exact intPow_add_realIDelDelBar hF (hA.add (hΘc.smul t)) _

end Cut

/-! ### Block determinants and product bases -/

section Block

/-- The derivative of the determinant of a block matrix in the last direction. -/
private theorem fs_det_deriv {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (Q : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) :
    HasDerivAt (fun t : ℝ => (Matrix.fromBlocks H 0 0 0 + (t : ℂ) • Q).det.re)
      (H.det * Q (Sum.inr 0) (Sum.inr 0)).re 0 := by
  let g : ℝ → ℂ := fun t => (Matrix.fromBlocks (H + (t : ℂ) • Q.toBlocks₁₁) ((t : ℂ) • Q.toBlocks₁₂)
    Q.toBlocks₂₁ Q.toBlocks₂₂).det
  have h1 : ∀ t : ℝ, (Matrix.fromBlocks H 0 0 0 + (t : ℂ) • Q).det = (t : ℂ) * g t := fun t => by
    have h2 : Matrix.fromBlocks H 0 0 0 + (t : ℂ) • Q =
        Matrix.fromBlocks (1 : Matrix n n ℂ) 0 0 ((t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          Matrix.fromBlocks (H + (t : ℂ) • Q.toBlocks₁₁) ((t : ℂ) • Q.toBlocks₁₂)
            Q.toBlocks₂₁ Q.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks Q]
      rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
      simp
    rw [h2, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁]
    simp [g]
  have hg : Continuous g := by
    refine Continuous.matrix_det ?_
    refine Continuous.matrix_fromBlocks ?_ ?_ continuous_const continuous_const
    · exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    · exact Complex.continuous_ofReal.smul continuous_const
  have hg0 : g 0 = H.det * Q (Sum.inr 0) (Sum.inr 0) := by
    simp only [g, Complex.ofReal_zero, zero_smul, add_zero]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp [Matrix.toBlocks₂₂]
  rw [hasDerivAt_iff_tendsto_slope_zero, ← hg0]
  have h2 : Tendsto (fun t : ℝ => (g t).re) (𝓝[≠] 0) (𝓝 (g 0).re) :=
    ((Complex.continuous_re.comp hg).tendsto 0).mono_left nhdsWithin_le_nhds
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [zero_add, h1, h1, Complex.ofReal_zero, zero_mul, Complex.zero_re, sub_zero, Complex.re_ofReal_mul,
    smul_eq_mul, inv_mul_cancel_left₀ ht']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The basis of `E × ℂ` from a basis of `E`. -/
private def fs_B {n : ℕ} (c : Basis (Fin n) ℂ E) : Basis (Fin n ⊕ Fin 1) ℂ (E × ℂ) :=
  c.prod (Basis.singleton (Fin 1) ℂ)

/-- The derivative of the top power of a form from `E` in the direction of a form on `E × ℂ`. -/
private theorem fs_wedge_deriv [FiniteDimensional ℂ E] {n m : ℕ} (c : Basis (Fin n) ℂ E)
    (ε : Fin n ⊕ Fin 1 ≃ Fin m) {a : E [⋀^Fin 2]→L[ℝ] ℝ} {θ : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ∀ u v, a ![Complex.I • u, Complex.I • v] = a ![u, v])
    (hθ : ∀ u v, θ ![Complex.I • u, Complex.I • v] = θ ![u, v]) :
    HasDerivAt (fun t : ℝ => (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ) + t • θ).wedgePow m
        (fs_R ((fs_B c).reindex ε)))
      (m.factorial * ((hermMatrixOfForm c a).det.re * θ ![((0 : E), (1 : ℂ)), ((0 : E), Complex.I)])) 0 := by
  let A' : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ)
  have hA' : ∀ u v : E × ℂ, A' ![u, v] = a ![u.1, v.1] := fun u v => by
    change a _ = _
    congr 1; funext i; fin_cases i <;> rfl
  have hinv : ∀ (t : ℝ) (u v : E × ℂ), (A' + t • θ) ![Complex.I • u, Complex.I • v] = (A' + t • θ) ![u, v] :=
    fun t u v => by
      change A' _ + t * θ _ = A' _ + t * θ _
      rw [hA', hA', hθ]
      congr 1
      exact ha u.1 v.1
  have hzero : ∀ (x : E), a ![0, x] = 0 ∧ a ![x, 0] = 0 := fun x =>
    ⟨a.map_coord_zero (m := ![0, x]) 0 rfl, a.map_coord_zero (m := ![x, 0]) 1 rfl⟩
  have hH : hermMatrixOfForm (fs_B c) A' = Matrix.fromBlocks (hermMatrixOfForm c a) 0 0 0 := by
    ext i j
    rw [hermMatrixOfForm_apply, hA', hA']
    have hl : ∀ i, (fs_B c (Sum.inl i)).1 = c i := fun i => by simp [fs_B]
    have hr : ∀ i, (fs_B c (Sum.inr i)).1 = 0 := fun i => by simp [fs_B]
    have hs : ∀ v : E × ℂ, (Complex.I • v).1 = Complex.I • v.1 := fun v => rfl
    rcases i with i | i <;> rcases j with j | j
    · rw [hs, hl, hl]; rfl
    · rw [hs, hr, smul_zero, (hzero _).2]; simp
    · rw [hr, (hzero _).1, (hzero _).1]; simp
    · rw [hr, (hzero _).1, (hzero _).1]; simp
  have h1 : ∀ t : ℝ, (A' + t • θ).wedgePow m (fs_R ((fs_B c).reindex ε)) =
      m.factorial * (Matrix.fromBlocks (hermMatrixOfForm c a) 0 0 0 +
        (t : ℂ) • hermMatrixOfForm (fs_B c) θ).det.re := fun t => by
    rw [fs_wedge_det _ (hinv t)]
    have h2 : hermMatrixOfForm ((fs_B c).reindex ε) (A' + t • θ) =
        (hermMatrixOfForm (fs_B c) (A' + t • θ)).submatrix ε.symm ε.symm := by
      ext i j
      simp [hermMatrixOfForm_apply]
      ring
    rw [h2, Matrix.det_submatrix_equiv_self, hermMatrixOfForm_add, hermMatrixOfForm_smul, hH]
  have h3 := (fs_det_deriv (hermMatrixOfForm c a) (hermMatrixOfForm (fs_B c) θ)).const_mul (m.factorial : ℝ)
  have h4 : (fun t : ℝ => (A' + t • θ).wedgePow m (fs_R ((fs_B c).reindex ε))) = _ := funext h1
  change HasDerivAt (fun t : ℝ => (A' + t • θ).wedgePow m (fs_R ((fs_B c).reindex ε))) _ 0
  rw [h4]
  refine h3.congr_deriv ?_
  congr 1
  have h5 : fs_B c (Sum.inr 0) = ((0 : E), (1 : ℂ)) := by simp [fs_B]
  have h6 : Complex.I • ((0 : E), (1 : ℂ)) = ((0 : E), Complex.I) := by
    refine Prod.ext (smul_zero _) ?_
    change Complex.I • (1 : ℂ) = _
    rw [smul_eq_mul, mul_one]
  have h7 : θ ![((0 : E), (1 : ℂ)), ((0 : E), (1 : ℂ))] = 0 :=
    θ.map_eq_zero_of_eq _ (by simp : ![((0 : E), (1 : ℂ)), ((0 : E), (1 : ℂ))] 0 =
      ![((0 : E), (1 : ℂ)), ((0 : E), (1 : ℂ))] 1) (by decide)
  rw [hermMatrixOfForm_apply, h5, h6, h7, Complex.ofReal_zero, mul_zero, sub_zero, Complex.re_mul_ofReal]

/-- The Haar measure of the product basis. -/
private theorem fs_haar [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {n m : ℕ} (c : Basis (Fin n) ℂ E) (ε : Fin n ⊕ Fin 1 ≃ Fin m) :
    ((fs_B c).reindex ε).complexToReal.addHaar = c.complexToReal.addHaar.prod (volume : Measure ℂ) := by
  let s : Basis (Fin 1) ℂ ℂ := Basis.singleton (Fin 1) ℂ
  have h1 : (fs_B c).complexToReal =
      (c.complexToReal.prod s.complexToReal).reindex (Equiv.sumProdDistrib (Fin n) (Fin 1) (Fin 2)).symm := by
    refine Basis.eq_of_apply_eq fun ⟨i, k⟩ => ?_
    rcases i with i | i
    · refine Prod.ext ?_ ?_ <;> simp [fs_B, s]
    · refine Prod.ext ?_ ?_ <;> simp [fs_B, s]
  have h2 : s.complexToReal = Complex.basisOneI.reindex (Equiv.uniqueProd (Fin 2) (Fin 1)).symm := by
    refine Basis.eq_of_apply_eq fun ⟨i, k⟩ => ?_
    simp [s]
  have h3 : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  rw [Basis.complexToReal_reindex, Basis.addHaar_reindex, h1, Basis.addHaar_reindex, Basis.prod_addHaar, h2,
    Basis.addHaar_reindex, h3]

end Block

/-! ### The degree of the central fibre -/

section Fibre

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SncModel

/-- The product chart: the inverse of `(B ∘ toM, 1/τ)`. -/
private def fs_prodChart (𝒴 : SncModel E M) (B : OpenPartialHomeomorph M E)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) : OpenPartialHomeomorph (E × ℂ) 𝒴.Y where
  toFun z := 𝒴.point (B.symm z.1) z.2
  invFun y := (B (𝒴.toM y), coordInfty (𝒴.base y))
  source := B.target ×ˢ Set.univ
  target := {y | ¬𝒴.Central y ∧ 𝒴.toM y ∈ B.source}
  map_source' z hz := ⟨𝒴.not_central_point _ _, by rw [𝒴.toM_point]; exact B.map_target hz.1⟩
  map_target' y hy := ⟨B.map_source hy.2, trivial⟩
  left_inv' z hz := by
    refine Prod.ext ?_ ?_
    · change B (𝒴.toM (𝒴.point _ _)) = z.1
      rw [𝒴.toM_point, B.right_inv hz.1]
    · exact fs_lam_point 𝒴 _ _
  right_inv' y hy := by
    change 𝒴.point (B.symm (B (𝒴.toM y))) (coordInfty (𝒴.base y)) = y
    rw [B.left_inv hy.2, 𝒴.point_eq y hy.1]
  open_source := B.open_target.prod isOpen_univ
  open_target := 𝒴.isOpen_noncentral.inter (B.open_source.preimage 𝒴.toM_holomorphic.continuous)
  continuousOn_toFun := fun z hz => by
    have h1 : ContinuousAt (fun z : E × ℂ => (B.symm z.1, z.2)) z :=
      (ContinuousAt.comp (g := B.symm) (B.continuousAt_symm hz.1) continuousAt_fst).prodMk continuousAt_snd
    exact (ContinuousAt.comp (f := fun z : E × ℂ => (B.symm z.1, z.2))
      𝒴.point_holomorphic.continuous.continuousAt h1).continuousWithinAt
  continuousOn_invFun := fun y hy =>
    ((ContinuousAt.comp (g := B) (B.continuousAt hy.2) 𝒴.toM_holomorphic.continuous.continuousAt).prodMk
      (fs_lam_continuousAt 𝒴 hy.1)).continuousWithinAt

private theorem fs_prodChart_holo (𝒴 : SncModel E M) {B : OpenPartialHomeomorph M E}
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {z : E × ℂ} (hz : z.1 ∈ B.target) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fs_prodChart 𝒴 B hB) z := by
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun v : E × ℂ => B.symm v.1) z :=
    ContMDiffAt.comp z (g := B.symm) (contMDiffAt_symm_of_mem_maximalAtlas hB hz)
      contDiff_fst.contDiffAt.contMDiffAt
  exact ContMDiffAt.comp z (g := fun q : M × ℂ => 𝒴.point q.1 q.2) (f := fun v : E × ℂ => (B.symm v.1, v.2))
    𝒴.point_holomorphic.contMDiffAt (h1.prodMk contDiff_snd.contDiffAt.contMDiffAt)

private theorem fs_prodChart_symm_holo (𝒴 : SncModel E M) {B : OpenPartialHomeomorph M E}
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) (hy' : 𝒴.toM y ∈ B.source) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fs_prodChart 𝒴 B hB).symm y := by
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun p => B (𝒴.toM p)) y :=
    ContMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hB hy') 𝒴.toM_holomorphic.contMDiffAt
  exact h1.prodMk_space (fs_lam_holo 𝒴 hy)

/-- The real differential of a holomorphic map is complex linear. -/
private theorem fs_rd_I {V W N N' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [TopologicalSpace N] [ChartedSpace V N] [TopologicalSpace N'] [ChartedSpace W N']
    {f : N → N'} {x : N} (hf : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, W) ∞ f x) (v : V) :
    rd V W f x (Complex.I • v) = Complex.I • rd V W f x v :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ (hf.mdifferentiableAt (by simp)) _ _

private theorem fs_real_diff {V W N N' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [TopologicalSpace N] [ChartedSpace V N] [TopologicalSpace N'] [ChartedSpace W N']
    {f : N → N'} {x : N} (hf : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, W) ∞ f x) :
    MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) f x := by
  have h := hf.restrictScalars ℝ
  simp only [modelWithCornersSelf_restrictScalars] at h
  exact h.mdifferentiableAt (by simp)

private theorem fs_rd_comp {V W U N N' N'' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
    [TopologicalSpace N] [ChartedSpace V N] [TopologicalSpace N'] [ChartedSpace W N']
    [TopologicalSpace N''] [ChartedSpace U N''] {g : N' → N''} {f : N → N'} {x : N}
    (hg : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, U) g (f x)) (hf : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) f x) (v : V) :
    rd V U (fun y => g (f y)) x v = rd W U g (f x) (rd V W f x v) := by
  have h := mfderiv_comp x hg hf
  unfold rd
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, U) (g ∘ f) x v = _
  rw [h]; rfl

private theorem fs_rd_flat {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {f : V → W} {f' : V →L[ℝ] W} {x : V} (hf : HasFDerivAt f f' x) (v : V) :
    rd V W f x v = f' v := by
  unfold rd
  rw [mfderiv_eq_fderiv, hf.fderiv]
  rfl

variable [T2Space M] [CompactSpace M]

/-- The form `ω₀` in the chart `B`. -/
private def fs_a (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (B : OpenPartialHomeomorph M E) (w : E) :
    E [⋀^Fin 2]→L[ℝ] ℝ :=
  (ω₀.val (B.symm w) : E [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.symm w : E →L[ℝ] E)

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℂ E] in
private theorem fs_a_apply (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (B : OpenPartialHomeomorph M E) (w u v : E) :
    fs_a ω₀ B w ![u, v] = ω₀.eval₂ (B.symm w) (rd E E B.symm w u) (rd E E B.symm w v) := by
  refine Eq.trans ?_ (SmoothBundleForm.eval₂_apply ω₀ _ _ _).symm
  change (ω₀.val (B.symm w) : E [⋀^Fin 2]→L[ℝ] ℝ) _ = _
  congr 1; funext i; fin_cases i <;> rfl

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℂ E] in
private theorem fs_eval_I {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace N]
    [ChartedSpace V N] [IsManifold 𝓘(ℂ, V) ∞ N] {β : SmoothTwoForm 𝓘(ℝ, V) N}
    (hβ : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold V N)) (x : N) (u v : V) :
    β.eval₂ x (Complex.I • u : V) (Complex.I • v : V) = β.eval₂ x u v := by
  have h := SmoothTwoForm.invariant_iff.mp hβ x u v
  simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℂ E] in
private theorem fs_a_I {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hω : ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) {B : OpenPartialHomeomorph M E}
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {w : E} (hw : w ∈ B.target) (u v : E) :
    fs_a ω₀ B w ![Complex.I • u, Complex.I • v] = fs_a ω₀ B w ![u, v] := by
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas hB hw
  rw [fs_a_apply, fs_a_apply, fs_rd_I h1, fs_rd_I h1]
  exact fs_eval_I hω _ _ _

/-- The derivative of the top power at a point of the product chart. -/
private theorem fs_value (𝒴 : SncModel E M) {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hω : ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    (hΘI : Θ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y))
    (hΘ : ∀ y, ¬𝒴.Central y → ∀ G : SmoothFun (E × ℂ) 𝒴.Y,
      G =ᶠ[𝓝 y] (fun p => fs_beta (coordInfty (𝒴.base p))) →
        ∀ a b : E × ℂ, Θ.eval₂ y a b = (ddc G).eval₂ y a b)
    {B : OpenPartialHomeomorph M E} (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {z : E × ℂ}
    (hz : z.1 ∈ B.target) {n m : ℕ} (c : Basis (Fin n) ℂ E) (ε : Fin n ⊕ Fin 1 ≃ Fin m) :
    HasDerivAt (fun t : ℝ => ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val
        (fs_prodChart 𝒴 B hB z)).wedgePow m
          (fun j => rd (E × ℂ) (E × ℂ) (fs_prodChart 𝒴 B hB) z (fs_R ((fs_B c).reindex ε) j)))
      (m.factorial * ((hermMatrixOfForm c (fs_a ω₀ B z.1)).det.re * fs_rho z.2)) 0 := by
  let e := fs_prodChart 𝒴 B hB
  let y := e z
  have hy : ¬𝒴.Central y := 𝒴.not_central_point _ _
  have he := fs_prodChart_holo 𝒴 hB hz
  have heR := fs_real_diff he
  let L : E × ℂ →L[ℝ] E × ℂ := mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) e z
  let θ : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
    (Θ.val y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap L
  have hθ : ∀ u v : E × ℂ, θ ![u, v] =
      Θ.eval₂ y (rd (E × ℂ) (E × ℂ) e z u) (rd (E × ℂ) (E × ℂ) e z v) := fun u v => by
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_apply Θ _ _ _).symm
    change (Θ.val y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) _ = _
    congr 1; funext i; fin_cases i <;> rfl
  have hθI : ∀ u v : E × ℂ, θ ![Complex.I • u, Complex.I • v] = θ ![u, v] := fun u v => by
    rw [hθ, hθ, fs_rd_I he, fs_rd_I he]
    exact fs_eval_I hΘI _ _ _
  -- the pullback of `ω₀`
  have hbs := contMDiffAt_symm_of_mem_maximalAtlas hB hz
  have htoM : ∀ u : E × ℂ, rd (E × ℂ) E 𝒴.toM y (rd (E × ℂ) (E × ℂ) e z u) = rd E E B.symm z.1 u.1 := by
    intro u
    have h1 := fs_rd_comp (g := 𝒴.toM) (f := e) (x := z)
      (fs_real_diff 𝒴.toM_holomorphic.contMDiffAt) heR u
    have h2 : (fun v => 𝒴.toM (e v)) = fun v : E × ℂ => B.symm v.1 := funext fun v => 𝒴.toM_point _ _
    rw [h2] at h1
    rw [← h1]
    have h3 := fs_rd_comp (V := E × ℂ) (W := E) (U := E) (N := E × ℂ) (g := B.symm)
      (f := fun v : E × ℂ => v.1) (x := z) (fs_real_diff hbs)
      (fs_real_diff contDiff_fst.contDiffAt.contMDiffAt) u
    rw [h3, fs_rd_flat (f' := ContinuousLinearMap.fst ℝ E ℂ) hasFDerivAt_fst]
    rfl
  have hA : ∀ t : ℝ, ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val y :
      (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap L =
        (fs_a ω₀ B z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ) + t • θ := fun t => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv]
    have h1 : ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val y :
        (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap L ![v 0, v 1] =
          (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).eval₂ y
            (rd (E × ℂ) (E × ℂ) e z (v 0)) (rd (E × ℂ) (E × ℂ) e z (v 1)) := by
      refine Eq.trans ?_ (SmoothBundleForm.eval₂_apply _ _ _ _).symm
      change ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val y :
        (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) _ = _
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : (fs_a ω₀ B z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ) ![v 0, v 1] =
        fs_a ω₀ B z.1 ![(v 0).1, (v 1).1] := by
      change fs_a ω₀ B z.1 _ = _
      congr 1; funext i; fin_cases i <;> rfl
    rw [h1]
    refine (ev_add _ _ y _ _).trans ?_
    change _ = (fs_a ω₀ B z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ) ![v 0, v 1] +
      t * θ ![v 0, v 1]
    rw [h2, hθ, fs_a_apply]
    refine congrArg₂ (· + ·) ?_ (ev_smul t Θ y _ _)
    refine (eval₂_mpullback_rd 𝒴.toM_contMDiff_real ω₀ y _ _).trans ?_
    rw [htoM, htoM]
    have h3 : 𝒴.toM y = B.symm z.1 := 𝒴.toM_point _ _
    rw [h3]
  -- the value of `Θ` in the direction of the base
  have hrho : θ ![((0 : E), (1 : ℂ)), ((0 : E), Complex.I)] = fs_rho z.2 := by
    let γ : ℂ → 𝒴.Y := fun l => 𝒴.point (B.symm z.1) l
    have hγ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ γ :=
      𝒴.point_holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
    have hγe : ∀ v : ℂ, rd (E × ℂ) (E × ℂ) e z ((0 : E), v) = rd ℂ (E × ℂ) γ z.2 v := fun v => by
      have h1 : HasFDerivAt (fun l : ℂ => (z.1, l)) (ContinuousLinearMap.inr ℝ E ℂ) z.2 :=
        hasFDerivAt_prodMk_right z.1 z.2
      have h2 := fs_rd_comp (V := ℂ) (W := E × ℂ) (U := E × ℂ) (N := ℂ) (N' := E × ℂ) (g := e)
        (f := fun l : ℂ => (z.1, l)) (x := z.2) heR h1.differentiableAt.mdifferentiableAt v
      rw [fs_rd_flat h1] at h2
      exact h2.symm
    obtain ⟨G, hG⟩ := exists_smoothFun_eventuallyEq (E := E × ℂ) (M := 𝒴.Y)
      (u := fun p => fs_beta (coordInfty (𝒴.base p))) (y := y) (by
        filter_upwards [𝒴.isOpen_noncentral.mem_nhds hy] with p hp
        have h1 := (fs_lam_holo 𝒴 hp).restrictScalars ℝ
        simp only [modelWithCornersSelf_restrictScalars] at h1
        exact fs_beta.contMDiff.contMDiffAt.comp p h1)
    rw [hθ, hγe, hγe, hΘ y hy G hG]
    have h1 := ddc_comp hγ (contMDiff_real hγ) G z.2 (1 : ℂ) Complex.I
    refine h1.symm.trans ?_
    refine ddc_congr ?_ _ _
    have h2 : Tendsto γ (𝓝 z.2) (𝓝 y) := hγ.continuous.tendsto z.2
    filter_upwards [h2.eventually hG] with l hl
    change G (γ l) = _
    rw [hl, fs_lam_point]
  have hfin := fs_wedge_deriv c ε (fs_a_I hω hB hz) hθI
  rw [hrho] at hfin
  refine hfin.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have h9 := congrArg (fun A : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ => A.wedgePow m (fs_R ((fs_B c).reindex ε))) (hA t)
  have h10 := DFunLike.congr_fun (ContinuousAlternatingMap.wedgePow_compContinuousLinearMap
    ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) L m)
      (fun j => fs_R ((fs_B c).reindex ε) j)
  exact h10.trans h9

open scoped Classical in
/-- The density of `χ ω₀^n / n!` in the chart `B`. -/
private def fs_kap (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (B : OpenPartialHomeomorph M E) (χ : M → ℝ) (w : E) : ℝ :=
  if w ∈ B.target then χ (B.symm w) * (hermMatrixOfForm (finBasis ℂ E) (fs_a ω₀ B w)).det.re else 0

omit [T2Space M] in
private theorem fs_integrable_smul {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℂ, V) ∞ N] [CompactSpace N]
    (φ : SmoothForm 𝓘(ℝ, V) N ℝ (2 * finrank ℂ V)) {χ : N → ℝ} (hχ : Continuous χ) :
    IntegrableTopForm (I := 𝓘(ℝ, V)) fun x => χ x • φ.val x :=
  (φ.isSmoothForm.fun_smul_of_continuous hχ).integrableTopForm (isClosed_tsupport _).isCompact
    (fs_R (finBasis ℂ V))

omit [T2Space M] in
private theorem fs_wedge_value (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hω : ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {B : OpenPartialHomeomorph M E} (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {w : E}
    (hw : w ∈ B.target) :
    ((ω₀.wedgePow (finrank ℂ E)).val (B.symm w) : E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
      (fun j => rd E E B.symm w (fs_R (finBasis ℂ E) j)) =
        (finrank ℂ E).factorial * (hermMatrixOfForm (finBasis ℂ E) (fs_a ω₀ B w)).det.re := by
  rw [← fs_wedge_det (finBasis ℂ E) (fs_a_I hω hB hw)]
  have h2 := DFunLike.congr_fun (ContinuousAlternatingMap.wedgePow_compContinuousLinearMap
    (ω₀.val (B.symm w) : E [⋀^Fin 2]→L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.symm w : E →L[ℝ] E) (finrank ℂ E)) (fun j => fs_R (finBasis ℂ E) j)
  refine Eq.trans ?_ h2
  exact DFunLike.congr_fun (SmoothForm.wedgePow_apply ω₀ (finrank ℂ E) (B.symm w)) _

omit [T2Space M] in
/-- The integral over `M` in a chart. -/
private theorem fs_int_M [MeasurableSpace E] [BorelSpace E] (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hω : ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {B : OpenPartialHomeomorph M E} (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {χ : M → ℝ}
    (hχ : Continuous χ) (hs : tsupport χ ⊆ B.source) :
    integralTopForm (complexManifoldOrientation E M)
      (fun x => χ x • (ω₀.wedgePow (finrank ℂ E)).val x) =
        (finrank ℂ E).factorial * ∫ w, fs_kap ω₀ B χ w ∂(finBasis ℂ E).complexToReal.addHaar := by
  classical
  have hs' : tsupport (α := E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
      (fun x => χ x • (ω₀.wedgePow (finrank ℂ E)).val x) ⊆ B.symm.target := by
    have h1 : tsupport (α := E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
        (fun x => χ x • (ω₀.wedgePow (finrank ℂ E)).val x) ⊆ tsupport χ := by
      refine closure_minimal (fun x hx => subset_tsupport _ fun h => hx ?_) (isClosed_tsupport χ)
      change χ x • (ω₀.wedgePow (finrank ℂ E)).val x = 0
      rw [h, zero_smul]
    exact h1.trans hs
  have h1 := fs_integral_param B.symm (contMDiffOn_symm_of_mem_maximalAtlas hB)
    (contMDiffOn_of_mem_maximalAtlas hB) (fs_integrable_smul (ω₀.wedgePow (finrank ℂ E)) hχ) hs' (finBasis ℂ E)
  refine h1.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ B.target
  · refine (if_pos hw).trans ?_
    have h2 : fs_kap ω₀ B χ w = χ (B.symm w) *
        (hermMatrixOfForm (finBasis ℂ E) (fs_a ω₀ B w)).det.re := if_pos hw
    simp only [h2]
    refine (congrArg (χ (B.symm w) * ·) (fs_wedge_value ω₀ hω hB hw)).trans ?_
    ring
  · refine (if_neg hw).trans ?_
    have h2 : fs_kap ω₀ B χ w = 0 := if_neg hw
    simp only [h2, mul_zero]

/-- The integral over the total space in a product chart. -/
private theorem fs_int_Y [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (𝒴 : SncModel E M) {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hω : ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    (hΘI : Θ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y))
    (hO : ∀ y ∈ fs_O 𝒴, Θ.val y = 0)
    (hΘ : ∀ y, ¬𝒴.Central y → ∀ G : SmoothFun (E × ℂ) 𝒴.Y,
      G =ᶠ[𝓝 y] (fun p => fs_beta (coordInfty (𝒴.base p))) →
        ∀ a b : E × ℂ, Θ.eval₂ y a b = (ddc G).eval₂ y a b)
    {φ : SmoothForm 𝓘(ℝ, E × ℂ) 𝒴.Y ℝ (2 * finrank ℂ (E × ℂ))}
    (hφ : ∀ y (v : Fin (2 * finrank ℂ (E × ℂ)) → E × ℂ), HasDerivAt (fun t : ℝ =>
      ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val y).wedgePow
        (finrank ℂ (E × ℂ)) v) (φ.val y v) 0)
    {B : OpenPartialHomeomorph M E} (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {χ : M → ℝ}
    (hχ : Continuous χ) (hs : tsupport χ ⊆ B.source) :
    integralTopForm (complexManifoldOrientation (E × ℂ) 𝒴.Y) (fun y => χ (𝒴.toM y) • φ.val y) =
      (finrank ℂ (E × ℂ)).factorial * ∫ w, fs_kap ω₀ B χ w ∂(finBasis ℂ E).complexToReal.addHaar := by
  classical
  have hfr : finrank ℂ (E × ℂ) = finrank ℂ E + 1 := by rw [finrank_prod, finrank_self]
  let ε : Fin (finrank ℂ E) ⊕ Fin 1 ≃ Fin (finrank ℂ (E × ℂ)) := finSumFinEquiv.trans (finCongr hfr.symm)
  have hC0 : ∀ y ∈ fs_O 𝒴, φ.val y = 0 := fun y hy => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 := hφ y v
    have h2 : ∀ t : ℝ, (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val y =
        (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀).val y := fun t => by
      change (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀).val y + t • Θ.val y = _
      rw [hO y hy, smul_zero, add_zero]
    have h3 : (fun t : ℝ => ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + t • Θ).val y).wedgePow
        (finrank ℂ (E × ℂ)) v) = fun _ => ((SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀).val y).wedgePow
          (finrank ℂ (E × ℂ)) v := funext fun t => by rw [h2]
    rw [h3] at h1
    exact h1.unique (hasDerivAt_const _ _)
  let e := fs_prodChart 𝒴 B hB
  have hs' : tsupport (α := (E × ℂ) [⋀^Fin (2 * finrank ℂ (E × ℂ))]→L[ℝ] ℝ)
      (fun y => χ (𝒴.toM y) • φ.val y) ⊆ e.target := by
    have h1 : tsupport (α := (E × ℂ) [⋀^Fin (2 * finrank ℂ (E × ℂ))]→L[ℝ] ℝ)
        (fun y => χ (𝒴.toM y) • φ.val y) ⊆ (fs_O 𝒴)ᶜ ∩ 𝒴.toM ⁻¹' tsupport χ := by
      refine closure_minimal (fun y hy => ⟨fun h => hy ?_, subset_tsupport _ fun h => hy ?_⟩)
        ((fs_isOpen_O 𝒴).isClosed_compl.inter
          ((isClosed_tsupport _).preimage 𝒴.toM_holomorphic.continuous))
      · change χ (𝒴.toM y) • φ.val y = 0
        rw [hC0 y h, smul_zero]
      · change χ (𝒴.toM y) • φ.val y = 0
        rw [h, zero_smul]
    exact fun y hy => ⟨fun h => (h1 hy).1 (fs_central_O 𝒴 h), hs (h1 hy).2⟩
  have h1 := fs_integral_param e (fun z hz => (fs_prodChart_holo 𝒴 hB hz.1).contMDiffWithinAt)
    (fun y hy => (fs_prodChart_symm_holo 𝒴 hB hy.1 hy.2).contMDiffWithinAt)
      (fs_integrable_smul φ (hχ.comp 𝒴.toM_holomorphic.continuous)) hs' ((fs_B (finBasis ℂ E)).reindex ε)
  refine h1.trans ?_
  rw [fs_haar]
  have h2 : ∀ z : E × ℂ, (if z ∈ e.source then
      ((χ (𝒴.toM (e z)) • φ.val (e z) : (E × ℂ) [⋀^Fin (2 * finrank ℂ (E × ℂ))]→L[ℝ] ℝ))
        (fun j => rd (E × ℂ) (E × ℂ) e z (fs_R ((fs_B (finBasis ℂ E)).reindex ε) j)) else 0) =
          (finrank ℂ (E × ℂ)).factorial * (fs_kap ω₀ B χ z.1 * fs_rho z.2) := fun z => by
    by_cases hz : z.1 ∈ B.target
    · have hz' : z ∈ e.source := ⟨hz, trivial⟩
      rw [if_pos hz']
      have h3 : fs_kap ω₀ B χ z.1 = χ (B.symm z.1) *
          (hermMatrixOfForm (finBasis ℂ E) (fs_a ω₀ B z.1)).det.re := if_pos hz
      have h4 := (hφ (e z) (fun j => rd (E × ℂ) (E × ℂ) e z
        (fs_R ((fs_B (finBasis ℂ E)).reindex ε) j))).unique (fs_value 𝒴 hω hΘI hΘ hB hz (finBasis ℂ E) ε)
      have h5 : 𝒴.toM (e z) = B.symm z.1 := 𝒴.toM_point _ _
      refine (congrArg (χ (𝒴.toM (e z)) * ·) h4).trans ?_
      rw [h3, h5]; ring
    · have hz' : z ∉ e.source := fun h => hz h.1
      rw [if_neg hz']
      have h3 : fs_kap ω₀ B χ z.1 = 0 := if_neg hz
      rw [h3]; ring
  refine (integral_congr_ae (Eventually.of_forall h2)).trans ?_
  refine (integral_const_mul _ _).trans (congrArg _ ?_)
  refine (integral_prod_mul (fs_kap ω₀ B χ) fs_rho).trans ?_
  rw [fs_integral_rho, mul_one]

/-- The degree of the central fibre with respect to the pullback of `ω₀`, by Fubini in product charts. -/
private theorem fs_degree_pull (𝒴 : SncModel E M) {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hω : ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    (hΘI : Θ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y))
    (hO : ∀ y ∈ fs_O 𝒴, Θ.val y = 0)
    (hΘ : ∀ y, ¬𝒴.Central y → ∀ G : SmoothFun (E × ℂ) 𝒴.Y,
      G =ᶠ[𝓝 y] (fun p => fs_beta (coordInfty (𝒴.base p))) →
        ∀ a b : E × ℂ, Θ.eval₂ y a b = (ddc G).eval₂ y a b) :
    intMixed (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀) Θ = intPow ω₀ fun _ => 1 := by
  classical
  have hF : 0 < finrank ℂ (E × ℂ) := by rw [finrank_prod, finrank_self]; omega
  have hfr : finrank ℂ (E × ℂ) = finrank ℂ E + 1 := by rw [finrank_prod, finrank_self]
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨C, hC1, hC2⟩ := exists_intMixed_coeff hF
    (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀) 0 Θ
  have h0 : intMixed (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀) Θ =
      (finrank ℂ (E × ℂ) : ℝ)⁻¹ *
        integralTopForm (complexManifoldOrientation (E × ℂ) 𝒴.Y) (C 0).val := by
    have h1 := hC1 0
    rw [zero_smul, add_zero] at h1
    rw [h1, Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul]
    · intro j _ hj; rw [zero_pow hj, zero_mul]
    · intro hn; simp at hn
  -- a finite partition of unity
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M)).elim_nhds_subcover (fun x => (chartAt E x).source)
    fun x _ => (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun a : t => (chartAt E a.1).source) (fun a => (chartAt E a.1).open_source) fun x hx => by
      obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact Set.mem_iUnion.2 ⟨⟨a, hat⟩, hxa⟩
  have hsum : ∀ x, ∑ a : t, χ a x = 1 := fun x => by
    have h1 := χ.sum_eq_one (Set.mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at h1
  have hχc : ∀ a, Continuous (χ a) := fun a => (χ a).contMDiff.continuous
  have hB : ∀ a : t, chartAt E a.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := fun a =>
    IsManifold.chart_mem_maximalAtlas a.1
  let κ : t → ℝ := fun a => ∫ w, fs_kap ω₀ (chartAt E a.1) (χ a) w ∂(finBasis ℂ E).complexToReal.addHaar
  have hM : ∀ a, integralTopForm (complexManifoldOrientation E M)
      (fun x => χ a x • (ω₀.wedgePow (finrank ℂ E)).val x) = (finrank ℂ E).factorial * κ a := fun a =>
    fs_int_M ω₀ hω (hB a) (hχc a) (hχ a)
  have hY : ∀ a, integralTopForm (complexManifoldOrientation (E × ℂ) 𝒴.Y)
      (fun y => χ a (𝒴.toM y) • (C 0).val y) = (finrank ℂ (E × ℂ)).factorial * κ a := fun a =>
    fs_int_Y 𝒴 hω hΘI hO hΘ (φ := C 0) (fun y v => hC2 y v) (hB a) (hχc a) (hχ a)
  have h1 : integralTopForm (complexManifoldOrientation (E × ℂ) 𝒴.Y) (C 0).val =
      ∑ a : t, (finrank ℂ (E × ℂ)).factorial * κ a := by
    have hi : ∀ a, IntegrableTopForm (I := 𝓘(ℝ, E × ℂ)) fun y => χ a (𝒴.toM y) • (C 0).val y := fun a =>
      fs_integrable_smul (C 0) ((hχc a).comp 𝒴.toM_holomorphic.continuous)
    rw [← Finset.sum_congr rfl fun a _ => hY a, ← integralTopForm_sum _
      (fun a : t => fun y => χ a (𝒴.toM y) • (C 0).val y) _ fun a _ => hi a]
    congr 1
    funext y
    rw [Finset.sum_apply, ← Finset.sum_smul, hsum, one_smul]
  have h2 : (intPow ω₀ fun _ => 1) = ∑ a : t, (finrank ℂ E).factorial * κ a := by
    rw [intPow_one_val, ← Finset.sum_congr rfl fun a _ => hM a, ← integralTopForm_sum _
      (fun a : t => fun x => χ a x • (ω₀.wedgePow (finrank ℂ E)).val x) _ fun a _ =>
        fs_integrable_smul (ω₀.wedgePow (finrank ℂ E)) (hχc a)]
    congr 1
    funext x
    rw [Finset.sum_apply, ← Finset.sum_smul, hsum, one_smul]
  rw [h0, h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 : ((finrank ℂ (E × ℂ)).factorial : ℝ) = finrank ℂ (E × ℂ) * (finrank ℂ E).factorial := by
    rw [hfr, Nat.factorial_succ]; push_cast; ring
  have h4 : (finrank ℂ (E × ℂ) : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  rw [h3, mul_assoc, inv_mul_cancel_left₀ h4]

/-- The degree of the central fibre is the volume of the general fibre. -/
private theorem fs_fibre_degree (𝒴 : SncModel E M) {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω : ω₀.IsKahlerForm E)
    {Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} (hΩ : Ω.IsClosed) {pot : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hpot : 𝒴.IsPotential ω₀ Ω pot d) :
    intMixed Ω (𝒴.divForm fun i => (𝒴.mult i : ℝ)) = intPow ω₀ fun _ => 1 := by
  obtain ⟨Θ, hΘ, hO, hΘ'⟩ := fs_exists_theta 𝒴
  obtain ⟨g, hg, hgΘ⟩ := exists_isDdc hΘ
  rw [fs_intMixed_congr hΩ (fs_divForm 𝒴 _) hΘ, fs_intMixed_pull 𝒴 hω.isClosed hpot hΘ hO]
  exact fs_degree_pull 𝒴 hω.invariant (IsDdc.closed_invariant hg hgΘ).2 hO hΘ'

end Fibre

/-! ### The two theorems -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- The slope of the ordinary Mabuchi energy in terms of the Monge–Ampère measure of the model function:
the canonical class of the total space is the pullback of `K_M` plus the relative canonical divisor plus
the pullback of `K_{ℙ¹}`. -/
theorem Test.mabuchiNA_eq (𝒳 : Test D) {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒳.Y}
    (hθ : 𝒳.IsDivisorForm θ fun i => 1 - (𝒳.mult i : ℝ)) :
    let f : D.NAKahler := ⟨𝒳.toSncModel, 𝒳.Ω, 𝒳.kahler, 𝒳.pot, 𝒳.div, 𝒳.isPotential, 0⟩
    𝒳.mabuchiNA θ = 4 * Real.pi * D.vol / (finrank ℂ E).factorial *
      (f.integralMA (fun v => v.logDisc) + D.scalAverage / (4 * Real.pi) * f.energy + f.twist) := by
  obtain ⟨m, h1, h2⟩ := fs_ricci_class 𝒳.toSncModel 𝒳.kahler D.kahler
  exact fs_mabuchiNA_eq_of 𝒳 hθ (fun i => (m i : ℝ)) h1 h2
    (fs_fibre_degree 𝒳.toSncModel D.kahler 𝒳.kahler.isClosed 𝒳.isPotential)

/-- The integral of a nonnegative function against the Monge–Ampère measure of a Kähler potential is
nonnegative. -/
theorem KahlerTorus.NAKahler.integralMA_nonneg (f : D.NAKahler) {h : DivPoint E M → ℝ}
    (hh : ∀ i, 0 ≤ h (f.Z.vertex i)) : 0 ≤ f.integralMA h := by
  refine mul_nonneg (inv_nonneg.2 vol_pos'.le) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (hh i))
  refine fs_intMixed_nonneg f.Z f.kahler (d := Pi.single i 1) ?_
  have h1 : (fun j => ((Pi.single i 1 : f.Z.ι → ℕ) j : ℝ)) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [h1]
  exact fs_divForm f.Z _

end WeightedYTD
