/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
module

public import WeightedYTD.Defs.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Functions with `dd^c φ = 0`, and the maximum principle on a strip
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace GeoStrip

/-! ### Functions with `dd^c φ = 0`, copied from `Proofs.Corollary` -/

/-- A smooth function in the preferred chart at `x₀`. -/
private abbrev inChart (u : SmoothFun E M) (x₀ : M) : E → ℝ := u ∘ (extChartAt 𝓘(ℝ, E) x₀).symm

omit [FiniteDimensional ℂ E] in
private theorem contDiffOn_inChart (u : SmoothFun E M) (x₀ : M) :
    ContDiffOn ℝ ∞ (inChart u x₀) (extChartAt 𝓘(ℝ, E) x₀).target :=
  contMDiffOn_iff_contDiffOn.mp (u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

omit [FiniteDimensional ℂ E] in
private theorem contDiffAt_inChart (u : SmoothFun E M) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) : ContDiffAt ℝ ∞ (inChart u x₀) z :=
  (contDiffOn_inChart u x₀ z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)

omit [FiniteDimensional ℂ E] in
/-- The form `realHalfDC u` in a chart, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential`. -/
private theorem realHalfDC_inChartAt (φ : SmoothFun E M) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    RoughForm.inChartAt (realHalfDC E φ).val x₀ z ![v] =
      -(2⁻¹ : ℝ) * fderiv ℝ (inChart φ x₀) z (Complex.I • v) := by
  rw [RoughForm.inChartAt_apply]
  have hv : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (Set.range 𝓘(ℝ, E)) z ((![v] : Fin 1 → E) i)) =
      ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (Set.range 𝓘(ℝ, E)) z v] := by
    ext i; fin_cases i; rfl
  rw [hv, realHalfDC_apply]
  congr 1
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_mfderivWithin_extChartAt_symm hz]
  have hsymm_open : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt hsymm_open
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z) :=
    φ.contMDiff.mdifferentiable (by simp) _
  have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (Set.range 𝓘(ℝ, E)) z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z := by
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [hmf]
  have hcomp := mfderiv_comp z hφ_mdiff hsymm_mdiff
  have hcomp_v := congrArg
    (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, ℝ)
        (φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) ↦ L (Complex.I • v)) hcomp
  rw [mfderiv_eq_fderiv] at hcomp_v
  exact hcomp_v.symm

omit [FiniteDimensional ℂ E] in
/-- The form `realIDelDelBar u` in a chart, copied from
`PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential`. -/
private theorem realIDelDelBar_inChartAt (φ : SmoothFun E M) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v w : E) :
    RoughForm.inChartAt (realIDelDelBar E φ).val x₀ z ![v, w] =
      2⁻¹ * (fderiv ℝ (fderiv ℝ (inChart φ x₀)) z w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v (Complex.I • w)) := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by rwa [hopen.interior_eq]
  have hΘ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt (realHalfDC E φ).val x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa only [hopen.interior_eq] using
      (realHalfDC E φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hΘ_diff : DifferentiableAt ℝ (RoughForm.inChartAt (realHalfDC E φ).val x₀) z :=
    ((hΘ_sm z hz).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  rw [coe_realIDelDelBar,
    ((realHalfDC E φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hz_int,
    extDeriv_apply_pair_of_differentiableAt hΘ_diff v w]
  have hd : DifferentiableAt ℝ (fderiv ℝ (inChart φ x₀)) z :=
    ((contDiffAt_inChart φ x₀ hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hder (u a : E) :
      fderiv ℝ (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).val x₀ y (fun _ ↦ u)) z a =
        -(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (inChart φ x₀)) z a (Complex.I • u) := by
    have heval : (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).val x₀ y (fun _ ↦ u)) =ᶠ[𝓝 z]
        fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (inChart φ x₀) y (Complex.I • u) := by
      filter_upwards [hopen.mem_nhds hz] with y hy
      have hfun : (fun _ : Fin 1 ↦ u) = ![u] := by ext i; fin_cases i; rfl
      rw [hfun, realHalfDC_inChartAt φ x₀ hy u]
    have hd1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • u) z)).const_mul
      (-(2⁻¹ : ℝ))
    rw [heval.fderiv_eq, hd1.fderiv]
    simp
  rw [hder w v, hder v w]
  ring

omit [FiniteDimensional ℂ E] in
private theorem hessian_of_ddc_eq_zero {φ : SmoothFun E M} (h : ddc φ = 0) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v v +
      fderiv ℝ (fderiv ℝ (inChart φ x₀)) z (Complex.I • v) (Complex.I • v) = 0 := by
  have h0 : realIDelDelBar E φ = 0 :=
    (smul_eq_zero.mp h).resolve_left (inv_ne_zero Real.pi_ne_zero)
  have h1 := realIDelDelBar_inChartAt φ x₀ hz v (Complex.I • v)
  have h2 : RoughForm.inChartAt (realIDelDelBar E φ).val x₀ z = 0 := by
    rw [h0]
    exact congrFun (RoughForm.inChartAt_zero (I := 𝓘(ℝ, E)) (F := ℝ) (k := 2) x₀) z
  rw [h2, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h1
  have h3 : (0 : ℝ) = 2⁻¹ * (fderiv ℝ (fderiv ℝ (inChart φ x₀)) z (Complex.I • v) (Complex.I • v) -
    -fderiv ℝ (fderiv ℝ (inChart φ x₀)) z v v) := h1
  linarith

omit [FiniteDimensional ℂ E] in
/-- If `dd^c φ = 0`, then `φ` is harmonic on every complex line of a chart. -/
private theorem harmonic_line {φ : SmoothFun E M} (h : ddc φ = 0) (x₀ : M) {z v : E} {t : ℂ}
    (ht : z + t • v ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    InnerProductSpace.HarmonicAt (fun s : ℂ => inChart φ x₀ (z + s • v)) t := by
  let A : ℂ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  have hA : ∀ s : ℂ, HasFDerivAt (fun s : ℂ => z + s • v) A s := fun s =>
    ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const v).const_add z
  have hAv : ∀ s : ℂ, A s = s • v := fun s => rfl
  have hopen : IsOpen {s : ℂ | z + s • v ∈ (extChartAt 𝓘(ℝ, E) x₀).target} :=
    (isOpen_extChartAt_target x₀).preimage (by fun_prop)
  have hsm : ∀ s : ℂ, z + s • v ∈ (extChartAt 𝓘(ℝ, E) x₀).target →
      ContDiffAt ℝ 2 (fun s : ℂ => inChart φ x₀ (z + s • v)) s := fun s hs =>
    ContDiffAt.comp s (g := inChart φ x₀) (f := fun s : ℂ => z + s • v)
      ((contDiffAt_inChart φ x₀ hs).of_le (by simp)) (by fun_prop)
  refine ⟨hsm t ht, ?_⟩
  filter_upwards [hopen.mem_nhds ht] with s hs
  have hd1 : fderiv ℝ (fun s : ℂ => inChart φ x₀ (z + s • v)) =ᶠ[𝓝 s]
      fun s => (fderiv ℝ (inChart φ x₀) (z + s • v)).comp A := by
    filter_upwards [hopen.mem_nhds hs] with y hy
    exact (((contDiffAt_inChart φ x₀ hy).differentiableAt (by simp)).hasFDerivAt.comp y
      (hA y)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ (inChart φ x₀)) (z + s • v) :=
    ((contDiffAt_inChart φ x₀ hs).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd2 : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ (fun s : ℂ => inChart φ x₀ (z + s • v))) s a b =
      fderiv ℝ (fderiv ℝ (inChart φ x₀)) (z + s • v) (a • v) (b • v) := fun a b => by
    have h1 : HasFDerivAt (fun s : ℂ => fderiv ℝ (inChart φ x₀) (z + s • v))
        ((fderiv ℝ (fderiv ℝ (inChart φ x₀)) (z + s • v)).comp A) s :=
      hd.hasFDerivAt.comp s (hA s)
    rw [hd1.fderiv_eq, (h1.clm_comp (hasFDerivAt_const A s)).fderiv]
    simp [hAv]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, hd2]
  simpa using hessian_of_ddc_eq_zero h x₀ hs v

/-- A smooth function with `dd^c φ = 0` on a compact connected manifold is constant. -/
theorem eq_const_of_ddc_eq_zero [CompactSpace M] [ConnectedSpace M] {φ : SmoothFun E M}
    (h : ddc φ = 0) : ∃ c : ℝ, ∀ x, φ x = c := by
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set M)) Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  have hmax : ∀ y, φ y ≤ φ m := fun y => hm (Set.mem_univ y)
  refine ⟨φ m, fun x => ?_⟩
  have hclosed : IsClosed {x | φ x = φ m} := isClosed_eq φ.contMDiff.continuous continuous_const
  have hopen : IsOpen {x | φ x = φ m} := by
    refine isOpen_iff_mem_nhds.mpr fun y (hy : φ y = φ m) => ?_
    let z := extChartAt 𝓘(ℝ, E) y y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) y) z
      (mem_extChartAt_target y)
    have hcenter : inChart φ y z = φ m := by
      change φ ((extChartAt 𝓘(ℝ, E) y).symm z) = φ m
      rw [extChartAt_to_inv, hy]
    have hz : ∀ w ∈ Metric.ball z ε, inChart φ y w = φ m := fun w hw => by
      have hv : ‖w - z‖ < ε := by rwa [← dist_eq_norm]
      obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ R * ‖w - z‖ < ε := by
        have hc : ContinuousAt (fun R : ℝ => R * ‖w - z‖) 1 := by fun_prop
        have h1 : ∀ᶠ R in 𝓝 (1 : ℝ), R * ‖w - z‖ < ε :=
          hc.eventually_lt continuousAt_const (by simpa using hv)
        obtain ⟨R, hR⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
        exact ⟨R, hR.2, hR.1⟩
      have hmem : ∀ s ∈ Metric.ball (0 : ℂ) R, z + s • (w - z) ∈ (extChartAt 𝓘(ℝ, E) y).target :=
        fun s hs => hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have h1 : ‖s‖ < R := by simpa using hs
          exact (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)).trans_lt hR)
      obtain ⟨F, hF, hFre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
        (f := fun s : ℂ => inChart φ y (z + s • (w - z))) (z := 0) (R := R)
        fun s hs => harmonic_line h y (hmem s hs)
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
      have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR1
      have hF0 : (F 0).re = φ m := by
        have h2 : (F 0).re = inChart φ y (z + (0 : ℂ) • (w - z)) := hFre h0
        rw [h2, zero_smul, add_zero, hcenter]
      have hexp := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (f := fun s => Complex.exp (F s))
        (convex_ball (0 : ℂ) R).isPreconnected Metric.isOpen_ball hF.differentiableOn.cexp h0
        fun s hs => by
          change ‖Complex.exp (F s)‖ ≤ ‖Complex.exp (F 0)‖
          have h2 : (F s).re = inChart φ y (z + s • (w - z)) := hFre hs
          rw [Complex.norm_exp, Complex.norm_exp, hF0, h2]
          exact Real.exp_le_exp.mpr (hmax _)
      have h2 : ‖Complex.exp (F 1)‖ = ‖Complex.exp (F 0)‖ := hexp h1
      have h3 : (F 1).re = inChart φ y (z + (1 : ℂ) • (w - z)) := hFre h1
      rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, hF0, h3, one_smul,
        add_sub_cancel] at h2
      exact h2
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, E) y) y := continuousAt_extChartAt y
    filter_upwards [hc.preimage_mem_nhds (Metric.ball_mem_nhds z hε),
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) y] with x hx hxs
    have h1 := hz _ hx
    change φ ((extChartAt 𝓘(ℝ, E) y).symm (extChartAt 𝓘(ℝ, E) y x)) = φ m at h1
    rwa [(extChartAt 𝓘(ℝ, E) y).left_inv hxs] at h1
  have huniv : {x | φ x = φ m} = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨m, rfl⟩
  exact (Set.eq_univ_iff_forall.mp huniv) x

/-! ### The form `i ∂∂bar h` on the complex line -/

/-- On `ℂ` the form `i ∂∂bar h` is one half of the Laplacian. -/
theorem realIDelDelBar_line (h : SmoothFun ℂ ℂ) (z : ℂ) :
    (realIDelDelBar ℂ h).eval₂ z (1 : ℂ) Complex.I =
      2⁻¹ * (fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I) := by
  have hz : extChartAt 𝓘(ℝ, ℂ) z z = z := by simp
  have h1 := realIDelDelBar_inChartAt h z (mem_extChartAt_target (I := 𝓘(ℝ, ℂ)) z) 1 Complex.I
  have h2 : inChart h z = h := by
    funext w
    simp [inChart]
  have h3 := RoughForm.inChartAt_extChartAt_self (I := 𝓘(ℝ, ℂ)) (F := ℝ) (realIDelDelBar ℂ h).val z
  rw [h2, h3, hz] at h1
  refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans (h1.trans ?_)
  rw [smul_eq_mul, smul_eq_mul, mul_one, Complex.I_mul_I, map_neg]
  ring

/-! ### The maximum principle -/

/-- The second derivative at a local maximum is not positive. -/
private theorem deriv_deriv_nonpos {p : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt p t) (h : IsLocalMax p t) :
    deriv (deriv p) t ≤ 0 := by
  by_contra hpos
  have h1 := isLocalMin_of_deriv_deriv_pos (not_le.1 hpos) h.deriv_eq_zero hc
  have h2 : p =ᶠ[𝓝 t] fun _ => p t := by
    filter_upwards [h, h1] with s hs hs'
    exact le_antisymm hs hs'
  have h3 : deriv (deriv p) t = 0 := by
    rw [h2.deriv.deriv_eq]
    simp
  exact hpos h3.le

/-- The second derivative along a line of a smooth function plus a quadratic polynomial. -/
private theorem deriv_deriv_line {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (z v : ℂ) (α β γ : ℝ) :
    deriv (deriv fun s : ℝ => h (z + s • v) + (α + β * s + γ * s ^ 2)) 0 =
      fderiv ℝ (fderiv ℝ h) z v v + 2 * γ := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => h (z + s • v) + (α + β * s + γ * s ^ 2))
      (fderiv ℝ h (z + s • v) v + (β + 2 * γ * s)) s := fun s => by
    have h2 := ((hh.differentiable (by simp)) (z + s • v)).hasFDerivAt.comp_hasDerivAt s (hl s)
    have h3 : HasDerivAt (fun s : ℝ => α + β * s + γ * s ^ 2) (β + 2 * γ * s) s := by
      have h4 := (((hasDerivAt_id s).const_mul β).const_add α).add
        (((hasDerivAt_id s).pow 2).const_mul γ)
      refine h4.congr_deriv ?_
      simp only [id]
      push_cast
      ring
    exact h2.add h3
  have hd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  rw [show (deriv fun s : ℝ => h (z + s • v) + (α + β * s + γ * s ^ 2)) =
    fun s => fderiv ℝ h (z + s • v) v + (β + 2 * γ * s) from funext fun s => (h1 s).deriv]
  have h5 := ((hd (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have h6 : HasDerivAt (fun s : ℝ => β + 2 * γ * s) (2 * γ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * γ)).const_add β
  have h7 := (h5.fun_add h6).deriv
  simpa using h7

/-- The maximum principle on the strip `0 ≤ Re z ≤ 1` for bounded functions with nonnegative
Laplacian. -/
theorem le_zero_of_strip {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) {K : ℝ}
    (hK : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → h z ≤ K) (h0 : ∀ z : ℂ, z.re = 0 → h z ≤ 0)
    (h1 : ∀ z : ℂ, z.re = 1 → h z ≤ 0)
    (hl : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : h z ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  let ε : ℝ := h z / (2 * (1 + z.im ^ 2))
  have hden : 0 < 2 * (1 + z.im ^ 2) := by positivity
  have hε : 0 < ε := div_pos hpos hden
  have hεz : ε * (2 * (1 + z.im ^ 2)) = h z := div_mul_cancel₀ _ hden.ne'
  let k : ℂ → ℝ := fun w => h w + (ε * (w.re ^ 2 - 1) - ε / 2 * w.im ^ 2)
  have hkc : Continuous k := by
    have h2 := hh.continuous
    fun_prop
  have hkz : 0 < k z := by
    change 0 < h z + (ε * (z.re ^ 2 - 1) - ε / 2 * z.im ^ 2)
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, mul_nonneg hε.le (sq_nonneg z.re),
      mul_nonneg hε.le (sq_nonneg z.im)]
  have hkle : ∀ w : ℂ, w.re ∈ Set.Icc (0 : ℝ) 1 → k w ≤ h w - ε / 2 * w.im ^ 2 := fun w hw => by
    change h w + (ε * (w.re ^ 2 - 1) - ε / 2 * w.im ^ 2) ≤ _
    have h2 : w.re ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    nlinarith
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ K < ε / 2 * R ^ 2 := by
    refine ⟨1 + 2 * |K| / ε, by positivity, ?_⟩
    have h2 : 0 ≤ 2 * |K| / ε := by positivity
    have h3 : ε / 2 * (2 * |K| / ε) = |K| := by field_simp
    nlinarith [le_abs_self K, mul_nonneg (half_pos hε).le (sq_nonneg (2 * |K| / ε)), half_pos hε]
  have hout : ∀ w : ℂ, w.re ∈ Set.Icc (0 : ℝ) 1 → R ^ 2 ≤ w.im ^ 2 → k w < 0 := fun w hw hwR => by
    have h2 := hkle w hw
    have h3 := hK w hw
    nlinarith [mul_le_mul_of_nonneg_left hwR (half_pos hε).le]
  let S : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-R) R
  have hzS : z ∈ S := by
    refine ⟨hz, abs_le.1 (not_lt.1 fun hlt => ?_)⟩
    refine absurd (hout z hz ?_) (not_lt.2 hkz.le)
    rw [← sq_abs z.im]
    exact pow_le_pow_left₀ hR0.le hlt.le 2
  obtain ⟨m, hmS, hm⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact S).exists_isMaxOn
    ⟨z, hzS⟩ hkc.continuousOn
  have hkm : 0 < k m := hkz.trans_le (hm hzS)
  have hmre : m.re ∈ Set.Icc (0 : ℝ) 1 := hmS.1
  have hle := hkle m hmre
  have hhm : 0 < h m := by nlinarith [mul_nonneg (half_pos hε).le (sq_nonneg m.im)]
  have hm0 : 0 < m.re := lt_of_le_of_ne hmre.1 fun he => absurd (h0 m he.symm) (not_le.2 hhm)
  have hm1 : m.re < 1 := lt_of_le_of_ne hmre.2 fun he => absurd (h1 m he) (not_le.2 hhm)
  have hmR : |m.im| < R := by
    by_contra hge
    refine absurd (hout m hmre ?_) (not_lt.2 hkm.le)
    rw [← sq_abs m.im]
    exact pow_le_pow_left₀ hR0.le (not_lt.1 hge) 2
  have hloc : IsLocalMax k m := by
    refine hm.isLocalMax ?_
    have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-R) R) := isOpen_Ioo.reProdIm isOpen_Ioo
    exact mem_of_superset (hopen.mem_nhds ⟨⟨hm0, hm1⟩, abs_lt.1 hmR⟩) fun w hw =>
      ⟨Set.Ioo_subset_Icc_self hw.1, Set.Ioo_subset_Icc_self hw.2⟩
  have hline : ∀ v : ℂ, IsLocalMax (fun s : ℝ => k (m + s • v)) 0 := fun v => by
    have hc : ContinuousAt (fun s : ℝ => m + s • v) 0 := by fun_prop
    have hc' : Tendsto (fun s : ℝ => m + s • v) (𝓝 0) (𝓝 m) := by
      simpa [ContinuousAt] using hc
    have h2 := hc'.eventually hloc
    filter_upwards [h2] with s hs
    simpa using hs
  have hcont : ∀ v : ℂ, ContinuousAt (fun s : ℝ => k (m + s • v)) 0 := fun v => by
    have h2 : Continuous fun s : ℝ => k (m + s • v) := hkc.comp (by fun_prop)
    exact h2.continuousAt
  have hx := deriv_deriv_nonpos (hcont 1) (hline 1)
  have hy := deriv_deriv_nonpos (hcont Complex.I) (hline Complex.I)
  have hx' : (fun s : ℝ => k (m + s • (1 : ℂ))) = fun s : ℝ => h (m + s • (1 : ℂ)) +
      ((ε * (m.re ^ 2 - 1) - ε / 2 * m.im ^ 2) + (2 * ε * m.re) * s + ε * s ^ 2) := by
    funext s
    simp only [k, Complex.add_re, Complex.add_im, Complex.real_smul, mul_one, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    ring
  have hy' : (fun s : ℝ => k (m + s • Complex.I)) = fun s : ℝ => h (m + s • Complex.I) +
      ((ε * (m.re ^ 2 - 1) - ε / 2 * m.im ^ 2) + (-ε * m.im) * s + (-(ε / 2)) * s ^ 2) := by
    funext s
    simp only [k, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hx', deriv_deriv_line hh] at hx
  rw [hy', deriv_deriv_line hh] at hy
  have h2 := hl m hmre
  linarith

end GeoStrip

end WeightedYTD
