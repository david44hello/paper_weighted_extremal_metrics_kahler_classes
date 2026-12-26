/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
module

public import WeightedYTD.Defs.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Potentials of the same metric

Two potentials of the same form differ by a constant. The private lemmas are the ones of
`Proofs.Corollary`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

namespace KahlerTorus

/-! ### Functions with `dd^c φ = 0` -/

section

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
private theorem eq_const_of_ddc_eq_zero [CompactSpace M] [ConnectedSpace M] {φ : SmoothFun E M}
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

end

/-- Two smooth functions with the same form `ω_u` differ by a constant. -/
theorem eq_add_const_of_form_eq [CompactSpace M] [ConnectedSpace M] {u w : SmoothFun E M}
    (h : D.form u = D.form w) : ∃ c : ℝ, ∀ x, u x = w x + c := by
  have h1 : ddc u = ddc w := add_left_cancel h
  have h2 : ddc (u - w) = 0 := by
    have h3 : ddc (u - w) = ddc u - ddc w := by simp only [ddc, map_sub, smul_sub]
    rw [h3, h1, sub_self]
  obtain ⟨c, hc⟩ := eq_const_of_ddc_eq_zero h2
  refine ⟨c, fun x => ?_⟩
  have h4 : u x - w x = c := hc x
  linarith

end KahlerTorus

end WeightedYTD
