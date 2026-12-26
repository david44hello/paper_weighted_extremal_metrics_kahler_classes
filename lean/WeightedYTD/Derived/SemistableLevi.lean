/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# The Levi form of the logarithm of the norm of a holomorphic map

The second derivatives of a product and of `log ‖F‖` along a line, and the strict positivity of the Levi form of
`log ‖F‖` in a direction in which the derivative of `F` is not a multiple of `F`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace

namespace WeightedYTD.SemistableLevi

section Line

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

theorem line_tendsto (z v : W) : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
  have h : Continuous fun s : ℝ => z + s • v := by fun_prop
  simpa using h.tendsto 0

theorem hasDerivAt_line (z v : W) (s : ℝ) : HasDerivAt (fun s : ℝ => z + s • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add z

theorem line_first {K : W → V} {z : W} (hK : ContDiffAt ℝ 2 K z) (v : W) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => K (z + s • v)) (fderiv ℝ K (z + s • v) v) s := by
  filter_upwards [(line_tendsto z v).eventually (hK.eventually (by simp))] with s hs
  exact (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line z v s)

theorem line_second {K : W → V} {z : W} (hK : ContDiffAt ℝ 2 K z) (v : W) :
    HasDerivAt (fun s : ℝ => fderiv ℝ K (z + s • v) v) (fderiv ℝ (fderiv ℝ K) z v v) 0 := by
  have hd : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) z) (z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact (hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line z v 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)
    |>.congr_deriv (by simp)

theorem second_unique {K : W → V} {z : W} (hK : ContDiffAt ℝ 2 K z) (v : W) {c₁ : ℝ → V} {c₂ : V}
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => K (z + s • v)) (c₁ s) s)
    (h2 : HasDerivAt c₁ c₂ 0) : fderiv ℝ (fderiv ℝ K) z v v = c₂ := by
  refine (line_second hK v).unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [h1, line_first hK v] with s h3 h4 using h4.unique h3

/-- The second derivative of a product along a line. -/
theorem second_mul {A B : W → ℝ} {z : W} (hA : ContDiffAt ℝ 2 A z) (hB : ContDiffAt ℝ 2 B z) (v : W) :
    fderiv ℝ (fderiv ℝ fun x => A x * B x) z v v =
      fderiv ℝ (fderiv ℝ A) z v v * B z + 2 * (fderiv ℝ A z v * fderiv ℝ B z v) +
        A z * fderiv ℝ (fderiv ℝ B) z v v := by
  refine second_unique (hA.mul hB) v (c₁ := fun s => fderiv ℝ A (z + s • v) v * B (z + s • v) +
    A (z + s • v) * fderiv ℝ B (z + s • v) v) ?_ ?_
  · filter_upwards [line_first hA v, line_first hB v] with s h1 h2 using h1.mul h2
  · have h := ((line_second hA v).mul (line_first hB v).self_of_nhds).add
      ((line_first hA v).self_of_nhds.mul (line_second hB v))
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring

end Line

section Log

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

theorem contDiffAt_log {n : WithTop ℕ∞} {F : W → V} {z : W} (hF : ContDiffAt ℝ n F z) (h0 : F z ≠ 0) :
    ContDiffAt ℝ n (fun x => 2⁻¹ * Real.log (‖F x‖ ^ 2)) z :=
  contDiffAt_const.mul ((hF.norm_sq ℝ).log (by positivity))

/-- The second derivative of `log ‖F‖` along a line. -/
theorem second_log {F : W → V} {z : W} (hF : ContDiffAt ℝ 2 F z) (h0 : F z ≠ 0) (v : W) :
    fderiv ℝ (fderiv ℝ fun x => 2⁻¹ * Real.log (‖F x‖ ^ 2)) z v v =
      (‖fderiv ℝ F z v‖ ^ 2 + ⟪F z, fderiv ℝ (fderiv ℝ F) z v v⟫_ℝ) / ‖F z‖ ^ 2 -
        2 * ⟪F z, fderiv ℝ F z v⟫_ℝ ^ 2 / (‖F z‖ ^ 2) ^ 2 := by
  refine second_unique (contDiffAt_log hF h0) v
    (c₁ := fun s => ⟪F (z + s • v), fderiv ℝ F (z + s • v) v⟫_ℝ / ‖F (z + s • v)‖ ^ 2) ?_ ?_
  · have hne : ∀ᶠ s in 𝓝 (0 : ℝ), F (z + s • v) ≠ 0 :=
      (line_tendsto z v).eventually (hF.continuousAt.eventually_ne h0)
    filter_upwards [line_first hF v, hne] with s h1 h2
    refine ((h1.norm_sq.log (by positivity)).const_mul (2⁻¹ : ℝ)).congr_deriv ?_
    ring
  · have h1 := (line_first hF v).self_of_nhds
    have h2 : F (z + (0 : ℝ) • v) ≠ 0 := by simpa using h0
    refine ((h1.inner ℝ (line_second hF v)).div h1.norm_sq (by positivity)).congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [real_inner_self_eq_norm_sq]
    have h3 : ‖F z‖ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

end Log

section Levi

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- The second real derivative of a holomorphic map is complex bilinear on the diagonal. -/
theorem second_I {F : W → V} {z : W} (hF : ContDiffAt ℂ 2 F z) (v : W) :
    fderiv ℝ (fderiv ℝ F) z (Complex.I • v) (Complex.I • v) = -fderiv ℝ (fderiv ℝ F) z v v := by
  have hR : ContDiffAt ℝ 2 F z := hF.restrict_scalars ℝ
  have h1 : ∀ᶠ x in 𝓝 z, fderiv ℝ F x (Complex.I • v) = Complex.I • fderiv ℝ F x v := by
    filter_upwards [hF.eventually (by simp)] with x hx
    rw [(hx.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    simp
  have hd := ((hR.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : ∀ a : W, fderiv ℝ (fderiv ℝ F) z a (Complex.I • v) =
      Complex.I • fderiv ℝ (fderiv ℝ F) z a v := fun a => by
    have h3 := hd.clm_apply (hasFDerivAt_const (Complex.I • v) z)
    have h4 := (hd.clm_apply (hasFDerivAt_const v z)).const_smul Complex.I
    have h5 := h3.unique (h4.congr_of_eventuallyEq h1)
    simpa using DFunLike.congr_fun h5 a
  have hs : IsSymmSndFDerivAt ℝ F z := hR.isSymmSndFDerivAt (by simp)
  rw [h2, hs.eq (Complex.I • v) v, h2, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- **The Levi form of `log ‖F‖`** is positive in each direction in which the derivative of `F` is not a
multiple of `F`. -/
theorem levi_log_pos {F : W → V} {z : W} (hF : ContDiffAt ℂ 2 F z) (h0 : F z ≠ 0) (v : W)
    (hv : ∀ r : ℂ, fderiv ℂ F z v ≠ r • F z) :
    0 < fderiv ℝ (fderiv ℝ fun x => 2⁻¹ * Real.log (‖F x‖ ^ 2)) z v v +
      fderiv ℝ (fderiv ℝ fun x => 2⁻¹ * Real.log (‖F x‖ ^ 2)) z (Complex.I • v) (Complex.I • v) := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have hR : ContDiffAt ℝ 2 F z := hF.restrict_scalars ℝ
  have hfd : ∀ a, fderiv ℝ F z a = fderiv ℂ F z a := fun a => by
    rw [(hF.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    simp
  rw [second_log hR h0, second_log hR h0, second_I hF, hfd, hfd, map_smul]
  have hv0 : fderiv ℂ F z v ≠ 0 := fun h => hv 0 (by rw [h, zero_smul])
  have hlt : ‖⟪F z, fderiv ℂ F z v⟫_ℂ‖ < ‖F z‖ * ‖fderiv ℂ F z v‖ := by
    refine lt_of_le_of_ne (norm_inner_le_norm _ _) fun h => ?_
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff h0 hv0).1 h
    exact hv r hr
  generalize fderiv ℂ F z v = a at *
  have h1 : ⟪F z, a⟫_ℝ = (⟪F z, a⟫_ℂ).re := rfl
  have h2 : ⟪F z, Complex.I • a⟫_ℝ = -(⟪F z, a⟫_ℂ).im := by
    change (⟪F z, Complex.I • a⟫_ℂ).re = _
    rw [inner_smul_right]
    simp
  have h3 : ‖Complex.I • a‖ = ‖a‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 : ‖⟪F z, a⟫_ℂ‖ ^ 2 = (⟪F z, a⟫_ℂ).re ^ 2 + (⟪F z, a⟫_ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h5 : ‖⟪F z, a⟫_ℂ‖ ^ 2 < (‖F z‖ * ‖a‖) ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  have h6 : 0 < ‖F z‖ ^ 2 := by positivity
  rw [h1, h2, h3, inner_neg_right]
  have h7 : (‖a‖ ^ 2 + ⟪F z, fderiv ℝ (fderiv ℝ F) z v v⟫_ℝ) / ‖F z‖ ^ 2 -
      2 * (⟪F z, a⟫_ℂ).re ^ 2 / (‖F z‖ ^ 2) ^ 2 +
      ((‖a‖ ^ 2 + -⟪F z, fderiv ℝ (fderiv ℝ F) z v v⟫_ℝ) / ‖F z‖ ^ 2 -
        2 * (-(⟪F z, a⟫_ℂ).im) ^ 2 / (‖F z‖ ^ 2) ^ 2) =
      2 * ((‖F z‖ * ‖a‖) ^ 2 - ‖⟪F z, a⟫_ℂ‖ ^ 2) / (‖F z‖ ^ 2) ^ 2 := by
    rw [h4]
    field_simp
    ring
  rw [h7]
  have h8 := sub_pos.2 h5
  positivity

end Levi

end WeightedYTD.SemistableLevi
