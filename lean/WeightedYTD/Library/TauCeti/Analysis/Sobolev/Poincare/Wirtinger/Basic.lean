/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Poincare.Potential
import WeightedYTD.Library.TauCeti.Analysis.Convex.Measure
import WeightedYTD.Library.TauCeti.Data.ENNReal.Inv
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Average
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.NormRpow
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.SchurTest

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The Poincaré–Wirtinger inequality for `C¹` functions on a convex domain

Let `Ω` be a bounded convex subset of a finite-dimensional real normed space `E` of
dimension `n`, let `μ` be an additive Haar measure, and let `S ⊆ Ω` have positive measure. For a
`C¹` function `u` on `Ω` and `1 ≤ p < ∞`, this file proves

`‖u - ⨍ y in S, u y ∂μ‖_{Lᵖ(Ω)} ≤ C * ‖Du‖_{Lᵖ(Ω)}`, where
`C = μ(B(0, 1)) * (diam Ω) ^ (n + 1) / μ(S)`.

The constant depends only on the dimension, through the Haar measure of the unit ball, on the
diameter of `Ω` and on the measure of `S`, as it must: rescaling `Ω` by `t` multiplies it by
`t`. The mean may be taken over any subset of positive measure, not only over `Ω` itself.
`Ω` need not be open: the frontier of a convex set is null, so each statement reduces to the open
convex set `interior Ω`, which has no larger diameter.

The proof bounds the deviation `u x - ⨍ S u` pointwise by the Riesz potential
`∫_Ω ‖Du y‖ ‖x - y‖ ^ (1 - n) dy` (`TauCeti.enorm_sub_setAverage_le_of_convex`), and bounds that
potential in `Lᵖ(Ω)` by Schur's test (`TauCeti.lintegral_rpow_lintegral_mul_le`): since `Ω` lies
in the closed ball of radius `diam Ω` about each of its points, the integral of the kernel
`‖x - y‖ ^ (1 - n)` over `Ω` in either variable is at most `n μ(B(0, 1)) diam Ω`. The constant is
not sharp; Gilbarg–Trudinger obtain `(μ(B(0, 1)) / μ(S)) ^ (1 - 1/n) (diam Ω) ^ n` from a finer
bound on the Riesz potential.

Integrating the pointwise estimate over a subset `A ⊆ Ω` instead, the integral of the kernel
over `A` is at most its integral over a ball of the same measure as `A`
(`TauCeti.setLIntegral_enorm_sub_rpow_le`), which gives a factor `μ(A) ^ (1/n)`. The resulting
bound on `∫_A ‖u - ⨍ S u‖` is a weak-type `L^{n/(n-1)}` Poincaré inequality, implied by the
strong `L^{n/(n-1)}` Sobolev–Poincaré inequality through Hölder's inequality, and it is invariant
under rescaling `Ω`.

## Main declarations

* `TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex`: the inequality in `∫⁻` form.
* `TauCeti.eLpNorm_sub_setAverage_le_of_convex`: the inequality between `Lᵖ` seminorms.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_of_convex`: the case `p = 2` for Bochner
  integrals of squared norms, for maps that are `C¹` on the whole space.
* `TauCeti.setIntegral_norm_sq_le_of_convex`: the consequence
  `∫_Ω ‖u‖² ≤ (2 + 4 μ(Ω)/μ(S)) C² ∫_Ω ‖Du‖² + (4 μ(Ω)/μ(S)) ∫_S ‖u‖²`, which bounds `u` on `Ω`
  by its derivative and its size on the subset `S`.
* `TauCeti.setLIntegral_enorm_sub_setAverage_le_mul_measure_rpow_mul_of_convex`: the `L¹`
  deviation on a subset `A ⊆ Ω` is at most `μ(B(0, 1)) ^ (1 - 1/n) * (diam Ω) ^ n / μ(S)` times
  `μ(A) ^ (1/n) ‖Du‖_{L¹(Ω)}`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.16 and equation (7.45).
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Metric Set Module
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F} {Ω S : Set E}

/-- **The Poincaré–Wirtinger inequality on a convex domain**, in `∫⁻` form. If `u` is `C¹` on a
bounded convex set `Ω` and `S ⊆ Ω` has positive measure, then for `1 ≤ p` the `p`-th power
of the deviation of `u` from its mean over `S` has integral over `Ω` at most `C ^ p` times the
integral of `‖Du‖ ^ p` over `Ω`, where `C = μ(B(0, 1)) * (diam Ω) ^ (n + 1) / μ(S)` and `n` is
the dimension of the space. -/
theorem lintegral_enorm_sub_setAverage_rpow_le_of_convex (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ 1 u Ω) (hS : S ⊆ Ω) (hS₀ : μ S ≠ 0) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫⁻ x in Ω, ‖u x - ⨍ y in S, u y ∂μ‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal ((μ.real (ball 0 1) * diam Ω ^ (finrank ℝ E + 1) / μ.real S) ^ p) *
        ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ ^ p ∂μ := by
  wlog hΩ : IsOpen Ω generalizing Ω S
  · -- Pass to `interior Ω`, which is a.e. equal to `Ω` and has no larger diameter.
    have hSae := hΩc.inter_interior_ae_eq (μ := μ) hS
    have h := this (S := S ∩ interior Ω) hΩc.interior (hb.subset interior_subset)
      (hu.mono interior_subset) inter_subset_right (by rwa [measure_congr hSae]) isOpen_interior
    rw [Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hΩc.addHaar_frontier μ)),
      Measure.restrict_congr_set hSae, measureReal_congr hSae] at h
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
    exact diam_mono interior_subset hb
  set n := finrank ℝ E
  set d := diam Ω
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hS_top : μ S ≠ ∞ := ((measure_mono hS).trans_lt hb.measure_lt_top).ne
  -- The Riesz kernel and its potential of the norm of the derivative.
  set k : E → E → ℝ≥0∞ := fun x y => ‖x - y‖ₑ ^ (1 - (n : ℝ))
  set V : E → ℝ≥0∞ := fun x => ∫⁻ y in Ω, k x y * ‖fderiv ℝ u y‖ₑ ∂μ
  -- The pointwise potential estimate, with its constant `c`.
  set c : ℝ≥0∞ := ENNReal.ofReal (d ^ n / n) / μ S
  have hpoint : ∀ x ∈ Ω, ‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤ c * V x := fun x hx => by
    simpa only [V, k, mul_comm (‖fderiv ℝ u _‖ₑ)] using
      enorm_sub_setAverage_le_of_convex hΩ hΩc hb hu hx hS hS₀
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero the left-hand side vanishes.
    rw [setLIntegral_congr_fun hΩ.measurableSet fun x _ => by
      rw [enorm_sub_setAverage_eq_zero_of_subsingleton x hS₀ hS_top,
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)], lintegral_zero]
    exact bot_le
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 finrank_pos
  have hd : 0 ≤ d := diam_nonneg
  -- Schur's test for the kernel `k` on `Ω`: both of its marginal integrals are at most `K`.
  set K : ℝ := n * μ.real (ball 0 1) * d
  have hK : 0 ≤ K := by positivity
  have hmarg : ∀ x ∈ Ω, ∫⁻ y in Ω, k x y ∂μ ≤ ENNReal.ofReal K := fun x hx =>
    lintegral_enorm_sub_rpow_le_of_mem hb hx
  have hcont := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hschur : ∫⁻ x in Ω, V x ^ p ∂μ ≤
      ENNReal.ofReal K ^ (p - 1) * ENNReal.ofReal K * ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ ^ p ∂μ :=
    lintegral_rpow_lintegral_mul_le (by fun_prop)
      (hcont.eNorm.aemeasurable hΩ.measurableSet) hp
      ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ hmarg))
      ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ fun y hy => by
        simpa only [k, eNorm_sub_rev y] using hmarg y hy))
  -- Assemble the constant.
  have hcK : c * ENNReal.ofReal K =
      ENNReal.ofReal (μ.real (ball 0 1) * d ^ (n + 1) / μ.real S) := by
    rw [show K = n * (μ.real (ball 0 1) * d) by ring,
      ENNReal.ofReal_pow_div_natCast_div_mul_ofReal_natCast_mul finrank_pos hd hS₀ hS_top]
    congr 1
    simp only [Measure.real]
    ring
  have hKp : ENNReal.ofReal K ^ (p - 1) * ENNReal.ofReal K = ENNReal.ofReal K ^ p := by
    rw [ENNReal.ofReal_rpow_of_nonneg hK (by linarith), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hK hp0, ← Real.rpow_add_one' hK (by linarith), sub_add_cancel]
  calc
    ∫⁻ x in Ω, ‖u x - ⨍ y in S, u y ∂μ‖ₑ ^ p ∂μ ≤ ∫⁻ x in Ω, c ^ p * V x ^ p ∂μ :=
      setLIntegral_mono' hΩ.measurableSet fun x hx => by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact ENNReal.rpow_le_rpow (hpoint x hx) hp0
    _ = c ^ p * ∫⁻ x in Ω, V x ^ p ∂μ := lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hp0 (ENNReal.div_ne_top ENNReal.ofReal_ne_top hS₀))
    _ ≤ c ^ p * (ENNReal.ofReal K ^ p * ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ ^ p ∂μ) := by
      rw [← hKp]
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, hcK,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]

end TauCeti
