/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Dilation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Determinant

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Dilation scaling of the lower Lebesgue integral

Dilating the variable of a function on a finite-dimensional real normed space `E` by a nonzero
scalar `r` rescales its integral against an additive Haar measure by `|(r ^ n)⁻¹|`, where `n` is
the dimension of `E`. Mathlib records this for the Bochner integral as
`MeasureTheory.Measure.integral_comp_smul`; this file is the lower-Lebesgue-integral counterpart,
proved the same way from `MeasureTheory.Measure.map_addHaar_smul`, and, like the Bochner version,
needing no measurability hypothesis. Unlike the Bochner version, it needs `r ≠ 0`: for `r = 0`
the left-hand side is `g 0 * μ univ`, which is `∞` in positive dimension unless `g 0 = 0`.

Dilating each coordinate of `ℝ^ι` by its own nonzero factor `cᵢ` rescales an additive Haar
measure by `|∏ᵢ cᵢ|⁻¹` (`MeasureTheory.Measure.map_mul_pi_addHaar_eq_smul`), by Mathlib's
`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar` for the diagonal matrix of the
factors. The Bochner integral is rescaled by the same factor, for all factors
(`TauCeti.integral_comp_mul_pi`), by the linear change of variables
`MeasureTheory.Measure.integral_comp_linearMap` for the diagonal matrix.

For `ε > 0` the dilation `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` of a kernel `k`, where `d` is the dimension
of `E`, has the same integral as `k`. Substituting `y = ε • z` turns the average of a function `g`
against `k_ε` into the average of `z ↦ g (ε • z)` against `k`. When `g` is bounded and continuous
at `0`, these averages converge to `(∫ k) • g 0` as `ε → 0⁺` by dominated convergence, with no sign,
normalization or support condition on the real or complex kernel `k`. Applied to the translates of
an `Lᵖ` function, this gives the approximate-identity property of dilated kernels in
`TauCeti.MeasureTheory.Function.Lp.Convolution.Basic`. For an essentially bounded kernel
supported in
`ball 0 R`, continuity of `g` can be replaced by a Lebesgue point condition at `0` with a
prescribed value `v`: the averages differ from `(∫ k) • v` by at most `K μ(ball 0 R)` times the
mean oscillation `⨍_{ball 0 (ε R)} ‖g - v‖`. This gives the convergence of approximate identities
at Lebesgue points in `TauCeti.Analysis.Convolution.LebesguePoint`.

On the plane `ℝ × ℝ`, the Bochner case `MeasureTheory.Measure.setIntegral_comp_smul` of a set
integral is restated with its Jacobian computed: substituting `z = c • z'` contributes the factor
`c * c`. On the complex plane, the Bochner case `MeasureTheory.Measure.integral_comp_smul` is
restated likewise: pulling back by the real dilation `z ↦ t • z` divides the integral by `t²`.

## Main declarations

* `MeasureTheory.Measure.lintegral_comp_smul`:
  `∫⁻ x, g (r • x) ∂μ = |(r ^ n)⁻¹| * ∫⁻ x, g x ∂μ`.
* `MeasureTheory.Measure.lintegral_comp_inv_smul`: the same law written for `r⁻¹`, with factor
  `|r ^ n|`.
* `MeasureTheory.Measure.lintegral_comp_homothety`: the same law for the homothety of ratio `r`
  about any centre.
* `MeasureTheory.Measure.integral_comp_homothety`: the Bochner counterpart, for every ratio `r`.
* `MeasureTheory.Measure.integral_pow_finrank_smul_comp_add_smul_sub`: for `t > 0`, the
  substitution `w = x + t • (y - x)`, of Jacobian `t ^ n`, preserves the Bochner integral.
* `MeasureTheory.Measure.setLIntegral_comp_add_smul`: the `lintegral_comp_smul` law for the
  affine map `y ↦ c + r • y`, on the preimage of any set.
* `MeasureTheory.Measure.lintegral_comp_mul_add`: the `ℝ` specialization for `t ↦ a * t + b`,
  `a ≠ 0`, with factor `|a⁻¹|`.
* `MeasureTheory.Measure.setLIntegral_comp_sub_smul`: the same law for `y ↦ x - r • y`, on any
  set, and `MeasureTheory.Measure.setLIntegral_ball_comp_sub_smul`: over a ball `B(0, R)` it gives
  `μ (B(0, R))` times the average over `B(x, r R)`, for `r > 0`.
* `MeasureTheory.Measure.measure_eq_ofReal_mul_measure_preimage_sub_smul`: the corresponding
  scaling of the measure of a set under `z ↦ r⁻¹ • (x - z)`.
* `MeasureTheory.Measure.map_mul_pi_addHaar_eq_smul`: the image of an additive Haar measure on
  `ℝ^ι` under `x ↦ (cᵢ xᵢ)ᵢ` is the measure scaled by `|∏ᵢ cᵢ|⁻¹`.
* `TauCeti.integral_comp_mul_pi`: `∫ x, F (fun i ↦ cᵢ xᵢ) = |∏ᵢ cᵢ|⁻¹ • ∫ y, F y` on `ℝ^ι`.
* `TauCeti.integral_inv_pow_finrank_smul_comp_inv_smul`: for `ε > 0` the dilation `k_ε` has the
  same integral as `k`.
* `TauCeti.integral_comp_inv_smul_smul`: the average of a function against the dilation
  `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` of a kernel is the average of its rescaling `g (ε • ·)` against `k`.
* `MeasureTheory.Integrable.inv_pow_finrank_smul_comp_inv_smul`: the dilation `k_ε` of an
  integrable function is integrable for every real `ε`.
* `TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul`: for `ε ≠ 0` the dilation `k_ε` has
  the same `L¹` norm as `k`, and `TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul_le`
  bounds its `L¹` norm by that of `k` for every real `ε`.
* `TauCeti.tendsto_integral_comp_inv_smul_smul`: for an integrable real or complex kernel `k` and
  a bounded function `g` continuous at `0`, the averages of `g` against `k_ε` converge to
  `(∫ k) • g 0` as `ε → 0⁺`.
* `TauCeti.norm_integral_comp_inv_smul_smul_sub_le`: for a kernel `k` bounded by `K` and supported
  in `ball 0 R`, the average of `g` against `k_ε` differs from `(∫ k) • v` by at most
  `K μ(ball 0 R) ⨍_{ball 0 (ε R)} ‖g - v‖`.
* `TauCeti.tendsto_integral_comp_inv_smul_smul_of_tendsto_average_norm_sub`: for an essentially
  bounded, compactly supported kernel `k` and a function `g` with Lebesgue value `v` at `0`, the
  averages of `g` against `k_ε` converge to `(∫ k) • v` as `ε → 0⁺`.
* `MeasureTheory.Measure.setIntegral_prod_eq_mul_smul_setIntegral_comp_smul`:
  `∫ z in s, f z = (c * c) • ∫ z in c⁻¹ • s, f (c • z)` on the plane `ℝ × ℝ`.
* `MeasureTheory.Measure.integral_comp_real_smul_complex`:
  `∫ z, g (t • z) = (t ^ 2)⁻¹ • ∫ z, g z` on `ℂ`, for every real `t`.
-/

public section

namespace MeasureTheory.Measure

open Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Dilation scaling of the lower Lebesgue integral.** This is the counterpart, for `∫⁻`, of
`MeasureTheory.Measure.integral_comp_smul`; as there, `g` need not be measurable. -/
theorem lintegral_comp_smul (g : E → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, g (r • x) ∂μ = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ x, g x ∂μ := by
  rw [← (measurableEmbedding_const_smul₀ hr).lintegral_map, map_addHaar_smul μ hr,
    lintegral_smul_measure, smul_eq_mul]

/-- **Homothety scaling of the lower Lebesgue integral.** Precomposing with the homothety of
ratio `r ≠ 0` about any centre `x` rescales a lower Lebesgue integral against an additive Haar
measure by `|(r ^ n)⁻¹|`, where `n` is the dimension of the ambient space. -/
theorem lintegral_comp_homothety (g : E → ℝ≥0∞) (x : E) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ y, g (AffineMap.homothety x r y) ∂μ =
      ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ y, g y ∂μ := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  rw [lintegral_sub_right_eq_self (fun z => g (r • z + x)) x,
    lintegral_comp_smul μ (fun z => g (z + x)) hr, lintegral_add_right_eq_self]

end MeasureTheory.Measure

