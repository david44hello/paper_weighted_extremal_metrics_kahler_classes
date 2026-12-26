/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Fourier.Continuous of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The Fourier integral of an integrable function

On a finite-dimensional real inner-product space, the Fourier transform `𝓕 f` of an integrable
`f` with values in a complex normed space is continuous, and so is the inverse transform `𝓕⁻ f`.
These are Mathlib's `VectorFourier.fourierIntegral_continuous` specialized to the inner-product
pairing and its negation, packaged so that consumers do not repeat the pairing-continuity bridge
at every call site.

This file also records the elementary algebraic and `L¹` properties of the Fourier integral of a
function: it is homogeneous for every function, additive on integrable functions and zero on
non-integrable ones, it and its inverse commute with continuous linear maps applied to the values
of an integrable function, it is self-dual for a bounded bilinear pairing of two integrable
functions, it is bounded from `L¹` to `L^∞` with norm at most one, and `L¹` convergence
of integrable functions makes their Fourier integrals converge uniformly. For a family of functions
depending on a real parameter, the inverse Fourier integral can be differentiated in the parameter
under the integral sign under the usual domination hypothesis.

## Main declarations

* `MeasureTheory.Integrable.continuous_fourier`: `𝓕 f` is continuous for integrable `f`.
* `MeasureTheory.Integrable.continuous_fourierInv`: `𝓕⁻ f` is continuous for integrable `f`.
* `Real.fourier_const_smul`, `Real.fourier_neg`: `𝓕 (c • f) = c • 𝓕 f` and `𝓕 (-f) = -𝓕 f`;
  `Real.fourierInv_const_smul`, `Real.fourierInv_neg`: the same for `𝓕⁻`.
* `Real.fourier_apply_zero`, `Real.fourierInv_apply_zero`: `𝓕 f 0 = ∫ f` and `𝓕⁻ f 0 = ∫ f`.
* `Real.fourier_eq_zero_of_not_integrable`, `Real.fourierInv_eq_zero_of_not_integrable`: the
  Fourier integral and the inverse Fourier integral of a non-integrable function are `0`.
* `Real.enorm_fourierInv_le_lintegral_enorm`: `‖𝓕⁻ f w‖ₑ ≤ ∫⁻ ‖f‖ₑ`, for every `f`.
* `MeasureTheory.Integrable.fourier_add`, `MeasureTheory.Integrable.fourier_sub`: the Fourier
  integral is additive on integrable functions; `MeasureTheory.Integrable.fourierInv_add`,
  `MeasureTheory.Integrable.fourierInv_sub`: so is the inverse Fourier integral.
* `ContinuousLinearMap.fourier_comp`, `ContinuousLinearMap.fourierInv_comp`: `𝓕 (φ ∘ f) = φ ∘ 𝓕 f`
  and `𝓕⁻ (φ ∘ f) = φ ∘ 𝓕⁻ f` for a continuous linear map `φ` and integrable `f`.
* `MeasureTheory.Integrable.fourierChar_smul`: an integrable function times a measurable phase
  `𝐞 (φ ξ)` is integrable.
* `TauCeti.enorm_fourier_apply_le_eLpNorm_one`, `TauCeti.eLpNorm_fourier_top_le`:
  `‖𝓕 f w‖ₑ ≤ ‖f‖₁` and `‖𝓕 f‖_∞ ≤ ‖f‖₁`.
* `ContinuousAt.enorm_sub_fourierInv_apply_le_eLpNorm_sub`: if `u` is continuous at `x` and
  almost everywhere `𝓕⁻ v`, then `‖u x - 𝓕⁻ g x‖ₑ ≤ ‖v - g‖₁`.
* `TauCeti.fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub`: vanishing at a point of functions
  continuous there passes to the inverse transform of any `L¹` limit of their Fourier data.
* `MeasureTheory.Integrable.integral_bilin_fourier_eq`,
  `MeasureTheory.Integrable.integral_bilin_fourierInv_eq`: the Fourier transform and its inverse
  are self-dual for a bounded bilinear pairing of two integrable functions.
* `MeasureTheory.Integrable.tendstoUniformly_fourier`: if integrable `gᵢ` tend to an integrable
  `f` in `L¹`, then `𝓕 gᵢ` tends to `𝓕 f` uniformly.
* `MeasureTheory.Integrable.tendstoUniformly_fourier_indicator`: if measurable sets `sᵢ`
  eventually contain almost every point, then `𝓕 (sᵢ.indicator f)` tends to `𝓕 f` uniformly.
* `Real.continuous_fourierChar_inner_right`: the phase `ξ ↦ 𝐞 ⟪ξ, x⟫` is continuous.
* `Real.hasDerivAt_fourierInv_of_dominated_loc_of_deriv_le`: differentiation in a real parameter
  under the inverse Fourier integral, for integrands whose parameter derivatives are dominated by
  an integrable function near the base point.
-/

public section

open _root_.MeasureTheory Filter Topology
open scoped ENNReal FourierTransform

namespace MeasureTheory.Integrable

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

/-- The inverse Fourier transform of an integrable function is continuous. This is Mathlib's
`VectorFourier.fourierIntegral_continuous` specialized to the negated inner-product pairing. -/
theorem continuous_fourierInv (hf : Integrable f) : Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (-innerSL ℝ).continuous₂ hf

end MeasureTheory.Integrable


