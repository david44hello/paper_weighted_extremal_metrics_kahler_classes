/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Convolution.Holder of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WeightedYTD.Library.TauCeti.Topology.MetricSpace.Holder
public import Mathlib.Algebra.Group.EvenFunction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integrable kernels preserve bounded Hölder estimates

Convolution with an integrable scalar kernel preserves both an almost-everywhere bound and a Hölder
constant, multiplying each by the integral of the kernel norm. This applies to truncated planar
Cauchy and Newtonian kernels, and to the normalized smoothing kernels used to pass their
estimates from smooth to Hölder data. An even kernel with vanishing integral sees only the second
differences `f (x + h) + f (x - h) - 2 f x` of the function it is convolved with, so a bound
`H ‖h‖ ^ s` on them bounds the convolution by `H` times the `s`-th moment of the kernel; this is
how the Littlewood–Paley blocks of a function in the Zygmund class are estimated.
-/

public noncomputable section

open _root_.MeasureTheory Metric Set
open scoped NNReal

namespace TauCeti

section

variable {E 𝕜 F : Type*} [Sub E] [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F]
  {K : E → 𝕜} {f : E → F} {M : ℝ}

/-- An integrable scalar kernel multiplies an almost-everywhere bound on the translated function by
its `L¹` norm. -/
theorem norm_integral_kernel_smul_sub_le (hK : Integrable K μ) {w : E}
    (hM : ∀ᵐ z ∂μ, ‖f (w - z)‖ ≤ M) :
    ‖∫ z, K z • f (w - z) ∂μ‖ ≤ (∫ z, ‖K z‖ ∂μ) * M := by
  calc
    _ ≤ ∫ z : E, ‖K z‖ * M ∂μ := norm_integral_le_of_norm_le (hK.norm.mul_const M)
      (hM.mono fun z hz ↦ (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
    _ = _ := integral_mul_const _ _

end

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]
  {K : E → 𝕜} {f : E → F} {M : ℝ}

variable [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopologyEither E F] {μ : Measure E}

end TauCeti
