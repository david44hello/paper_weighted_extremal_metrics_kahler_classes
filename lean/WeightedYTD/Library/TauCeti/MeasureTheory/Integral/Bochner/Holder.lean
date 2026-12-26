/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Bochner.Holder of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Hölder-type bounds for Bochner integrals

For `r ≥ 1`, Hölder's inequality against the constant function `1` bounds the `r`-th power of the
extended norm of a Bochner integral: `‖∫ f‖ₑ ^ r ≤ μ univ ^ (r - 1) * ∫⁻ ‖f‖ₑ ^ r`. Under a measure
of mass at most one this is Jensen's inequality `‖∫ f‖ₑ ^ r ≤ ∫⁻ ‖f‖ₑ ^ r`.

Let `w` vanish almost everywhere off a set `A` of finite measure. For exponents `r, s > 0` with
`1/r + 1/s ≤ 1`, Hölder's inequality with the three exponents `r`, `s` and
`(1 - 1/r - 1/s)⁻¹`, the last applied to the indicator of `A`, gives

`‖∫ f • w‖ ≤ ‖f‖_{Lʳ} ‖w‖_{Lˢ} μ(A) ^ (1 - 1/r - 1/s)`.

The factor `μ(A) ^ (1 - 1/r - 1/s)` is what makes the inequality useful when `A` is small. In
Stampacchia's and De Giorgi's methods, `w` is a truncation `(u - k)⁺`, `A` is the superlevel set
`{u > k}`, and the power of its measure is the source of the superlinear gain that drives the
iteration.

## Main declarations

* `TauCeti.enorm_integral_rpow_le_measure_univ_rpow_mul`: the bound on `‖∫ f‖ₑ ^ r`.
* `TauCeti.MeasureTheory.norm_integral_smul_le_eLpNorm_mul_eLpNorm_mul_measureReal_rpow`: the
  inequality for a function vanishing off a set.
* `TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero`: Cauchy–Schwarz on the
  support; if `g` vanishes almost everywhere off `S`, then `‖∫ g dμ‖² ≤ μ S · ∫_S ‖g‖² dμ`.

## References

* `TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero` is adapted from grh-lean
  (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), folder `grh`, file
  `src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean` (`New.Floors.enorm_integral_sq_le`), for
  functions with values in any real normed space, with `g` vanishing almost everywhere off `S`.
-/

public section

noncomputable section

open _root_.MeasureTheory Set

open scoped ENNReal NNReal

namespace TauCeti

/-- **Jensen's inequality for the norm of a Bochner integral**: for `r ≥ 1`, the `r`-th power of
the extended norm of `∫ f ∂μ` is at most `μ univ ^ (r - 1) * ∫⁻ ‖f‖ₑ ^ r ∂μ`. In particular it is
at most `∫⁻ ‖f‖ₑ ^ r ∂μ` when `μ` has mass at most one. No integrability or finiteness is
assumed: a non-integrable `f`, or a codomain that is not complete, has integral `0`. -/
theorem enorm_integral_rpow_le_measure_univ_rpow_mul {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α → E) {r : ℝ} (hr : 1 ≤ r) :
    ‖∫ x, f x ∂μ‖ₑ ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ :=
  (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm f) (zero_le_one.trans hr)).trans
    (rpow_lintegral_le_measure_univ_rpow_mul hr)

end TauCeti
