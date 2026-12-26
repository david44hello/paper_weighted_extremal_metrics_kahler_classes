/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, OpenAI Codex
-/
-- Shortened copy of the module TauCeti.Analysis.Complex.Liouville of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Liouville's theorem and affine rigidity

An entire function `f` with `f(s) = -g(1 / s) / s²` near infinity, where `g` is continuous at
`0`, vanishes identically (`Differentiable.eq_zero_of_eq_neg_inv_sq_smul`): it tends to `0` at
infinity, so it is zero by Liouville's theorem. This is the transformation law of the coefficient
of a one-form `f(t) dt = g(s) ds` under the change of coordinate `s = 1 / t`, and it shows that a
holomorphic one-form on the Riemann sphere vanishes.

An entire function that is little-o of `z ^ (n + 1)` is a polynomial of degree at most `n`
(`Differentiable.exists_eq_polynomial_eval_of_isLittleO_pow`). In particular, an entire function
that is little-o of `z²` is affine, with its value and derivative at zero as coefficients
(`Differentiable.eq_affine_of_isLittleO_sq`). This strict-growth form of Liouville's theorem
identifies the exponent in an order-one Hadamard factorization.

An entire function whose iterated derivatives at `0` vanish beyond order `n` is the polynomial of
degree at most `n` given by its Taylor coefficients
(`Differentiable.exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero`). Cauchy's estimates then
show that an entire function bounded by `C R ^ s` on the circles `‖z‖ = R` for arbitrarily large
`R` is a polynomial of degree at most `⌊s⌋₊`
(`Differentiable.exists_eq_polynomial_eval_of_frequently_norm_le_rpow`); no bound between those
circles is needed.

An entire map `f : E → V` between complex inner product spaces, with `E` finite-dimensional and
nonzero, vanishes when `‖f w‖² (1 + ‖w‖)^(-a)` is integrable for some `a < dim_ℝ E`
(`Differentiable.eq_zero_of_integrable_norm_sq_mul_rpow`). This is Liouville's theorem in weighted
`L²`: by the sub-mean inequality on balls, `‖f x‖²` is bounded by a multiple of `R^(a - dim_ℝ E)`
for every large radius `R`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
* `Growth.lean` and `Order.lean` in
  [PrimeNumberTheoremAnd, revision df0ccba](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/df0ccba486bb86e273ecab565b6ab222c37f8320/PrimeNumberTheoremAnd/Mathlib/Analysis/Complex/HadamardFactorization),
  whose order-rigidity step for the Hadamard quotient is the source of
  `Differentiable.exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero` and
  `Differentiable.exists_eq_polynomial_eval_of_frequently_norm_le_rpow`; here only an unbounded
  set of circles is assumed.
-/

public section

open Set Filter Topology

namespace Differentiable

/-- **Liouville's theorem for the transformation law of a one-form under `t ↦ 1 / t`.** If an entire
function `f` satisfies `f(s) = -g(1 / s) / s²` near infinity, with `g` continuous at `0`, then
`f` tends to `0` at infinity, so it vanishes. -/
theorem eq_zero_of_eq_neg_inv_sq_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : ℂ → F} (hf : Differentiable ℂ f) (hg : ContinuousAt g 0)
    (h : ∀ᶠ s in cocompact ℂ, f s = -(s ^ 2)⁻¹ • g s⁻¹) (t : ℂ) : f t = 0 := by
  have hinv : Tendsto (fun s : ℂ ↦ s⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hlim : Tendsto (fun s : ℂ ↦ -(s⁻¹ ^ 2) • g s⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using (hinv.pow 2).neg.smul (hg.tendsto.comp hinv)
  refine hf.apply_eq_of_tendsto_cocompact t (hlim.congr' ?_)
  filter_upwards [h] with s hs
  rw [hs, inv_pow]

end Differentiable

open Complex Bornology Asymptotics

open _root_.MeasureTheory Metric Module


