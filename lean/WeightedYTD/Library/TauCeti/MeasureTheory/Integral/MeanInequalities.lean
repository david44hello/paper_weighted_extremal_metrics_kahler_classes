/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.MeanInequalities of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Variants of Hölder's inequality

For `1 ≤ p ≤ q` and `1/p + 1/r = 1 + 1/q`, and functions `k g : β → ℝ≥0∞`,

`∫⁻ k g ≤ (∫⁻ k ^ r g ^ p) ^ (1/q) (∫⁻ k ^ r) ^ (1 - 1/p) (∫⁻ g ^ p) ^ (1/p - 1/q)`.

This is the pointwise step in the proof of Young's inequality for integral kernels,
`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`: integrating it in the remaining
variable and applying Tonelli's theorem gives the `Lᵖ → L^q` bound for the integral operator.

The statement is in `ℝ≥0∞`, so it needs no integrability hypotheses.

For conjugate exponents `p'` and `p` and `(γ - 1) p' = q`, Hölder's inequality also bounds
`∫⁻ w ^ (γ - 1) ‖g‖ₑ` by `(∫⁻ w ^ q) ^ (1/p') ‖g‖_{Lᵖ}`. This is the step of Maz'ya's truncation
method that bounds the gradient of a power `w ^ γ` of a truncation through the `Lᵖ` norm of the
gradient of the original function.

The file also records the weighted Young inequality for a pairing,
`∫ w ⟪G, η⟫ ≤ (δ / 2) ∫ w ‖η‖² + (2 δ)⁻¹ ∫ w ‖G‖²` for a nonnegative weight `w` and `δ > 0`,
which absorbs a pairing into a coercive term in energy estimates. Absorbing it into a weighted
coercivity estimate `δ ∫ w ‖η‖² ≤ ∫ w ⟪G, η⟫` bounds `∫ w ‖η‖²` by `δ⁻² ∫ w ‖G‖²`.

On a finite measure space, a weight `0 ≤ θ ≤ K` and a function with `‖g‖ ∈ L^{2q}` satisfy

`∫ θ² ‖g‖² ≤ (K^(2q' - 1) ∫ θ)^(1/q') (∫ ‖g‖^(2q))^(1/q)`

for Hölder conjugate exponents `q, q'`, and the same with every exponent `γ ≥ 1` in place of `2`,
so the weighted integral is small when the mean of `θ` is
small. This is how the mean oscillation of the coefficients enters regularity estimates for
divergence-form equations. Combined with a volume ratio `|t| = δ^N |s|`, it turns a decay estimate
for integrals over `t ⊆ s` with such a weighted error into the same estimate for averages.

For a product of `k` functions, the norm of its integral is at most the average of their `k`th
absolute moments. This form of the arithmetic-geometric mean inequality gives uniform bounds on
expected products without any independence assumption.

## Main declarations

* `TauCeti.lintegral_mul_le_of_inv_add_inv_eq`: the three-exponent Hölder inequality.
* `TauCeti.lintegral_mul_le_rpow_mul_eLpNorm`: uniform `1 < p ≤ ∞` Hölder bound
  `∫⁻ k g ≤ (∫⁻ k ^ (1 - 1/p)⁻¹) ^ (1 - 1/p) * ‖g‖_p`.
* `TauCeti.lintegral_rpow_sub_one_mul_le`: Hölder's inequality
  `∫⁻ h ^ (P - 1) φ ≤ ‖h‖_P ^ (P - 1) ‖φ‖_P` for `P ≥ 1`.
* `TauCeti.integral_rpow_mul_rpow_le`: Hölder's inequality `∫ f ^ p g ^ q ≤ (∫ f) ^ p (∫ g) ^ q`
  for nonnegative integrable real functions and exponents with `p + q = 1`.
* `TauCeti.lintegral_rpow_le_rpow_mul_rpow`: log-convexity of moments,
  `∫⁻ f ^ ((1 - t) r + t s) ≤ (∫⁻ f ^ r) ^ (1 - t) (∫⁻ f ^ s) ^ t` for `r, s ≥ 0` and
  `0 ≤ t ≤ 1`.
* `TauCeti.lintegral_rpow_mul_rpow_rpow_le`: Hölder's inequality for a geometric mean in `Lʳ`,
  `‖Ψ ^ (1 / q) Φ ^ (1 - 1 / q)‖ᵣ ≤ ‖Ψ‖ᵣ ^ (1 / q) ‖Φ‖ᵣ ^ (1 - 1 / q)` for `1 ≤ q` and `0 < r`.
* `TauCeti.lintegral_ofReal_rpow_mul_eNorm_le`: Hölder's inequality for `w ^ (γ - 1) ‖g‖ₑ`.
* `TauCeti.lintegral_mul_sq_le_weighted`: Cauchy–Schwarz with reciprocal weights.
* `TauCeti.integral_mul_inner_le`: the weighted Young inequality for a pairing.
* `TauCeti.integral_mul_norm_sq_le_of_mul_le_integral_mul_inner` and
  `TauCeti.integral_mul_norm_sq_le_of_mul_le_integral_mul_inner_of_le`: weighted coercivity
  `δ ∫ w ‖η‖² ≤ ∫ w ⟪G, η⟫` bounds `∫ w ‖η‖²` by `δ⁻² ∫ w ‖G‖²`, also after changing to a
  comparable weight (`TauCeti.integral_mul_norm_sq_le_mul_of_le`).
* `TauCeti.integral_rpow_mul_norm_rpow_le_of_ae_le`: Hölder's inequality with a bounded weight,
  at every exponent `γ ≥ 1`; `TauCeti.integral_sq_mul_norm_sq_le_of_ae_le` is the case `γ = 2`,
  and `TauCeti.setAverage_rpow_mul_norm_rpow_le_of_ae_le` the form for averages.
* `TauCeti.setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq`: the averaged form of a decay
  estimate whose error is controlled by Hölder's inequality with a bounded weight.
* `MeasureTheory.norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow`:
  the absolute-moment bound for an integral of a finite product.
* `MeasureTheory.sq_lintegral_le`: lower-integral Cauchy–Schwarz inequality; if `f` and `g` are
  a.e. measurable and `h x ^ 2 ≤ f x * g x` almost everywhere with respect to `μ`, then
  `(∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ)`.
* `MeasureTheory.MemLp.sq_integral_eq_measureReal_univ_mul_integral_sq_iff`: for a finite measure
  `μ` and a real function `f` in `L²(μ)`, equality `(∫ f) ^ 2 = μ(univ) ∫ f ^ 2` in the
  Cauchy–Schwarz inequality against the constant function `1` holds exactly when `f` is a.e. equal
  to its average.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  proof of Proposition 6.36.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 197, for the log-convexity of moments.
* `MeasureTheory.sq_lintegral_le` is adapted from `New.sq_lintegral_le` in
  `grh/src/Lib/General/Measure/IdempotentKernel.lean`
  (https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/IdempotentKernel.lean)
  of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), weakened to an a.e. bound.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal InnerProductSpace

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- **Hölder's inequality for Young's exponents.** Let `1 ≤ p ≤ q` and let `r` be the exponent with
`1/p + 1/r = 1 + 1/q`. Then
`∫⁻ k g ≤ (∫⁻ k ^ r g ^ p) ^ (1/q) (∫⁻ k ^ r) ^ (1 - 1/p) (∫⁻ g ^ p) ^ (1/p - 1/q)`. -/
theorem lintegral_mul_le_of_inv_add_inv_eq {k g : β → ℝ≥0∞} (hk : AEMeasurable k ν)
    (hg : AEMeasurable g ν) {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    ∫⁻ y, k y * g y ∂ν ≤ (∫⁻ y, k y ^ r * g y ^ p ∂ν) ^ q⁻¹ * (∫⁻ y, k y ^ r ∂ν) ^ (1 - p⁻¹) *
      (∫⁻ y, g y ^ p ∂ν) ^ (p⁻¹ - q⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have ha : 0 ≤ q⁻¹ := by positivity
  have hb : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp)
  have hc : 0 ≤ p⁻¹ - q⁻¹ := sub_nonneg.2 (inv_anti₀ hp0 hpq)
  have hr0 : 0 < r := inv_pos.1 (by linarith [inv_pos.2 hq0])
  have hr' : q⁻¹ + (1 - p⁻¹) = r⁻¹ := by linarith
  have hkr : r * (q⁻¹ + (1 - p⁻¹)) = 1 := by rw [hr', mul_inv_cancel₀ hr0.ne']
  have hgp : p * (q⁻¹ + (p⁻¹ - q⁻¹)) = 1 := by rw [add_sub_cancel, mul_inv_cancel₀ hp0.ne']
  -- Hölder's inequality with the three exponents `1/q`, `1 - 1/p` and `1/p - 1/q`, which add up
  -- to `1`, applied to the factorization
  -- `k g = (k ^ r g ^ p) ^ (1/q) (k ^ r) ^ (1 - 1/p) (g ^ p) ^ (1/p - 1/q)`.
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := ν) Finset.univ
    (f := ![fun y => k y ^ r * g y ^ p, fun y => k y ^ r, fun y => g y ^ p])
    (p := ![q⁻¹, 1 - p⁻¹, p⁻¹ - q⁻¹])
    (fun i _ => by
      fin_cases i
      · exact (hk.pow_const r).mul (hg.pow_const p)
      · exact hk.pow_const r
      · exact hg.pow_const p)
    (by simp [Fin.sum_univ_three]; ring)
    (fun i _ => by fin_cases i <;> [exact ha; exact hb; exact hc])
  simp only [Fin.prod_univ_three, Matrix.cons_val] at h
  refine le_trans (lintegral_mono fun y => le_of_eq ?_) h
  -- The pointwise factorization: expand the powers, split the exponents of `k y` and `g y`
  -- with `hkr` and `hgp`, and regroup.
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  calc k y * g y = k y ^ (r * (q⁻¹ + (1 - p⁻¹))) * g y ^ (p * (q⁻¹ + (p⁻¹ - q⁻¹))) := by
        rw [hkr, hgp, ENNReal.rpow_one, ENNReal.rpow_one]
    _ = _ := by
        rw [mul_add, mul_add,
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0.le ha) (mul_nonneg hr0.le hb),
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp0.le ha) (mul_nonneg hp0.le hc)]
        ring

end TauCeti

