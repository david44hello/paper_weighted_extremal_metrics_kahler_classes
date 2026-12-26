/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.Seminorm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Classical
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Seminorms on arbitrary-order Sobolev spaces

Using the order-truncation operators `TauCeti.Wkp.toOrderL`, each intermediate weak derivative of
order `j + 1 ≤ k` of `u ∈ TauCeti.Wkp mu Omega p k` is accessed uniformly as
`TauCeti.Wkp.iteratedGradient j (toOrderL h u)`. Taking `Lᵖ` norms of the value (`j = 0`) and of
each intermediate weak derivative (`1 ≤ j ≤ k`) defines the standard family of Sobolev seminorms
`TauCeti.Wkp.seminorm k j h` on `W^{k,p}(Ω)`, bundled as Mathlib `Seminorm`s over `ℝ`.

Order truncation (`TauCeti.Wkp.toOrderL`), subdomain restriction (`TauCeti.Wkp.restrictL`),
exponent lowering on finite-measure domains (`TauCeti.Wkp.ofExponentLEL`), and directional
differentiation (`TauCeti.Wkp.lineDerivL`) obey the natural seminorm identities and estimates. On
smooth representatives, each seminorm agrees with the classical multilinear derivative `Lᵖ` norm
`MeasureTheory.lpNorm (iteratedFDeriv ℝ j f) p (mu.restrict Omega)`.

At `p = 2`, the iterated graph norm on `W^{k,2}(Ω)` equals the Euclidean combination
`S(u) = √(∑_{j ≤ k} |u|_{j,2}²)` at every order `k`. For general `1 ≤ p ≤ ∞`, the first-order
norm is the `Lᵖ` norm of the pointwise Euclidean norm of `(u, ∇u)` rather than
`(‖u‖_p² + ‖∇u‖_p²)^{1/2}`, while every higher graph step uses an exact Euclidean product norm.
Consequently `S(u)` and `‖u‖` are equivalent up to a universal factor of `√2` independent of `k`,
`p`, the dimension, and the domain: `‖u‖ ≤ √2 · S(u)` and `S(u) ≤ √2 · ‖u‖`. On `(0, 2π)` at
`p = ∞` and `k = 1`, `sin` has graph norm `1` and `S(sin) = √2`, showing that the factor `√2` in
`TauCeti.Wkp.sqrt_le_sqrt_two_mul_norm` is sharp.

## Main definitions

* `TauCeti.Wkp.seminorm`: the order-`j` Sobolev seminorm `|·|_{j,p}` on `W^{k,p}(Ω)` for `j ≤ k`,
  bundled as a `Seminorm ℝ (Wkp mu Omega p k)`.

## Main results

* `TauCeti.Wkp.seminorm_one_apply`: the order-one seminorm is the `Lᵖ` norm of the weak gradient
  of the first-order part.
* `TauCeti.Wkp.seminorm_toOrderL`, `TauCeti.Wkp.seminorm_lowerOrder`,
  `TauCeti.Wkp.seminorm_zero_eq_zero_iff`, `TauCeti.Wkp.continuous_seminorm`: compatibility with
  order truncation, vanishing of the order-zero seminorm, and continuity.
* `TauCeti.Wkp.seminorm_eq_lpNorm_of_contDiffOn`,
  `TauCeti.Wkp.seminorm_rpow_eq_integral_norm_iteratedFDeriv_rpow_of_contDiffOn`,
  `TauCeti.Wkp.seminorm_exponent_top_le_of_contDiffOn`,
  `TauCeti.Wkp.norm_iteratedFDeriv_le_seminorm_exponent_top_of_contDiffOn`: classical
  identification, finite-exponent integral formula, and pointwise `L^∞` bounds for `C^j`
  representatives.
* `TauCeti.Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn`: a `Cᵏ` function with bounded
  derivatives is an element of `W^{k,∞}(Ω)` whose seminorms are bounded by those bounds.
* `TauCeti.Wkp.seminorm_restrictL_le`, `TauCeti.Wkp.seminorm_ofExponentLEL_le`,
  `TauCeti.Wkp.seminorm_lineDerivL_le`: monotonicity under subdomain restriction, Hölder scaling
  `μ(Ω) ^ (1/p - 1/q)` under exponent lowering, and componentwise bound under directional
  differentiation.
* `TauCeti.Wkp.diam_rpow_mul_seminorm_ofExponentLEL_le`: on a bounded domain in dimension `n`, the
  diameter-weighted seminorms `(diam Ω) ^ (j - n/p) |u|_{j,p}` grow by at most the factor
  `μ(B(0, 1)) ^ (1/p - 1/q)` when the exponent is lowered from `q` to `p`.
* `TauCeti.Wkp.norm_le_sum_seminorm`: the norm is at most the sum of the seminorms;
  `TauCeti.Wkp.norm_le_of_forall_pow_mul_seminorm_le`: bounds `δ ^ l |u|_{l,p} ≤ X` for every
  `l ≤ k` give `‖u‖ ≤ (k + 1) max(1, δ⁻¹) ^ k X`;
  `TauCeti.Wkp.norm_le_of_value_eq_lineDerivL`: the `W^{1,p}` norm of `∂_τ U` is at most
  `‖τ‖ (|U|_{1,p} + |U|_{2,p})`.
* `TauCeti.Wkp.norm_eq_sqrt_sum_seminorm_sq`, `TauCeti.Wkp.norm_le_sqrt_two_mul`,
  `TauCeti.Wkp.sqrt_le_sqrt_two_mul_norm`, `TauCeti.Wkp.tendsto_iff_forall_seminorm_sub`: exact
  `p = 2` identity, sharp `√2` norm comparisons for every `k` and `p`, and characterization of
  convergence via seminorms.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., §3.1.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  §§4.1–4.2.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open _root_.MeasureTheory TopologicalSpace
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega U : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### Sobolev seminorms -/

/-- The order-`j` Sobolev seminorm `|·|_{j,p}` on `W^{k,p}(Ω)` for `j ≤ k`, bundled as a Mathlib
`Seminorm` over `ℝ`. At order `0` it is the `Lᵖ` norm of the value; at order `j + 1` it is the `Lᵖ`
norm of the order-`(j + 1)` weak derivative `iteratedGradient j (toOrderL h u)`. -/
def seminorm (k : ℕ) : (j : ℕ) → j ≤ k → Seminorm ℝ (Wkp mu Omega p k)
  | 0, _ => (normSeminorm ℝ (Lp ℝ p (mu.restrict Omega))).comp
      (valueL (mu := mu) (Omega := Omega) (p := p) k).toLinearMap
  | j + 1, h => (normSeminorm ℝ (Lp (IteratedGradient E j) p (mu.restrict Omega))).comp
      ((iteratedGradientL (mu := mu) (Omega := Omega) (p := p) j).comp
        (toOrderL (mu := mu) (Omega := Omega) (p := p) h)).toLinearMap

/-- The order-zero Sobolev seminorm is the pullback of the `Lᵖ` norm along `valueL k`. -/
theorem seminorm_zero (k : ℕ) (h : 0 ≤ k) :
    seminorm (mu := mu) (Omega := Omega) (p := p) k 0 h =
      (normSeminorm ℝ (Lp ℝ p (mu.restrict Omega))).comp
        (valueL (mu := mu) (Omega := Omega) (p := p) k).toLinearMap :=
  (rfl)

/-- The order-`(j + 1)` Sobolev seminorm is the pullback of the `Lᵖ` norm along
`(iteratedGradientL j).comp (toOrderL h)`. -/
theorem seminorm_succ (k j : ℕ) (h : j + 1 ≤ k) :
    seminorm (mu := mu) (Omega := Omega) (p := p) k (j + 1) h =
      (normSeminorm ℝ (Lp (IteratedGradient E j) p (mu.restrict Omega))).comp
        ((iteratedGradientL (mu := mu) (Omega := Omega) (p := p) j).comp
          (toOrderL (mu := mu) (Omega := Omega) (p := p) h)).toLinearMap :=
  (rfl)

/-- Evaluating the order-zero seminorm gives the `Lᵖ` norm of `value k u`. -/
@[simp]
theorem seminorm_zero_apply (k : ℕ) (h : 0 ≤ k) (u : Wkp mu Omega p k) :
    seminorm k 0 h u = ‖value k u‖ := by
  rw [seminorm_zero, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
    valueL_apply]

/-- On `W^{0,p}(Ω) = Lᵖ(Ω)`, the order-zero Sobolev seminorm is `normSeminorm`. -/
@[simp]
theorem seminorm_zero_zero (h : 0 ≤ 0) :
    seminorm (mu := mu) (Omega := Omega) (p := p) 0 0 h =
      normSeminorm ℝ (Lp ℝ p (mu.restrict Omega)) := by
  ext u
  rw [seminorm_zero_apply, value_zero, coe_normSeminorm]

/-- Evaluating the order-`(j + 1)` seminorm gives the `Lᵖ` norm of
`iteratedGradient j (toOrderL h u)`. -/
@[simp]
theorem seminorm_succ_apply (k j : ℕ) (h : j + 1 ≤ k) (u : Wkp mu Omega p k) :
    seminorm k (j + 1) h u = ‖iteratedGradient j (toOrderL h u)‖ := by
  rw [seminorm_succ, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, iteratedGradientL_apply]

/-- Evaluating the top seminorm on `W^{k+1,p}(Ω)` gives the `Lᵖ` norm of `iteratedGradient k u`. -/
theorem seminorm_succ_self_apply (k : ℕ) (h : k + 1 ≤ k + 1) (u : Wkp mu Omega p (k + 1)) :
    seminorm (k + 1) (k + 1) h u = ‖iteratedGradient k u‖ := by
  rw [seminorm_succ_apply, toOrderL_self, ContinuousLinearMap.id_apply]

/-- Pulling back the order-`i` seminorm along truncation `toOrderL h₂` gives the order-`i` seminorm
on the higher-order space. -/
@[simp]
theorem seminorm_comp_toOrderL {i j k : ℕ} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (seminorm (mu := mu) (Omega := Omega) (p := p) j i h₁).comp (toOrderL h₂).toLinearMap =
      seminorm k i (h₁.trans h₂) := by
  ext u
  cases i with
  | zero => simp
  | succ i =>
      simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, seminorm_succ_apply]
      rw [toOrderL_toOrderL]

/-- Order truncation preserves all seminorms up to the truncated order. -/
@[simp]
theorem seminorm_toOrderL {i j k : ℕ} (h₁ : i ≤ j) (h₂ : j ≤ k) (u : Wkp mu Omega p k) :
    seminorm j i h₁ (toOrderL h₂ u) = seminorm k i (h₁.trans h₂) u := by
  rw [← ContinuousLinearMap.coe_coe, ← Seminorm.comp_apply, seminorm_comp_toOrderL]

/-- Forgetting the highest derivative preserves every lower-order seminorm. -/
@[simp]
theorem seminorm_lowerOrder {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p (k + 1)) :
    seminorm k j h (lowerOrder k u) = seminorm (k + 1) j (Nat.le_succ_of_le h) u := by
  rw [← lowerOrderL_apply, ← toOrderL_le_succ k (Nat.le_succ k), seminorm_toOrderL]

/-- Componentwise Sobolev seminorm bound for `lineDerivL`: for every `j ≤ k`,
`|∂ᵥ u|_{j,p} ≤ ‖v‖ * |u|_{j+1,p}`. -/
theorem seminorm_lineDerivL_le (v : E) {j k : ℕ} (h : j ≤ k)
    (u : Wkp mu Omega p (k + 1)) :
    seminorm k j h (lineDerivL v k u) ≤
      ‖v‖ * seminorm (k + 1) (j + 1) (Nat.succ_le_succ h) u := by
  cases j with
  | zero =>
      rw [seminorm_zero_apply, seminorm_succ_apply, ← value_toOrderL h,
        toOrderL_lineDerivL, value_zero]
      exact norm_lineDerivL_zero_apply_le v _
  | succ j =>
      rw [seminorm_succ_apply, seminorm_succ_apply, toOrderL_lineDerivL]
      exact norm_iteratedGradient_lineDerivL_le v j _

/-! ### Comparison between the Sobolev norm and the seminorms -/

/-! ### Concrete checks -/

end TauCeti.Wkp
