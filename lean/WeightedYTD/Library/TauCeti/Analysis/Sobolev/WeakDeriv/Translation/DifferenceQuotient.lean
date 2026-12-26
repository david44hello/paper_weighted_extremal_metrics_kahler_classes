/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Group.Integral
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.Translation
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.MinkowskiIntegral

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Increments and difference quotients of weakly differentiable functions

Let `E` be a finite-dimensional real vector space with an additive Haar measure `μ`, let `F` be a
real Banach space, and let `g : E → F` be the weak derivative of `f : E → F` in the direction
`h` on an open set `Ω`. If every segment `x + [0, 1] h` starting at a point `x` of an open set `V`
lies in `Ω`, then for almost every `x ∈ V` the increment of `f` along the segment is the integral
of `g` over it:

`f (x + h) - f x = ∫ r in 0..1, g (x + r • h)`.

This is the fundamental theorem of calculus along lines for weak derivatives, with no assumption on
the Banach space `F`. Minkowski's integral inequality turns it into the translation estimate

`‖f (· + h) - f‖_{Lᵖ(V)} ≤ ‖g‖_{Lᵖ(Ω)}`,  `1 ≤ p ≤ ∞`.

On the whole space, applied to the direction `t • v` with weak derivative `t • g`, it bounds every
difference quotient by the weak derivative:

`‖t⁻¹ • (f (· + t • v) - f)‖_p ≤ ‖g‖_p`.

This is the direction of the difference-quotient characterisation of Sobolev spaces that holds
for every Banach space `F`, including the endpoints `p = 1` and `p = ∞`; the converse direction
needs a geometric assumption on `F` and is not treated here. Its first step is, however: for a
locally integrable `f`, with no differentiability assumed, and a compactly supported `C¹`
function `φ`, the difference quotients of `f` paired with `φ` converge to the distributional
derivative,

`∫ φ • t⁻¹ • (f (· + t • v) - f) → -∫ ∂_v φ • f`  as `t → 0`.

## Proof

Fix a scalar test function `φ` on `V`. The function `Φ y = ∫ r in 0..1, φ (y - r • h)` is a test
function on `Ω` with `∂_h Φ = φ - φ (· - h)`
(`TauCeti.exists_testFunction_eq_intervalIntegral`). Testing the weak derivative with `Φ` and
using translation invariance of `μ` gives
`∫ φ x • (f (x + h) - f x) dx = ∫ Φ y • g y dy`, and Fubini's theorem with another translation
rewrites the right side as `∫ φ x • ∫ r in 0..1, g (x + r • h) dx`. The fundamental lemma of the
calculus of variations on `V` then gives the pointwise identity.

## Main declarations

* `TauCeti.HasWeakLineDerivOn.ae_restrict_comp_add_sub_eq_intervalIntegral`: the increment
  identity on an open set `V` whose segments `V + [0, 1] h` lie in `Ω`.
* `TauCeti.HasWeakLineDerivOn.ae_comp_add_sub_eq_intervalIntegral`,
  `TauCeti.HasWeakLineDerivOn.ae_comp_add_smul_sub_eq_intervalIntegral`: on the whole space,
  `f (x + h) - f x = ∫ r in 0..1, g (x + r • h)` and
  `f (x + t • v) - f x = ∫ s in 0..t, g (x + s • v)` for almost every `x`.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_restrict_comp_add_sub_le`: the local translation estimate.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_comp_add_sub_le`,
  `TauCeti.HasWeakLineDerivOn.eLpNorm_comp_add_smul_sub_le`: the whole-space translation
  estimates `‖f (· + h) - f‖_p ≤ ‖g‖_p` and `‖f (· + t • v) - f‖_p ≤ |t| ‖g‖_p`.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_inv_smul_comp_add_smul_sub_le`: difference quotients are
  bounded by the weak derivative.
* `TauCeti.integral_smul_inv_smul_sub_tendsto_neg_integral_lineDeriv_smul`: paired with a
  compactly supported `C¹` function, the difference quotients of a locally integrable function
  converge to its distributional derivative.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5.
* L. C. Evans, *Partial Differential Equations*, §5.8.2, Theorem 3.
-/

public section

noncomputable section

open _root_.MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped Distributions ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {h : E} {Ω V : Opens E}

/-! ### The increment identity -/

/-! ### Translation estimates and difference quotients -/

/-! ### Difference quotients and the distributional derivative -/

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Translation invariance moves the step of a difference quotient onto the test function:
`∫ φ • t⁻¹ • (f (· + t • v) - f) = ∫ t⁻¹ (φ (· - t • v) - φ) • f`. -/
theorem integral_smul_inv_smul_sub_eq [μ.IsAddRightInvariant] {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hf : LocallyIntegrable f μ)
    (v : E) (t : ℝ) :
    ∫ x, φ x • (t⁻¹ • (f (x + t • v) - f x)) ∂μ =
      ∫ y, (t⁻¹ * (φ (y - t • v) - φ y)) • f y ∂μ := by
  have h₀ : Integrable (fun y => φ y • f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport hφ hφc
  have h₁ : Integrable (fun y => φ (y - t • v) • f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport (hφ.comp (continuous_sub_right _))
      (hφc.comp_homeomorph (Homeomorph.subRight (t • v)))
  have h₂ : Integrable (fun x => φ x • f (x + t • v)) μ := by
    simpa using h₁.comp_add_right (t • v)
  have h₃ : ∫ x, φ x • f (x + t • v) ∂μ = ∫ y, φ (y - t • v) • f y ∂μ := by
    rw [← integral_add_right_eq_self (fun y => φ (y - t • v) • f y) (t • v)]
    simp
  calc ∫ x, φ x • (t⁻¹ • (f (x + t • v) - f x)) ∂μ
      = t⁻¹ • (∫ x, φ x • f (x + t • v) ∂μ - ∫ x, φ x • f x ∂μ) := by
        rw [← integral_sub h₂ h₀, ← integral_smul]
        simp_rw [smul_comm (φ _) t⁻¹, smul_sub]
    _ = ∫ y, (t⁻¹ * (φ (y - t • v) - φ y)) • f y ∂μ := by
        rw [h₃, ← integral_sub h₁ h₀, ← integral_smul]
        simp_rw [mul_smul, sub_smul]

omit [μ.IsAddHaarMeasure] in
/-- **Difference quotients converge to the distributional derivative.** If `f` is locally
integrable and `φ` is a compactly supported `C¹` function, then as `t → 0` with `t ≠ 0`,

`∫ φ • t⁻¹ • (f (· + t • v) - f) → -∫ ∂_v φ • f`.

No differentiability of `f` is assumed. -/
theorem integral_smul_inv_smul_sub_tendsto_neg_integral_lineDeriv_smul [μ.IsAddRightInvariant]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hf : LocallyIntegrable f μ) (v : E) :
    Tendsto (fun t : ℝ => ∫ x, φ x • (t⁻¹ • (f (x + t • v) - f x)) ∂μ) (𝓝[≠] 0)
      (𝓝 (-∫ x, lineDeriv ℝ φ x v • f x ∂μ)) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
  set K := cthickening ‖v‖ (tsupport φ)
  have hK : IsCompact K := hφc.isCompact.cthickening
  simp_rw [integral_smul_inv_smul_sub_eq hφ.continuous hφc hf, ← integral_neg, ← neg_smul]
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun y => L * ‖v‖ * ‖f y‖)
    (Eventually.of_forall fun t => ?_) ?_ ?_ (Eventually.of_forall fun y => ?_)
  · exact ((continuous_const.mul ((hφ.continuous.comp (continuous_sub_right _)).sub
      hφ.continuous)).aestronglyMeasurable).smul hf.aestronglyMeasurable
  · -- For `0 < |t| ≤ 1` the integrand is bounded by `L ‖v‖ ‖f‖` and vanishes off `K`.
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0) one_pos),
      self_mem_nhdsWithin] with t ht ht0
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hlip := hL.dist_le_mul (y - t • v) y
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs] at hlip
      have ht0' : |t| ≠ 0 := abs_ne_zero.2 ht0
      calc |t|⁻¹ * |φ (y - t • v) - φ y| * ‖f y‖
          ≤ |t|⁻¹ * (L * (|t| * ‖v‖)) * ‖f y‖ := by gcongr
        _ = L * ‖v‖ * ‖f y‖ := by field_simp
    · have hy₀ : y ∉ tsupport φ := fun h => hy (self_subset_cthickening _ h)
      have hy₁ : y - t • v ∉ tsupport φ := fun h => hy <|
        mem_cthickening_of_dist_le y _ _ _ h (by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg v) (abs_le.2 ht))
      simp [image_eq_zero_of_notMem_tsupport hy₀, image_eq_zero_of_notMem_tsupport hy₁,
        indicator_of_notMem hy]
  · exact IntegrableOn.integrable_indicator ((hf.integrableOn_isCompact hK).norm.const_mul _)
      hK.isClosed.measurableSet
  · -- The scalar difference quotients of `φ` converge to `-∂_v φ`.
    have hd : HasDerivAt (fun s : ℝ => φ (y + s • -v)) (lineDeriv ℝ φ y (-v)) 0 :=
      ((hφ.differentiable one_ne_zero y).lineDifferentiableAt).hasLineDerivAt
    have := (hd.tendsto_slope_zero).smul_const (f y)
    simp only [zero_add, zero_smul, sub_zero, smul_neg, ← sub_eq_add_neg, smul_eq_mul,
      lineDeriv_neg] at this
    exact this

end TauCeti
