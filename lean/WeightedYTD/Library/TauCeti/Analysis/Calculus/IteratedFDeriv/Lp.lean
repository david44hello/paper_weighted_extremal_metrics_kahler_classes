/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.IteratedFDeriv.Lp of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.Support
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Precomposition
import Mathlib.Analysis.LocallyConvex.Polar
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Iterated derivative seminorms: linear changes of variables and the Euclidean Hessian

Composing a vector-valued function with a linear automorphism `e` multiplies the `Lᵖ` seminorm
of its `i`-th derivative by at most `‖e‖ ^ i * |det e|^(-1 / p)`. The estimate compares a set
with its preimage under `e`, works against any additive Haar measure on a finite-dimensional
real normed space, and requires no differentiability of the function. Only the derivative of
the composite must be a.e. strongly measurable on the preimage. Against any measure, the `i`-th
derivative of `f ∘ e` is in `Lᵖ` exactly when that of `f` read through `e` is, and their real
`Lᵖ` norms differ by at most the factors `‖e‖ ^ i` and `‖e⁻¹‖ ^ i`
(`ContinuousLinearEquiv.memLp_iteratedFDeriv_comp_right_iff`,
`ContinuousLinearEquiv.lpNorm_iteratedFDeriv_comp_right_le`,
`ContinuousLinearEquiv.lpNorm_iteratedFDeriv_le_pow_mul_lpNorm_iteratedFDeriv_comp_right`).

For a finite-dimensional real normed space it also records finiteness and change-of-variables
bounds for iterated derivatives of a `Cᵏ` function on bounded sets. The `Lᵖ` norm of `Dᵏu` on a
bounded measurable set whose closure lies where `u` is `Cᵏ` is finite
(`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_ne_top_of_closure_subset`), in particular the `L²`
norm of `D²u` on a thickening of a bounded set
(`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_two_thickening_ne_top`). For any measurable set
`T`, the `L²` norm of `D²(u ∘ e)` on a subset of `e ⁻¹' T` is controlled by that of `D²u` on `T`,
through the ellipticity constants of `e`
(`MeasureTheory.Measure.toReal_eLpNorm_iteratedFDeriv_two_comp_le`).

On a finite-dimensional inner product space with an additive Haar measure, the Hessian of a
function supported in a closed ball, continuous on a measurable set `s` and with all second partial
derivatives along an orthonormal basis bounded by `B` on `s`, is in `Lᵖ` on `s`, with norm at most
the `1/p`-th power of the measure of the ball times `(card ι)² B`
(`Measure.memLp_and_toReal_eLpNorm_iteratedFDeriv_two_le_of_support_subset_closedBall`).

The iterated derivatives of order at most `k` of a compactly supported `C^k` function are in every
`Lᵖ`, also when evaluated on fixed directions (`ContDiff.memLp_iteratedFDeriv_of_hasCompactSupport`,
`ContDiff.memLp_iteratedFDeriv_apply_of_hasCompactSupport`). On a proper space, those of a `C^k`
function are in every `Lᵖ` of a measure restricted to a bounded set of finite measure
(`ContDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top`), and those of sums,
differences and constant multiples of `C^k` functions are in `Lᵖ` when those of the functions are
(`ContDiff.memLp_iteratedFDeriv_add`, `ContDiff.memLp_iteratedFDeriv_sub`,
`MeasureTheory.MemLp.iteratedFDeriv_const_smul`). For a continuous bilinear map `B`,
the Leibniz rule and Hölder's inequality bound the `Lᵖ` norm of `D^k (B (u, v))` by a binomial sum
of products of `Lᵠ` norms of `D^i u` and `Lʳ` norms of `D^(k-i) v`
(`ContinuousLinearMap.eLpNorm_iteratedFDeriv_le_of_bilinear`). The derivative of the `k`-th
derivative has the `Lᵖ` norm of the `(k + 1)`-th derivative, for any function and any measure
(`TauCeti.eLpNorm_fderiv_iteratedFDeriv`, `TauCeti.lpNorm_fderiv_iteratedFDeriv`), so the
derivatives of a directional derivative `y ↦ Df(y) v` are in `Lᵖ` with those of `f`
(`MeasureTheory.MemLp.iteratedFDeriv_fderiv_apply`), and the zeroth
derivative has the `Lᵖ` norm of the function and lies in `Lᵖ`, or is integrable, exactly when
the function does (`TauCeti.eLpNorm_iteratedFDeriv_zero`, `TauCeti.lpNorm_iteratedFDeriv_zero`,
`TauCeti.memLp_iteratedFDeriv_zero_iff`, `TauCeti.integrable_iteratedFDeriv_zero_iff`). If a
function and its derivative are in `Lᵖ`, so are its iterated derivatives through order one
(`TauCeti.memLp_iteratedFDeriv_le_one`).
-/

public section

namespace TauCeti

open _root_.MeasureTheory

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The zeroth derivative of a function has its `eLpNorm`, since the two differ by a linear
isometry equivalence. -/
@[simp]
theorem eLpNorm_iteratedFDeriv_zero (f : E → F) (p : ENNReal) (μ : Measure E) :
    eLpNorm (iteratedFDeriv 𝕜 0 f) p μ = eLpNorm f p μ := by
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_def]
  exact LinearIsometryEquiv.eLpNorm_comp _ _ p μ

/-- The zeroth derivative of a function has its `Lᵖ` norm, since the two differ by a linear
isometry equivalence. -/
theorem lpNorm_iteratedFDeriv_zero (f : E → F) (p : ENNReal) (μ : Measure E) :
    lpNorm (iteratedFDeriv 𝕜 0 f) p μ = lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_iteratedFDeriv_zero]

/-- The zeroth derivative of a function is in `Lᵖ` exactly when the function is, since the two
have the same `eLpNorm`. -/
theorem memLp_iteratedFDeriv_zero_iff {f : E → F} {p : ENNReal} {μ : Measure E} :
    MemLp (iteratedFDeriv 𝕜 0 f) p μ ↔ MemLp f p μ := by
  rw [iteratedFDeriv_zero_eq_comp]
  exact LipschitzWith.memLp_comp_iff_of_antilipschitz
    (continuousMultilinearCurryFin0 𝕜 E F).symm.lipschitzWith
    (continuousMultilinearCurryFin0 𝕜 E F).symm.antilipschitzWith (map_zero _)

end TauCeti

