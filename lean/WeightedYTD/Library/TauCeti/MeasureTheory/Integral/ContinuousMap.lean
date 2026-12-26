/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.ContinuousMap of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Average
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integrals of continuous functions on a compact space

Throughout, `X` is a compact space whose measurable sets include the open sets
(`OpensMeasurableSpace X`). On such a space, every continuous function is integrable against a
finite measure (`Continuous.integrable_of_compactSpace`, `ContinuousMap.integrable`), as is its
product with an integrable function against any measure
(`MeasureTheory.Integrable.mul_continuous_of_compactSpace`). When the finite measure is positive on
nonempty open sets, a continuous `u` with `∫ ⟪u, u⟫ dμ = 0` vanishes
(`Continuous.eq_zero_of_integral_inner_self_eq_zero`), and a pointwise bound
`u + v ≤ C (p + q)` between continuous real functions integrates to the same bound on integrals
(`TauCeti.integral_add_integral_le_mul_of_forall_le`). Integration against a finite
measure is Lipschitz, hence continuous, in the integrand for the sup norm on `C(X, E)`
(`MeasureTheory.Measure.lipschitzWith_integral_continuousMap`,
`TauCeti.continuous_integral_continuousMap`). This is what lets an identity between integrals
pass from a dense subset of `C(X, E)` to all of it. Consequently, integrating a jointly continuous
function of a parameter and of `x ∈ X` gives a continuous function of the parameter
(`TauCeti.continuous_parametric_integral_of_compactSpace`).

For `𝕜 = ℝ` or `ℂ`, integration against a finite measure is a positive linear functional on
`C(X, 𝕜)` (`ContinuousMap.integralPositiveLinearMap`), the compact-space, `𝕜`-valued counterpart of
Mathlib's `CompactlySupportedContinuousMap.integralPositiveLinearMap`. For `𝕜 = ℂ` it is a positive
functional on the commutative C⋆-algebra `C(X, ℂ)`, and a state when the measure is a probability
measure. In particular, integration against a probability measure concentrated on a compact set `K`
is a state on `C(K, 𝕜)` (`ContinuousMap.integralPositiveLinearMap_comap_subtypeVal_one`).

A `𝕜`-linear functional on `C(X, 𝕜)` that agrees with integration on real functions agrees with it
everywhere (`LinearMap.apply_eq_integral_of_forall_realToRCLike`), since every `f : C(X, 𝕜)` is
`re f + i im f`. This turns a Riesz–Markov–Kakutani measure of a real positive functional into a
representation of its complexification.

More generally, pairing `f : C(X, E)` through a continuous `𝕜`-bilinear map
`B : E →L[𝕜] F →L[𝕜] G` with an `L¹` weight `g : X → F` produces an integrable integrand against
any Borel-compatible measure `μ` (`ContinuousLinearMap.integrable_bilin_continuousMap_left`), and
`f ↦ ∫ x, B (f x) (g x) ∂μ` defines a continuous `𝕜`-linear operator
`ContinuousLinearMap.continuousMapIntegralCLM : C(X, E) →L[𝕜] G` of norm at most
`‖B‖ * ∫ x, ‖g x‖ ∂μ`.
-/

public section

open _root_.MeasureTheory Set
open scoped ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

section Integrable

/-- On a compact space, a continuous function is integrable against every finite measure. -/
theorem Continuous.integrable_of_compactSpace {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : Continuous f) {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

end Integrable


