/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.InfiniteSum of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.ContinuousMap.CompactlySupported

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Infinite sums in `Lᵖ`: pointwise behaviour and absolutely convergent series in `L^r`

If a family `u` in `Lᵖ` has sum `v` in the `Lᵖ` norm, then `‖v x‖ₑ ≤ ∑' i, ‖u i x‖ₑ` at almost
every point. Unlike `MeasureTheory.Lp.hasSum_coeFn_tsum`, this needs neither a countable index
type nor summability of the norms `‖u i‖`: it only uses that some sequence of finite partial sums
converges to `v` almost everywhere. A typical use is a sum of functions with disjoint supports in
`L²`, whose norms are square-summable but need not be summable.

Countably many integrable functions with summable `L¹` norms have an absolutely convergent
pointwise series at almost every point.

Conversely, a series `∑ᵢ xᵢ` of `Lᵖ` functions whose `L^r` seminorms are summable has a sum `v` in
the Banach space `L^r`, even though the `xᵢ` are a priori elements of a different space `Lᵖ`, and
the tails of the series obey `‖v - ∑_{i ∈ s} xᵢ‖_{L^r} ≤ ∑_{i ∉ s} ‖xᵢ‖_{L^r}`.

For `1 ≤ p < ∞`, cutting an `Lᵖ` function off to countably many pairwise disjoint measurable pieces
covering almost every point where it does not vanish decomposes it as a sum in `Lᵖ`, by dominated
convergence.

## Main declarations

* `MeasureTheory.Lp.ae_enorm_le_tsum_enorm_of_hasSum`: the pointwise bound.
* `MeasureTheory.Lp.ae_eq_of_hasSum_of_ae_hasSum`: for a countable family, the sum in `Lᵖ`
  agrees almost everywhere with the pointwise sum, wherever the latter exists.
* `MeasureTheory.Lp.ae_hasSum_of_hasSum`: for a countable family in `Lᵖ` with sum `v` and
  summable `Lᵖ` norms, the pointwise series converges absolutely to `v` almost everywhere.
* `MeasureTheory.ae_summable_norm_of_summable_integral_norm`: countably many integrable functions
  with summable `L¹` norms have an almost everywhere absolutely convergent pointwise series.
* `MeasureTheory.ae_summable_of_summable_integral`: the same for almost everywhere nonnegative real
  functions with summable integrals.
* `MeasureTheory.exists_eLpNorm_sub_sum_le_tsum_compl`: a series of `Lᵖ` functions whose `L^r`
  seminorms are summable has a sum in `L^r`, with the tail bound
  `‖v - ∑_{i ∈ s} xᵢ‖_{L^r} ≤ ∑_{i ∉ s} ‖xᵢ‖_{L^r}`.
* `MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum`: a sum in `L^r` agrees almost
  everywhere with a limit in `Lᵖ` of partial sums along an exhausting sequence of finite sets.
* `MeasureTheory.MemLp.hasSum_toLp_indicator`: for `1 ≤ p < ∞`, a function in `Lᵖ` is the sum in
  `Lᵖ` of its cut-offs to countably many disjoint pieces covering almost every point of its
  support.
* `CompactlySupportedContinuousMap.ae_hasSum_of_hasSum_toLp`: for a countable family of compactly
  supported continuous functions whose `Lᵖ` classes sum to `v` with summable `Lᵖ` norms, the
  pointwise series converges absolutely to `v` almost everywhere.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

namespace Lp

variable {α E κ : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a family `u` in `Lᵖ` has sum `v`, then at almost every point the extended norm of `v` is at
most the sum of the extended norms of the `u i`. -/
theorem ae_enorm_le_tsum_enorm_of_hasSum {u : κ → Lp E p μ} {v : Lp E p μ} (h : HasSum u v) :
    ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ ∑' i, ‖u i x‖ₑ := by
  -- A summable family in the metric space `Lᵖ` has countable support, so we may sum over it.
  have := h.summable.countable_support.to_subtype
  obtain ⟨S, -, hS⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hasSum_subtype_support.2 h)).exists_seq_tendsto_ae'
  have hsum : ∀ᵐ x ∂μ, ∀ n, (⇑(∑ i ∈ S n, u i) : α → E) x = ∑ i ∈ S n, u i x :=
    ae_all_iff.2 fun n => coeFn_fun_finsetSum (S n) _
  filter_upwards [hS, hsum] with x hx hxsum
  refine le_of_tendsto' (continuous_eNorm.tendsto _ |>.comp hx) fun n => ?_
  simp only [Function.comp_apply, hxsum n]
  exact (eNorm_sum_le _ _).trans <| (_root_.sum_le_tsum _).trans <|
    tsum_comp_le_tsum_of_injective Subtype.val_injective fun i => ‖u i x‖ₑ

end Lp

variable {α ι F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  {p r : ℝ≥0∞} [Fact (1 ≤ r)]

end MeasureTheory

