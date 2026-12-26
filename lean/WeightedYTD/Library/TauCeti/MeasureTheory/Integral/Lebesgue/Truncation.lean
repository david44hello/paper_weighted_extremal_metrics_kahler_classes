/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Lebesgue.Truncation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Prod.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1
-- `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` and
-- `Mathlib.MeasureTheory.Function.SpecialFunctions.Basic` are imported privately: they supply the
-- continuity and measurability of `x ↦ x ^ q` on `ℝ≥0∞` inside the proof of
-- `TauCeti.lintegral_rpow_le_of_forall_le`. `TauCeti.MeasureTheory.Integral.Prod.Basic` supplies
-- the measurability of set integrals along a jointly measurable relation, and
-- `TauCeti.MeasureTheory.Integral.Lebesgue.Indicator` the `q`-th power of an indicator.

/-!
# Lebesgue integrals of truncations

The truncations `min f M` of a function `f : α → ℝ≥0∞` at finite levels `M` increase to `f`, so by
monotone convergence their Lebesgue integrals tend to that of `f` as `M → ∞`. Neither `f` nor its
integral needs to be finite.

A function `f : α → ℝ≥0∞` of finite Lebesgue integral exceeds a large constant `M` only by an
amount of small integral: `∫⁻ x, f x - M ∂μ → 0` as `M → ∞`. The excess and the truncation
`min f M` add up to `f`, so by superadditivity of the integral the integral of the excess is at
most `∫⁻ f - ∫⁻ min f M`, which tends to `0` by monotone convergence for the truncations.

Cutting the truncations off outside the sets spanning a σ-finite measure also makes every
power of them integrable, so a bound on `∫⁻ φ ^ q` proved for all `φ ≤ G` with `∫⁻ φ ^ q`
finite passes to `∫⁻ G ^ q`. This is the usual way to divide an inequality by a power of the
quantity being estimated.

A bound on `∫⁻ V_n² u` for the bounded truncations `V_n = W / (1 + W / (n + 1))` of a real weight
`W` passes to `W` itself by Fatou's lemma, since `V_n → W` pointwise.

## Main statements

* `TauCeti.tendsto_lintegral_min_atTop`: `∫⁻ x, min (f x) M ∂μ → ∫⁻ x, f x ∂μ` as `M → ∞`.
* `TauCeti.tendsto_lintegral_tsub_atTop`: the integral of the excess of `f` over the constant `M`
  tends to `0` as `M → ∞`.
* `TauCeti.lintegral_enorm_rpow_eq_setLIntegral`: the `q`-th power integral of a truncation to a
  measurable set is the truncated integral.
* `TauCeti.lintegral_rpow_le_of_forall_le`: a bound on `∫⁻ φ ^ q` for the measurable `φ ≤ G` with
  `∫⁻ φ ^ q` finite is a bound on `∫⁻ G ^ q`.
* `TauCeti.measurable_rpow_mul_setLIntegral_lt`, `TauCeti.measurable_rpow_mul_setLIntegral_le`:
  the weighted upper and lower truncated integrals of `f ^ q` are measurable in the height.
* `TauCeti.lintegral_ofReal_sq_mul_le_of_forall_lintegral_div_one_add_mul_le`: Fatou's lemma for
  the truncated weights `W / (1 + W / (n + 1))`.
* `TauCeti.measurableSet_ofReal_mul_rpow_lt`, `TauCeti.measurableSet_le_ofReal_mul_rpow`: the
  regions of `ℝ × α` above and up to the graph of a height `c * t ^ γ` are measurable.
* `TauCeti.measurable_ofReal_rpow_mul_setLIntegral_rpow`: a power-weighted power of the truncated
  integrals of `f ^ pᵢ` along a jointly measurable relation is measurable in the parameter.
-/

public section

namespace TauCeti

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The `q`-th power integral of a truncation of `f` is a truncated integral of `‖f‖ ^ q`. -/
theorem lintegral_enorm_rpow_eq_setLIntegral {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] {q : ℝ} {f g : α → E} {R : Set α} (hR : MeasurableSet R)
    (hg : g =ᵐ[μ] R.indicator f) (hq : 0 < q) :
    ∫⁻ x, ‖g x‖ₑ ^ q ∂μ = ∫⁻ x in R, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator hR]
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx, eNorm_indicator_rpow R f hq]

/-- The region of `ℝ × α` above the graph of the height `c * t ^ γ` is measurable. -/
theorem measurableSet_ofReal_mul_rpow_lt {f : α → ℝ≥0∞} (hf : Measurable f) (c γ : ℝ) :
    MeasurableSet {z : ℝ × α | ENNReal.ofReal (c * z.1 ^ γ) < f z.2} :=
  measurableSet_lt ((measurable_fst.pow_const γ).const_mul c).ennreal_ofReal
    (hf.comp measurable_snd)

/-- The region of `ℝ × α` up to the graph of the height `c * t ^ γ` is measurable. -/
theorem measurableSet_le_ofReal_mul_rpow {f : α → ℝ≥0∞} (hf : Measurable f) (c γ : ℝ) :
    MeasurableSet {z : ℝ × α | f z.2 ≤ ENNReal.ofReal (c * z.1 ^ γ)} :=
  measurableSet_le (hf.comp measurable_snd)
    ((measurable_fst.pow_const γ).const_mul c).ennreal_ofReal

/-- A power weight `t ^ s` times a power of the truncated integrals `∫⁻ x in {x | R t x}, f x ^ pᵢ`
is measurable in `t` when the truncating relation is jointly measurable. -/
theorem measurable_ofReal_rpow_mul_setLIntegral_rpow [SFinite μ] {f : α → ℝ≥0∞}
    {R : ℝ → α → Prop} (hR : MeasurableSet {z : ℝ × α | R z.1 z.2}) (hf : AEMeasurable f μ)
    (s pᵢ r : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ s) * (∫⁻ x in {x | R t x}, f x ^ pᵢ ∂μ) ^ r :=
  (measurable_id.pow_const s).ennreal_ofReal.mul
    ((measurable_setLIntegral_of_measurableSet hR (hf.pow_const pᵢ)).pow_const r)

end TauCeti
