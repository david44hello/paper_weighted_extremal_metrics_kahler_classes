/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Measure.PositiveDensity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure.Chart.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Positive continuous density measures on a manifold

A measure `μ` on a manifold `M` is a *positive continuous density measure* when, read in every
preferred chart, it is Haar measure on the model weighted by a strictly positive continuous
function: the pushforward of `μ` restricted to the source of `extChartAt I x` is
`w_x(y) dν(y)` on the chart target, with `w_x` continuous and positive there. Riemannian volume
measures of continuous metrics are examples (`TauCeti.isPositiveDensityMeasure_riemannianVolume`),
and so is any such measure reweighted by a strictly positive continuous function on `M`. No metric
and no orientation enters the definition.

These measures are the integration measures of first-order analysis on manifolds without a
preferred metric. Each is locally finite and positive on nonempty open sets. On a Lindelöf
manifold they agree on every measure-zero question: their null sets are exactly the chartwise null
sets `TauCeti.IsNullSet`, so their almost-everywhere filters all agree with
`TauCeti.Manifold.ae I M`.
Integrals do depend on the choice, but on a second countable manifold any two of them differ by a
strictly positive continuous weight.

The general facts about chart pushforwards used here are in
`TauCeti.Geometry.Manifold.Measure.Chart.Basic`.

Like `TauCeti.IsNullSet`, the definition asks for a density with respect to every additive Haar
measure on the model. One Haar measure suffices
(`TauCeti.isPositiveDensityMeasure_iff_of_isAddHaarMeasure`), since two of them differ by a
positive constant factor.

## Main definitions

* `TauCeti.IsPositiveDensityMeasure I μ`: in every preferred chart, `μ` has a strictly positive
  continuous density with respect to every additive Haar measure on the model.

## Main results

* `TauCeti.IsPositiveDensityMeasure.exists_density`: the chart densities with respect to an
  additive Haar measure on the model.
* `TauCeti.isPositiveDensityMeasure_iff_of_isAddHaarMeasure`: one additive Haar measure on the
  model suffices to test the definition.
* `TauCeti.IsPositiveDensityMeasure.measure_eq_zero_iff_image_of_subset`: a subset of a chart
  source is `μ`-null exactly when its image in the chart is Haar-null.
* `TauCeti.IsPositiveDensityMeasure.isNullSet_iff_measure_eq_zero`,
  `TauCeti.IsPositiveDensityMeasure.ae_eq`: on a Lindelöf manifold, the `μ`-null sets are the
  chartwise null sets, so `ae μ = TauCeti.Manifold.ae I M`.
* `TauCeti.IsPositiveDensityMeasure.isLocallyFiniteMeasure`,
  `TauCeti.IsPositiveDensityMeasure.isOpenPosMeasure`: such a measure is locally finite and
  positive on nonempty open sets.
* `TauCeti.IsPositiveDensityMeasure.withDensity`: reweighting by a strictly positive continuous
  function on `M` gives another positive continuous density measure.
* `TauCeti.IsPositiveDensityMeasure.exists_eq_withDensity`: conversely, on a second countable
  manifold any two positive continuous density measures differ by a strictly positive continuous
  weight, `μ' = ρ μ`.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (positive absolutely
  continuous Radon measures on a manifold, whose null sets are the chartwise null sets).
-/

public section

open _root_.MeasureTheory Set
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] {μ : Measure M}

variable (I) in
/-- A measure on a manifold is a *positive continuous density measure* when in every preferred
chart it reads as every additive Haar measure `ν` on the model weighted by a strictly positive
continuous function: the pushforward by `extChartAt I x` of `μ` restricted to the chart source is
`ν` restricted to the chart target, with a density `y ↦ w y` that is continuous and positive on
the target. -/
def IsPositiveDensityMeasure (μ : Measure M) : Prop :=
  ∀ x : M, ∀ (ν : Measure E) [ν.IsAddHaarMeasure], ∃ w : E → ℝ,
    ContinuousOn w (extChartAt I x).target ∧ (∀ y ∈ (extChartAt I x).target, 0 < w y) ∧
    (μ.restrict (extChartAt I x).source).map (extChartAt I x) =
      (ν.restrict (extChartAt I x).target).withDensity fun y ↦ ENNReal.ofReal (w y)

/-- **Haar independence.** A measure on a manifold with a finite-dimensional model is a positive
continuous density measure as soon as it has strictly positive continuous chart densities with
respect to one additive Haar measure on the model. -/
theorem isPositiveDensityMeasure_iff_of_isAddHaarMeasure [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    IsPositiveDensityMeasure I μ ↔ ∀ x : M, ∃ w : E → ℝ,
      ContinuousOn w (extChartAt I x).target ∧ (∀ y ∈ (extChartAt I x).target, 0 < w y) ∧
      (μ.restrict (extChartAt I x).source).map (extChartAt I x) =
        (ν.restrict (extChartAt I x).target).withDensity fun y ↦ ENNReal.ofReal (w y) := by
  refine ⟨fun hμ x ↦ hμ x ν, fun h x ν' _ ↦ ?_⟩
  obtain ⟨w, hwc, hwpos, hw⟩ := h x
  -- `ν = c • ν'` for a positive constant `c`, which is absorbed into the density.
  set c : ℝ≥0 := Measure.addHaarScalarFactor ν ν'
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν ν'
  refine ⟨fun y ↦ c * w y, continuousOn_const.mul hwc,
    fun y hy ↦ mul_pos (NNReal.coe_pos.2 hc) (hwpos y hy), ?_⟩
  rw [hw, Measure.isAddLeftInvariant_eq_smul ν ν', Measure.restrict_smul,
    ENNReal.smul_def, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  congr 1
  ext y
  simp [c, ENNReal.ofReal_mul (NNReal.coe_nonneg c)]

variable [BorelSpace M] [BorelSpace E]

/-! ### Charts and null sets -/

/-- A subset of the source of a preferred chart is null for a positive continuous density measure
exactly when its image in the chart is null for an additive Haar measure. The set need not be
measurable. -/
theorem IsPositiveDensityMeasure.measure_eq_zero_iff_image_of_subset
    (hμ : IsPositiveDensityMeasure I μ) {x : M} {s : Set M} (hsub : s ⊆ (extChartAt I x).source)
    (ν : Measure E) [ν.IsAddHaarMeasure] : μ s = 0 ↔ ν ((extChartAt I x) '' s) = 0 := by
  let e := extChartAt I x
  have hsrc : MeasurableSet e.source := (isOpen_extChartAt_source x).measurableSet
  obtain ⟨w, hwc, hwpos, hw⟩ := hμ x ν
  have htgt : MeasurableSet e.target := measurableSet_extChartAt_target x
  -- The density is positive on the target, so the chart measure has the null sets of `ν` there.
  have hzero : ∀ A ⊆ e.target, (μ.restrict e.source).map e A = 0 ↔ ν A = 0 := fun A hA ↦ by
    rw [hw, withDensity_apply_eq_zero' (f := fun y ↦ ENNReal.ofReal (w y))
      ((ENNReal.continuous_ofReal.comp_continuousOn hwc).aemeasurable htgt),
      Measure.restrict_apply' htgt]
    congr! 2
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.1.2, fun hy ↦ ⟨⟨(ENNReal.ofReal_pos.2 (hwpos y (hA hy))).ne', hy⟩, hA hy⟩⟩
  have himage : e '' s ⊆ e.target := e.image_source_eq_target ▸ image_mono hsub
  rw [← hzero _ himage]
  constructor
  · intro hs
    -- Enlarge `s` to a measurable null subset of the chart source.
    let t := toMeasurable μ s ∩ e.source
    have ht : MeasurableSet t := (measurableSet_toMeasurable μ s).inter hsrc
    have hst : s ⊆ t := fun y hy ↦ ⟨subset_toMeasurable μ s hy, hsub hy⟩
    refine measure_mono_null (image_mono hst) ?_
    rw [map_restrict_extChartAt_source_apply_image ht inter_subset_right]
    exact measure_mono_null inter_subset_left (by rwa [measure_toMeasurable])
  · intro hs
    have hle := Measure.le_map_apply ((continuousOn_extChartAt x).aemeasurable hsrc (μ := μ))
      (e '' s)
    rw [hs, nonpos_iff_eq_zero, Measure.restrict_apply' hsrc] at hle
    have hs' : s ⊆ e ⁻¹' (e '' s) ∩ e.source := fun y hy ↦ ⟨mem_image_of_mem e hy, hsub hy⟩
    exact measure_mono_null hs' hle

/-! ### Local finiteness and full support -/

/-- A positive continuous density measure is positive on nonempty open sets. -/
theorem IsPositiveDensityMeasure.isOpenPosMeasure [FiniteDimensional ℝ E]
    (hμ : IsPositiveDensityMeasure I μ) : μ.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    refine (measure_mono_null (inter_subset_left : U ∩ (extChartAt I x).source ⊆ U)).mt ?_
    rw [hμ.measure_eq_zero_iff_image_of_subset inter_subset_right Measure.addHaar]
    exact (measure_image_extChartAt_inter_source_pos hU ⟨x, hx, mem_extChartAt_source x⟩ _).ne'

/-- A positive continuous density measure is locally finite: near a point, its chart density is
bounded, so a small neighbourhood has finite measure. -/
theorem IsPositiveDensityMeasure.isLocallyFiniteMeasure [FiniteDimensional ℝ E]
    (hμ : IsPositiveDensityMeasure I μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨w, hwc, -, hw⟩ := hμ x Measure.addHaar
  obtain ⟨U, hUo, hxU, hUsub, hU⟩ :=
    exists_isOpen_setLIntegral_image_extChartAt_lt_top hwc (Measure.addHaar : Measure E)
  have hUm : MeasurableSet (extChartAt I x '' U) := hUo.measurableSet.image_extChartAt x hUsub
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  rwa [← map_restrict_extChartAt_source_apply_image hUo.measurableSet hUsub, hw,
    withDensity_apply _ hUm, Measure.restrict_restrict hUm,
    inter_eq_left.2 ((image_mono hUsub).trans (extChartAt I x).image_source_eq_target.subset)]

/-! ### Comparison of density measures -/

end TauCeti
