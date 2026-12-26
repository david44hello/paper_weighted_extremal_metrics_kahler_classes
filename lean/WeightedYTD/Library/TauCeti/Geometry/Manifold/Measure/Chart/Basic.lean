/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Measure.Chart.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Support

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Measures read in the charts of a manifold

A measure `μ` on a manifold is read in the preferred chart at `x` as the pushforward by
`extChartAt I x` of `μ` restricted to the chart source. This file collects the basic facts about
these chart pushforwards, two estimates for measures on the model seen through a chart, and the
integral of a kernel read in a chart against a measure with a density in that chart.

It also integrates in an arbitrary chart `e : OpenPartialHomeomorph M E` in which `μ` reads as a
weighted measure `w(y) dν(y)` on the chart target: integrals over the chart source become weighted
integrals over the chart target, and functions supported in the preimage of a compact subset of
the target are integrable.

## Main results

* `TauCeti.map_restrict_extChartAt_source_apply_image`: the chart pushforward gives the chart
  image of a measurable subset of the source the measure of the subset.
* `TauCeti.setLIntegral_eq_setLIntegral_map_extChartAt`: lower integrals over a subset of a chart
  source are lower integrals in the chart against the chart pushforward, with no measurability
  assumption.
* `TauCeti.restrict_extChartAt_source_eq_of_map_eq`: two measures with the same chart pushforward
  agree on the chart source.
* `TauCeti.map_withDensity_restrict_extChartAt_source`: reweighting by a continuous function read
  in the chart multiplies a chart density by that function.
* `TauCeti.setIntegral_map_extChartAt`: the integral over a measurable subset `s` of a compact
  subset `K` of a chart source is the integral over the chart image of `K`, against the chart
  pushforward of the measure restricted to `s`, of the integrand read in the chart.
* `TauCeti.integral_eq_setIntegral_smul_extChartAt_symm`: the integral of a function supported in
  a chart source is the integral over the chart target of the function read in the chart, weighted
  by the chart density.
* `TauCeti.setIntegral_map_comap_withDensity_extChartAt`: integrals against a weighted coordinate
  measure carried to a chart source are weighted coordinate integrals.
* `TauCeti.measure_image_extChartAt_inter_source_pos`: the chart image of the part of an open set
  in the chart source has positive measure when that part is nonempty, even at boundary or corner
  points.
* `TauCeti.exists_isOpen_setLIntegral_image_extChartAt_lt_top`: a function continuous on the chart
  target has finite integral over the chart image of a small open neighbourhood of `x`.
* `TauCeti.integral_mul_eq_setIntegral_target`: if `μ` has the density `ρ` in a chart `e`,
  `K(x, y) = F(e x, e y)` on the product of the chart sources, `K` vanishes elsewhere, and `F(z, w)`
  vanishes for `w` outside a compact subset of the chart target, then
  `∫ K(x, y) u(y) dμ(y) = ∫_{e.target} ρ(w) F(e x, w) u(e⁻¹ w) dν(w)`.
* `OpenPartialHomeomorph.setIntegral_source_eq_setIntegral_target_smul`: for a measure that reads
  in a chart `e` as `w(y) dν(y)`, the integral over the chart source is computed in coordinates,
  `∫_{e.source} F dμ = ∫_{e.target} w(y) F(e⁻¹ y) dν(y)`.
* `OpenPartialHomeomorph.integral_eq_setIntegral_target_smul`: the same formula for the integral
  over `M` of a function continuous on the chart source and vanishing off it.
* `OpenPartialHomeomorph.integrable_of_support_subset_symm_image`: for such a measure, a function
  continuous on the chart source and supported in the preimage of a compact subset of the chart
  target is integrable.
* `OpenPartialHomeomorph.map_restrict_source_eq_map_comap`: the chart pushforward of a measure
  restricted to the chart source is the pushforward of its pullback to the source along the chart.
* `OpenPartialHomeomorph.aestronglyMeasurable_comp_symm_map_iff`: a function read in a chart is
  a.e.-strongly measurable for the chart pushforward exactly when it is on the chart source.
* `OpenPartialHomeomorph.integrable_comp_symm_map_iff`: a function read in a chart is integrable
  for the chart pushforward exactly when it is integrable on the chart source.
* `OpenPartialHomeomorph.aestronglyMeasurable_comp_symm_restrict_target` and
  `OpenPartialHomeomorph.integrableOn_target_smul_comp_symm`: for such a measure with a positive
  density, a function a.e.-strongly measurable, respectively integrable, on the chart source reads
  in the chart as an a.e.-strongly measurable function, respectively a weighted integrable function,
  on the chart target.
-/

public section

open _root_.MeasureTheory Set
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti

section ExtChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Measures on the model seen through a chart -/

/-- The chart image of the part of an open set `U` in the source of the preferred chart at `x`
has positive measure, when that part is nonempty, for every measure on the model that is positive
on nonempty open sets. This holds also at boundary or corner points, where the chart image need not
be open. -/
theorem measure_image_extChartAt_inter_source_pos {U : Set M} (hU : IsOpen U) {x : M}
    (hne : (U ∩ (extChartAt I x).source).Nonempty) (ν : Measure E) [ν.IsOpenPosMeasure] :
    0 < ν (extChartAt I x '' (U ∩ (extChartAt I x).source)) := by
  let e := extChartAt I x
  obtain ⟨z, hzU, hz⟩ := hne
  rw [inter_comm U, e.image_source_inter_eq', inter_comm]
  -- The chart image of `U ∩ e.source` contains `e z` in the closure of its interior.
  refine Measure.measure_pos_of_nonempty_interior _ (Nonempty.of_closure ⟨e z, ?_⟩)
  exact extChartAt_mem_closure_interior (I := I) (x₀ := x)
    (subset_closure (mem_interior_iff_mem_nhds.2 (hU.mem_nhds hzU))) hz

/-- A function continuous on the target of the preferred chart at `x` has finite integral, for a
measure on a finite-dimensional model that is finite on compact sets, over the chart image of a
small open neighbourhood of `x` in the chart source. -/
theorem exists_isOpen_setLIntegral_image_extChartAt_lt_top [FiniteDimensional ℝ E] {g : E → ℝ}
    {x : M} (hg : ContinuousOn g (extChartAt I x).target) (ν : Measure E)
    [IsFiniteMeasureOnCompacts ν] :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∫⁻ y in extChartAt I x '' U, ENNReal.ofReal (g y) ∂ν < ∞ := by
  let e := extChartAt I x
  have hxe : x ∈ e.source := mem_extChartAt_source x
  -- Near `e x` in the model, the function stays below `g (e x) + 1`.
  let V := {y | g y < g (e x) + 1} ∩ Metric.ball (e x) 1
  have hV : V ∈ 𝓝[range I] (e x) := by
    refine Filter.inter_mem ?_ (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos))
    rw [← nhdsWithin_extChartAt_target_eq' hxe]
    exact (hg (e x) (e.map_source hxe)).eventually_lt_const (lt_add_one _)
  have hU : e.source ∩ e ⁻¹' V ∈ 𝓝 x := Filter.inter_mem (extChartAt_source_mem_nhds' hxe)
    (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin hxe hV)
  refine ⟨interior (e.source ∩ e ⁻¹' V), isOpen_interior, mem_interior_iff_mem_nhds.2 hU,
    interior_subset.trans inter_subset_left, ?_⟩
  have himage : e '' interior (e.source ∩ e ⁻¹' V) ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset hz).2
  refine setLIntegral_lt_top_of_le_nnreal ?_ ⟨(g (e x) + 1).toNNReal, fun y hy ↦ ?_⟩
  · exact ((measure_mono (himage.trans inter_subset_right)).trans_lt measure_ball_lt_top).ne
  · exact ENNReal.ofReal_le_ofReal (himage hy).1.le

/-! ### Chart pushforwards of measures on the manifold -/

variable [MeasurableSpace M] [BorelSpace M] [BorelSpace E] {μ : Measure M}

/-- The pushforward of `μ` restricted to a chart source gives a measurable set of the model the
measure of its preimage in the chart source. -/
theorem map_restrict_extChartAt_source_apply (x : M) {A : Set E} (hA : MeasurableSet A) :
    (μ.restrict (extChartAt I x).source).map (extChartAt I x) A =
      μ ((extChartAt I x) ⁻¹' A ∩ (extChartAt I x).source) := by
  have hsrc : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt x).aemeasurable hsrc) hA,
    Measure.restrict_apply' hsrc]

/-- The pushforward of `μ` restricted to a chart source gives the coordinate image of a measurable
subset of the source the measure that `μ` gives the subset. -/
theorem map_restrict_extChartAt_source_apply_image {x : M} {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (extChartAt I x).source) :
    (μ.restrict (extChartAt I x).source).map (extChartAt I x) ((extChartAt I x) '' s) = μ s := by
  rw [map_restrict_extChartAt_source_apply x (hs.image_extChartAt x hsub),
    (extChartAt I x).injOn.preimage_image_inter hsub]

/-- **Integration in coordinates** against a weighted coordinate measure carried to a chart source:
pull `ν.withDensity ρ` back along the preferred chart at `x` and push it to `M`. Over a measurable
set `s`, the integral of `g` against this measure is the coordinate integral, over the image of
the part of `s` in the chart source, of `g` read in the chart weighted by `ρ`. No measurability or
integrability of `g` is needed. -/
theorem setIntegral_map_comap_withDensity_extChartAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x : M) (ν : Measure E) {ρ : E → ℝ≥0∞} {s : Set M} (hs : MeasurableSet s)
    (hρ : AEMeasurable ρ (ν.restrict (extChartAt I x '' (s ∩ (extChartAt I x).source))))
    (hρ_top : ∀ᵐ y ∂ν.restrict (extChartAt I x '' (s ∩ (extChartAt I x).source)), ρ y < ∞)
    (g : M → F) :
    ∫ z in s, g z ∂((ν.withDensity ρ).comap
        ((extChartAt I x).source.domRestrict (extChartAt I x))).map Subtype.val =
      ∫ y in extChartAt I x '' (s ∩ (extChartAt I x).source),
        (ρ y).toReal • g ((extChartAt I x).symm y) ∂ν := by
  set e := extChartAt I x
  -- `measurableEmbedding_extChartAt_restrict` is stated for the Borel σ-algebra of `E`.
  have hR : MeasurableEmbedding (e.source.domRestrict e) := by
    obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
    exact measurableEmbedding_extChartAt_restrict x
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source x).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  -- Read `g` on the chart source through the coordinate map `e`.
  have hg (μ : Measure e.source) : ∫ z, g z ∂μ =
      ∫ z, (fun y ↦ g (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp only [Set.domRestrict_apply, e.left_inv z.property])
  rw [hval.restrict_map, hval.integral_map, hR.restrict_comap, himage, hg]
  refine (hR.integral_map (fun y ↦ g (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    inter_eq_right.2 (himage ▸ image_subset_range _ _),
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ hρ_top _ hA]

end ExtChart

/-! ### Set integrals over a compact subset of a chart source -/

/-! ### Integrals against a measure with a density in a chart -/

end TauCeti

/-! ### Integrals read in a chart -/

