/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Measure.Atlas of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure.Differentiable
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Null sets and almost everywhere in charts of the maximal atlas

Let `M` be a manifold, possibly with boundary or corners, modelled on a finite-dimensional real
normed space `E`. Null sets of `M` (`TauCeti.IsNullSet`) and the almost-everywhere filter
`TauCeti.Manifold.ae I M` can be read in charts of the maximal atlas rather than only in the
preferred charts: the image of a null set in any chart of the `C¹` maximal atlas is null for every
additive Haar measure, and a set is null as soon as its images in the charts of a countable `C¹`
atlas are null for one additive Haar measure. No Lindelöf or second countability assumption on `M`
is needed.

## Main results

* `TauCeti.isNullSet_iff_of_isAddHaarMeasure`, `TauCeti.Manifold.ae_iff_of_isAddHaarMeasure`: one
  additive Haar measure on the model suffices to test nullity, and almost everywhere, in the
  preferred charts.
* `TauCeti.IsNullSet.measure_extend_image_eq_zero`,
  `TauCeti.isNullSet_iff_measure_extend_image_eq_zero`, `TauCeti.Manifold.ae_extend_of_ae`: null
  sets, and almost everywhere, are read in a chart of the `C¹` maximal atlas.
* `TauCeti.isNullSet_iff_of_iUnion_source_eq_univ`,
  `TauCeti.Manifold.ae_iff_of_iUnion_source_eq_univ`: nullity, and almost everywhere, are tested
  in the charts of a countable `C¹` atlas, for one additive Haar measure.
* `TauCeti.Manifold.ae_modelWithCornersSelf`: on the model space itself, the almost-everywhere
  filter is that of any additive Haar measure.
-/

public section

open Filter _root_.MeasureTheory Module Set
open scoped Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I 1 M] {e : OpenPartialHomeomorph M H}

/-- The image of a null set in a chart of the `C¹` maximal atlas is null for every additive Haar
measure on the finite-dimensional model. -/
theorem IsNullSet.measure_extend_image_eq_zero {s : Set M} (hs : IsNullSet I s)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (e.extend I '' (s ∩ e.source)) = 0 := by
  -- The source of `e` is second countable, so countably many preferred charts cover it.
  have := I.secondCountableTopology
  have := e.secondCountableTopology_source
  obtain ⟨t, htc, -, hcover⟩ := (isLindelof_iff_lindelofSpace (s := e.source)).2 inferInstance
    |>.elim_nhds_subcover (fun x : M ↦ (chartAt H x).source) fun x _ ↦ chart_source_mem_nhds H x
  have hst : s ∩ e.source = ⋃ x ∈ t, s ∩ e.source ∩ (chartAt H x).source := by
    rw [← inter_iUnion₂, eq_comm, inter_eq_left]
    exact inter_subset_right.trans hcover
  rw [hst, image_iUnion₂]
  refine (measure_biUnion_null_iff htc).2 fun x _ ↦ ?_
  -- In the chart at `x`, the piece is the image of a null set of the model under a coordinate
  -- change.
  have hA : s ∩ e.source ∩ (chartAt H x).source ⊆ (extChartAt I x).source := by
    rw [extChartAt_source]
    exact inter_subset_right
  rw [← (extChartAt I x).symm_image_image_of_subset_source hA, image_image]
  refine (isNullSet_modelWithCornersSelf_iff μ).1 <|
    ((isNullSet_modelWithCornersSelf_iff μ).2 ?_).image_of_mdifferentiableOn le_rfl ?_
  · refine measure_mono_null (image_mono ?_) (hs.chartwise x μ)
    exact fun y hy ↦ ⟨hy.1.1, hA hy⟩
  · refine (e.mdifferentiableOn_extend he).comp ((mdifferentiableOn_extChartAt_symm (x := x)).mono
      (image_subset_iff.2 fun y hy ↦ (extChartAt I x).map_source (hA hy))) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, (extChartAt I x).left_inv (hA hy)]
    exact hy.1.2

/-- A subset of the source of a chart of the `C¹` maximal atlas is null when its image in the
chart is null for one additive Haar measure on the finite-dimensional model. -/
theorem isNullSet_of_measure_extend_image_eq_zero {s : Set M} (hsub : s ⊆ e.source)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : μ (e.extend I '' s) = 0) : IsNullSet I s := by
  have hsub' : s ⊆ (e.extend I).source := by rwa [OpenPartialHomeomorph.extend_source]
  rw [← (e.extend I).symm_image_image_of_subset_source hsub']
  exact ((isNullSet_modelWithCornersSelf_iff μ).2 hs).image_of_mdifferentiableOn le_rfl
    ((mdifferentiableOn_extend_symm he).mono (image_subset_iff.2 fun _ hx ↦
      (e.extend I).map_source (hsub' hx)))

end TauCeti
