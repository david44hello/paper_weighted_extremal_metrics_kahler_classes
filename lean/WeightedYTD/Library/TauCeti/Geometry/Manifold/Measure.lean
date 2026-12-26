/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Measure of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Boundary.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.LocallyNull

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Null sets on manifolds

This file defines chartwise nullity for subsets of a charted manifold, without installing a
measurable structure on the manifold itself.  The definition is independent of the choice of Haar
measure on the model and has the usual subset and countable-union closure properties. On a
manifold with a finite-dimensional model a null set has empty interior, so its complement is
dense; this is how Sard's theorem produces regular values. If the model is moreover nontrivial,
every countable set is null. With a finite-dimensional model, nullity is local
(`TauCeti.isNullSet_iff_forall_exists_nhds`): it can be checked on a neighbourhood of each point,
with no countability assumption on the manifold.

Nullity of an image `f '' s` under a map between manifolds can be checked on coordinate
expressions (`TauCeti.isNullSet_image_of_forall_addHaar_image_extChartAt`): when the source is
Lindelöf, it suffices that every coordinate expression
`extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm` sends the chart image of the points of `s` seen by
both charts to a Haar-null set. This is how Sard-type statements about maps between normed spaces
pass to manifolds. Likewise, for an open set `U ⊆ M` and an open partial homeomorphism `φ`, the
extended-chart domain `(φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U` differs from its interior only
along the Haar-null boundary of `range I`
(`OpenPartialHomeomorph.measure_diff_interior_extend_eq_zero`,
`OpenPartialHomeomorph.measure_restrict_interior_extend_eq`). Consequently a subset of an open set
on which a map `u` to another manifold is continuous is null once, for every pair of preferred
charts, almost every point of the interior of the chart overlap lies outside its chart image
(`TauCeti.isNullSet_of_forall_ae_extChartAt_symm_notMem`).
-/

public section

open Set
open _root_.MeasureTheory
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A set is null on a manifold when its image in every extended chart is null for every Haar
measure on the model.  This definition needs no measurable structure on the manifold itself. -/
def IsNullSet (I : ModelWithCorners ℝ E H) [MeasurableSpace E] [hE : BorelSpace E]
    (s : Set M) : Prop :=
  let _ : BorelSpace E := hE
  ∀ x : M, ∀ (μ : Measure E) [μ.IsAddHaarMeasure],
    μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0

/-- The chartwise characterization of `IsNullSet`. -/
theorem isNullSet_iff (I : ModelWithCorners ℝ E H) [MeasurableSpace E] [hE : BorelSpace E]
    (s : Set M) :
    IsNullSet I s ↔ ∀ x : M, ∀ (μ : Measure E) [μ.IsAddHaarMeasure],
      μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0 := by
  rfl

/-- The chartwise nullity statement for a null set at a point and Haar measure. -/
theorem IsNullSet.chartwise {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [BorelSpace E]
    {s : Set M} (hs : IsNullSet I s) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0 :=
  (isNullSet_iff I s).1 hs x μ

/-- A subset of a null set is null. -/
theorem IsNullSet.mono {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {s t : Set M} (ht : IsNullSet I t) (hst : s ⊆ t) : IsNullSet I s := by
  rw [isNullSet_iff] at ht ⊢
  intro x μ hμ
  apply measure_mono_null _ (ht x μ)
  exact image_mono (inter_subset_inter_left _ hst)

/-- A countable union of null sets is null. -/
theorem IsNullSet.iUnion {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {ι : Sort*} [Countable ι] {s : ι → Set M} (hs : ∀ i, IsNullSet I (s i)) :
    IsNullSet I (⋃ i, s i) := by
  rw [isNullSet_iff]
  intro x μ hμ
  rw [iUnion_inter, image_iUnion]
  exact measure_iUnion_null fun i ↦ (hs i).chartwise x μ

/-- A union of null sets indexed by a countable set is null. -/
theorem IsNullSet.biUnion {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {ι : Type*} {t : Set ι} (ht : t.Countable) {s : ι → Set M}
    (hs : ∀ i ∈ t, IsNullSet I (s i)) : IsNullSet I (⋃ i ∈ t, s i) := by
  have := ht.to_subtype
  rw [biUnion_eq_iUnion]
  exact IsNullSet.iUnion fun i ↦ hs i i.property

/-- **Nullity is local.** On a manifold with a finite-dimensional model, a set is null exactly
when each of its points has a neighbourhood meeting it in a null set. No countability assumption
on the manifold is needed, since each chart source is second countable. -/
theorem isNullSet_iff_forall_exists_nhds {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set M} :
    IsNullSet I s ↔ ∀ x ∈ s, ∃ U ∈ 𝓝 x, IsNullSet I (s ∩ U) := by
  refine ⟨fun hs x _ ↦ ⟨univ, Filter.univ_mem, by rwa [inter_univ]⟩, fun h ↦ ?_⟩
  choose! U hU hsU using h
  have := I.secondCountableTopology
  refine (isNullSet_iff I s).2 fun x₀ μ _ ↦ ?_
  have := (chartAt H x₀).secondCountableTopology_source
  -- The part of `s` in the chart source is Lindelöf, so its image is null once it is locally so.
  have hL : IsLindelof ((chartAt H x₀).source ∩ s) := by
    simpa only [Subtype.image_preimage_coe] using
      (HereditarilyLindelofSpace.isLindelof ((↑) ⁻¹' s : Set (chartAt H x₀).source)).image
        continuous_subtypeVal
  rw [extChartAt_source, inter_comm]
  refine measure_image_null_of_locally_null hL fun x hx ↦ ⟨(chartAt H x₀).source ∩ s ∩ U x,
    inter_mem_nhdsWithin _ (hU x hx.2), ?_⟩
  refine measure_mono_null (image_mono fun y hy ↦ ?_) ((hsU x hx.2).chartwise x₀ μ)
  exact ⟨⟨hy.1.2, hy.2⟩, by rw [extChartAt_source]; exact hy.1.1⟩

/-- The intrinsic boundary of any finite-dimensional real manifold is chartwise null.
No measurable structure on the manifold itself is required. -/
theorem isNullSet_boundary {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] : IsNullSet I (I.boundary M) := by
  rw [isNullSet_iff]
  intro x μ hμ
  refine measure_mono_null ?_ (I.convex_range.addHaar_frontier μ)
  rintro y ⟨z, hz, rfl⟩
  have hsource : z ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using hz.2
  exact (ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range one_ne_zero
    (IsManifold.chart_mem_maximalAtlas x) hsource).mp hz.1

section Image

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {f : M → N} {s : Set M}

/-- **Nullity of an image is read in coordinates.** Let `M` be Lindelöf. Suppose that for every
chart at `x₀` of `M` and every chart at `y₀` of `N`, the coordinate expression
`extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm` sends the chart image of the points of `s` lying in
both charts to a set that is null for every Haar measure. Then `f '' s` is null in `N`.

No regularity of `f` is assumed, and both manifolds may have boundary or corners. -/
theorem isNullSet_image_of_forall_addHaar_image_extChartAt [LindelofSpace M]
    (h : ∀ (x₀ : M) (y₀ : N) (μ : Measure E') [μ.IsAddHaarMeasure],
      μ ((extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) ''
        (extChartAt I x₀ '' (s ∩ (chartAt H x₀).source ∩ f ⁻¹' (chartAt H' y₀).source))) = 0) :
    IsNullSet J (f '' s) := by
  obtain ⟨t, htc, -, hcover⟩ := isLindelof_univ.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x _ ↦ chart_source_mem_nhds H x
  have hst : s = ⋃ x ∈ t, s ∩ (chartAt H x).source := by
    rw [← inter_iUnion₂, eq_comm, inter_eq_left]
    exact (subset_univ s).trans hcover
  rw [hst, image_iUnion₂]
  refine IsNullSet.biUnion htc fun x₀ _ ↦ (isNullSet_iff J _).2 fun y₀ μ _ ↦ ?_
  convert h x₀ y₀ μ using 2
  -- On the source of the chart at `x₀`, the inverse chart undoes the chart.
  rw [extChartAt_source, ← image_inter_preimage, image_image, image_image]
  refine image_congr fun x hx ↦ ?_
  have hx' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx.1.2
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx']

end Image

end TauCeti
