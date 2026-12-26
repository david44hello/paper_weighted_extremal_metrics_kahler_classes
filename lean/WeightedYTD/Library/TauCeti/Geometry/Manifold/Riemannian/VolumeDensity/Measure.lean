/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfCoordinates
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure.Chart.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Riemannian volume in a chart

A continuous Riemannian metric determines a measure locally by weighting coordinate Lebesgue
measure with the positive square root of the metric Gram determinant. This file constructs that
measure on the source of each preferred manifold chart and proves that the resulting measures
agree on chart overlaps. The compatibility theorem is the descent input for assembling the
Riemannian volume measure on the whole manifold.

The coordinate Lebesgue measure is `Module.finBasis ℝ E |>.addHaar`, matching the basis used by
`TauCeti.chartVolumeDensity`. The overlap proof applies Mathlib's change-of-variables theorem to
the extended chart transition and uses
`TauCeti.chartVolumeDensity_symm_apply_changeChart_fderivWithin` for its Jacobian factor.

The construction works without an orientation and for manifolds with boundary or corners. It
follows J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
Proposition 2.44.

## Main definitions

* `TauCeti.chartRiemannianVolume`: the Riemannian volume measure supplied by one preferred chart.

## Main results

* `TauCeti.continuousOn_chartVolumeDensity_extChartAt_symm`: the chart density of a continuous
  metric, read in coordinates, is continuous on the chart target.
* `TauCeti.exists_ball_subset_target_chartVolumeDensity_mem_Icc`: on a small coordinate ball about
  the chart image of a point `α`, whose chart preimage lies in a given neighbourhood of `α`, the
  chart density is within a factor `1 ± δ` of its value at `α`.
* `TauCeti.aemeasurable_ofReal_chartVolumeDensity_extChartAt_symm`: it is a.e.-measurable on
  every measurable subset of the chart target.
* `TauCeti.chartRiemannianVolume_apply`: the coordinate integral formula.
* `TauCeti.setLIntegral_chartRiemannianVolume`, `TauCeti.setIntegral_chartRiemannianVolume`:
  integration against a chart volume in coordinates.
* `TauCeti.chartRiemannianVolume_restrict_source`: a chart volume is supported on its source.
* `TauCeti.chartRiemannianVolume_restrict_overlap`: chart volume measures agree on overlaps.
* `TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume`: in coordinates which are
  orthonormal for the metric at the chart centre, the coordinate measure is the volume of
  Euclidean space divided by the chart density at the centre.
* `TauCeti.exists_equiv_map_addHaar_eq_smul_volume`: such coordinates exist at every point.
-/

public section

open Bundle FiberBundle _root_.MeasureTheory Riemannian.Tensor Set
open scoped ENNReal Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The coordinate density in a chart, extended measurably by zero off the chart target. -/
private structure ChartVolumeDensityData (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (alpha : M) where
  toFun : E → ℝ≥0∞
  measurable_toFun : Measurable toFun
  eq_on_target : Set.EqOn toFun
    (fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) alpha ((extChartAt I alpha).symm y)))
    (extChartAt I alpha).target

omit [MeasurableSpace M] [BorelSpace M] in
/-- The chart density of a continuous metric, read in coordinates, is continuous on the chart
target. -/
theorem continuousOn_chartVolumeDensity_extChartAt_symm
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) :
    ContinuousOn (fun y ↦ chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
      (extChartAt I α).target := by
  have : IsManifold I (0 + 1) M := by
    simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  apply (contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.comp
    (continuousOn_extChartAt_symm α)
  intro y hy
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source,
    PartialEquiv.symm_target] using (extChartAt I α).symm.map_source hy

private def chartVolumeDensityData
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (alpha : M) :
    ChartVolumeDensityData I M alpha := by
  let target := (extChartAt I alpha).target
  let density := fun y ↦
    ENNReal.ofReal (chartVolumeDensity (I := I) alpha ((extChartAt I alpha).symm y))
  have htarget : MeasurableSet target := by
    simpa only [target, Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (measurableEmbedding_extChartAt_restrict (I := I) alpha).measurableSet_range
  have hdensity : ContinuousOn density target :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_chartVolumeDensity_extChartAt_symm alpha)
  classical
  refine
    { toFun := target.piecewise density 0
      measurable_toFun := hdensity.measurable_piecewise continuousOn_const htarget
      eq_on_target := by
        intro y hy
        exact Set.piecewise_eq_of_mem _ _ _ hy }

/-- The local Riemannian volume measure supplied by the preferred chart at `α`. It is supported
on the source of that chart. -/
def chartRiemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) : Measure M :=
  (((Module.finBasis ℝ E).addHaar.withDensity (chartVolumeDensityData (I := I) α).toFun).comap
        ((extChartAt I α).source.domRestrict (extChartAt I α))).map Subtype.val

/-- **Integration in coordinates** against a chart volume measure: the integral of `φ` over a
measurable set `s` is the coordinate integral, over the image of the part of `s` in the chart
source, of `φ` read in the chart times the chart density. No measurability of `φ` is needed. -/
theorem setLIntegral_chartRiemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → ℝ≥0∞) :
    ∫⁻ x in s, φ x ∂chartRiemannianVolume (I := I) α =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) *
          φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
  set e := extChartAt I α
  set d := chartVolumeDensityData (I := I) α
  have hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict α
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source α).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    Set.image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  -- Read `φ` on the chart source through the coordinate map `e`.
  have hφ (μ : Measure e.source) : ∫⁻ z, φ z ∂μ =
      ∫⁻ z, (fun y ↦ φ (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    lintegral_congr fun z ↦ by simp only [Set.domRestrict_apply, e.left_inv z.property]
  rw [chartRiemannianVolume, hval.restrict_map, hval.lintegral_map, hR.restrict_comap, himage, hφ]
  refine (hR.lintegral_map (fun y ↦ φ (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    Set.inter_eq_right.2 (himage ▸ Set.image_subset_range _ _),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ d.measurable_toFun _ hA
      ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))]
  · refine setLIntegral_congr_fun hA fun y hy ↦ ?_
    rw [Pi.mul_apply, d.eq_on_target (htarget hy)]
  · rw [d.eq_on_target (htarget hy)]
    exact ENNReal.ofReal_lt_top

/-- **Integration in coordinates** against a chart volume measure, for Bochner integrals: the
integral of `φ` over a measurable set `s` is the coordinate integral, over the image of the part of
`s` in the chart source, of `φ` read in the chart weighted by the chart density. No measurability
or integrability of `φ` is needed. -/
theorem setIntegral_chartRiemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → F) :
    ∫ x in s, φ x ∂chartRiemannianVolume (I := I) α =
      ∫ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        chartVolumeDensity (I := I) α ((extChartAt I α).symm y) • φ ((extChartAt I α).symm y)
          ∂(Module.finBasis ℝ E).addHaar := by
  set e := extChartAt I α
  set d := chartVolumeDensityData (I := I) α
  have hA : MeasurableSet (e '' (s ∩ e.source)) :=
    (hs.inter (isOpen_extChartAt_source α).measurableSet).image_extChartAt α inter_subset_right
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  rw [chartRiemannianVolume, setIntegral_map_comap_withDensity_extChartAt α _ hs
    d.measurable_toFun.aemeasurable
    ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))]
  · refine setIntegral_congr_fun hA fun y hy ↦ ?_
    rw [d.eq_on_target (htarget hy), ENNReal.toReal_ofReal (chartVolumeDensity_nonneg _ _)]
  · rw [d.eq_on_target (htarget hy)]
    exact ENNReal.ofReal_lt_top

/-- A chart volume measure evaluates a measurable set by integrating the chart density over its
coordinate image inside the chart source. -/
theorem chartRiemannianVolume_apply
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {s : Set M} (hs : MeasurableSet s) :
    chartRiemannianVolume (I := I) α s =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
          ∂(Module.finBasis ℝ E).addHaar := by
  simpa only [mul_one, setLIntegral_one] using
    setLIntegral_chartRiemannianVolume (I := I) α hs (fun _ ↦ 1)

/-- A chart volume measure is supported on the source of its chart. -/
@[simp]
theorem chartRiemannianVolume_restrict_source
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α : M) :
    (chartRiemannianVolume (I := I) α).restrict (chartAt H α).source =
      chartRiemannianVolume (I := I) α := by
  ext s hs
  rw [Measure.restrict_apply hs, chartRiemannianVolume_apply α
    (hs.inter (chartAt H α).open_source.measurableSet), chartRiemannianVolume_apply α hs]
  congr 2
  simp only [extChartAt_source, inter_assoc, inter_self]

omit [MeasurableSpace M] [BorelSpace M] in
/-- On the overlap of two chart sources, the `α` coordinate density is the `β` coordinate density
times the absolute Jacobian determinant of the change of chart, read at the `α` coordinates. -/
private theorem ofReal_chartVolumeDensity_eq_mul_abs_det (α β : M) {x : M}
    (hxα : x ∈ (extChartAt I α).source) (hxβ : x ∈ (extChartAt I β).source) :
    ENNReal.ofReal (chartVolumeDensity (I := I) α x) =
      ENNReal.ofReal
          |(fderivWithin ℝ ((extChartAt I β) ∘ (extChartAt I α).symm) (Set.range I)
              ((extChartAt I α) x)).det| *
        ENNReal.ofReal (chartVolumeDensity (I := I) β x) := by
  have hy : extChartAt I α x ∈ ((extChartAt I α).symm ≫ extChartAt I β).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      (extChartAt I α).left_inv hxα]
    exact ⟨(extChartAt I α).map_source hxα, hxβ⟩
  have h := chartVolumeDensity_symm_apply_changeChart_fderivWithin (I := I) α β hy
  rw [(extChartAt I α).left_inv hxα] at h
  rw [h, ENNReal.ofReal_mul (abs_nonneg _)]

/-- Coordinate form of the cocycle condition: on a measurable subset `t` of the overlap of two
chart sources, the `α` and `β` coordinate integrals of the chart densities over the images of `t`
agree. -/
private theorem setLIntegral_chartVolumeDensity_image_eq (α β : M) {t : Set M}
    (ht : MeasurableSet t)
    (htα : t ⊆ (extChartAt I α).source) (htβ : t ⊆ (extChartAt I β).source) :
    ∫⁻ y in (extChartAt I α) '' t,
        ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
          ∂(Module.finBasis ℝ E).addHaar =
      ∫⁻ y in (extChartAt I β) '' t,
        ENNReal.ofReal (chartVolumeDensity (I := I) β ((extChartAt I β).symm y))
          ∂(Module.finBasis ℝ E).addHaar := by
  -- Work on the α-coordinate image of the measurable part of the overlap.
  let A := (extChartAt I α) '' t
  let e := (extChartAt I α).symm ≫ extChartAt I β
  have hA : MeasurableSet A := ht.image_extChartAt α htα
  have hA_target : A ⊆ (extChartAt I α).target :=
    image_mono htα |>.trans (extChartAt I α).image_source_eq_target.subset
  have hA_range : A ⊆ Set.range I := hA_target.trans (extChartAt_target_subset_range α)
  have hA_source : A ⊆ e.source := by
    rintro y ⟨x, hx, rfl⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      (extChartAt I α).left_inv (htα hx)]
    exact ⟨(extChartAt I α).map_source (htα hx), htβ hx⟩
  have himage : e '' A = (extChartAt I β) '' t := by
    simp only [A, image_image]
    apply image_congr
    intro x hx
    simp only [e, PartialEquiv.trans_apply, (extChartAt I α).left_inv (htα hx)]
  have hderiv : ∀ y ∈ A,
      HasFDerivWithinAt e
        (fderivWithin ℝ ((extChartAt I β) ∘ (extChartAt I α).symm) (Set.range I) y) A y := by
    rintro y ⟨x, hx, rfl⟩
    exact (hasFDerivWithinAt_tangentCoordChange (I := I)
      (mem_inter (htα hx) (htβ hx))).mono hA_range
  -- Change variables to β-coordinates, then use the density's Jacobian transformation law.
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (Module.finBasis ℝ E).addHaar hA hderiv (e.injOn.mono hA_source)]
  apply setLIntegral_congr_fun hA
  rintro y ⟨x, hx, rfl⟩
  have he_apply : e ((extChartAt I α) x) = (extChartAt I β) x := by
    simp only [e, PartialEquiv.trans_apply, (extChartAt I α).left_inv (htα hx)]
  beta_reduce
  rw [he_apply, (extChartAt I α).left_inv (htα hx), (extChartAt I β).left_inv (htβ hx)]
  exact ofReal_chartVolumeDensity_eq_mul_abs_det α β (htα hx) (htβ hx)

/-- The local Riemannian volume measures supplied by two preferred charts agree on their overlap.
This is the cocycle condition needed to descend the local coordinate measures to the manifold. -/
theorem chartRiemannianVolume_restrict_overlap
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (α β : M) :
    (chartRiemannianVolume (I := I) α).restrict
        ((extChartAt I α).source ∩ (extChartAt I β).source) =
      (chartRiemannianVolume (I := I) β).restrict
        ((extChartAt I α).source ∩ (extChartAt I β).source) := by
  let U := (extChartAt I α).source ∩ (extChartAt I β).source
  have hU : MeasurableSet U :=
    (isOpen_extChartAt_source α).measurableSet.inter (isOpen_extChartAt_source β).measurableSet
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    chartRiemannianVolume_apply α (hs.inter hU),
    chartRiemannianVolume_apply β (hs.inter hU)]
  have hsα : (s ∩ U) ∩ (extChartAt I α).source = s ∩ U :=
    inter_eq_left.mpr (inter_subset_right.trans inter_subset_left)
  have hsβ : (s ∩ U) ∩ (extChartAt I β).source = s ∩ U :=
    inter_eq_left.mpr (inter_subset_right.trans inter_subset_right)
  rw [hsα, hsβ]
  exact setLIntegral_chartVolumeDensity_image_eq α β (hs.inter hU)
    (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_right)

end TauCeti
