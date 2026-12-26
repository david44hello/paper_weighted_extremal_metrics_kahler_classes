/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure.PositiveDensity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Null sets for the Riemannian volume

The Riemannian volume of a continuous metric is a positive continuous density measure
(`TauCeti.isPositiveDensityMeasure_riemannianVolume`), so a set has Riemannian volume zero exactly
when its images in the charts are null for Haar measure. In other words, the null sets
of `TauCeti.riemannianVolume` are the chartwise null sets `TauCeti.IsNullSet`. This makes
chartwise results such as Sard's theorem apply to the Riemannian volume, also on manifolds with
boundary or corners.

## Main results

* `TauCeti.riemannianVolume_eq_zero_iff_image_of_subset`: a subset of a chart source has volume
  zero exactly when its image in the chart is null for an additive Haar measure.
* `TauCeti.isNullSet_iff_riemannianVolume_eq_zero`: a set is chartwise null exactly when it has
  Riemannian volume zero.
* `TauCeti.ae_riemannianVolume`: almost everywhere for the Riemannian volume of any continuous
  metric means almost everywhere for the chartwise null sets, `TauCeti.Manifold.ae I M`.
* `TauCeti.nullSingletonClass_riemannianVolume`: on a manifold of positive dimension, every point
  has Riemannian volume zero.
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ENNReal Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section Null

variable [MeasurableSpace E] [BorelSpace E]

/-- A subset of the source of an extended chart has Riemannian volume zero exactly when its image
in the chart is null for an additive Haar measure. The set need not be measurable. -/
theorem riemannianVolume_eq_zero_iff_image_of_subset {α : M} {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source) (μ : Measure E) [μ.IsAddHaarMeasure] :
    riemannianVolume I M s = 0 ↔ μ ((extChartAt I α) '' s) = 0 :=
  isPositiveDensityMeasure_riemannianVolume.measure_eq_zero_iff_image_of_subset hsub μ

end Null

end TauCeti
