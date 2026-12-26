/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Measure.Haar.Lipschitz of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Geometry.Euclidean.Volume.Measure
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.LocallyNull
import WeightedYTD.Library.TauCeti.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Hausdorff measure and null-set transport under Lipschitz maps

A map from a finite-dimensional real normed space to one of at least the same dimension that is
Lipschitz on a set `s` sends `s` to a null set whenever `s` is null, for any additive Haar measures
on the source and the target. In dimension `d` the Hausdorff measure `μH[d]` is an additive Haar
measure, so every additive Haar measure is mutually absolutely continuous with it. Lipschitz maps
increase the Hausdorff `d`-measure by at most the factor `K ^ d`
(`LipschitzOnWith.hausdorffMeasure_image_le`), and a set of zero Hausdorff `d`-measure has zero
Hausdorff `d'`-measure for every `d' ≥ d`. The same factor `K ^ d` bounds the growth of the
normalized Euclidean Hausdorff measure `μHE[d]`, a constant multiple of `μH[d]`, and on a
separable extended metric space locally Lipschitz maps preserve `μHE[d]`-null subsets.
Inverse-Lipschitz maps on a parameter set give the reverse measure bound. Together these
bounds give null-set and almost-everywhere equivalences for bi-Lipschitz parametrizations,
for normalized Hausdorff measure and for additive Haar measure on the source. The raw
Hausdorff transport results are in `TauCeti.MeasureTheory.Measure.Hausdorff`.
No measurability of the parameter set or its image is required. One-sided a.e. transport
uses only Lipschitz control in the forward direction and inverse-Lipschitz control in reverse.

## Main statements

* `LipschitzOnWith.addHaar_image_eq_zero` — a map Lipschitz on a Haar-null set has a Haar-null
  image, from a finite-dimensional real normed space to one of at least the same dimension.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_le` — a `K`-Lipschitz map increases `μHE[d]`
  by at most the factor `K ^ d`.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_inter_cone_div_le` — for a map `K`-Lipschitz
  on a set in a `k`-dimensional inner product space, the `μHE[k]` measure of the image of the
  parameters in a thin cone `{v | |ψ v| ≤ t ‖v‖}` within the ball of radius `c r`, divided by the
  volume of the ball of radius `r`, is at most `K ^ k c ^ k` times the share of the cone in the
  unit ball.
* `AntilipschitzWith.le_euclideanHausdorffMeasure_image_of_domRestrict` — localized lower bound.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_eq_zero_iff` — bi-Lipschitz null-set transport.
* `LipschitzOnWith.ae_euclideanHausdorffMeasure_image_iff` — bi-Lipschitz a.e. transport.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_eq_zero_iff_addHaar`,
  `LipschitzOnWith.ae_euclideanHausdorffMeasure_exists_of_addHaar`, and
  `LipschitzOnWith.ae_image_iff_addHaar` — the corresponding source Haar-measure transport and
  equivalences.
* `LocallyLipschitzOn.euclideanHausdorffMeasure_image_eq_zero_of_subset` — a map locally Lipschitz
  on `s` sends every `μHE[d]`-null subset `t ⊆ s` to a `μHE[d]`-null set.
* `LocallyLipschitzOn.addHaar_image_eq_zero` — a map locally Lipschitz on `s` sends every Haar-null
  subset of `s` to a Haar-null set, from a finite-dimensional real normed space to one of at least
  the same dimension.
* `LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_of_leftInvOn`,
  `LocallyLipschitzOn.ae_comp_of_leftInvOn` — for `φ : s → t` with a left inverse locally Lipschitz
  on `t`, from a space to one of at most the same dimension, preimages of Haar-null sets are
  Haar-null and almost-everywhere properties on `t` pull back along `φ`.
* `LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_iff_of_leftInvOn` — for mutually inverse
  locally Lipschitz maps between spaces of equal dimension, exceptional null sets correspond in both
  directions.
-/

public section

open _root_.MeasureTheory _root_.MeasureTheory.Measure Module Set
open scoped NNReal ENNReal

namespace LipschitzOnWith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Lipschitz maps preserve Haar-null sets.** If `f : E → F` is Lipschitz on a set `s` that is
null for an additive Haar measure `μ` on `E`, and `E` and `F` are finite-dimensional real normed
spaces with `finrank ℝ E ≤ finrank ℝ F`, then `f '' s` is null for every additive Haar measure `ν`
on `F`. -/
theorem addHaar_image_eq_zero (μ : Measure E) [IsAddHaarMeasure μ] (ν : Measure F)
    [IsAddHaarMeasure ν] (hdim : finrank ℝ E ≤ finrank ℝ F) {K : ℝ≥0} {f : E → F}
    {s : Set E} (hf : LipschitzOnWith K f s) (hs : μ s = 0) : ν (f '' s) = 0 := by
  -- With `d = finrank ℝ E`, `s` is `μH[d]`-null, hence so is its Lipschitz image; that image is
  -- then `μH[finrank ℝ F]`-null, and `ν` is absolutely continuous with respect to this measure.
  have hsE : μH[finrank ℝ E] s = 0 := absolutelyContinuous_isAddHaarMeasure _ μ hs
  have himage : μH[finrank ℝ E] (f '' s) = 0 := by
    simpa [hsE] using hf.hausdorffMeasure_image_le (finrank ℝ E).cast_nonneg
  exact absolutelyContinuous_isAddHaarMeasure ν μH[finrank ℝ F] <|
    nonpos_iff_eq_zero.1 ((hausdorffMeasure_mono (Nat.cast_le.2 hdim) _).trans_eq himage)

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

end LipschitzOnWith


