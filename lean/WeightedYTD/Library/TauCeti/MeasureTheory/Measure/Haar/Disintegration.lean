/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Measure.Haar.Disintegration of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Haar measures under surjective linear maps

The image of an additive Haar measure under a surjective linear map between finite-dimensional
spaces is a positive (possibly infinite) multiple of any additive Haar measure on the target
(`LinearMap.exists_map_addHaar_eq_smul_addHaar`). Hence such a map is quasi-measure-preserving:
preimages of null sets are null. This is the linear model of the fact that submersions pull null
sets back to null sets.

For a surjective linear map `A` between finite-dimensional real spaces, the linear coordinates
`x ↦ (A x, P x)` of `ContinuousLinearMap.linearCoord`, with `P` a projection onto `ker A`, carry an
additive Haar measure on the source to a positive multiple of the product of Haar measures on the
target and on `ker A`, so integrals of products factor in these coordinates.

## Main results

* `LinearMap.quasiMeasurePreserving_of_surjective`: a surjective linear map is quasi-measure
  preserving for additive Haar measures on its source and target.
* `ContinuousLinearMap.map_linearCoord`: in the linear coordinates
  `ContinuousLinearMap.linearCoord` `x ↦ (A x, P x)` of a surjective linear map `A`, an additive
  Haar measure on the source is a positive multiple `ContinuousLinearMap.linearScale` of the
  product of Haar measures on the target and on `ker A`.
* `ContinuousLinearMap.integral_mul_linearCoord`: Fubini's theorem in these coordinates.
* `MeasureTheory.LocallyIntegrableOn.comp_surjective`: local integrability on an open set pulls
  back along a surjective linear map.
* `MeasureTheory.IntegrableOn.exists_mem_nhds_integrableOn_of_comp_surjective`: if `g ∘ A` is
  integrable on a neighbourhood of `x`, then `g` is integrable on a neighbourhood of `A x`.
-/

public section

open _root_.MeasureTheory Measure

section QuasiMeasurePreserving

variable {𝕜 E F : Type*}
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace 𝕜 E]
  [LocallyCompactSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [NormedSpace 𝕜 F]

/-- A surjective linear map out of a locally compact space is quasi-measure-preserving for
additive Haar measures on its source and target: the preimage of a null set is null. Unlike
`LinearMap.quasiMeasurePreserving`, the source and target may have different dimensions. -/
theorem LinearMap.quasiMeasurePreserving_of_surjective (L : E →ₗ[𝕜] F)
    (hL : Function.Surjective L) (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F)
    [ν.IsAddHaarMeasure] : QuasiMeasurePreserving L μ ν := by
  have : FiniteDimensional 𝕜 E := .of_locallyCompactSpace 𝕜
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar μ ν hL
  exact ⟨L.continuous_of_finiteDimensional.aemeasurable, hc ▸ smul_absolutelyContinuous⟩

end QuasiMeasurePreserving

/-! ### Integrability along a surjective linear map -/

