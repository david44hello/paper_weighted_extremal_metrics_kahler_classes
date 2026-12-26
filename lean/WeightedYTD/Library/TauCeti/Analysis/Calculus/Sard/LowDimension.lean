/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.Sard.LowDimension of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.Hausdorff

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Sard's lemma when the source has smaller dimension

This file proves the lower-dimensional-source case of finite-dimensional Sard's theorem. If a
differentiable map goes from a finite-dimensional real normed space to one of strictly larger
dimension, then the image of every subset of the source has additive Haar measure zero. In
particular, the whole range is null.

Every derivative in this dimension range is nonsurjective, so the range is exactly the set of
critical values. The proof uses the Hausdorff-dimension route already developed in Mathlib:
`DifferentiableOn.dimH_image_le` says that differentiable maps do not increase dimension, and
`Measure.addHaar_eq_zero_of_dimH_lt_finrank` turns the strict dimension bound into nullity for every
normalization of additive Haar measure.

Together with the equal-dimensional case, this isolates the higher-regularity Morse--Sard argument
to the remaining case where the source dimension is larger.

## Main declarations

* `DifferentiableOn.addHaar_image_eq_zero_of_dimH_lt_finrank`: a differentiable map on a
  set of sufficiently small Hausdorff dimension sends it to an additive-Haar-null set.
* `DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank`: a map differentiable on a
  set in a strictly lower-dimensional space sends that set to an additive-Haar-null set.
* `Differentiable.addHaar_range_eq_zero_of_finrank_lt_finrank`: the whole range of such a
  map is additive-Haar-null.
* `TauCeti.not_surjective_fderiv_of_finrank_lt_finrank`: every derivative in this dimension range
  is nonsurjective.
* `TauCeti.setOf_not_surjective_fderiv_eq_univ_of_finrank_lt_finrank`: every point belongs to the
  critical locus in this dimension range.
* `Differentiable.addHaar_image_not_surjective_fderiv_eq_zero_of_finrank_lt_finrank`: the
  critical values are additive-Haar-null, in the form used by Sard's theorem.

The Hausdorff-dimension argument follows the one used for the lower-dimensional Sard corollary in
Mathlib's `Topology.MetricSpace.HausdorffDimension`.
-/

public section

open Function _root_.MeasureTheory _root_.MeasureTheory.Measure Module Set TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A differentiable map on a set of Hausdorff dimension strictly smaller than the dimension of
the codomain sends that set to an additive-Haar-null set.

The source may be any real normed space, the codomain may carry an arbitrary norm, and `ν` may be
any normalization of additive Haar measure. -/
theorem DifferentiableOn.addHaar_image_eq_zero_of_dimH_lt_finrank {s : Set E} {f : E → F}
    (ν : Measure F) [IsAddHaarMeasure ν]
    (hf : DifferentiableOn ℝ f s) (hsF : dimH s < finrank ℝ F) : ν (f '' s) = 0 :=
  addHaar_eq_zero_of_dimH_lt_finrank ν (hf.dimH_image_le.trans_lt hsF)

end

variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] {s : Set E} {f : E → F} (ν : Measure F) [IsAddHaarMeasure ν]

/-- A map differentiable on a subset of a finite-dimensional real normed space sends that set
to an additive-Haar-null set when the codomain has strictly larger dimension. -/
theorem DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank
    (hf : DifferentiableOn ℝ f s) (hEF : finrank ℝ E < finrank ℝ F) :
    ν (f '' s) = 0 := by
  apply hf.addHaar_image_eq_zero_of_dimH_lt_finrank ν
  exact (dimH_mono (subset_univ s)).trans_lt <| by
    simpa only [Real.dimH_univ_eq_finrank, Nat.cast_lt] using hEF

