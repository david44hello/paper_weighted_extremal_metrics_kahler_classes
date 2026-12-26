/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperateGrowth

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Multiplication of tempered distributions by functions of temperate growth

Mathlib's `TemperedDistribution.smulLeftCLM F g` multiplies a tempered distribution by a function
`g` of temperate growth, through its action `u ↦ g • u` on test functions. This file records that
on the tempered distribution of a Schwartz function `f`, taken against any measure of temperate
growth, it is the tempered distribution of the pointwise product `g • f`, so that it extends
Mathlib's `SchwartzMap.smulLeftCLM`. Mathlib proves the corresponding statement for `g` of
temperate growth lying in `Lᵖ`, acting on `L^q` functions with Hölder exponents
(`MeasureTheory.Lp.toTemperedDistribution_smul_eq`).

Directional derivatives of such products obey the Leibniz rule
`∂_v (g f) = (∂_v g) f + g ∂_v f`, where `∂_v g` is the classical derivative `x ↦ Dg(x) v`, again
a function of temperate growth. By duality this is the Leibniz rule for Schwartz functions
(`SchwartzMap.lineDerivOp_smulLeftCLM`).

## Main results

* `TemperedDistribution.smulLeftCLM_eq_zero_of_not_hasTemperateGrowth`: for a symbol without
  temperate growth, `smulLeftCLM` is the junk value `0`.
* `TemperedDistribution.dsupport_sub_smulLeftCLM_subset`: multiplication by a function equal to
  `1` on an open set does not change a tempered distribution there.
* `TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq`: multiplication by `g` on
  tempered distributions extends multiplication by `g` on Schwartz functions.
* `TemperedDistribution.lineDerivOp_smulLeftCLM`: the Leibniz rule for the product of a tempered
  distribution with a function of temperate growth.
* `TemperedDistribution.lineDerivOp_smulLeftCLM_schwartzMap`: the Leibniz rule for a Schwartz
  multiplier, with its derivative written as the Schwartz function `∂_v φ`.
* `TemperedDistribution.smulLeftCLM_delta`: multiplication of the Dirac mass by a function of
  temperate growth, `g • δ_ξ = g(ξ) δ_ξ`.
* `TemperedDistribution.delta_ne_zero`: the Dirac mass `δ_ξ` is nonzero.
-/

public section

namespace TemperedDistribution

open _root_.MeasureTheory
open scoped SchwartzMap LineDeriv

section TVS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

/-- Multiplication by a function without temperate growth is the junk value `0`, because
`SchwartzMap.smulLeftCLM` is `0` for such a function. -/
@[simp]
theorem smulLeftCLM_eq_zero_of_not_hasTemperateGrowth {g : E → ℂ}
    (hg : ¬ g.HasTemperateGrowth) : smulLeftCLM F g = 0 := by
  refine ContinuousLinearMap.ext fun u => ?_
  ext f'
  simp [hg]

end TVS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℂ F]

end TemperedDistribution
