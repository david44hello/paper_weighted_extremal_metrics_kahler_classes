/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperateGrowth
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Fourier multipliers on tempered distributions

Mathlib's Fourier multiplier `TemperedDistribution.fourierMultiplierCLM F g` on tempered
distributions conjugates multiplication by a temperate-growth symbol `g` with the Fourier
transform. This file records that it is additive in the symbol, the tempered analogue of
`SchwartzMap.fourierMultiplierCLM_add`.

It also records how multipliers interact with frequency localization. A tempered distribution
`u` is localized in frequency to the complement of a set `s` when its Fourier transform vanishes
on `s` (`Distribution.IsVanishingOn (𝓕 u) s`). Every multiplier whose symbol vanishes on `s`
produces such a distribution. A multiplier whose symbol equals one away from a closed subset of
`s` fixes `u`, one whose symbol is supported in `s` annihilates `u`, and directional derivatives,
which are the multipliers with symbols `2πi ⟪ξ, m⟫`, preserve the localization. This is how
band-limited functions are reproduced by a multiplier with a smooth compactly supported symbol,
the starting point of Bernstein's inequalities.

The multipliers are Mathlib's, defined for a normed target space `F`. The statements that
derivatives and the Laplacian preserve the vanishing of the Fourier transform do not involve
multipliers, and hold for tempered distributions with values in any topological vector space `F`
over `ℂ`.

## Main results

* `TemperedDistribution.fourierMultiplierCLM_add`: Fourier multipliers are additive in the symbol.
* `TemperedDistribution.fourierMultiplierCLM_apply_apply_transpose`: the transpose of a multiplier
  is the multiplier on Schwartz functions with the reflected symbol, `(T_g u) f = u (T_{g(-·)} f)`.
* `TemperedDistribution.fourierMultiplierCLM_apply_apply_of_even`: a multiplier with an even
  symbol is the transpose of the multiplier on Schwartz functions, `(T_g u) f = u (T_g f)`.
* `TemperedDistribution.fourierMultiplierCLM_two_pi_I_smul_inner`: the directional derivative `∂ₘ`
  is the Fourier multiplier with symbol `2πi ⟪ξ, m⟫`.
* `TemperedDistribution.fourierMultiplierCLM_two_pi_I_pow_mul_prod_inner`: the iterated directional
  derivative `∂^{m}` along `m : Fin k → E` is the Fourier multiplier with the monomial symbol
  `(2πi)ᵏ ∏ᵢ ⟪ξ, mᵢ⟫`.
* `TemperedDistribution.hasTemperateGrowth_two_pi_I_pow_mul_prod_inner`: this monomial symbol has
  temperate growth.
* `TemperedDistribution.lineDerivOp_fourierMultiplierCLM`,
  `TemperedDistribution.iteratedLineDerivOp_fourierMultiplierCLM`: directional derivatives and
  their iterates commute with Fourier multipliers.
* `TemperedDistribution.fourierMultiplierCLM_fourierInv_delta`: a Fourier multiplier with symbol
  `g` acts on the plane wave `𝓕⁻ δ_ξ` as multiplication by `g(ξ)`.
* `TemperedDistribution.fourierInv_delta_zero`: the inverse Fourier transform of `δ₀` is the
  constant function `1` (`MeasureTheory.volume.toTemperedDistribution`).
* `TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`: the multiplier of
  a symbol without temperate growth is the junk value `0`.
* `TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn`: a multiplier whose symbol
  is one outside the set where `𝓕 u` vanishes fixes `u`.
* `TemperedDistribution.fourierMultiplierCLM_eq_zero_of_isVanishingOn`: a multiplier whose symbol
  is supported in the set where `𝓕 u` vanishes annihilates `u`.
* `TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM`: the Fourier transform of a
  multiplier vanishes wherever its symbol does.
* `TemperedDistribution.isVanishingOn_fourier_lineDerivOp`,
  `TemperedDistribution.isVanishingOn_fourier_iteratedLineDerivOp`,
  `TemperedDistribution.isVanishingOn_fourier_laplacian`: derivatives and the Laplacian preserve
  the vanishing of the Fourier transform.
-/

public section

namespace TemperedDistribution

open Distribution
open scoped SchwartzMap FourierTransform LineDeriv Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Fourier multiplier of a symbol without temperate growth is the junk value `0`, because
`TemperedDistribution.smulLeftCLM` is `0` for such a symbol. -/
@[simp]
theorem fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth {g : E → ℂ}
    (hg : ¬ g.HasTemperateGrowth) : fourierMultiplierCLM F g = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [fourierMultiplierCLM_apply, smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg, zero_apply,
    FourierTransform.fourierInv_zero, zero_apply]

end TemperedDistribution
