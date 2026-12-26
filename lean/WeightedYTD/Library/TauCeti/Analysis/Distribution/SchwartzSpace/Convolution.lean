/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.SchwartzSpace.Convolution of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Convolution
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Convolution and the Fourier transform on Schwartz space

For a Schwartz symbol `σ : 𝓢(E, ℂ)`, the Fourier multiplier `φ ↦ 𝓕⁻ (σ • 𝓕 φ)` on Schwartz
functions (Mathlib's `SchwartzMap.fourierMultiplierCLM`) is convolution with the Schwartz function
`𝓕⁻ σ`:

`𝓕⁻ (σ • 𝓕 φ) x = ∫ 𝓕⁻ σ (x - y) • φ y`.

This is the convolution theorem `SchwartzMap.fourier_convolution` read backwards. It identifies
the kernel of a multiplier whose symbol is smooth and rapidly decreasing, which is the form taken
by the truncated symbols in the Littlewood–Paley proof of the Mihlin–Hörmander multiplier theorem.
By Young's inequality (`MeasureTheory.eLpNorm_convolution_le`), such a multiplier is bounded in
every `Lᵖ` norm, `1 ≤ p ≤ ∞`, by the `L¹` norm of its kernel: `‖T_σ φ‖_p ≤ ‖𝓕⁻ σ‖₁ ‖φ‖_p`.

Dually, the Fourier transform turns pointwise products into convolutions: for Schwartz functions
`f`, `g` and a continuous bilinear map `B`,

`𝓕 (B (f ·) (g ·)) ξ = ∫ B (𝓕 f t) (𝓕 g (ξ - t)) dt`.

This follows from the inverse convolution theorem `𝓕⁻ (f ⋆ g) = 𝓕⁻ f · 𝓕⁻ g`, which in turn is
Mathlib's `Real.fourier_bilin_convolution_eq` composed with the reflection `ξ ↦ -ξ`. It is the
starting point of the estimates for multiplication operators on Sobolev spaces.

## Main declarations

* `SchwartzMap.fourierMultiplierCLM_eq_convolution`: the multiplier with symbol `σ` is
  `SchwartzMap.convolution` with `𝓕⁻ σ`.
* `SchwartzMap.fourierMultiplierCLM_apply_eq_integral`: the same, pointwise, as an integral.
* `SchwartzMap.fourier_smulLeftCLM_fourierInv_apply`: the convolution theorem
  `𝓕 (𝓕 K • 𝓕⁻ φ) y = ∫ x, K (x - y) * φ x` for an integrable kernel `K` and a test function `φ`.
* `SchwartzMap.eLpNorm_fourierMultiplierCLM_le`: the `Lᵖ` bound `‖T_σ φ‖_p ≤ ‖𝓕⁻ σ‖₁ ‖φ‖_p`.
* `SchwartzMap.fourier_convolution_fourierInv_apply`: the Fourier transform of the convolution of
  `𝓕⁻ σ` with `f` is the bilinear multiplier `ξ ↦ B (σ ξ) (𝓕 f ξ)`.
* `SchwartzMap.norm_fourierInv_bilin_fourier_apply_le`: the pointwise bound
  `‖𝓕⁻ (B (σ ·) (𝓕 f ·)) x‖ ≤ ‖B‖ ‖𝓕⁻ σ‖₁ sup ‖f‖` for a bilinear multiplier with a Schwartz
  symbol, such as an operator-valued one, and
  `SchwartzMap.norm_integral_fourierChar_smul_bilin_fourier_le`: the same bound
  `‖𝓕⁻ ρ‖₁ ‖B‖ ‖𝓕⁻ σ‖₁ sup ‖f‖` for the multiplier composed with the scalar multiplier `ρ`, written
  as a single Fourier integral.
* `SchwartzMap.integrable_sub_smul`: for a Schwartz function `f` and `u ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the
  convolution integral `∫ f (x - y) • u y` converges absolutely at every `x`.
* `SchwartzMap.fourierInv_convolution`: the inverse Fourier transform of a convolution is the
  pairing of the inverse Fourier transforms.
* `SchwartzMap.lineDerivOp_convolution`, `SchwartzMap.iteratedLineDerivOp_convolution`: directional
  derivatives of a convolution fall on the first factor.
* `SchwartzMap.integral_iteratedFDeriv_compSubConstCLM_apply`: the derivatives of a convolution
  integrate those of the translates of the first factor against the second.
* `SchwartzMap.fourier_pairing`, `SchwartzMap.fourier_pairing_apply`: the Fourier transform of a
  pointwise product is the convolution of the Fourier transforms.
* `SchwartzMap.fourier_smulLeftCLM_apply`: the same for the product with a scalar Schwartz
  function, `𝓕 (φ • f) ξ = ∫ 𝓕 φ t • 𝓕 f (ξ - t) dt`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Sections 2.2 and 2.5.
-/

public section

open scoped FourierTransform SchwartzMap ENNReal RealInnerProductSpace
open FourierTransform ContinuousLinearMap _root_.MeasureTheory
open scoped Convolution

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

section NotCompleteSpace

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]

/-- Into a space which is not complete, the convolution of Schwartz functions is `0`, as the
inverse Fourier transform defining it is. -/
theorem convolution_eq_zero_of_not_completeSpace_target (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (hF₃ : ¬CompleteSpace F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) : convolution B f g = 0 := by
  simp [convolution, fourierInv_eq_zero_of_not_completeSpace hF₃]

end NotCompleteSpace

/-- On Schwartz functions, the multiplier with a Schwartz symbol `σ` is convolution with the
Schwartz function `𝓕⁻ σ`. -/
theorem fourierMultiplierCLM_eq_convolution (σ : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F σ = convolution (lsmul ℂ ℂ) (𝓕⁻ σ) := by
  ext1 φ
  by_cases hF : CompleteSpace F
  · rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, F))
        (convolution (lsmul ℂ ℂ) (𝓕⁻ σ) φ),
      fourier_convolution, fourier_fourierInv_eq, fourierMultiplierCLM_apply]
    congr 1
    ext ξ
    simp [smulLeftCLM_apply_apply σ.hasTemperateGrowth]
  · simp [fourierMultiplierCLM_apply, fourier_eq_zero_of_not_completeSpace hF,
      convolution_eq_zero_of_not_completeSpace_target _ hF]

/-- The multiplier with a Schwartz symbol `σ` on Schwartz functions, as an integral against the
kernel `𝓕⁻ σ`: `T_σ φ x = ∫ 𝓕⁻ σ (x - y) • φ y`. -/
theorem fourierMultiplierCLM_apply_eq_integral (σ : 𝓢(E, ℂ)) (φ : 𝓢(E, F)) (x : E) :
    fourierMultiplierCLM F σ φ x = ∫ y, 𝓕⁻ σ (x - y) • φ y := by
  by_cases hF : CompleteSpace F
  · rw [fourierMultiplierCLM_eq_convolution, convolution_apply, MeasureTheory.convolution_eq_swap]
    simp only [lsmul_apply]
  · simp [fourierMultiplierCLM_apply, fourier_eq_zero_of_not_completeSpace hF,
      integral_of_not_completeSpace hF]

end SchwartzMap
