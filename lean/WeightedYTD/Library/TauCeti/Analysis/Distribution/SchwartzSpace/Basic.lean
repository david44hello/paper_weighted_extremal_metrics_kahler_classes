/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.SchwartzSpace.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Star.Conjneg
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.RCLike.Lemmas
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperateGrowth
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Weighted bounds and integrability of Schwartz functions

A Schwartz function is bounded and decays faster than any power. Pointwise, it absorbs any
polynomial weight `⟨c x⟩ ^ m = (1 + ‖c x‖²) ^ (m / 2)` and still decays like `(1 + ‖x‖) ^ (-k)`.
Consequently `‖x‖ ^ k ‖f x‖²` is
integrable against any measure of temperate growth. This is the integrability input for weighted
`L²` estimates such as the weighted Plancherel identity. Likewise the pointwise inner product of two
Schwartz functions is integrable, which justifies splitting `L²` pairings of Schwartz functions.

## Main declarations

* `SchwartzMap.one_add_norm_smul_sq_rpow_mul_norm_le`: `⟨c x⟩ ^ m ‖f x‖` is bounded by a finite
  supremum of Schwartz seminorms of `f` times `(1 + ‖x‖) ^ (-k)`.
* `SchwartzMap.norm_le_add_seminorm_mul_inv_one_add_norm_pow`: `‖f x‖` is bounded by the sum of its
  `(0, 0)` and `(k, 0)` seminorms times `(1 + ‖x‖ ^ k)⁻¹`.
* `SchwartzMap.integrable_norm_pow_mul_norm_sq`: `‖x‖ ^ k ‖f x‖²` is integrable.
* `SchwartzMap.integrable_inner`: `⟪f x, g x⟫` is integrable.
* `SchwartzMap.integrable_mul`: `f x * g x` is integrable for Schwartz functions with values in a
  normed ring.
* `SchwartzMap.integrable_norm_rpow_mul_norm`: `‖x‖ ^ s ‖f x‖` is integrable for real `s ≥ 0`.
* `SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm`: `(1 + ‖x‖ ^ 2) ^ r ‖f x‖` is integrable
  for every real `r`.
* `SchwartzMap.integrable_one_add_norm_smul_sq_rpow_mul_norm`: `⟨c x⟩ ^ m ‖f x‖` is integrable
  against any measure of temperate growth.
* `SchwartzMap.integrable_norm_iteratedFDeriv`: `‖D^k f x‖` is integrable.
* `SchwartzMap.integrable_smul_apply`: a Schwartz function times a homogeneous polynomial
  `A (x, …, x)` is integrable.
* `SchwartzMap.exists_integrable_norm_iteratedFDeriv_add_le`: `‖D^n f (z + h)‖` has an integrable
  envelope in `z`, uniformly for `‖h‖ ≤ 1`, so convolutions with `f` can be differentiated under
  the integral.
* `SchwartzMap.postcompCLM_re_add_I_smul_im`: a complex Schwartz function is its real part plus `I`
  times its imaginary part, so complex-linear maps out of `𝓢(E, ℂ)` are determined by real
  Schwartz functions.
* `SchwartzMap.integrable_iteratedFDeriv_comp_left`,
  `SchwartzMap.integral_norm_iteratedFDeriv_comp_left_le`: for a continuous linear map `L`, the
  derivatives of `L ∘ f` are integrable, with `∫ ‖D^k (L ∘ f)‖ ≤ ‖L‖ ∫ ‖D^k f‖`.
* `SchwartzMap.seminorm_eq_seminorm`: the Schwartz seminorms do not depend on the scalar field.
* `SchwartzMap.seminorm_postcompCLM_linearIsometry`: postcomposition with a linear isometry
  preserves the Schwartz seminorms.
* `SchwartzMap.norm_toLp_sq`: the squared `L²` norm of `f` is `∫ ‖f x‖²`.
* `SchwartzMap.conjnegCLM`: the continuous conjugate-linear reversed-conjugation involution,
  with exact reflected-support, compact-support and near-origin cutoff laws.
* `SchwartzMap.reflectTranslateCLM`: the reflected translate `z ↦ f (x - z)`, a continuous linear
  map.
* `SchwartzMap.bilinLeftCLM_apply_eq_sum`: the pointwise product of Schwartz functions with
  `A x = ∑ i ∈ s, c i x • L i` is `∑ i ∈ s, L i (c i f)`.
* `SchwartzMap.smulLeftCLM_pow_apply`: the `k`-th power of multiplication by `g` multiplies by
  `g ^ k`.
* `SchwartzMap.bilinLeftCLM_eq_sum_smulLeftCLM`: the expansion of `x ↦ B (u x) (g x)` in a basis
  of `G` as a finite sum of scalar multiplications.
* `SchwartzMap.conjCLM`: pointwise conjugation of scalar Schwartz functions, a continuous
  conjugate-linear map.
* `SchwartzMap.integral_norm_sq_eq_zero_iff`: a Schwartz function vanishes exactly when the
  integral of its squared norm does, for a measure charging every nonempty open set.
* `SchwartzMap.eq_of_forall_integral_mul_eq`: two `𝕜`-valued Schwartz functions with the same
  integral pairing against every Schwartz function are equal.
* `IsOpen.eqOn_of_integral_clm_apply_eq`: two operator families continuous on an open set `U`
  agree there if they have the same integrals against compactly supported Schwartz functions
  supported in `U`.
* `TauCeti.eq_zero_of_forall_integral_apply_eq_zero`: a continuous operator-valued function that
  integrates to zero against every Schwartz function vanishes.
* `SchwartzMap.closure_range_toLp_eq`: the closure of the Schwartz functions in `Lᵖ` is the
  topological closure of the range of `SchwartzMap.toLpCLM`, a closed subspace.
* `SchwartzMap.bijective_of_apply_apply`: a map of Schwartz space whose square is composition
  with a continuous linear automorphism is bijective, and
  `SchwartzMap.continuousLinearEquivOfApplyApply`: such a continuous linear map is a continuous
  linear equivalence.
* `SchwartzMap.exists_apply_eq`: on a finite-dimensional space, every vector is the value at a
  given point of some Schwartz function.
* `HasCompactSupport.toSchwartzMap_toLp`: the `Lᵖ` class of a smooth compactly supported function
  is the same whether built through `HasCompactSupport.toSchwartzMap` or from `MemLp`.
-/

public section

open _root_.MeasureTheory

namespace SchwartzMap

open scoped SchwartzMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.HasTemperateGrowth]

omit [SecondCountableTopology E] in
/-- For a Schwartz function `f`, the function `‖x‖ ^ k * ‖D^n f x‖` is integrable. Unlike
`SchwartzMap.integrable_pow_mul_iteratedFDeriv`, this needs no second countability of `E`: the
function is real-valued and continuous. -/
theorem integrable_pow_mul_norm_iteratedFDeriv (f : 𝓢(E, F)) (k n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) μ := by
  refine ((Measure.integrable_pow_neg_integrablePower μ).const_mul
    (2 ^ μ.integrablePower * (SchwartzMap.seminorm ℝ 0 n f +
      SchwartzMap.seminorm ℝ (k + μ.integrablePower) n f))).mono'
    ((continuous_norm.pow k).mul
      ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).norm).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_mul_le_of_le_of_pow_mul_le (norm_nonneg _) (norm_nonneg _)
    (norm_iteratedFDeriv_le_seminorm ℝ _ _ x) (le_seminorm ℝ _ _ _ x)

omit [SecondCountableTopology E] in
/-- For a Schwartz function `f`, the function `‖x‖ ^ k ‖f x‖²` is integrable. -/
theorem integrable_norm_pow_mul_norm_sq (f : 𝓢(E, F)) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * ‖f x‖ ^ 2) μ := by
  refine ((f.integrable_pow_mul_norm_iteratedFDeriv (μ := μ) k 0).const_mul
    (SchwartzMap.seminorm ℝ 0 0 f)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc, mul_comm _ ‖f x‖,
    norm_iteratedFDeriv_zero]
  gcongr
  exact f.norm_le_seminorm ℝ x

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

section Postcomp

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]

/-- As a function, the postcomposition of a Schwartz function `f` with a continuous linear map
`L` is the composite `L ∘ f`. -/
@[simp]
theorem coe_postcompCLM (f : 𝓢(E, F)) (L : F →L[𝕜] G) : ⇑(f.postcompCLM L) = L ∘ f := by
  ext x
  rw [postcompCLM_apply, Function.comp_apply]

end Postcomp

section RealImag

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complex Schwartz function is its real part plus `I` times its imaginary part, both embedded
back into complex Schwartz space by `Complex.ofRealCLM`. -/
theorem postcompCLM_re_add_I_smul_im (φ : 𝓢(E, ℂ)) :
    (φ.postcompCLM Complex.reCLM).postcompCLM Complex.ofRealCLM +
      Complex.I • (φ.postcompCLM Complex.imCLM).postcompCLM Complex.ofRealCLM = φ := by
  ext x
  simpa [mul_comm] using Complex.re_add_im (φ x)

end RealImag

end SchwartzMap

namespace TauCeti

open scoped SchwartzMap

section Smul

open SchwartzMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

/-- Multiplication by a function which is not of temperate growth is the zero map: Mathlib's
`SchwartzMap.smulLeftCLM` is defined to be `0` there. -/
@[simp]
theorem smulLeftCLM_of_not_hasTemperateGrowth {g : E → 𝕜} (hg : ¬g.HasTemperateGrowth) :
    smulLeftCLM F g = 0 := by
  simp [smulLeftCLM, hg]

/-- Multiplication by a function `g` of temperate growth is the multiplier `bilinLeftCLM` of the
flipped scalar multiplication `(a, c) ↦ c • a`, paired with `g`. -/
theorem smulLeftCLM_eq_bilinLeftCLM {g : E → 𝕜} (hg : g.HasTemperateGrowth) :
    smulLeftCLM F g = bilinLeftCLM (ContinuousLinearMap.lsmul 𝕜 𝕜).flip hg := by
  ext f x
  simp only [smulLeftCLM_apply_apply hg, bilinLeftCLM_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply]

end Smul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure]
  {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W] [CompleteSpace W]
  [LinearMap.CompatibleSMul V W ℝ 𝕜]

end TauCeti

