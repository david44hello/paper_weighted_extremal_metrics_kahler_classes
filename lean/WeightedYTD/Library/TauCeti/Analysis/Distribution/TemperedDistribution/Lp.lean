/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.TemperedDistribution.Lp of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.One
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperateGrowth
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import WeightedYTD.Library.TauCeti.Analysis.Fourier.Continuous
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# `Lᵖ` functions as tempered distributions

An `Lᵖ` function `u` defines the tempered distribution `φ ↦ ∫ φ • u`
(`MeasureTheory.Lp.toTemperedDistribution`). This file records facts about that embedding which
are needed to read off a pointwise representative from an identity of tempered distributions,
and a criterion for an operator into tempered distributions to take values in `Lᵖ`.

* An `Lᵖ` function is determined almost everywhere by its pairings with Schwartz functions,
  even when it is compared with a locally integrable function that need not lie in the same
  `Lᵖ` space. Mathlib's `MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot` is the case of
  two functions in one `Lᵖ` space.
  For `1 < p ≤ ∞` countably many Schwartz functions suffice, since the conjugate space `L^q`,
  `q < ∞`, is separable, so the comparison can be made at almost every value of a parameter.
* The distributional Fourier transform and inverse Fourier transform of an integrable function
  `v` are the bounded continuous functions `𝓕 v` and `𝓕⁻ v`, given by the absolutely convergent
  Fourier integrals. This is the multiplication formula `∫ (𝓕⁻ φ) • v = ∫ φ • 𝓕⁻ v`, and its
  analogue for `𝓕`, of `VectorFourier.integral_bilin_fourierIntegral_eq_flip`, read through the
  definition `𝓕⁻ T (φ) = T (𝓕⁻ φ)` of the inverse Fourier transform on `𝓢'`.

Together they turn the statement "the Fourier transform of `u ∈ Lᵖ` is an `L¹` function `v`" into
the continuous representative `𝓕⁻ v` of `u` (`MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq`);
this is how the Sobolev embedding `H^s(ℝⁿ) ⊆ C₀(ℝⁿ)`, `s > n / 2`, is derived from
`TemperedDistribution.MemSobolev.fourier_memL1`. Multiplying the tempered distribution of an `Lᵖ`
function by a function of temperate growth multiplies the function pointwise
(`MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply`).

* A continuous linear map `T : Lᵖ → 𝓢'`, `p < ∞`, that is given on Schwartz functions by an
  operator bounded in the `Lᵖ` norm takes values in `Lᵖ`, with the same bound. Schwartz functions
  are dense in `Lᵖ`, so the bounded operator extends, and the extension agrees with `T` because
  `𝓢'` is Hausdorff. This is how `Lᵖ` bounds for Fourier multipliers and multiplication operators,
  proved on Schwartz functions, pass to all of `Lᵖ` or of a Sobolev space.

## Main declarations

* `MeasureTheory.Lp.toTemperedDistribution_add`, `MeasureTheory.Lp.toTemperedDistribution_smul`
  and their companions: the embedding `Lᵖ → 𝓢'` is linear, stated on the coercion.
* `MeasureTheory.MemLp.toTemperedDistribution_toLp`: the `Lᵖ` class of a function of temperate
  growth is its tempered distribution `Function.HasTemperateGrowth.toTemperedDistribution`.
* `MeasureTheory.Lp.toTemperedDistribution_one`: the constant one of `L^∞` is integration
  against `μ`.
* `MeasureTheory.Lp.toTemperedDistribution_apply_eq_integral_inner`: for complex `u`, the pairing
  `∫ φ • u` is `∫ ⟪conj φ, u⟫` in the inner product of `ℂ`.
* `MeasureTheory.Lp.toTemperedDistribution_apply_eq_inner`: for `u ∈ L²`, the pairing `∫ φ • u`
  is the `L²` inner product `⟪conj φ, u⟫`.
* `MeasureTheory.Lp.toTemperedDistribution_injective`: an `Lᵖ` function is determined by its
  tempered distribution.
* `MeasureTheory.Lp.exists_seq_forall_eq_zero_of_forall_toTemperedDistribution_apply_eq_zero`:
  for `1 < p ≤ ∞`, countably many Schwartz functions suffice, and
  `MeasureTheory.Lp.ae_eq_of_forall_ae_toTemperedDistribution_apply_eq`: a family of `Lᵖ`
  functions depending on a parameter is determined almost everywhere by its pairings, each known
  for almost every value of the parameter.
* `MeasureTheory.Lp.norm_toTemperedDistribution_apply_le`: Hölder's inequality
  `‖∫ φ • u‖ ≤ ‖u‖_p ‖φ‖_q` for the pairing with a Schwartz function, `q` the conjugate exponent.
* `MeasureTheory.Lp.toTemperedDistribution_eq_toTemperedDistribution_iff`,
  `MeasureTheory.Lp.toTemperedDistribution_add_toTemperedDistribution_eq_iff`: functions in `Lᵖ`
  spaces for different exponents have the same tempered distribution, or tempered distributions
  adding up, exactly when the same holds almost everywhere.
* `MeasureTheory.Lp.exists_toTemperedDistribution_eq_and_norm_le_of_subsingleton`: on a
  subsingleton space every `Lᵖ` function is an `L^∞` function, with a bound on the norm.
* `MeasureTheory.Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq`: products of almost everywhere
  equal factors have the same tempered distribution, for any two Hölder triples of exponents.
* `MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq`: an `Lᵖ` function whose pairings
  with Schwartz functions agree with those of a locally integrable `g` is almost everywhere
  equal to `g`.
* `MeasureTheory.Lp.toTemperedDistribution_compLp_apply`: applying a continuous linear map to the
  values of an `Lᵖ` function applies it to its tempered distribution.
* `MeasureTheory.Lp.toTemperedDistribution_ofRealCLM_compLp_apply`: the complex tempered
  distribution of a real `Lᵖ` function `u` is integration against `u`.
* `MeasureTheory.Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM`: on a real
  Schwartz function it is a real integral.
* `SchwartzMap.toTemperedDistributionCLM_postcompCLM_apply`: the same for the values of a
  Schwartz function.
* `MeasureTheory.Lp.fourier_toTemperedDistribution_apply`: the Fourier transform of the tempered
  distribution of an `Lᵖ` function `v` with an integrable representative `f` pairs with `φ` as
  `∫ φ • 𝓕 f`.
* `MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply`: the same for the inverse Fourier
  transform, which pairs with `φ` as `∫ φ • 𝓕⁻ f`.
* `MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq`: an `Lᵖ` function whose Fourier transform is
  an `L¹` function `v` agrees almost everywhere with `𝓕⁻ v`.
* `MeasureTheory.Lp.eq_fourierInv_of_ae_eq`: every continuous representative of such a function
  is `𝓕⁻ v`.
* `MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply`: the product of the tempered
  distribution of an `Lᵖ` function `u` with a function `g` of temperate growth pairs with `φ` as
  `∫ φ • (g • u)`.
* `MeasureTheory.Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le`: the product with
  a function `g` bounded by `G` almost everywhere is an `Lᵖ` function of norm at most `G ‖u‖_p`.
* `MeasureTheory.Lp.toTemperedDistribution_eq_smulLeftCLM_iff`: an `Lᵖ` function `w` is the
  product of the tempered distribution of `u` with a function `g` of temperate growth exactly
  when `w = g • u` almost everywhere, even for unbounded `g`.
* `ContinuousLinearMap.exists_apply_eq_toTemperedDistribution_and_norm_le`: an operator
  `Lᵖ → 𝓢'` bounded on Schwartz functions takes values in `Lᵖ`.
* `BoundedContinuousFunction.toTemperedDistribution_toLpTop_injective`: for a measure positive on
  open sets, a bounded continuous function is determined by its tempered distribution, which is
  integration against it (`BoundedContinuousFunction.toTemperedDistribution_toLpTop_apply`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., §2.3 (functions as tempered distributions
  and the Fourier transform on `𝓢'`).
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open SchwartzMap
open scoped ContDiff FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An `Lᵖ` function is almost everywhere equal to any locally integrable function with the same
pairings against Schwartz functions. The two functions need not lie in the same `Lᵖ` space. -/
theorem ae_eq_of_toTemperedDistribution_apply_eq {μ : Measure E} [μ.HasTemperateGrowth]
    {p : ENNReal} [hp : Fact (1 ≤ p)] (u : Lp F p μ) {g : E → F}
    (hg : LocallyIntegrable g μ)
    (h : ∀ φ : 𝓢(E, ℂ), (u : 𝓢'(E, F)) φ = ∫ x, φ x • g x ∂μ) :
    u =ᵐ[μ] g := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable hp.out) hg
    fun ψ hψ hψc => ?_
  -- A smooth compactly supported real function is a complex Schwartz function.
  have hψ₁ : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
  have hψ₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  simpa [Lp.toTemperedDistribution_apply] using h (hψ₁.toSchwartzMap hψ₂)

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The inverse Fourier transform of an integrable function as a tempered distribution.** If
the `Lᵖ` function `v` agrees almost everywhere with an integrable function `f`, the distributional
inverse Fourier transform of `v` is the function `𝓕⁻ f` given by the absolutely convergent Fourier
integral: it pairs with a Schwartz function `φ` as `∫ φ • 𝓕⁻ f`. -/
theorem fourierInv_toTemperedDistribution_apply {p : ENNReal} [Fact (1 ≤ p)]
    (v : Lp F p (volume : Measure E)) {f : E → F} (hf : Integrable f) (hvf : v =ᵐ[volume] f)
    (φ : 𝓢(E, ℂ)) :
    𝓕⁻ (v : 𝓢'(E, F)) φ = ∫ x, φ x • 𝓕⁻ f x := by
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    integral_congr_ae (hvf.mono fun x hx => by rw [hx]), SchwartzMap.fourierInv_coe]
  -- On functions, `𝓕⁻` is defined (`Real.instFourierTransformInv`) as the Fourier integral for
  -- the pairing `-⟪·, ·⟫`, which is its own flip, so this is the multiplication formula for that
  -- pairing.
  have hflip : (-innerₗ E).flip = -innerₗ E :=
    LinearMap.ext₂ fun x y => by simp [real_inner_comm]
  have hL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    fun_prop
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hf
  rwa [hflip] at h

/-- **The representative of an `Lᵖ` function with integrable Fourier transform.** If the
distributional Fourier transform of `u ∈ Lᵖ` is an `L¹` function `v`, then `u` agrees almost
everywhere with the continuous function `𝓕⁻ v`. -/
theorem ae_eq_fourierInv_of_fourier_eq {p : ENNReal} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} {v : Lp F 1 (volume : Measure E)}
    (h : 𝓕 (u : 𝓢'(E, F)) = v) :
    u =ᵐ[volume] 𝓕⁻ (v : E → F) := by
  have hcont : Continuous (𝓕⁻ (v : E → F)) := (L1.integrable_coeFn v).continuous_fourierInv
  have hu : (u : 𝓢'(E, F)) = 𝓕⁻ (v : 𝓢'(E, F)) := by
    rw [← h, FourierTransform.fourierInv_fourier_eq]
  refine ae_eq_of_toTemperedDistribution_apply_eq u hcont.locallyIntegrable fun φ => ?_
  rw [hu, fourierInv_toTemperedDistribution_apply v (L1.integrable_coeFn v) .rfl]

end InnerProductSpace

end MeasureTheory.Lp

namespace ContinuousLinearMap

open _root_.MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- **Extension from Schwartz functions.** Let `T` be a continuous linear map from `Lᵖ`,
`p < ∞`, to tempered distributions, which on Schwartz functions `φ` is given by a linear
operator `M` on Schwartz functions, not necessarily continuous, with `‖M φ‖_p ≤ C ‖φ‖_p`. Then
`T` takes values in `Lᵖ`: every `T f` is the tempered distribution of some `g ∈ Lᵖ` with
`‖g‖_p ≤ C ‖f‖_p`.

The function `g` is the value at `f` of the bounded extension of `φ ↦ M φ` from the dense
Schwartz functions to `Lᵖ`; it agrees with `T f` because both sides are continuous in `f` with
values in the Hausdorff space of tempered distributions. -/
theorem exists_apply_eq_toTemperedDistribution_and_norm_le {μ : Measure E}
    [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (T : Lp F p μ →L[ℂ] 𝓢'(E, F)) (M : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F)) {C : ℝ}
    (hT : ∀ φ : 𝓢(E, F), T (φ.toLp p μ) = ((M φ).toLp p μ : 𝓢'(E, F)))
    (hM : ∀ φ : 𝓢(E, F), ‖(M φ).toLp p μ‖ ≤ C * ‖φ.toLp p μ‖) (f : Lp F p μ) :
    ∃ g : Lp F p μ, T f = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  set e : 𝓢(E, F) →ₗ[ℂ] Lp F p μ := (SchwartzMap.toLpCLM ℂ F p μ).toLinearMap
  have he : DenseRange e := SchwartzMap.denseRange_toLpCLM (F := F) (μ := μ) hp
  set S : 𝓢(E, F) →ₗ[ℂ] Lp F p μ := e ∘ₗ M
  have hSe : ∀ φ, ‖S φ‖ ≤ C * ‖e φ‖ := fun φ ↦ by
    simpa only [S, e, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      SchwartzMap.toLpCLM_apply] using hM φ
  refine ⟨S.extendOfNorm e f, ?_, LinearMap.norm_extendOfNorm_apply_le he _ hSe f⟩
  refine congrFun (he.equalizer (g := T) (h := fun f ↦ (S.extendOfNorm e f : 𝓢'(E, F)))
    T.continuous ((Lp.toTemperedDistributionCLM F μ p).continuous.comp
      (S.extendOfNorm e).continuous) (funext fun φ ↦ ?_)) f
  simp only [Function.comp_apply, LinearMap.extendOfNorm_eq he ⟨_, hSe⟩]
  simpa only [S, e, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    SchwartzMap.toLpCLM_apply] using hT φ

end ContinuousLinearMap

