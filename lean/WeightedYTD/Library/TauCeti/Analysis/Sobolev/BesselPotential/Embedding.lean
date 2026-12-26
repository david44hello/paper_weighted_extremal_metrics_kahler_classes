/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.BesselPotential.Embedding of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.BesselPotential.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Classical
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.CastMeasure
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Sobolev embeddings of `H^s(ℝⁿ)` into `C₀(ℝⁿ)` and `C^k(ℝⁿ)`

Let `E` be a finite-dimensional real inner product space of dimension `n`. A function in the
`L²` Sobolev space of order `s > n / 2` on `E` agrees almost everywhere with a continuous function
vanishing at infinity, and

`|u(x)| ≤ C ‖u‖_{H^s}` for almost every `x`,

with `C` the `L²` norm of `(1 + ‖ξ‖ ^ 2) ^ (-s / 2)`. If `s > k + n / 2`, this continuous
representative is `C^k`, its derivatives of order `j ≤ k` vanish at infinity, and

`‖D^j u(x)‖ ≤ C ‖u‖_{H^s}` for all `x` and `j ≤ k`.

In particular, for `2s > n`, convergence in `H^s` implies uniform convergence of the continuous
representatives.

A tempered distribution lying in `H^s` for every real `s` is therefore a smooth function. These
whole-space statements hold for every real order and with values in a complex Hilbert space; for
integer orders on an open set, without bounds, see `TauCeti.Wkp.exists_contDiffOn_ae_eq`. For the
weak-derivative space `W^{k,2}(ℝⁿ)` with `2k > n` the continuous representative depends linearly
and boundedly on the function, so that

`sup_x |u(x)| ≤ C ‖u‖_{W^{k,2}}`.

For a `Cᵏ` function `f` with square-integrable derivatives through order `k` this reads
`sup_x |f(x)| ≤ C ∑_{i ≤ k} ‖Dⁱ f‖₂`.

## The Fourier argument

For a tempered distribution `u` in the Bessel-potential space `H^s`, `2s > n`, Mathlib's
`TemperedDistribution.MemSobolev.fourier_memL1` shows that its Fourier transform is an `L¹`
function `v`: Cauchy–Schwarz pairs `(1 + |ξ|²)^{s/2} 𝓕u ∈ L²` with `(1 + |ξ|²)^{-s/2} ∈ L²`. Fourier
inversion on `𝓢'` gives `u = 𝓕⁻ v`, and for `v ∈ L¹` the distribution `𝓕⁻ v` is the function
`x ↦ ∫ e^{2πi⟪ξ, x⟫} v(ξ) dξ` (`MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply`). This
function is continuous by dominated convergence and vanishes at infinity by the Riemann–Lebesgue
lemma, and it represents `u` almost everywhere because both have the same pairings with Schwartz
functions (`MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq`). Quantitatively,
`|𝓕⁻ v (x)| ≤ ‖v‖₁`, and by Plancherel the `H^s` norm of `u` is the `L²` norm of
`(1 + |ξ|²)^{s/2} v`, so Cauchy–Schwarz gives `‖v‖₁ ≤ ‖(1 + |ξ|²)^{-s/2}‖₂ ‖u‖_{H^s}`
(`TemperedDistribution.MemSobolev.eLpNorm_one_le_mul_enorm_toBesselPotentialSpace`,
`TauCeti.memLp_rpow_neg_one_add_norm_sq`).

For derivatives the same argument applies to the moments of `v`: Cauchy–Schwarz pairs
`(1 + |ξ|²)^{s/2} v ∈ L²` with `(1 + |ξ|²)^{-(s-j)/2} ∈ L²`, so `‖ξ‖ ^ j ‖v ξ‖` is integrable when
`2 (s - j) > n`. Mathlib's `Real.contDiff_fourier` and `Real.iteratedFDeriv_fourier` then make
`𝓕⁻ v` a `C^k` function whose `j`-th derivative is the Fourier transform of an integrable function,
bounded by `(2π) ^ j ∫ ‖ξ‖ ^ j ‖v ξ‖` and vanishing at infinity by the Riemann–Lebesgue lemma.

On the whole space the weak-derivative space `W^{k,2}` is the Bessel-potential space `H^{k,2}`
(`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`), so every `u ∈ W^{k,2}(ℝⁿ)` has a
representative in `C₀(ℝⁿ)`. Two continuous functions that agree almost everywhere are equal, so
the representative is unique and depends linearly on `u`. Its graph is closed, since convergence
in `W^{k,2}` gives almost-everywhere convergence along a subsequence and convergence in `C₀` is
uniform, so the closed graph theorem makes the map `u ↦ u` bounded from `W^{k,2}(ℝⁿ)` to `C₀(ℝⁿ)`.
This last step does not depend on `k` or `p`, and is `TauCeti.Wkp.toZeroAtInftyOfExists`.

The statements are for Lebesgue measure `volume`, the measure of Mathlib's Bessel-potential
spaces.

## Main declarations

* `TemperedDistribution.MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq`: an `L²` function in
  `H^s`, `2s > n`, agrees almost everywhere with a continuous function vanishing at infinity.
* `MemSobolev.eLpNorm_one_add_norm_sq_rpow_smul_eq_enorm_toBesselPotentialSpace` (in
  `TemperedDistribution`): the `H^s` norm of a distribution whose Fourier transform is an `L¹`
  function `v` is the `L²` norm of `(1 + ‖ξ‖ ^ 2) ^ (s / 2) v`.
* `TemperedDistribution.MemSobolev.eLpNorm_one_le_mul_enorm_toBesselPotentialSpace`: the bound
  `‖v‖₁ ≤ ‖(1 + ‖ξ‖ ^ 2) ^ (-s / 2)‖₂ ‖f‖_{H^s}` for that `v`.
* `TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace`: the bound
  `|u(x)| ≤ C ‖u‖_{H^s}`, `2s > n`, almost everywhere.
* `TemperedDistribution.ae_tendsto_of_tendsto_toBesselPotentialSpace`: convergence in `H^s`,
  `2s > n`, implies convergence almost everywhere.
* `TemperedDistribution.exists_toBesselPotentialSpace_eq_tsum_and_ae_tendsto`: a series of `L²`
  functions in `H^s`, `2s > n`, converging in `H^s` converges almost everywhere to an `L²`
  function whose `H^s` element is its sum.
* `TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions`: a continuous real
  function in `H^s`, `2s > n`, tends to zero at infinity.
* `TemperedDistribution.MemSobolev.exists_contDiff_ae_eq`: an `L²` function in `H^s`,
  `2s > n + 2k`, agrees almost everywhere with a `C^k` function.
* `TemperedDistribution.exists_contDiff_ae_eq_of_mem_realSobolevFunctions`: the version for real
  functions; `TemperedDistribution.exists_contDiff_ae_eq_of_forall_mem_realSobolevFunctions` gives
  a smooth representative of a real function lying in every `H^k`.
* `TemperedDistribution.contDiff_of_mem_realSobolevFunctions`,
  `TemperedDistribution.exists_norm_iteratedFDeriv_le_of_mem_realSobolevFunctions`: a continuous
  real function in `H^s`, `2s > n + 2k`, is `C^k` with bounded derivatives of order at most `k`.
* `TemperedDistribution.MemSobolev.integrable_norm_pow_mul_norm`,
  `TemperedDistribution.MemSobolev.integral_norm_pow_mul_norm_le`: the moments
  `∫ ‖ξ‖ ^ j ‖v ξ‖ ≤ ‖(1 + ‖ξ‖ ^ 2) ^ (-(s - j) / 2)‖₂ ‖f‖_{H^s}` of `v = 𝓕 f`, `2 (s - j) > n`.
* `TemperedDistribution.MemSobolev.contDiff_of_ae_eq`: a continuous representative of an `L²`
  function in `H^s`, `s > k + n / 2`, is `C^k`.
* `TemperedDistribution.MemSobolev.tendsto_iteratedFDeriv_cocompact_of_ae_eq`: its derivatives
  of order `j`, `s > j + n / 2`, vanish at infinity.
* `TemperedDistribution.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace`: the bound
  `‖D^j u(x)‖ ≤ C ‖u‖_{H^s}` for `j ≤ k`, `s > k + n / 2`.
* `TemperedDistribution.tendstoUniformly_of_tendsto_toBesselPotentialSpace`: convergence in
  `H^s`, `2s > n`, implies uniform convergence of the continuous representatives.
* `TemperedDistribution.contDiff_of_forall_memSobolev_of_ae_eq`,
  `TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev`: functions and tempered
  distributions lying in every `H^s` are smooth.
* `TauCeti.Wkp.toZeroAtInfty`: the Sobolev embedding `W^{k,2}(ℝⁿ) →L[ℝ] C₀(ℝⁿ)` for `2k > n`.
* `TauCeti.Wkp.value_ae_eq_toZeroAtInfty`, `TauCeti.Wkp.toZeroAtInfty_eq_iff`: the embedding sends
  a Sobolev function to its unique continuous representative.
* `TauCeti.Wkp.toZeroAtInfty_injective`: the continuous representative determines the Sobolev
  function.
* `TauCeti.exists_norm_le_mul_sum_lpNorm_iteratedFDeriv`: the bound
  `sup_x |f(x)| ≤ C ∑_{i ≤ k} ‖Dⁱ f‖₂` for `Cᵏ` functions `f` with square-integrable derivatives
  through order `k`, `2k > n`.

## References

* G. B. Folland, *Real Analysis*, 2nd ed., §9.3 (the Sobolev embeddings `H_s ⊆ C₀` for
  `s > n / 2` and `H_s ⊆ C^k` for `s > k + n / 2`, proved by showing that the Fourier transform,
  weighted by `|ξ|^j` for `j ≤ k`, is integrable).
* M. Taylor, *Partial Differential Equations I*, Chapter 4, §1.
-/

public section

noncomputable section

open _root_.MeasureTheory Filter Module Topology TopologicalSpace
open scoped FourierTransform SchwartzMap ZeroAtInfty ENNReal Real

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace TemperedDistribution

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Sobolev embedding into `C₀`.** An `L²` function on `E` lying in the Bessel-potential space
`H^s` with `s > dim E / 2` agrees almost everywhere with a continuous function vanishing at
infinity. -/
theorem MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq {s : ℝ} (hs : finrank ℝ E < 2 * s)
    {u : Lp F 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, F))) :
    ∃ g : C₀(E, F), u =ᵐ[volume] g := by
  obtain ⟨v, hv⟩ := hu.fourier_memL1 hs
  have hint : Integrable (fun x => (v : E → F) (-x)) :=
    (L1.integrable_coeFn v).comp_neg
  -- The inverse Fourier transform of `v` is the Fourier transform of `x ↦ v (-x)`.
  have hneg : 𝓕⁻ (v : E → F) = 𝓕 (fun x => (v : E → F) (-x)) :=
    Real.fourierInv_eq_fourier_comp_neg _
  let g : C₀(E, F) :=
    { toFun := 𝓕⁻ (v : E → F)
      continuous_toFun := hneg ▸ VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar
        (by simpa only [innerₗ_apply_apply] using continuous_inner) hint
      zero_at_infty' := hneg ▸ tendsto_integral_exp_inner_smul_cocompact _ }
  -- Fourier inversion on `𝓢'` identifies `u` with `𝓕⁻ v`.
  refine ⟨g, ?_⟩
  rw [ZeroAtInftyContinuousMap.coe_mk]
  exact Lp.ae_eq_fourierInv_of_fourier_eq hv

/-! ### Derivatives: the embedding `H^s ⊆ C^k` for `s > k + n / 2` -/

end TemperedDistribution

namespace TauCeti

namespace Wkp

variable {k : ℕ}

/-- If `2k > dim E`, every function in the weak-derivative Sobolev space `W^{k,2}` on the whole
space agrees almost everywhere with a continuous function vanishing at infinity. The bundled form
is `TauCeti.Wkp.toZeroAtInfty`. -/
private theorem exists_zeroAtInftyContinuousMap_ae_eq (hk : finrank ℝ E < 2 * k)
    (u : Wkp (volume : Measure E) ⊤ 2 k) : ∃ g : C₀(E, ℝ), value k u =ᵐ[volume] g := by
  have hvolume : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  set w : Lp ℝ 2 (volume : Measure E) := castLpₗᵢ (𝕜 := ℝ) hvolume (value k u)
  have hw : ∀ x, w x = value k u x := coeFn_castLpₗᵢ hvolume _
  have hS := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top k w).mpr
    ⟨u, .of_forall fun x => (hw x).symm⟩
  obtain ⟨g, hg⟩ := hS.exists_zeroAtInftyContinuousMap_ae_eq (by exact_mod_cast hk)
  -- The complex representative is real almost everywhere, so its real part represents `u`.
  refine ⟨⟨⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩, by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp g.zero_at_infty'⟩, ?_⟩
  filter_upwards [hg, Complex.ofRealCLM.coeFn_compLp w] with x hgx hx
  rw [← hw]
  simp [← hgx, hx]

/-- **The Sobolev embedding `W^{k,2}(ℝⁿ) →L[ℝ] C₀(ℝⁿ)`** for `2k > dim E`: the bounded linear map
sending a function in the whole-space weak-derivative Sobolev space `W^{k,2}` to its unique
representative that is continuous and vanishes at infinity. Its boundedness is the estimate
`sup_x |u(x)| ≤ C ‖u‖_{W^{k,2}}`. -/
def toZeroAtInfty (hk : finrank ℝ E < 2 * k) : Wkp (volume : Measure E) ⊤ 2 k →L[ℝ] C₀(E, ℝ) :=
  toZeroAtInftyOfExists (exists_zeroAtInftyContinuousMap_ae_eq hk)

/-- The Sobolev embedding sends a Sobolev function to a representative of its value. -/
theorem value_ae_eq_toZeroAtInfty (hk : finrank ℝ E < 2 * k)
    (u : Wkp (volume : Measure E) ⊤ 2 k) :
    value k u =ᵐ[volume] toZeroAtInfty hk u :=
  value_ae_eq_toZeroAtInftyOfExists _ u

end Wkp

end TauCeti
