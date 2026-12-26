/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Fourier.L2Multiplier.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Translation
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Precomposition
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.LinearAlgebra.Eigenspace.Basic
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import WeightedYTD.Library.TauCeti.Analysis.Fourier.Continuous
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Fourier multipliers on `L²`

Let `E` be a finite-dimensional real inner product space and `F` a complex Hilbert space. For an
essentially bounded symbol `m ∈ L^∞(E)`, the **Fourier multiplier** with symbol `m` is the
operator

`T_m f = 𝓕⁻ (m • 𝓕 f)`

on `L²(E, F)`, where `𝓕 = MeasureTheory.Lp.fourierTransformₗᵢ` is the Fourier transform on `L²`.
By Plancherel's theorem it is conjugate to multiplication by `m`, so it is bounded with
`‖T_m‖ = ‖m‖_∞` (for nonzero `F`).

Mathlib defines Fourier multipliers on Schwartz functions and on tempered distributions
(`SchwartzMap.fourierMultiplierCLM`, `TemperedDistribution.fourierMultiplierCLM`), but they are
meaningful only for symbols of temperate growth, which are in particular smooth. The symbols
of the classical singular integral operators are bounded but not smooth at the origin: the
Riesz transforms have symbols `-i ξⱼ / ‖ξ‖`, and `∂ⱼ∂ₖ Δ⁻¹` has symbol `ξⱼ ξₖ / ‖ξ‖²`. The `L²`
multiplier accepts any essentially bounded symbol, and it is the `L²`-bounded operator that the
Calderón–Zygmund theory and the Mihlin–Hörmander multiplier theorem start from. Where both are
defined, it agrees with Mathlib's multipliers.

## Main declarations

* `MeasureTheory.Lp.fourierMultiplierCLM`: the Fourier multiplier on `L²` with symbol in `L^∞`.
* `MeasureTheory.Lp.fourier_fourierMultiplierCLM`: `𝓕 (T_m f) = m • 𝓕 f`, pointwise almost
  everywhere for a symbol given by a function
  (`MeasureTheory.Lp.coeFn_fourier_fourierMultiplierCLM_toLp`), and
  `MeasureTheory.Lp.eq_fourierMultiplierCLM_iff`, which characterizes `T_m` by it.
* `MeasureTheory.Lp.norm_fourierMultiplierCLM_le`: the bound `‖T_m‖ ≤ ‖m‖_∞`, and
  `MeasureTheory.Lp.norm_fourierMultiplierCLM_toLp_le`: `‖T_m‖ ≤ C` for a symbol given by a
  function bounded by `C` almost everywhere, and `MeasureTheory.Lp.norm_fourierMultiplierCLM`:
  the equality `‖T_m‖ = ‖m‖_∞` for nonzero `F`.
* `MeasureTheory.Lp.exists_fourierMultiplierCLM_eq`: on data whose Fourier transform lives where
  `|m| > κ > 0`, the multiplier `T_m` has a right inverse of norm at most `κ⁻¹`.
* `MeasureTheory.Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM`: `T_{m₁} ∘ T_{m₂} =
  T_{m₁ m₂}`, with linearity in the symbol and `T_c = c • id` for a constant symbol.
* `MeasureTheory.Lp.adjoint_fourierMultiplierCLM`: the adjoint of `T_m` is `T_{star m}`, so a
  real symbol gives a self-adjoint multiplier
  (`MeasureTheory.Lp.isSelfAdjoint_fourierMultiplierCLM`).
* `SchwartzMap.toLp_fourierMultiplierCLM_eq` and
  `MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq`: for a bounded symbol of
  temperate growth, `T_m` agrees with Mathlib's multipliers on Schwartz functions and, as a
  tempered distribution, on every `f ∈ L²`.
* `SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul`: for any bounded symbol `m`, a
  Schwartz function `g` with `𝓕 g = m • 𝓕 f` is `T_m f` in `L²`.
* `MeasureTheory.Lp.coeFn_fourier_translateLp`: on the Fourier side, translation by `h` is
  multiplication by `exp(2πi ⟪h, ξ⟫)`.
* `SchwartzMap.coeFn_fourierMultiplierCLM_toLp`: for a Schwartz symbol `σ`, `T_σ` is
  convolution with the Schwartz kernel `𝓕⁻ σ`, that is `T_σ f x = ∫ 𝓕⁻ σ (x - y) • f y` for
  almost every `x`. On Schwartz functions this is `SchwartzMap.fourierMultiplierCLM_eq_convolution`.
* `SchwartzMap.integral_fourierInv_sub_mul_fourierChar`: convolution with `𝓕⁻ σ` multiplies the
  character `𝐞 ⟪·, ξ⟫` by `σ ξ`.
* `TauCeti.convolutionLp_eq_fourierMultiplierCLM`: convolution with an integrable kernel `k` is
  the multiplier whose symbol is the Fourier transform of `k`, and
  `TauCeti.coeFn_fourier_convolutionLp`, its Fourier-side form `𝓕 (k ⋆ f) = 𝓕 k • 𝓕 f`.
* `MeasureTheory.Lp.tendsto_fourierMultiplierCLM_apply`: if the symbols `m i` are eventually
  uniformly bounded and converge to `m₀` almost everywhere along a countably generated filter,
  then `T_{m i} f → T_{m₀} f` in `L²`.
* `MeasureTheory.Lp.tendsto_fourierMultiplierCLM_apply_self`: symbols uniformly bounded and
  tending to `1` almost everywhere give `T_{m i} f → f` in `L²`.
* `MeasureTheory.Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto`: if the partial sums of the
  symbols are uniformly bounded and converge to `1` almost everywhere, the partial sums of the
  multipliers converge to the identity in `L²`.
* `MeasureTheory.Lp.hasDerivAt_fourierMultiplierCLM_toLp_apply`: if symbols `m s` depending on a
  real parameter are differentiable in `s` at almost every frequency, with derivative `a ξ m' ξ`
  and increments bounded by `C ‖a ξ‖ |s - t|`, then `s ↦ T_{m s} f` has derivative `T_{m'} h` in
  `L²` whenever `𝓕 h = a • 𝓕 f`. With `a = 1` this differentiates multiplier families
  applied to arbitrary `f ∈ L²`; with `a` the symbol of a differential operator `P`, it
  differentiates them applied to `f` with `P f = h ∈ L²`.
* `MeasureTheory.Lp.fourierMultiplierCLM_dilateLp`: `T_m D_r = D_r T_{m (r⁻¹ • ·)}` for the
  normalized dilation `D_r` of `L²`: conjugating a multiplier by a dilation dilates its symbol.
* `MeasureTheory.Lp.hasSum_norm_fourierMultiplierCLM_sq`: Plancherel's identity for a family of
  multipliers, `∑ᵢ ‖T_{m i} f‖₂² = ∫ S ξ ‖𝓕 f ξ‖² dξ` when the squared moduli of the symbols sum
  to a bounded `S`, with the bounds
  `MeasureTheory.Lp.mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_sq` (from `c ≤ S`) and
  `MeasureTheory.Lp.tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq` (from `S ≤ C`).
* `MeasureTheory.Lp.le_of_forall_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_sq` and
  `MeasureTheory.Lp.le_of_forall_tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq`: a lower or
  upper constant valid for every `f ∈ L²` is bounded by `S` at its points of continuity.

## Kernels of multipliers

A bounded symbol `m` is in general not the Fourier transform of an integrable function, so `T_m`
is not a convolution with an integrable kernel. The Calderón–Zygmund theory instead asks for a
kernel representation off the support of the argument, and the proof of the Mihlin–Hörmander
multiplier theorem obtains it by approximation: `m` is cut into Schwartz symbols `σ`, for which
`T_σ` is convolution with `𝓕⁻ σ` almost everywhere, the convolution integral converging at every
point, and `T_m` is recovered as the strong limit of the operators `T_σ`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Sections 2.5 and 6.2.2.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV, §3.
-/

public section

noncomputable section

open scoped ENNReal FourierTransform ComplexInnerProductSpace SchwartzMap InnerProduct Topology
  Convolution
open FourierTransform ContinuousLinearMap Filter

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

variable (F) in
/-- The **Fourier multiplier** on `L²(E, F)` with symbol `m ∈ L^∞(E)`: the bounded operator
`f ↦ 𝓕⁻ (m • 𝓕 f)`, where `𝓕` is the Fourier transform on `L²`. -/
def fourierMultiplierCLM (m : Lp ℂ ∞ (volume : Measure E)) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  fourierInvCLM ℂ (Lp F 2 (volume : Measure E)) ∘L
    (lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2 m ∘L
      fourierCLM ℂ (Lp F 2 (volume : Measure E))

variable (m m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) (f : Lp F 2 (volume : Measure E))

theorem fourierMultiplierCLM_apply :
    fourierMultiplierCLM F m f = 𝓕⁻ (m • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  rw [fourierMultiplierCLM, comp_apply, comp_apply, fourierCLM_apply, fourierInvCLM_apply]
  refine congrArg 𝓕⁻ (Lp.ext ?_)
  filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).coeFn_holder (r := 2) m (𝓕 f),
    coeFn_lpSMul (r := 2) m (𝓕 f)] with x h₁ h₂
  simp [h₁, h₂]

/-- On the Fourier side, the multiplier with symbol `m` is multiplication by `m`. -/
@[simp]
theorem fourier_fourierMultiplierCLM :
    𝓕 (fourierMultiplierCLM F m f) = (m • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  rw [fourierMultiplierCLM_apply, fourier_fourierInv_eq]

/-- The multiplier with symbol `m` changes the `L²` norm by at most the factor `‖m‖_∞`. -/
theorem norm_fourierMultiplierCLM_apply_le : ‖fourierMultiplierCLM F m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [← norm_fourier_eq, fourier_fourierMultiplierCLM, ← norm_fourier_eq f]
  exact Lp.norm_smul_le m (𝓕 f)

/-- **Plancherel bound** for Fourier multipliers: `‖T_m‖ ≤ ‖m‖_∞`. -/
theorem norm_fourierMultiplierCLM_le : ‖fourierMultiplierCLM (E := E) F m‖ ≤ ‖m‖ :=
  opNorm_le_bound _ (norm_nonneg m) (norm_fourierMultiplierCLM_apply_le m)

/-! ### Dependence on the symbol -/

@[simp]
theorem fourierMultiplierCLM_zero :
    fourierMultiplierCLM F (0 : Lp ℂ ∞ (volume : Measure E)) = 0 := by
  ext1 f
  simp [fourierMultiplierCLM_apply]

theorem fourierMultiplierCLM_smul (c : ℂ) :
    fourierMultiplierCLM F (c • m) = c • fourierMultiplierCLM F m := by
  ext1 f
  simp [fourierMultiplierCLM_apply, Lp.smul_assoc]

/-- The adjoint of the multiplier with symbol `m` is the multiplier with the complex conjugate
symbol `star m`. In particular a real symbol gives a self-adjoint multiplier. -/
theorem adjoint_fourierMultiplierCLM :
    (fourierMultiplierCLM (E := E) F m)† = fourierMultiplierCLM F (star m) := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [← inner_fourier_eq, fourier_fourierMultiplierCLM, ← inner_fourier_eq f,
    fourier_fourierMultiplierCLM, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSMul (r := 2) (star m) (𝓕 f), coeFn_lpSMul (r := 2) m (𝓕 g),
    Lp.coeFn_star m] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃, inner_smul_left, inner_smul_right]

/-! ### Comparison with multipliers on Schwartz functions and tempered distributions -/

variable {g : E → ℂ}

/-- On Schwartz functions, the `L²` multiplier with a bounded symbol `g` of temperate growth is
the Schwartz-space multiplier `SchwartzMap.fourierMultiplierCLM F g`. -/
theorem _root_.SchwartzMap.toLp_fourierMultiplierCLM_eq (hg : g.HasTemperateGrowth)
    (hg' : MemLp g ∞) (f : 𝓢(E, F)) :
    fourierMultiplierCLM F (hg'.toLp g) (f.toLp 2) =
      (SchwartzMap.fourierMultiplierCLM F g f).toLp 2 := by
  have : (hg'.toLp g • 𝓕 (f.toLp 2) : Lp F 2 (volume : Measure E)) =
      (SchwartzMap.smulLeftCLM F g (𝓕 f)).toLp 2 := by
    apply Lp.ext
    filter_upwards [coeFn_lpSMul (r := 2) (hg'.toLp g) (𝓕 (f.toLp 2)), hg'.coeFn_toLp,
      (𝓕 f).coeFn_toLp two_ne_zero,
      (SchwartzMap.smulLeftCLM F g (𝓕 f)).coeFn_toLp two_ne_zero] with x h₁ h₂ h₃ h₄
    rw [SchwartzMap.toLp_fourier_eq] at h₁
    simp [h₁, h₂, h₃, h₄, SchwartzMap.smulLeftCLM_apply_apply hg]
  rw [fourierMultiplierCLM_apply, this, SchwartzMap.toLp_fourierInv_eq,
    SchwartzMap.fourierMultiplierCLM_apply]

/-! ### Schwartz symbols and convolution kernels -/

/-- The `L²` form of `SchwartzMap.fourierMultiplierCLM_apply_eq_integral`, before extending to
all of `L²` by density. -/
private theorem coeFn_fourierMultiplierCLM_toLp_toLp (σ : 𝓢(E, ℂ)) (φ : 𝓢(E, F)) :
    fourierMultiplierCLM F (σ.toLp ∞) (φ.toLp 2) =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ σ (x - y) • φ y := by
  -- `σ.toLp ∞` is by definition the symbol `(σ.memLp ∞ _).toLp σ` of the comparison theorem.
  have h : fourierMultiplierCLM F (σ.toLp ∞) (φ.toLp 2) =
      (SchwartzMap.fourierMultiplierCLM F σ φ).toLp 2 :=
    SchwartzMap.toLp_fourierMultiplierCLM_eq σ.hasTemperateGrowth (σ.memLp ∞ ENNReal.top_ne_zero) φ
  rw [h]
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.fourierMultiplierCLM F σ φ) two_ne_zero]
    with x hx
  rw [hx, SchwartzMap.fourierMultiplierCLM_apply_eq_integral]

/-- The `L²` multiplier with a Schwartz symbol `σ` is convolution with the Schwartz kernel
`𝓕⁻ σ`: for every `f ∈ L²`, `T_σ f x = ∫ 𝓕⁻ σ (x - y) • f y` for almost every `x`. The
integral converges for every `x`, since `y ↦ 𝓕⁻ σ (x - y)` lies in `L²`.

With `k x y = 𝓕⁻ σ (x - y) • id`, this is the kernel representation of `T_σ` that the
Calderón–Zygmund theorems take as hypothesis, valid at almost every point and not only off the
support of `f`. -/
theorem _root_.SchwartzMap.coeFn_fourierMultiplierCLM_toLp (σ : 𝓢(E, ℂ))
    (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierCLM F (σ.toLp ∞) f =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ σ (x - y) • f y := by
  have hK : ∀ x, MemLp (fun y ↦ 𝓕⁻ σ (x - y)) 2 volume := fun x ↦
    ((𝓕⁻ σ).memLp 2 two_ne_zero volume).comp_measurePreserving (volume.measurePreserving_sub_left x)
  -- Approximate `f` by Schwartz functions `u n`; along a subsequence `T_σ (u n) → T_σ f` almost
  -- everywhere, while the kernel integrals converge at every point.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(E, F), Tendsto (fun n ↦ (u n).toLp 2) atTop (𝓝 f) := by
    have := (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).closure_range ▸ Set.mem_univ f
    obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 this
    choose u hu using hv
    refine ⟨u, ?_⟩
    convert hvf using 2 with n
    exact hu n
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((fourierMultiplierCLM F (σ.toLp ∞)).continuous.tendsto f).comp hu)).exists_seq_tendsto_ae
  have hsch : ∀ᵐ x ∂(volume : Measure E), ∀ n : ℕ,
      fourierMultiplierCLM F (σ.toLp ∞) ((u n).toLp 2) x =
        ∫ y, 𝓕⁻ σ (x - y) • ((u n).toLp 2 : E → F) y := by
    refine ae_all_iff.2 fun n ↦ ?_
    filter_upwards [coeFn_fourierMultiplierCLM_toLp_toLp σ (u n)] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (u n) two_ne_zero] with y hy
    rw [hy]
  filter_upwards [hae, hsch] with x hx hxs
  refine tendsto_nhds_unique hx ?_
  -- Pairing with `y ↦ 𝓕⁻ σ (x - y) ∈ L²` is continuous on `L²`.
  have hpair : ∀ g : Lp F 2 (volume : Measure E), (lsmul ℂ ℂ).lpPairing volume 2 2
      ((hK x).toLp _) g = ∫ y, 𝓕⁻ σ (x - y) • g y := fun g ↦ by
    rw [lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hK x).coeFn_toLp] with y hy
    rw [lsmul_apply, hy]
  simp only [Function.comp_apply, hxs, ← hpair]
  exact ((((lsmul ℂ ℂ).lpPairing volume 2 2 ((hK x).toLp _)).continuous.tendsto f).comp hu).comp
    hns.tendsto_atTop

/-- If the symbols `m i` are eventually bounded in `L^∞` uniformly in `i` along a countably
generated filter `l` and converge to `m₀` almost everywhere along `l`, then
`T_{m i} f → T_{m₀} f` in `L²` along `l` for every `f ∈ L²`. -/
theorem tendsto_fourierMultiplierCLM_apply {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ι → Lp ℂ ∞ (volume : Measure E)} {m₀ : Lp ℂ ∞ (volume : Measure E)} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖m i‖ ≤ C) (hm : ∀ᵐ ξ, Tendsto (fun i ↦ m i ξ) l (𝓝 (m₀ ξ)))
    (f : Lp F 2 (volume : Measure E)) :
    Tendsto (fun i ↦ fourierMultiplierCLM F (m i) f) l (𝓝 (fourierMultiplierCLM F m₀ f)) := by
  -- Reduce to sequences `s n → l`, so that the almost-everywhere statements below range over a
  -- countable index set.
  refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
  replace hC := hs.eventually hC
  replace hm := hm.mono fun ξ hξ ↦ hξ.comp hs
  simp only [Function.comp_def, fourierMultiplierCLM_apply] at hm ⊢
  refine ((fourierInvCLM ℂ (Lp F 2 (volume : Measure E))).continuous.tendsto _).comp ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hmb : ∀ g : Lp ℂ ∞ (volume : Measure E), ∀ᵐ ξ, ‖g ξ‖ₑ ≤ ‖g‖ₑ := fun g ↦ by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  -- Dominated convergence on the Fourier side, with dominating function `‖𝓕 f‖`.
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp)
    (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable _) (Lp.memLp (𝓕 f))
    (C := C.toNNReal + ‖m₀‖₊) (hC.mono fun n hn ↦ ?_) ?_
  · filter_upwards [coeFn_lpSMul (r := 2) (m (s n)) (𝓕 f), coeFn_lpSMul (r := 2) m₀ (𝓕 f),
      hmb (m (s n)), hmb m₀] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', ← sub_smul, eNorm_smul, ENNReal.coe_add,
      ← eNorm_eq_nnNorm]
    gcongr
    exact eNorm_sub_le.trans (add_le_add (h₃.trans ((ofReal_norm (m (s n))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hn))) h₄)
  · filter_upwards [ae_all_iff.2 fun n ↦ coeFn_lpSMul (r := 2) (m (s n)) (𝓕 f),
      coeFn_lpSMul (r := 2) m₀ (𝓕 f), hm] with ξ h₁ h₂ h₃
    simp only [h₁, h₂, Pi.smul_apply']
    exact h₃.smul_const _

/-! ### Sums of squared norms of multipliers

By Plancherel's theorem, `‖T_m f‖₂² = ∫ ‖m ξ‖² ‖𝓕 f ξ‖² dξ`. So for symbols `ψ i` whose squared
moduli sum to a bounded function `S`, the squared norms `‖T_{ψ i} f‖₂²` sum to
`∫ S ξ ‖𝓕 f ξ‖² dξ`. A lower bound `c ≤ S` or an upper bound `S ≤ C` almost everywhere gives
`c ‖f‖₂² ≤ ∑ᵢ ‖T_{ψ i} f‖₂²` or `∑ᵢ ‖T_{ψ i} f‖₂² ≤ C ‖f‖₂²`. Conversely, either inequality for
all `f` forces `c ≤ S ξ₀` or `S ξ₀ ≤ C` at every point `ξ₀` where `S` is continuous, by testing it
on a datum whose Fourier transform is the indicator of a small ball around `ξ₀`. So where `S` is
continuous and attains its bounds, these are the best constants. -/

/-! ### Dilations -/

end MeasureTheory.Lp

/-! ### Convolution with an integrable kernel -/

