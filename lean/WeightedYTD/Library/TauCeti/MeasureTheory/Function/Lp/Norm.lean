/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.Norm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Sets.Opens
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import WeightedYTD.Library.TauCeti.Analysis.Normed.Group.Basic
import WeightedYTD.Library.TauCeti.Data.ENNReal.Inv
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Restrict

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Norm inequalities in `Lᵖ` spaces

This file contains norm estimates for `Lᵖ` functions derived from almost-everywhere pointwise
bounds.

## Main declarations

* `MeasureTheory.Lp.normLp`: the pointwise norm `x ↦ ‖f x‖` bundled as an element of `Lp ℝ p μ`;
  for `1 ≤ p` it is `1`-Lipschitz (`MeasureTheory.Lp.lipschitzWith_normLp`).
* `MeasureTheory.Lp.norm_le_add_of_ae_norm_le`: an `Lᵖ` norm bound from pointwise domination by a
  two-term linear combination; `MeasureTheory.Lp.norm_le_add_add_of_ae_norm_le` and
  `MeasureTheory.Lp.norm_le_add_add_add_of_ae_norm_le` are the three- and four-term forms.
* `MeasureTheory.Lp.ofReal_norm_add_mul_norm` and `MeasureTheory.memLp_of_eLpNorm_add_mul_ne_top`:
  the cost `‖g‖ + t ‖h‖` of a pair of `Lᵖ` functions in terms of `eLpNorm`, and a pair of
  functions of finite cost `‖f₀‖_{p₀} + t ‖f₁‖_{p₁}`, `t > 0`, lies in `L^{p₀} × L^{p₁}`.
* `MeasureTheory.MemLp.monotoneOn_setIntegral_ball_inter_norm_sq`: for `g ∈ L²(U)`, the `L²` mass
  of `g` on `ball z t ∩ H` is nondecreasing in the radius while the ball stays inside `U`.
* `MeasureTheory.L1.norm_eq_integral_of_nonneg`: the norm of a nonnegative real `L¹` function is
  its integral.
* `MeasureTheory.MemLp.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos`: an a.e. power
  majorant with nonpositive integral bounds the finite-exponent seminorm of an a.e. strongly
  measurable `g` by that of `f ∈ Lᵖ`.
* `MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow`: for `0 < p < ∞`, the integral of the `p`-th
  power of the pointwise norm of an `Lᵖ` function is the `p`-th power of its `Lᵖ` norm.
* `MeasureTheory.Lp.norm_add_rpow_add_mul_norm_sub_rpow_le_mul_of_forall`: a two-point bound
  `‖a + b‖ ^ p + δ ‖a - b‖ ^ p ≤ C (‖a‖ ^ p + ‖b‖ ^ p)` holds for all `f g : Lp E p μ`.
* `MeasureTheory.Lp.integral_norm_sq_eq_norm_sq`: the integral of the squared pointwise
  norm of an `L²` function is its squared `L²` norm.
* `MeasureTheory.Lp.norm_sq_eq_integral_of_ae_eq`: the same for any function almost everywhere
  equal to the class.
* `MeasureTheory.Lp.eNorm_rpow_eq_lintegral` and `MeasureTheory.Lp.eNorm_rpow_two_eq_lintegral`:
  the same identities for the extended norm and the lower integral of an `Lᵖ` function.
* `MeasureTheory.Lp.eLpNorm_rpow_eq_lintegral_lintegral`: for an `Lᵖ`-valued function `g`, the
  `p`-th power of its `Lᵖ` seminorm is the iterated lower integral of `‖g x y‖ₑ ^ p`.
* `MeasureTheory.Lp.integral_norm_mul_norm_le`: Cauchy–Schwarz, `∫ ‖f‖ ‖g‖ ≤ ‖f‖₂ ‖g‖₂` for
  `L²` functions.
* `MeasureTheory.MemLp.norm_toLp_sq`: the same for the class of a square-integrable function.
* `MeasureTheory.integral_norm_sq_eq_toReal_eLpNorm_sq`: the integral of the squared pointwise
  norm of any a.e. strongly measurable function is its squared `L²` seminorm, as a real number.
* `MeasureTheory.integral_norm_sq_eq_toReal_lintegral_enorm` and
  `MeasureTheory.integral_sq_eq_toReal_lintegral_enorm`: the integral of `‖f‖²` (and `f²` for
  real-valued `f`) is the real part of `∫⁻ ‖f‖ₑ²` for any a.e. strongly measurable function;
  `MeasureTheory.MemLp.ofReal_integral_norm_sq_eq_lintegral_enorm`: for `f ∈ L²` the two
  integrals agree, `ENNReal.ofReal (∫ ‖f‖²) = ∫⁻ ‖f‖ₑ²`.
* `MeasureTheory.MemLp.eLpNorm_two_eq_ofReal_sqrt_integral`: the `L²` seminorm of a
  square-integrable function is the square root of the integral of its squared norm.
* `MeasureTheory.MemLp.eLpNorm_two_le_ofReal_mul_sqrt`: `∫ ‖g‖² ≤ M² c` with `0 ≤ M` bounds
  the `L²` seminorm of `g` by `M √c`.
* `MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub`: L² convergence implies
  convergence of the integral of the squared norm.
* `MeasureTheory.integral_norm_sq_le_three_mul`: `∫ ‖f₁ + f₂ + f₃‖² ≤ 3 (∫ ‖f₁‖² + ∫ ‖f₂‖² +
  ∫ ‖f₃‖²)` for `f₁, f₂, f₃ ∈ L²`.
* `MeasureTheory.integral_norm_sq_le_sq_mul_of_norm_le`: `‖f‖ ≤ c ‖g‖` almost everywhere gives
  `∫ ‖f‖² ≤ c² ∫ ‖g‖²`, and `MeasureTheory.memLp_clm_apply_and_integral_norm_sq_le` is its instance
  for operators bounded by `c` applied to `f`.
* `LipschitzWith.tendsto_integral_norm_sub_sq`: if `∫ ‖f i - g‖² → 0` with eventually integrable
  integrands, then the Bochner integrals `∫ ‖T (f i) - T g‖²` tend to `0` for Lipschitz `T`.
* `MeasureTheory.Lp.dist_le_of_ae_dist_le_top`: an almost everywhere bound of the pointwise
  distance of two `L∞` classes bounds their `L∞` distance; conversely, their `L∞` distance bounds
  the pointwise distance almost everywhere (`MeasureTheory.Lp.ae_dist_le_dist_top`).
* `ContinuousLinearMap.ae_dist_le_opNorm_top`: a bounded operator `T` into `L∞` satisfies
  `dist (T a x) (T b x) ≤ ‖T‖ * dist a b` for almost every `x`.
* `MeasureTheory.lpNorm_congr_ae`: the `Lᵖ` norm of a function depends only on its almost
  everywhere class.
* `MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq`: the norm of an element of `Lᵖ(ν)` is the `Lᵖ` norm of
  any representative.
* `MeasureTheory.Lp.memLp_of_restrict_coe_opens_top` and
  `MeasureTheory.Lp.norm_eq_lpNorm_of_restrict_coe_opens_top`: an element of `Lᵖ` over the whole
  space, written as the top open set, is an `Lᵖ` function for the measure itself, with the same
  norm.
* `MeasureTheory.eLpNorm_restrict_coe_opens_top` and
  `MeasureTheory.integral_restrict_coe_opens_top`: the `eLpNorm` and the integral of a function for
  the restriction of a measure to the top open set are those for the measure itself.
* `MeasureTheory.lpNorm_le_norm_of_ae_eq_of_le`: for `ν ≤ ν'`, the `Lᵖ(ν)` norm of a
  representative of an element of `Lᵖ(ν')` is at most its norm.
* `MeasureTheory.Lp.ae_norm_le_norm_top`: an `L∞` function is bounded almost everywhere by its
  norm, for any measure.
* `MeasureTheory.Lp.norm_toLp_memLp_top_const_le`: the `L∞` class of a constant `c` has norm at
  most `‖c‖`.
* `MeasureTheory.Lp.norm_le_norm_top_of_ae_eq_of_continuousAt`: when the measure is positive on
  open sets, a representative of an `L∞` class is bounded by its norm at every point where it is
  continuous.
* `MeasureTheory.Lp.ae_eq_max_min_norm_top`: a representative of a real `L∞` class agrees almost
  everywhere with its truncation to `[-‖f‖, ‖f‖]`.
* `MeasureTheory.Lp.measure_lt_norm_ne_zero`: every level strictly below the `L∞` norm is
  exceeded on a set of nonzero measure.
* `MeasureTheory.Lp.exists_measurableSet_mul_norm_lt_norm_apply_measure_lt_top`: on a σ-finite
  measure space, every nonnegative level strictly below the `L∞` norm of an operator-valued
  function is witnessed at a single vector on a measurable set of positive finite measure.
* `MeasureTheory.Lp.integral_norm_le_mul_norm`: on a finite measure space, the `L¹` norm of an
  `Lᵖ` function, `1 ≤ p`, is at most `μ(univ)^{1 - 1/p}` times its `Lᵖ` norm.
* `MeasureTheory.MemLp.integral_norm_le_mul_eLpNorm`: the same bound for a function in `Lᵖ`.
* `MeasureTheory.Lp.norm_integral_le_of_ae_norm_le_mul`: the resulting bound on the integral of a
  function dominated pointwise by a multiple of the norm of an `Lᵖ` function.
* `MeasureTheory.Lp.setIntegral_norm_sq_le_norm_sq`: so its integral over a subset of the set it
  lives on is at most its squared `L²` norm.
* `MeasureTheory.MemLp.norm_toLp_le_of_ae_bound`: on a finite measure space, a function in `Lᵖ`
  bounded almost everywhere in norm by `C ≥ 0` has `Lᵖ` norm at most
  `measureUnivNNReal μ ^ p.toReal⁻¹ * C`.
* `MeasureTheory.MemLp.norm_toLp_le_of_eLpNorm_le`: an `eLpNorm` bound `‖g‖_q ≤ B ‖u‖_p` against
  a representative `u` of `v ∈ Lᵖ` is the norm bound `‖g‖ ≤ B ‖v‖`, with `g` read in `L^q`.
* `MeasureTheory.memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul`: a bound `‖g‖_p ≤ K ‖f‖_p` with
  `‖f‖_p ≤ N` puts `g` in `Lᵖ`, with `‖g‖_p ≤ K N` as a real number.
* `TauCeti.Lp.isBounded_range_of_ae_bound` and `TauCeti.isBounded_range_toLp_of_ae_bound`: on a
  finite measure space, a family in `Lᵖ` (`1 ≤ p`) with a uniform almost-everywhere pointwise norm
  bound has bounded range.
* `MeasureTheory.setIntegral_norm_indicator_pow`: `∫_t ‖1_s g‖ᵖ = ∫_{t ∩ s} ‖g‖ᵖ` for a
  measurable set `s` and `p ≠ 0`.
* `MeasureTheory.MemLp.norm_toLp_le_measureReal_rpow_mul`: on a set `s` of finite measure, a
  function bounded by `M` has `Lᵖ(s)` norm at most `μ(s)^{1/p} M`, `1 ≤ p < ∞`.
* `MeasureTheory.Lp.norm_le_of_ae_eq_of_forall_norm_le`: an `Lᵖ` class, `p = ∞` included, bounded by
  `M ≥ 0` and vanishing off a set `s` of finite measure has norm at most `μ(s)^{1/p} M`.
* `MeasureTheory.memLp_and_eLpNorm_le_of_norm_le_add`: a function vanishing off a measurable set
  `s` and dominated there by `c₁ ‖g₁‖ + c₂ ‖g₂‖` with `g₁, g₂ ∈ Lʳ(s)` lies in `Lʳ`, with the
  matching norm bound.
* `MeasureTheory.Lp.exists_ae_eq_norm_le_sum_of_subset_iUnion`: classes in `Lᵖ` on finitely many
  sets with a common representative glue to a class on any set they cover, with norm at most the
  sum of their norms.
* `MeasureTheory.Lp.norm_le_mul_norm_of_ae_eq_smul`: multiplying an `Lᵖ` class by a function
  bounded by `C` multiplies its norm by at most `C`.
* `MeasureTheory.eLpNorm_smul_const`: the `Lᵖ` seminorm of `t ↦ f t • x`, for a scalar function `f`
  and a fixed vector `x`, is `‖f‖_p ‖x‖`.
* `MeasureTheory.Lp.eLpNorm_smul_add_le` and `MeasureTheory.Lp.eLpNorm_smul_neg`: for any weight
  `w`, the weighted seminorm `‖w g‖_p` of `g ∈ Lᵖ` is subadditive for `1 ≤ p` and invariant under
  negation.
* `MeasureTheory.Lp.eLpNorm_smul_const_smul` and `MeasureTheory.Lp.eLpNorm_smul_sum_nsmul_le`:
  the weighted seminorm scales by `‖a‖` under `g ↦ a g`, and for `1 ≤ p` it is at most
  `∑ᵢ Cᵢ ‖w gᵢ‖_p` on a finite sum `∑ᵢ Cᵢ gᵢ` with multiplicities `Cᵢ ∈ ℕ`.
* `MeasureTheory.MemLp.eLpNorm_rpow_toReal_eq_enorm_integral`: for `0 < q < ∞`, the `q`-th power of
  the `L^q` norm of `f` is the norm of the integral of `‖f‖ ^ q`.
* `MeasureTheory.integral_norm_rpow_le_toReal_rpow_of_eLpNorm_le`: for `0 < p`, `‖f‖_p ≤ B < ∞`
  gives `∫ ‖f‖ ^ p ≤ B ^ p`.
* `MeasureTheory.memLp_of_ae_tendsto_of_eLpNorm_le`: an almost everywhere limit of functions
  bounded in `Lᵖ` is in `Lᵖ`.
* `MeasureTheory.memLp_top_inv_of_ae_le_norm` and
  `MeasureTheory.memLp_top_inv_sub_of_ae_le_norm_sub`: an almost-everywhere strongly measurable
  function into a normed division ring bounded away from zero (or from a scalar `z`) almost
  everywhere has essentially bounded reciprocal (`MemLp · ∞ μ`).
-/

public section

namespace MeasureTheory.Lp

open scoped ENNReal

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

/-- Pointwise norm `x ↦ ‖f x‖` bundled as an element of `Lp ℝ p μ`. -/
noncomputable def normLp [NormedAddCommGroup E] (f : Lp E p μ) : Lp ℝ p μ :=
  (Lp.memLp f).norm.toLp fun x ↦ ‖f x‖

/-- `Lp.normLp f` equals `x ↦ ‖f x‖` almost everywhere. -/
theorem coeFn_normLp [NormedAddCommGroup E] (f : Lp E p μ) :
    normLp f =ᵐ[μ] fun x ↦ ‖f x‖ :=
  (Lp.memLp f).norm.coeFn_toLp

/-- Taking `Lp.normLp` preserves the `Lᵖ` norm. -/
@[simp]
theorem norm_normLp [NormedAddCommGroup E] (f : Lp E p μ) : ‖normLp f‖ = ‖f‖ := by
  rw [normLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]

end MeasureTheory.Lp

namespace MeasureTheory

open Filter
open scoped ENNReal NNReal Topology

/-- The norm of an `Lᵖ` function dominated pointwise by a three-term combination of three other
`Lᵖ` functions obeys the same bound in norm. -/
theorem Lp.norm_le_add_add_of_ae_norm_le {alpha E F G H : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {m : Measure alpha} {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : Lp E q m} {g : Lp F q m} {h : Lp G q m}
    {k : Lp H q m} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : ∀ᵐ z ∂m, ‖f z‖ ≤ a * ‖g z‖ + b * ‖h z‖ + c * ‖k z‖) :
    ‖f‖ ≤ a * ‖g‖ + b * ‖h‖ + c * ‖k‖ := by
  calc ‖f‖ ≤ ‖a • Lp.normLp g + b • Lp.normLp h + c • Lp.normLp k‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hle, Lp.coeFn_normLp g, Lp.coeFn_normLp h, Lp.coeFn_normLp k,
          Lp.coeFn_add (a • Lp.normLp g + b • Lp.normLp h) (c • Lp.normLp k),
          Lp.coeFn_add (a • Lp.normLp g) (b • Lp.normLp h),
          Lp.coeFn_smul a (Lp.normLp g), Lp.coeFn_smul b (Lp.normLp h),
          Lp.coeFn_smul c (Lp.normLp k)]
          with z hz hA hB hC hadd₁ hadd₂ hsA hsB hsC
        simp only [hadd₁, Pi.add_apply, hadd₂, hsA, hsB, hsC, Pi.smul_apply, smul_eq_mul, hA, hB,
          hC]
        exact hz.trans (Real.le_norm_self _)
    _ ≤ ‖a • Lp.normLp g‖ + ‖b • Lp.normLp h‖ + ‖c • Lp.normLp k‖ := norm_add₃_le
    _ = a * ‖g‖ + b * ‖h‖ + c * ‖k‖ := by
        simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          Real.norm_of_nonneg hc, Lp.norm_normLp]

/-- The norm of an `Lᵖ` function dominated pointwise by a two-term combination of two other
`Lᵖ` functions obeys the same bound in norm. -/
theorem Lp.norm_le_add_of_ae_norm_le {alpha F G H : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H] {m : Measure alpha}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : Lp F q m} {g : Lp G q m} {h : Lp H q m} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ᵐ z ∂m, ‖f z‖ ≤ a * ‖g z‖ + b * ‖h z‖) :
    ‖f‖ ≤ a * ‖g‖ + b * ‖h‖ := by
  simpa using Lp.norm_le_add_add_of_ae_norm_le ha hb le_rfl (k := (0 : Lp ℝ q m))
    (hle.mono fun z hz ↦ by simpa using hz)

/-- An `L∞` function is bounded almost everywhere by its norm. The converse bound is
`MeasureTheory.Lp.norm_le_of_ae_bound_top`. -/
theorem Lp.ae_norm_le_norm_top {alpha F : Type*} [MeasurableSpace alpha] [NormedAddCommGroup F]
    {m : Measure alpha} (f : Lp F ∞ m) : ∀ᵐ x ∂m, ‖f x‖ ≤ ‖f‖ := by
  simpa [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)

/-- For `0 < p < ∞`, the integral of the `p`-th power of the pointwise norm of an `Lᵖ` function
is the `p`-th power of its `Lᵖ` norm. -/
theorem Lp.integral_norm_rpow_eq_norm_rpow {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (f : Lp F p m) :
    ∫ x, ‖f x‖ ^ p.toReal ∂m = ‖f‖ ^ p.toReal := by
  have h_nonneg : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal ∂m :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp (Lp.aestronglyMeasurable f),
    ← Real.rpow_mul h_nonneg, inv_mul_cancel₀ (ENNReal.toReal_pos hp0 hp).ne', Real.rpow_one]

/-- The integral of the squared pointwise norm of an `L²` function is its squared `L²` norm. -/
theorem Lp.integral_norm_sq_eq_norm_sq {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] (f : Lp F 2 m) :
    ∫ x, ‖f x‖ ^ 2 ∂m = ‖f‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) f

/-- **Cauchy–Schwarz for `L²` functions.** For `f, g ∈ L²`, possibly with different codomains,
`∫ ‖f‖ ‖g‖ ≤ ‖f‖₂ ‖g‖₂`. -/
theorem Lp.integral_norm_mul_norm_le {alpha E F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup E] [NormedAddCommGroup F] (f : Lp E 2 m)
    (g : Lp F 2 m) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂m ≤ ‖f‖ * ‖g‖ := by
  have hf : MemLp (fun x => ‖f x‖) (ENNReal.ofReal (2 : ℝ)) m := by
    simpa using (Lp.memLp f).norm
  have hg : MemLp (fun x => ‖g x‖) (ENNReal.ofReal (2 : ℝ)) m := by
    simpa using (Lp.memLp g).norm
  simpa only [norm_norm, Real.rpow_two, ← Real.sqrt_eq_rpow, Lp.integral_norm_sq_eq_norm_sq,
    Real.sqrt_sq_eq_abs, abs_norm] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg

section Smul

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]

/-- **Multiplication by a bounded function.** If `‖ψ‖ ≤ C` almost everywhere and `v = ψ • u`
almost everywhere for `u, v ∈ Lᵖ`, then `‖v‖ ≤ C ‖u‖`. -/
theorem Lp.norm_le_mul_norm_of_ae_eq_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] {p : ℝ≥0∞} {ψ : X → 𝕜} {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C)
    {u v : Lp F p μ} (hv : v =ᵐ[μ] fun x ↦ ψ x • u x) :
    ‖v‖ ≤ C * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hv, hC] with x hx hCx
  rw [hx]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hCx (norm_nonneg _))

end Smul

section IntegralRpow

variable {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

/-- For `0 < q < ∞`, the `q`-th power of the `L^q` norm of `f` is the norm of the integral of
`‖f‖ ^ q`. -/
theorem MemLp.eLpNorm_rpow_toReal_eq_enorm_integral {V : Type*} [NormedAddCommGroup V]
    {f : α → V} {q : ℝ≥0∞} (hf : MemLp f q μ) (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    eLpNorm f q μ ^ q.toReal = ‖∫ x, ((‖f x‖ ^ q.toReal : ℝ) : 𝕜) ∂μ‖ₑ := by
  have hr := ENNReal.toReal_pos hq0 hq
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ q.toReal ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm hq0 hq, ENNReal.ofReal_rpow_of_nonneg
    (Real.rpow_nonneg hI _) hr.le, Real.rpow_inv_rpow hI hr.ne', integral_ofReal, ← ofReal_norm,
    RCLike.norm_ofReal, abs_of_nonneg hI]

end IntegralRpow

end MeasureTheory
