/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Bochner.Set of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Continuity of parametric integrals with compactly supported integrand

Mathlib's `continuousOn_integral_of_compact_support` gives continuity of a parametric integral on
a set. This file records its global form: a jointly continuous integrand which vanishes unless the
integration variable lies in a fixed compact set has a continuous parametric integral, against any
measure which is finite on compact sets. So does the integral of a function against a jointly
continuous kernel with values in the unit circle, by dominated convergence. It also
records that the indicator function of a
bounded interval `[a, b)` is integrable against a locally finite measure, that the integral of
`|f|` over a set splits along the sign of `f`, that an integral over a set splits along finitely
many disjoint measurable subsets, that an almost everywhere positive function has positive
integral, as does a nonnegative function continuous on a set and positive at a point adherent to
its interior, bounds for the integral of the reciprocal of a function bounded below by a positive
constant, the bound `∫_s ψ² ≤ K² |B|` for a function bounded by `K` and supported in a closed
ball `B`, the bound `∫ ‖f‖ ≤ K |s|` for a function bounded by `K` on a set `s` of finite measure
and vanishing off it, integrability and the bound `‖∫ h dμ‖ ≤ C μ(X)` against a finite measure `μ`
carried by a set on which `h` is continuous (and the set compact) or bounded by `C`, the integral
of `Φ x (f₀ x)` for an almost everywhere zero extension `f₀` of `f` from `s` and an integrand `Φ`
vanishing at `0`, the identity
`∫ 1_s • f = ∫_s f` for a measurable set `s`, the pairing
`∫ h φ = ∫_B (φ - c) h` of a function `h` of integral zero vanishing off `B`, and that a
continuous square-integrable function `h` with `∫ conj (h x) * h x = 0` vanishes, against a
measure positive on nonempty open sets.
It also bounds the integral over a measurable set `S` by integrals over unions with disjoint sets,
that a pointwise bound `m ≤ K σ` on `[a, a + K]` gives `m ≤ ∫_a^{a+K} σ`, that a pointwise
bound `0 ≤ f ≤ c₁ g₁ + c₂ g₂` integrates to the same bound for the integrals, also when `g₂` is
only controlled through its lower integral, and turns a bound
on the Lebesgue integral of a nonnegative function into integrability and a bound on its Bochner
integral. Finally, the set integrals of two integrable functions over any set differ by at most
their `L¹` distance.

## Main statements

* `TauCeti.continuous_integral_of_compact_support`: the parametric integral of a jointly
  continuous integrand which vanishes unless `r ∈ K`, for compact `K`, is continuous.
* `TauCeti.continuous_integral_mul_circle`: the integral `x ↦ ∫ f(y) k(x, y) dμ(y)` of a function
  `f` against a jointly continuous `Circle`-valued kernel `k` is continuous.
* `TauCeti.integrable_indicator_Ico_one`: the indicator function of `[a, b)` is integrable.
* `MeasureTheory.Measure.integral_sign_sub_sub_sign_sub_div_two`: the integral of the half
  difference of two shifted signs gives the open interval mass with half weight at each endpoint.
* `TauCeti.setIntegral_abs_eq_sub`: the integral of `|f|` over `s` is the integral of `f` over the
  part of `s` where `f ≥ 0` minus its integral over the rest of `s`.
* `TauCeti.setIntegral_pos_of_ae_pos`: an integrable function that is almost everywhere positive
  on a set of positive measure has positive integral over it.
* `TauCeti.div_le_setIntegral_inv`, `TauCeti.setIntegral_inv_le_div` and
  `TauCeti.setIntegral_inv_pos`: if `λ ≤ a ≤ M` almost everywhere on a set `s` of finite measure,
  with `λ > 0`, then `μ(s) / M ≤ ∫_s a⁻¹ ≤ μ(s) / λ`; the lower bound `a ≥ λ` alone gives the
  upper bound, and `∫_s a⁻¹ > 0` when `μ s > 0`.
* `TauCeti.le_setIntegral_Icc_add_of_le_mul`: if `m ≤ K σ` on `[a, a + K]`, with `K > 0`, then
  `m ≤ ∫_a^{a+K} σ`.
* `TauCeti.setIntegral_le_mul_add_mul_of_le`: a pointwise bound `0 ≤ f ≤ c₁ g₁ + c₂ g₂` on a
  measurable set integrates to `∫_s f ≤ c₁ ∫_s g₁ + c₂ ∫_s g₂`.
* `TauCeti.integral_le_mul_add_mul_of_lintegral_ofReal_le`: a pointwise bound
  `0 ≤ f ≤ c₁ g₁ + c₂ g₂` with `∫⁻ g₂ ≤ E` integrates to `∫ f ≤ c₁ ∫ g₁ + c₂ E`.
* `TauCeti.setIntegral_sq_le_of_support_subset_closedBall`: a function bounded by `K` on a closed
  ball `B` and vanishing off it has `∫_s ψ² ≤ K² |B|` over every set `s`.
* `TauCeti.integral_norm_le_of_forall_compl_eq_zero`: a function bounded by `K` on a set `s` of
  finite measure and vanishing off it has `∫ ‖f‖ ≤ K |s|`.
* `TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero`,
  `TauCeti.norm_integral_le_of_measure_compl_eq_zero`: a function continuous on a compact set `K`
  is integrable against every finite measure carried by `K`, and a function bounded by `C` on a set
  `s` integrates against a finite measure `μ` carried by `s` to at most `C μ(X)`.
* `TauCeti.integral_eq_setIntegral_of_ae_eq_indicator`: if `f₀` is almost everywhere the zero
  extension `1_s f` and `Φ x 0 = 0`, then `∫ Φ x (f₀ x) = ∫_s Φ x (f x)`.
* `TauCeti.integral_indicator_one_smul`: for measurable `s`, `∫ 1_s • f = ∫_s f`.
  `TauCeti.integral_indicatorConstLp_one_smul` is the same for the `Lᵖ` class `𝟙_s`.
* `TauCeti.integral_mul_eq_setIntegral_sub_mul`: if `h` vanishes off `B` and has integral zero,
  then `∫ h φ = ∫_B (φ - c) h` for every constant `c`.
* `TauCeti.setIntegral_le_setIntegral_add_setIntegral`: if nonnegative `f` and `g` agree off a
  measurable set `T`, then `∫_S f ≤ ∫_S g + ∫_T f` on any set `S`.
* `TauCeti.integrableOn_sin_of_measure_ne_top`,
  `TauCeti.integrableOn_exp_ofReal_mul_I_of_measure_ne_top`: the sine and the unit-circle
  exponential `exp (t x I)` are integrable on a set of finite measure.
* `MeasureTheory.setIntegral_eq_setIntegral_sdiff_iUnion_add_sum`: an integral over `T` splits along
  finitely many pairwise disjoint measurable subsets of `T` and the rest of `T`.
* `MeasureTheory.setIntegral_mul_le_mul_setIntegral_abs`: the pairing of an integrable `f` on `Ω`
  with a function `g` bounded by `S` on `V ⊆ Ω` is at most `S ∫_Ω |f|`.
* `MeasureTheory.setLIntegral_enorm_sq_eq_ofReal_setIntegral`: the Lebesgue integral of `‖f‖ₑ ^ 2`
  over `A` is `ofReal` of the Bochner integral of `‖f‖ ^ 2`, and
  `MeasureTheory.setLIntegral_enorm_sq_le_ofReal` the corresponding bound.
* `MeasureTheory.integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le`: a function nonnegative
  on `Ω ⊆ S` whose Lebesgue integral over `S` is at most `ENNReal.ofReal E` is integrable on `Ω`
  with Bochner integral at most `E`.
* `MeasureTheory.integrableOn_and_setIntegral_le_of_nonneg_of_setLIntegral_ofReal_le`: the
  same with pointwise nonnegativity on an arbitrary `Ω ⊆ S`.
* `MeasureTheory.integral_conj_mul_self`: the integral of `conj (f x) * f x` is the real integral
  of `‖f x‖²`.
* `Continuous.eq_zero_of_integral_conj_mul_self_eq_zero`: a continuous square-integrable function
  `h` with `∫ conj (h x) * h x = 0` vanishes.
* `MeasureTheory.norm_setIntegral_le_add_of_disjoint`: the integral over `S` is bounded by the
  integrals over `H ∪ (S ∪ T)`, `H` and `T`, for disjoint `H`, `S`, `T`.
* `MeasureTheory.edist_setIntegral_le_eLpNorm_sub`: on every set, the set integrals of two
  integrable functions differ by at most their `L¹` distance.
* `ContinuousOn.integrableOn_insertNth_Icc`: continuity on a closed box `Set.Icc a b` gives
  integrability on every coordinate slice `x i = c` (`c ∈ Set.Icc (a i) (b i)`) against any
  measure finite on compact sets.
* `ContinuousOn.setIntegral_pos_of_mem_closure_interior`: a nonnegative function continuous on `s`
  and positive at a point of `s` adherent to the interior of `s` has positive integral over `s`.
-/

public section

open _root_.MeasureTheory Function Set
open scoped ENNReal

/-- **A nonnegative function positive at one point has positive integral.** Let `μ` be a measure
positive on nonempty open sets and `f` a real function continuous on a set `s`, integrable there
and almost everywhere nonnegative on it. If `f` is positive at a point `x₀ ∈ s` adherent to the
interior of `s`, as is every point of a closed box with nonempty interior or of a closed half-space,
then the integral of `f` over `s` is positive. -/
theorem ContinuousOn.setIntegral_pos_of_mem_closure_interior {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {s : Set α} {f : α → ℝ}
    (hf : ContinuousOn f s) (hfi : IntegrableOn f s μ) (hnn : 0 ≤ᵐ[μ.restrict s] f) {x₀ : α}
    (hx₀ : x₀ ∈ s) (hx₀' : x₀ ∈ closure (interior s)) (hpos : 0 < f x₀) :
    0 < ∫ x in s, f x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hfi]
  -- Positivity of `f` near `x₀` within `s` reaches a nonempty open subset of the interior of `s`.
  obtain ⟨U, hUo, hxU, hUf⟩ := mem_nhdsWithin.mp
    ((hf.continuousWithinAt hx₀).eventually (lt_mem_nhds hpos))
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.mp hx₀' U hUo hxU
  refine (((hf.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi).measure_pos μ
    ⟨z, hz, hUf ⟨hzU, interior_subset hz⟩⟩).trans_le (measure_mono fun y hy ↦ ?_)
  exact ⟨ne_of_gt hy.2, interior_subset hy.1⟩
