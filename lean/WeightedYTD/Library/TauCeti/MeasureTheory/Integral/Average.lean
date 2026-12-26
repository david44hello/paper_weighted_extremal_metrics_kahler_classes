/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Average of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Bochner.Holder
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Norms and basic inequalities for averages

The extended norm of the average of a function is at most the average of its extended norm, and
consequently the measure of a set times the norm of the average over it is at most the integral of
the norm over it. These are the estimates used to bound a function that has been replaced by its
averages on the pieces of a partition, as in the Calderón–Zygmund decomposition.

Both hold without any integrability or finiteness assumption: when the codomain is not complete
or the integrand is not integrable, the average is `0` by convention
(`MeasureTheory.average_of_not_completeSpace`, `MeasureTheory.average_undef`).

The average of a function over a set `s` is also controlled by its average over a larger set
`t ⊇ s`, at the cost of the ratio `μ t / μ s` of their measures.

Since some point of a set lies at or above the average, a set of measure below `δ / c`, with
`c > 0`, over which a real function has integral at least `δ` contains a point where the function
exceeds `c`. No integrability assumption is needed, since otherwise the integral is `0`.

Hölder's inequality also bounds the average by the `Lᵖ` seminorm on the set, with the
normalizing factor `μ s ^ (-1/p)`, and bounds its `q`-th power by `(μ s)⁻¹ ∫⁻_s ‖f‖ₑ ^ q`.
These estimates hold for arbitrary sets, including zero or infinite measure, with only the
exponent restrictions `1 ≤ p ≤ ∞` or `1 ≤ q`.

Jensen's inequality holds for powers of lower and Bochner averages, and for a function that is
convex and monotone on a half-line `[a, ∞)` applied to an integrable function that is almost
everywhere at least `a`.

Related topics live in sibling modules under `TauCeti.MeasureTheory.Integral.Average`:
mean oscillation about the average (`Oscillation`), orthogonal splitting and best constants in
inner product spaces (`InnerProduct`), change of variables and scalar multiples of measures
(`ChangeOfVariables`), convergence along sets (`Tendsto`), and averages of real powers
(`Rpow.Basic`, `Rpow.Vanishing`).

## Main results

* `MeasureTheory.average_of_not_completeSpace`: `⨍ x, f x ∂μ = 0` when `¬CompleteSpace E`.
* `MeasureTheory.average_undef`: `⨍ x, f x ∂μ = 0` when `¬Integrable f μ`.

* `ConvexOn.map_average_le_of_monotoneOn_Ici`: for `g` almost everywhere at least `a` over a
  finite nonzero measure, `Φ (⨍ g) ≤ ⨍ Φ ∘ g` when `Φ` is convex and monotone on `[a, ∞)` and
  `g`, `Φ ∘ g` are integrable; it rests on `ConvexOn.continuousOn_Ici_of_monotoneOn`.
* `TauCeti.enorm_setAverage_rpow_le`, `TauCeti.enorm_setAverage_le`: Hölder's bounds on an
  average over an arbitrary set, in `∫⁻` and `Lᵖ` form.
* `TauCeti.measure_mul_enorm_setAverage_rpow_le`: the measure form of Hölder's bound,
  `μ s * ‖⨍_s f‖ₑ ^ q ≤ ∫⁻_s ‖f‖ₑ ^ q` for `q ≥ 1`.
* `TauCeti.enorm_setAverage_le_eLpNorm_top`: the extended norm of the average over a set is at
  most the `L^∞` seminorm of `f` on the set, `‖⨍_s f‖ₑ ≤ eLpNorm f ∞ (μ.restrict s)`.
* `TauCeti.enorm_setAverage_le_setLAverage`: the extended norm of an average over a set is at most
  the average of the extended norm over the set.
* `TauCeti.measure_mul_enorm_setAverage_le`: the measure of a set times the extended norm of the
  average over it is at most the integral of the extended norm over it.
* `TauCeti.average_mono_ae`: the average of integrable real functions is monotone under an almost
  everywhere inequality.
* `TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm`: the mean of the extended norm of an
  integrable function over a set is the `ENNReal.ofReal` of the mean of its norm.
* `TauCeti.ofReal_setAverage_norm_le_setLAverage_enorm`: without integrability, the
  `ENNReal.ofReal` of the mean of the norm is still at most the mean of the extended norm.
* `TauCeti.ofReal_setAverage_norm_rpow`: the same for the power `‖h‖ ^ k`, `k ≥ 0`.
* `ContinuousLinearMap.average_apply`: an average of continuous linear maps, applied to a vector,
  is the average of the applications.
* `TauCeti.norm_setAverage_sub_le_of_subset`: the average over a subset `s ⊆ t`
  differs from a constant `c` by at most `μ t / μ s` times the average of `‖f - c‖` over `t`.
* `TauCeti.norm_sub_le_setAverage_add_div_mul_setAverage_of_subset`: two constants `c` and `d`
  approximating `g` on `s ⊆ t` and on `t` satisfy
  `‖c - d‖ ≤ ⨍_s ‖g - c‖ + (μ t / μ s) ⨍_t ‖g - d‖`.
* `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`: the average of a nonnegative function
  over a subset `s ⊆ t` is at most `μ t / μ s` times its average over `t`.
* `TauCeti.rpow_setLAverage_le_mul_rpow_setLAverage_of_subset`: if moreover `t` has finite
  measure and `μ t ≤ K μ s`, the `r`-th power of the average over `s` is at most `K ^ r` times that
  over `t`, for `r ≥ 0`.
* `TauCeti.enorm_setAverage_sub_le_of_subset`: the extended-norm form of
  `TauCeti.norm_setAverage_sub_le_of_subset`.
* `TauCeti.norm_setAverage_le_of_norm_le_const_ae'` and
  `TauCeti.norm_setAverage_le_of_norm_le_const`: an average of a function bounded in norm by `C`
  on `s`, almost everywhere or everywhere, is bounded in norm by `C`.
* `TauCeti.enorm_setAverage_sub_le_setLAverage`: on a set of finite positive measure, the average
  differs from a constant `c` by at most the average of `‖f - c‖ₑ`, with no integrability
  assumption.
* `TauCeti.sq_setAverage_norm_le_setAverage_norm_sq`: Jensen's inequality
  `(⨍_s ‖g‖)² ≤ ⨍_s ‖g‖²`, bounding the mean oscillation by the square mean oscillation.
* `TauCeti.measureReal_mul_sq_norm_setAverage_le`: the real form `μ s ‖f_s‖² ≤ ∫_s ‖f‖²`, for
  `f ∈ L²(s)`, of Hölder's bound `TauCeti.enorm_setAverage_rpow_le` at exponent `2`.
* `TauCeti.norm_le_add_sqrt_of_ae_eq`: a pointwise bound from `L²` and oscillation bounds.
* `TauCeti.laverage_const_mul`: a finite constant factor comes out of the lower average.
* `TauCeti.setLAverage_add_const`: a constant term comes out of the lower average over a set of
  finite nonzero measure.
* `TauCeti.laverage_enorm_add_le`: the lower average of the extended norm is subadditive.
* `TauCeti.laverage_rpow_enorm_rpow_inv_eq`: `(⨍ ‖f‖ ^ p) ^ (1/p)` is the `Lᵖ` seminorm divided by
  the `p`-th root of the total mass.
* `TauCeti.setLAverage_enorm_sq_le_of_setIntegral_le`: an estimate between Bochner integrals of
  squared norms over sets `s` and `t` with `μ t = k μ s`, read between averages in `ℝ≥0∞`.
* `TauCeti.ofReal_div_sq_mul_setLAverage_eq`: a factor `1 / λ²` in front of the average of `f²`
  moves inside it as `(f / λ)²`.
* `TauCeti.setLAverage_div_rpow_lt_top`: the average of `(f / c) ^ p` over `S` is finite when
  the integral of `f ^ p` over `S` is.
* `TauCeti.rpow_laverage_le_laverage_rpow`: Jensen's inequality `(⨍ u) ^ r ≤ ⨍ u ^ r` for a
  nonnegative function and `r ≥ 1`.
* `TauCeti.sq_setLAverage_enorm_le_ofReal_setAverage_norm_sq`: Jensen's inequality
  `(⨍_s ‖h‖ₑ)² ≤ ofReal (⨍_s ‖h‖²)` between a lower average and a Bochner average.
* `TauCeti.setLAverage_enorm_sq_le_of_ae_eq_zero`: the mean of `‖f‖²` is at most
  `2 (1 + θ⁻¹)` times the mean of `‖f - c‖²` when `f` vanishes on a proportion `θ` of the set.
* `TauCeti.exists_lt_of_measure_lt_of_le_setIntegral`: a set of measure below `δ / c` with
  integral at least `δ` contains a point where the function exceeds `c`.
* `TauCeti.setAverage_mul_setAverage_le_of_setLIntegral_mul_le`: a bound `C μ(B)²` on the product of
  the integrals of two almost everywhere nonnegative functions over `B` is a bound `C` on the
  product of their averages.
* `TauCeti.setLIntegral_enorm_sub_setAverage_le_add_of_integrableOn`: the deviation of `u` from its
  mean over `T` on `A ⊆ U` is at most that of an approximation `v`, plus `(1 + μ(U) / μ(T))` times
  the `L¹(U)` distance from `v` to `u`.
* `TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton`: the deviation from the mean vanishes on a
  subsingleton domain.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

section ENorm

variable {α E : Type*} {_ : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extended norm of an average is at most the average of the extended norm. -/
theorem enorm_average_le_laverage (μ : Measure α) (f : α → E) :
    ‖⨍ x, f x ∂μ‖ₑ ≤ ⨍⁻ x, ‖f x‖ₑ ∂μ := by
  rw [average_eq', laverage_eq']
  exact eNorm_integral_le_lintegral_eNorm _

/-- The extended norm of an average over a set is at most the average of the extended norm over
the set. -/
theorem enorm_setAverage_le_setLAverage (μ : Measure α) (f : α → E) (s : Set α) :
    ‖⨍ x in s, f x ∂μ‖ₑ ≤ ⨍⁻ x in s, ‖f x‖ₑ ∂μ :=
  enorm_average_le_laverage _ _

/-- The measure of a set times the extended norm of the average over it is at most the integral of
the extended norm over it. -/
theorem measure_mul_enorm_setAverage_le (μ : Measure α) (f : α → E) (s : Set α) :
    μ s * ‖⨍ x in s, f x ∂μ‖ₑ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  by_cases hs : μ s = ∞
  · simp [setAverage_eq, measureReal_def, hs]
  · rw [← measure_mul_setLAverage _ hs]
    gcongr
    exact enorm_setAverage_le_setLAverage μ f s

end ENorm

section Holder

variable {α F : Type*} [MeasurableSpace α] {mu : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : α → F} {p : ℝ≥0∞} {s : Set α}

/-- **Hölder's bound on an average**, in `∫⁻` form: the `q`-th power of the average of `f` over a
set `s` is at most `(μ s)⁻¹` times the integral of `‖f‖ ^ q` over `s`.
The single factor `(μ s)⁻¹` is what survives after the `q`-th power of the normalization
`(μ s)⁻¹` cancels against the `(μ s) ^ (q - 1)` of Hölder's inequality.
No measurability or integrability hypothesis is needed, since a function not integrable on `s`
has average zero. -/
theorem enorm_setAverage_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    ‖⨍ y in s, f y ∂mu‖ₑ ^ q ≤ (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq
  by_cases hs0 : mu s = 0
  · simp [setAverage_eq, measureReal_def, hs0, ENNReal.zero_rpow_of_pos hq0]
  by_cases hs : mu s = ∞
  · simp [setAverage_eq, measureReal_def, hs, ENNReal.zero_rpow_of_pos hq0]
  -- Jensen's inequality for the integral over `s`, normalized by `μ s`.
  have hJ := enorm_integral_rpow_le_measure_univ_rpow_mul (μ := mu.restrict s) f hq
  rw [Measure.restrict_apply_univ] at hJ
  have hnorm : ‖(mu.real s)⁻¹‖ₑ = (mu s)⁻¹ := by
    rw [eNorm_inv (by simp [measureReal_def, ENNReal.toReal_eq_zero_iff, hs0, hs]),
      Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hs]
  have hexp : -q + (q - 1) = (-1 : ℝ) := by ring
  calc ‖⨍ y in s, f y ∂mu‖ₑ ^ q
      = (mu s)⁻¹ ^ q * ‖∫ y in s, f y ∂mu‖ₑ ^ q := by
        rw [setAverage_eq, eNorm_smul, hnorm, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    _ ≤ (mu s)⁻¹ ^ q * (mu s ^ (q - 1) * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu) := mul_le_mul' le_rfl hJ
    _ = (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
        rw [← mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hs0 hs,
          hexp, ENNReal.rpow_neg_one]

/-- The extended norm of the average of `f` over a set `s` is at most the essential supremum of
`‖f‖ₑ` on `s`, that is, the `L^∞` seminorm of `f` on `s`:
`‖⨍_s f‖ₑ ≤ eLpNorm f ∞ (μ.restrict s)`. This is the `p = ∞` case of `enorm_setAverage_le`. -/
theorem enorm_setAverage_le_eLpNorm_top :
    ‖⨍ y in s, f y ∂mu‖ₑ ≤ eLpNorm f ∞ (mu.restrict s) :=
  ((enorm_setAverage_le_setLAverage mu f s).trans
    (laverage_le_essSup (μ := mu.restrict s) fun x ↦ ‖f x‖ₑ)).trans eLpNormEssSup_le_eLpNorm_top

/-- **Hölder's bound on an average**: the average of `f` over a set `s` is at most
`μ s ^ (-1/p)` times the `Lᵖ` seminorm of `f` on `s`, for `1 ≤ p ≤ ∞`. At `p = 1` this is the
bound by the average of `‖f‖`, and the volume factor sharpens as `p` grows because a larger
exponent controls the mass of `s` more efficiently; at `p = ∞` the factor is `1` and the bound is
the essential supremum of `‖f‖` on `s`. No measurability or integrability hypothesis
is needed, since a function not integrable on `s` has average zero. -/
theorem enorm_setAverage_le (hp : 1 ≤ p) :
    ‖⨍ y in s, f y ∂mu‖ₑ ≤ mu s ^ (-(p.toReal)⁻¹) * eLpNorm f p (mu.restrict s) := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simpa using enorm_setAverage_le_eLpNorm_top
  by_cases hf : IntegrableOn f s mu
  swap
  · simp [setAverage_eq, integral_undef hf]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : (0 : ℝ) < p.toReal := one_pos.trans_le hq
  have hroot := ENNReal.rpow_le_rpow
    (enorm_setAverage_rpow_le (f := f) (mu := mu) (s := s) (q := p.toReal) hq) (inv_pos.mpr hq0).le
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one] at hroot
  refine hroot.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf.aestronglyMeasurable, one_div]

end Holder

section Jensen

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Jensen's inequality for the average of a nonnegative function**: for `r ≥ 1`, the `r`-th
power of the average of `u` is at most the average of `u ^ r`. No finiteness is assumed: if the
measure is zero or infinite, both averages vanish. -/
theorem rpow_laverage_le_laverage_rpow {u : X → ℝ≥0∞} {r : ℝ}
    (hr : 1 ≤ r) : (⨍⁻ x, u x ∂μ) ^ r ≤ ⨍⁻ x, u x ^ r ∂μ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  rw [laverage_eq, laverage_eq]
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · rw [Measure.measure_univ_eq_zero.1 h0]
    simp [ENNReal.zero_rpow_of_pos hr0]
  rcases eq_or_ne (μ Set.univ) ∞ with htop | htop
  · simp [htop, ENNReal.zero_rpow_of_pos hr0]
  have key := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ) (u := u) hr
  have hpow0 : μ Set.univ ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
  have hpowtop : μ Set.univ ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr0.le htop
  rw [ENNReal.div_rpow_of_nonneg _ _ hr0.le, ENNReal.div_le_iff hpow0 hpowtop]
  calc (∫⁻ x, u x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := key
    _ = (∫⁻ x, u x ^ r ∂μ) / μ Set.univ * μ Set.univ ^ r := by
      rw [ENNReal.rpow_sub _ _ h0 htop, ENNReal.rpow_one, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul]
      ring

end Jensen

section Subset

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s t : Set X}

/-- The average of a nonnegative function over a subset `s` of `t` is at most `μ t / μ s` times
its average over `t`. -/
theorem setLAverage_le_div_mul_setLAverage_of_subset {g : X → ℝ≥0∞} (hst : s ⊆ t)
    (ht : μ t ≠ ⊤) : ⨍⁻ x in s, g x ∂μ ≤ μ t / μ s * ⨍⁻ x in t, g x ∂μ := by
  rcases eq_or_ne (μ t) 0 with ht0 | ht0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ (measure_mono_null hst ht0),
      ENNReal.zero_div]
    exact zero_le
  have h : μ t / μ s * ((∫⁻ x in t, g x ∂μ) / μ t) = (∫⁻ x in t, g x ∂μ) / μ s := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_div_cancel ht0 ht,
      ← ENNReal.div_eq_inv_mul]
  rw [setLAverage_eq, setLAverage_eq, h]
  exact ENNReal.div_le_div_right (lintegral_mono_set hst) _

/-- The average of `f` over a subset `s` of `t` differs from a constant `c` by at most `μ t / μ s`
times the average of `‖f - c‖ₑ` over `t`. This is the extended-norm form of
`TauCeti.norm_setAverage_sub_le_of_subset`. No integrability is assumed: if `f` is not integrable
on `s`, the right-hand side is infinite. -/
theorem enorm_setAverage_sub_le_of_subset (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ⊤)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ₑ ≤ μ t / μ s * ⨍⁻ x in t, ‖f x - c‖ₑ ∂μ := by
  have hs' : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
  by_cases hfi : IntegrableOn f s μ
  · calc ‖(⨍ x in s, f x ∂μ) - c‖ₑ = ‖⨍ x in s, (f x - c) ∂μ‖ₑ := by
          rw [setAverage_fun_sub hfi (integrableOn_const hs'), setAverage_const hs hs']
      _ ≤ ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := enorm_setAverage_le_setLAverage _ _ _
      _ ≤ μ t / μ s * ⨍⁻ x in t, ‖f x - c‖ₑ ∂μ :=
          setLAverage_le_div_mul_setLAverage_of_subset hst ht
  -- If `f` is not integrable on `s`, then `‖f - c‖ₑ` has infinite integral over `s ⊆ t`.
  have htop : ∫⁻ x in t, ‖f x - c‖ₑ ∂μ = ⊤ := by
    refine top_le_iff.1 ((top_le_iff.2 ?_).trans (lintegral_mono_set hst))
    by_contra h
    have hfc : IntegrableOn (fun x => f x - c) s μ :=
      ⟨hf.sub aestronglyMeasurable_const, lt_top_iff_ne_top.2 h⟩
    exact hfi ((hfc.add (integrableOn_const hs')).congr (.of_forall fun x => by simp))
  have hts : μ t / μ s ≠ 0 := by
    rw [Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨fun h => hs (measure_mono_null hst h), hs'⟩
  rw [setLAverage_eq, htop, ENNReal.top_div_of_ne_top ht, ENNReal.mul_top hts]
  exact le_top

/-- On a set of finite positive measure, the average of an almost everywhere strongly measurable
`f` differs from a constant `c` by at most the average of `‖f - c‖ₑ`. No integrability is assumed:
if `f` is not integrable on `s`, the right-hand side is infinite. -/
theorem enorm_setAverage_sub_le_setLAverage (hf : AEStronglyMeasurable f (μ.restrict s))
    (hs : μ s ≠ 0) (hs' : μ s ≠ ⊤) (c : F) :
    ‖(⨍ x in s, f x ∂μ) - c‖ₑ ≤ ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  simpa [ENNReal.div_self hs hs'] using enorm_setAverage_sub_le_of_subset subset_rfl hs hs' hf c

end Subset

section Subsingleton

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {u : X → F} {S : Set X}

/-- On a subsingleton domain a function is constant, so its deviation from its mean over any set
`S` of finite positive measure vanishes. -/
theorem enorm_sub_setAverage_eq_zero_of_subsingleton [Subsingleton X] (x : X)
    (hS₀ : μ S ≠ 0) (hS_top : μ S ≠ ∞) : ‖u x - ⨍ y in S, u y ∂μ‖ₑ = 0 := by
  have hu : u = fun _ => u x := funext fun y => congrArg u (Subsingleton.elim y x)
  rw [hu, setAverage_const hS₀ hS_top, sub_self, eNorm_zero]

end Subsingleton

end TauCeti

