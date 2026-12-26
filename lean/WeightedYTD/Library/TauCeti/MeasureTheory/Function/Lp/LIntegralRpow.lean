/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.LIntegralRpow of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# `Lᵖ` seminorm bounds out of bounds between the integrals `∫⁻ ‖·‖ₑ ^ p`

For `0 < p < ∞` the `Lᵖ` seminorm of an a.e. strongly measurable `v` is the `p`-th root of
`∫⁻ ‖v x‖ₑ ^ p ∂μ` (a function that is not a.e. strongly measurable has seminorm `∞`), so a
bound `∫⁻ ‖v‖ₑ ^ p ≤ c ^ p * ∫⁻ ‖w‖ₑ ^ p` between those integrals, with a real factor `c ≥ 0`,
implies the bound `‖v‖_p ≤ c * ‖w‖_p` between the seminorms; this also holds at `p = 0`, but not at
`p = ∞`. This file records that implication, which is the direction an estimate proved by
integration produces.

The two functions are allowed to take values in different spaces, and those spaces need carry
nothing beyond an extended norm, since that is all `eLpNorm` reads. In particular the statement
covers comparing a function with its derivative.

## Main declarations

* `TauCeti.eLpNorm_rpow_eq_lintegral`: for an a.e. measurable `ℝ≥0∞`-valued function, the `p`-th
  power of the `Lᵖ` seminorm is the integral `∫⁻ f ^ p`; `TauCeti.eLpNorm_eq_lintegral_rpow` is
  the same identity solved for the seminorm, and `TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow`
  the same identity at a real exponent `q`, read through `ENNReal.ofReal q`.
* `TauCeti.eLpNorm_two_sq_eq_lintegral`: the square of the `L²` seminorm is the integral of the
  squared extended norm.
* `TauCeti.lintegral_enorm_indicator_rpow_two`: the integral of `‖1_S F‖ₑ ^ 2` is the square of the
  `L²(S)` seminorm of `F`; `TauCeti.lintegral_enorm_indicator_rpow_two_ne_top` records that it is
  finite for `F ∈ L²(S)`.
* `TauCeti.eLpNorm_ennreal_le_of_ae_tendsto`: the `ℝ≥0∞`-valued Fatou lemma for the `Lᵖ` seminorm,
  along any countably generated filter at arbitrary `p : ℝ≥0∞`.
* `TauCeti.ae_lt_top_of_eLpNorm_ne_top`: at any nonzero exponent, an `ℝ≥0∞`-valued function with
  finite `Lᵖ` seminorm is finite almost everywhere.
* `TauCeti.exists_measurable_le_lt_eLpNorm`: on a σ-finite space, the `Lᵖ` seminorm of an
  `ℝ≥0∞`-valued function, `0 < p < ∞`, is approximated from below by the seminorms of measurable
  minorants with finite seminorm.
* `TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le`: for an a.e. strongly measurable `v`, a real
  factor `c ≥ 0` and a finite exponent `p` (`0` included), from
  `∫⁻ ‖v‖ₑ ^ p ∂μ ≤ c ^ p * ∫⁻ ‖w‖ₑ ^ p ∂ν` conclude `‖v‖_{p,μ} ≤ c * ‖w‖_{p,ν}`, for measures `μ`
  and `ν` on possibly different spaces; no measurability of `w` is needed.
* `TauCeti.rpow_lintegral_le_measure_univ_rpow_mul`: Hölder's extended-valued integral inequality
  `(∫⁻ u) ^ r ≤ μ univ ^ (r - 1) * ∫⁻ u ^ r` for `u : α → ℝ≥0∞`.  On a finite measure space it
  expresses the nesting `L^r ⊆ L¹`; for a general `μ` it is only the inequality.
-/

public section

namespace TauCeti

open Filter
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology

/-- The square of the `L²` seminorm of an a.e. strongly measurable function is the integral of
its squared extended norm. -/
theorem eLpNorm_two_sq_eq_lintegral {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ENorm ε] {f : α → ε} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  simpa only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hf

/-- Turn a bound between the `∫⁻ ‖·‖ₑ ^ p` integrals into a bound between the `Lᵖ` seminorms.
The two functions may have different codomains, which is what lets such a bound compare a
function with its derivative; only a topology and an extended norm on each is needed.

Only the function on the left has to be a.e. strongly measurable: without that its `Lᵖ` seminorm
is `∞` by definition, whatever the integral bound says, while a non-measurable `w` only makes the
right-hand side larger. The factor `c` is a nonnegative real number, and the exponent must be
finite: `0` is allowed, where the left-hand side vanishes, but `∞` is not, since there
`p.toReal = 0` and the hypothesis carries no information. The two integrals may be taken against
different measures `μ` and `ν`, even on different spaces, as when an estimate is transported by a
change of variables. -/
theorem eLpNorm_le_eLpNorm_of_lintegral_rpow_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {G H : Type*} [ENorm G] [TopologicalSpace G] [ENorm H] [TopologicalSpace H]
    {v : α → G} {w : β → H} {c : ℝ}
    (hc : 0 ≤ c) {p : ℝ≥0∞} (hp : p ≠ ∞) (hv : AEStronglyMeasurable v μ)
    (h : ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) :
    eLpNorm v p μ ≤ ENNReal.ofReal c * eLpNorm w p ν := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hv]
    exact zero_le
  have hr0 : (0 : ℝ) < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hwle : (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ≤ eLpNorm w p ν := by
    by_cases hw : AEStronglyMeasurable w ν
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hw).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hv]
  calc (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal c * (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hc hr0.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal c * eLpNorm w p ν := by gcongr

/-- **Hölder's inequality in extended-valued `∫⁻` form**, raised to the power `r`: the `L¹`
integral of `u : α → ℝ≥0∞` is controlled by its `L^r` integral at the cost of the factor
`μ univ ^ (r - 1)`.  Stated for an `ℝ≥0∞`-valued `u`, so a norm-valued application passes
`fun x => ‖f x‖ₑ`; no measurability of `u` is needed.

On a finite measure space this is the nesting `L^r ⊆ L¹`; for a general `μ` it is only the
displayed inequality, which does not by itself give that inclusion.  No finiteness is assumed, and
the bound is not vacuous when `μ univ = ∞`: arithmetic in `ℝ≥0∞` makes the right-hand side `0`
rather than `∞` whenever `∫⁻ ‖f‖ₑ ^ r = 0`, and the inequality still holds there: a zero lower
integral of `u ^ r` forces a zero lower integral of `u`.  (This does not make a nonmeasurable `u`
vanish almost everywhere.) -/
theorem rpow_lintegral_le_measure_univ_rpow_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, u x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
  have main (g : α → ℝ≥0∞) (hu : AEMeasurable g μ) :
      (∫⁻ x, g x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := by
    have hf : AEStronglyMeasurable g μ := hu.aestronglyMeasurable
    have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
    have hCr : eLpNorm g (ENNReal.ofReal r) μ = (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hf,
        ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
    have holder : ∫⁻ x, g x ∂μ
        ≤ (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r) := by
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := g) (μ := μ) hle hf
      rw [eLpNorm_one_eq_lintegral_eNorm hf, hCr, ENNReal.toReal_one,
        ENNReal.toReal_ofReal hr0.le, div_one] at this
      simpa only [eNorm_eq_self] using this
    have hinv : 1 / r * r = 1 := by field_simp
    have hexp : (1 - 1 / r) * r = r - 1 := by field_simp
    calc (∫⁻ x, g x ∂μ) ^ r
        ≤ ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r)) ^ r :=
          ENNReal.rpow_le_rpow holder hr0.le
      _ = ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r)) ^ r * (μ Set.univ ^ (1 - 1 / r)) ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le
      _ = (∫⁻ x, g x ^ r ∂μ) * μ Set.univ ^ (r - 1) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hinv, hexp, ENNReal.rpow_one]
      _ = μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := mul_comm _ _
  -- Replace `u` by a measurable minorant `g ≤ u` with the same lower integral.
  obtain ⟨g, hgm, hgu, hg⟩ := exists_measurable_le_lintegral_eq μ u
  calc (∫⁻ x, u x ∂μ) ^ r = (∫⁻ x, g x ∂μ) ^ r := by rw [hg]
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := main g hgm.aemeasurable
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
        gcongr with x
        exact hgu x

end TauCeti
