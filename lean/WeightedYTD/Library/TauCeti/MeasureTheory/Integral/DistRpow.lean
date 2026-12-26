/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.DistRpow of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integrals of negative powers of the distance against growth-bounded weights

In a pseudometric measure space whose balls of radius `r > R` satisfy the growth bound
`μ (ball y r) ≤ A rⁿ` (with `A : ℝ≥0∞`), the tail integral of `x ↦ dist x y ^ (-s)` obeys,
for `n < s` and `R > 0`, the extended-valued bound

`∫_{dist x y > R} dist x y ^ (-s) dx ≤ A 2ⁿ R ^ (n - s) / (1 - 2 ^ (n - s))`

(`TauCeti.setLIntegral_ofReal_dist_rpow_neg_le`). When `A < ∞` the right-hand side is finite, so
`dist x y ^ (-s)` is integrable on `{x | R < dist x y}`. The exponent `n` need not be an integer.
For an additive Haar measure on a finite-dimensional real normed space the growth bound holds with
`n` the dimension and `A` the measure of the unit ball
(`MeasureTheory.Measure.setLIntegral_ofReal_norm_rpow_neg_le`).

More generally, the measure may be replaced by a weight `g ≥ 0` whose mass on balls grows like a
power of the radius, `∫_{B(y, r)} g ≤ M r^λ`. Away from the pole, for `0 ≤ s` and `λ < s`,

`∫_{dist x y ≥ R} dist x y ^ (-s) g(x) dx ≤ M 2^λ R ^ (λ - s) / (1 - 2 ^ (λ - s))`

(`TauCeti.setLIntegral_ofReal_dist_rpow_neg_mul_le`), and near the pole, for `0 ≤ s < λ`,

`∫_{B(y, ρ)} dist x y ^ (-s) g(x) dx ≤ M 2^s ρ ^ (λ - s) / (1 - 2 ^ (s - λ))`

(`TauCeti.setLIntegral_ball_ofReal_dist_rpow_neg_mul_le`). These are the two halves of the
estimates for potentials of functions in Morrey spaces, where `g = |f|`.

For `0 ≤ s` the proofs split the region into dyadic annuli: `2ᵏ R ≤ dist x y < 2ᵏ⁺¹ R` away from
the pole and `2⁻ᵏ⁻¹ ρ < dist x y ≤ 2⁻ᵏ ρ` near it. On each annulus `dist x y ^ (-s)` is at most
its value on the inner sphere, and the annulus lies in a ball of mass at most `M` times a power of
its radius, so the annuli contribute a convergent geometric series. The unweighted bound is the
case `g = 1`. For `s < 0` the dyadic bound on an annulus fails and the unweighted statement is
degenerate: if `A < ∞` the growth bound forces `μ = 0`, and if `A = ∞` the right-hand side is
`∞`.

## Main declarations

* `TauCeti.setLIntegral_ofReal_dist_rpow_neg_le`: the tail bound for `dist x y ^ (-s)`.
* `TauCeti.setLIntegral_ofReal_dist_rpow_neg_mul_le`,
  `TauCeti.setLIntegral_ball_ofReal_dist_rpow_neg_mul_le`: the bounds against a weight, away from
  and near the pole.
* `TauCeti.ofReal_dist_rpow_neg_le_tsum`: off the ball `B(c, 2 r)`, `dist z c ^ (-s)` is dominated
  by a sum over the dyadic balls `B(c, 2^(k+2) r)` of the value `(2^(k+1) r) ^ (-s)` it bounds on
  the `k`-th annulus.
* `TauCeti.measure_closedBall_le_of_forall_mem`: a growth bound on the balls centred in a set
  carrying the measure holds, with constant `2ᵅ C`, on all balls of at most half the radius.
* `MeasureTheory.Measure.setLIntegral_ofReal_norm_rpow_neg_le`: the tail bound for `‖x‖ ^ (-s)`
  under an additive Haar measure, for `s` above the dimension.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

section Weighted

variable [OpensMeasurableSpace X]

/-- **A power of the distance against a weight, away from the pole.** If a weight `g` has mass
`∫_{B(y, r)} g ≤ M r^λ` on the balls about `y` of radius `r > R`, then for `λ < s`, `0 ≤ s` and
`R > 0`,

`∫_{dist x y ≥ R} dist x y ^ (-s) g(x) dx ≤ M 2^λ R^(λ - s) / (1 - 2^(λ - s))`. -/
theorem setLIntegral_ofReal_dist_rpow_neg_mul_le {y : X} {g : X → ℝ≥0∞} {M : ℝ≥0∞}
    {s lam R : ℝ} (hg : ∀ r, R < r → ∫⁻ x in ball y r, g x ∂μ ≤ M * ENNReal.ofReal (r ^ lam))
    (hs : 0 ≤ s) (hlams : lam < s) (hR : 0 < R) :
    ∫⁻ x in {x | R ≤ dist x y}, ENNReal.ofReal (dist x y ^ (-s)) * g x ∂μ ≤
      M * ENNReal.ofReal (2 ^ lam / (1 - 2 ^ (lam - s)) * R ^ (lam - s)) := by
  set q : ℝ := 2 ^ (lam - s)
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq0 : 0 ≤ q := by positivity
  -- The dyadic annuli `2ᵏ R ≤ dist x y < 2ᵏ⁺¹ R` cover the region `R ≤ dist x y`.
  set S : ℕ → Set X := fun k => (fun x => dist x y) ⁻¹' Ico (2 ^ k * R) (2 ^ (k + 1) * R)
  have hcover : {x | R ≤ dist x y} ⊆ ⋃ k, S k := by
    intro x hx
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hR).2 hx) one_lt_two
    exact mem_iUnion.2 ⟨k, (le_div_iff₀ hR).1 hk, (div_lt_iff₀ hR).1 hk'⟩
  -- On the `k`-th annulus the kernel is at most `(2ᵏ R) ^ (-s)`, and the annulus lies in the
  -- ball of radius `2ᵏ⁺¹ R`.
  have hS (k : ℕ) : ∫⁻ x in S k, ENNReal.ofReal (dist x y ^ (-s)) * g x ∂μ ≤
      M * ENNReal.ofReal (2 ^ lam * R ^ (lam - s) * q ^ k) := by
    set u : ℝ := 2 ^ k * R
    have hRu : R ≤ u := le_mul_of_one_le_left hR.le (one_le_pow₀ one_le_two)
    have hu : 0 < u := hR.trans_le hRu
    have hpow : u ^ (-s) * (2 * u) ^ lam = 2 ^ lam * R ^ (lam - s) * q ^ k := by
      have hqk : q ^ k * R ^ (lam - s) = u ^ (lam - s) := by
        rw [Real.rpow_pow_comm zero_le_two, ← Real.mul_rpow (by positivity) hR.le]
      rw [mul_assoc, mul_comm (R ^ _), hqk, sub_eq_add_neg, Real.rpow_add hu,
        Real.mul_rpow zero_le_two hu.le]
      ring
    have hSk : MeasurableSet (S k) :=
      measurableSet_Ico.preimage (continuous_id.dist continuous_const).measurable
    calc ∫⁻ x in S k, ENNReal.ofReal (dist x y ^ (-s)) * g x ∂μ
        ≤ ∫⁻ x in S k, ENNReal.ofReal (u ^ (-s)) * g x ∂μ := by
          exact setLIntegral_mono' hSk fun x hx => mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hu hx.1 (neg_nonpos.2 hs))) _
      _ = ENNReal.ofReal (u ^ (-s)) * ∫⁻ x in S k, g x ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (u ^ (-s)) * (M * ENNReal.ofReal ((2 * u) ^ lam)) := by
          gcongr
          refine (lintegral_mono_set fun x hx => mem_ball.2 ?_).trans (hg _ (by linarith))
          exact hx.2.trans_eq (by ring)
      _ = M * ENNReal.ofReal (2 ^ lam * R ^ (lam - s) * q ^ k) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), hpow]
  calc ∫⁻ x in {x | R ≤ dist x y}, ENNReal.ofReal (dist x y ^ (-s)) * g x ∂μ
      ≤ ∫⁻ x in ⋃ k, S k, ENNReal.ofReal (dist x y ^ (-s)) * g x ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' k, ∫⁻ x in S k, ENNReal.ofReal (dist x y ^ (-s)) * g x ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k, M * ENNReal.ofReal (2 ^ lam * R ^ (lam - s) * q ^ k) := by gcongr with k; exact hS k
    _ = M * ENNReal.ofReal (2 ^ lam / (1 - q) * R ^ (lam - s)) := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0 hq1]
        congr 2
        ring

/-- **The tail of a power of the distance.** If the balls about `y` of radius `r > R` satisfy the
growth bound `μ (ball y r) ≤ A rⁿ`, then for `n < s` and `R > 0`,

`∫_{dist x y > R} dist x y ^ (-s) dx ≤ A 2ⁿ R ^ (n - s) / (1 - 2 ^ (n - s))`. -/
theorem setLIntegral_ofReal_dist_rpow_neg_le {y : X} {A : ℝ≥0∞} {n s R : ℝ}
    (hμ : ∀ r, R < r → μ (ball y r) ≤ A * ENNReal.ofReal (r ^ n))
    (hns : n < s) (hR : 0 < R) :
    ∫⁻ x in {x | R < dist x y}, ENNReal.ofReal (dist x y ^ (-s)) ∂μ ≤
      A * ENNReal.ofReal (2 ^ n / (1 - 2 ^ (n - s)) * R ^ (n - s)) := by
  set q : ℝ := 2 ^ (n - s)
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- For negative `s`, the growth bound forces `μ = 0` unless `A = ⊤`, when the bound is trivial.
  rcases lt_or_ge s 0 with hs | hs
  · by_cases hA : A = ⊤
    · have hpos : 0 < 2 ^ n / (1 - q) * R ^ (n - s) :=
        mul_pos (div_pos (by positivity) (sub_pos.2 hq1)) (by positivity)
      simp [hA, hpos]
    · have hball (r : ℝ) (hr : R < r) : μ (ball y r) = 0 := by
        refine le_antisymm (ge_of_tendsto (b := μ (ball y r)) (x := Filter.atTop)
          (f := fun t : ℝ ↦ A * ENNReal.ofReal (t ^ n)) ?_ ?_) bot_le
        · have h0 : Filter.Tendsto (fun t : ℝ ↦ t ^ n) Filter.atTop (nhds 0) := by
            simpa using tendsto_rpow_neg_atTop (y := -n) (by linarith)
          simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0) (Or.inr hA)
        · filter_upwards [Filter.eventually_ge_atTop r] with t ht
          exact (measure_mono (ball_subset_ball ht)).trans (hμ t (hr.trans_le ht))
      have hμ0 : μ = 0 := by
        refine Measure.measure_univ_eq_zero.1 ?_
        have : (univ : Set X) = ⋃ k : ℕ, ball y (R + k + 1) := by
          refine (eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_).symm
          obtain ⟨k, hk⟩ := exists_nat_gt (dist x y - R)
          exact ⟨k, mem_ball.2 (by linarith)⟩
        rw [this]
        exact measure_iUnion_null fun k ↦ hball _ (by linarith [k.cast_nonneg (α := ℝ)])
      simp [hμ0]
  -- For `s ≥ 0` this is the weighted bound for the weight `1`.
  calc ∫⁻ x in {x | R < dist x y}, ENNReal.ofReal (dist x y ^ (-s)) ∂μ
      ≤ ∫⁻ x in {x | R ≤ dist x y}, ENNReal.ofReal (dist x y ^ (-s)) * 1 ∂μ := by
        simp_rw [mul_one]
        exact lintegral_mono_set fun x (hx : R < dist x y) => hx.le
    _ ≤ _ := setLIntegral_ofReal_dist_rpow_neg_mul_le (g := 1)
        (fun r hr => by simpa using hμ r hr) hs hns hR

end Weighted

end TauCeti

namespace MeasureTheory.Measure

open Metric

/-- **The tail of a negative power of the norm.** For an additive Haar measure `μ` on a
finite-dimensional real normed space of dimension `n`, `n < s` and `R > 0`,

`∫_{‖x‖ > R} ‖x‖ ^ (-s) dx ≤ μ (B(0, 1)) 2ⁿ R ^ (n - s) / (1 - 2 ^ (n - s))`. -/
theorem setLIntegral_ofReal_norm_rpow_neg_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : ℝ} (hs : Module.finrank ℝ E < s) {R : ℝ}
    (hR : 0 < R) :
    ∫⁻ x in {x | R < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-s)) ∂μ ≤
      μ (ball 0 1) * ENNReal.ofReal (2 ^ (Module.finrank ℝ E : ℝ) /
        (1 - 2 ^ (Module.finrank ℝ E - s)) * R ^ (Module.finrank ℝ E - s)) := by
  simpa using TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (y := 0) (μ := μ) (A := μ (ball 0 1))
    (fun r hr ↦ by rw [Measure.addHaar_ball_of_pos μ 0 (hR.trans hr), mul_comm, Real.rpow_natCast])
    hs hR

end MeasureTheory.Measure
