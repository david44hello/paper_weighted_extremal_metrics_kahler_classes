/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Analytic.MultiIndex.TaylorCoeff of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.Coeff
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import WeightedYTD.Library.TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import WeightedYTD.Library.TauCeti.GroupTheory.Perm.FiberSubgroup
import WeightedYTD.Library.TauCeti.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Multi-index Taylor coefficients of analytic functions

For a function `f : (ι → 𝕜) → F` on a finite product over a nontrivially normed field `𝕜`,
`TauCeti.mvTaylorCoeff f x α` is the multi-index Taylor coefficient of `f` at `x` of index
`α : ι → ℕ`: the coefficient `p.mvCoeff α` of `(z - x) ^ α` in any formal multilinear power series
`p` representing `f` around `x`, and `0` when `f` is not analytic at `x`. By the identity theorem
in multi-index form (`HasFPowerSeriesAt.mvCoeff_eq_of_eventuallyEq`), this value does not depend
on the choice of formal power series `p`.

Relating Taylor coefficients to iterated derivatives multiplies by the multi-index factorial
`∏ i, (α i)!` rather than dividing by it (`AnalyticAt.prod_factorial_smul_mvTaylorCoeff`), so the
formula holds in arbitrary characteristic. Under a continuous linear change of variables `A`,
vanishing of all Taylor coefficients of a fixed total degree `k` at `A x` transfers to `G ∘ A` at
`x` (`ContinuousLinearMap.mvTaylorCoeff_comp_eq_zero`), whereas coordinatewise bounds `α i < m` do
not.

## Main definitions and results

* `TauCeti.mvTaylorCoeff`: the multi-index Taylor coefficient of `f` at `x`, equal to `0` if `f`
  is not analytic at `x`.
* `HasFPowerSeriesAt.mvTaylorCoeff_eq` and `HasFPowerSeriesOnBall.mvTaylorCoeff_eq`: agreement
  with `FormalMultilinearSeries.mvCoeff` for any power series of `f` at `x`.
* `Filter.EventuallyEq.mvTaylorCoeff_eq`,
  `AnalyticAt.eventuallyEq_zero_iff_forall_mvTaylorCoeff_eq_zero`, and
  `AnalyticAt.eventuallyEq_iff_forall_mvTaylorCoeff_eq`: locality and analytic-germ extensionality.
* `TauCeti.mvTaylorCoeff_const`, `TauCeti.mvTaylorCoeff_zero`, `TauCeti.mvTaylorCoeff_one`,
  `TauCeti.mvTaylorCoeff_const_smul`, `TauCeti.mvTaylorCoeff_neg`,
  `AnalyticAt.mvTaylorCoeff_add`, `AnalyticAt.mvTaylorCoeff_sub`, `TauCeti.mvTaylorCoeff_sum`,
  `TauCeti.mvTaylorCoeff_comp_add_right`, `TauCeti.mvTaylorCoeff_comp_sub`: algebraic and
  translation properties.
* `AnalyticAt.exists_hasSum_mvTaylorCoeff` and `TauCeti.mvTaylorCoeff_eq_of_hasSum`: local
  normally convergent multi-index expansion on a polydisc and characterization of Taylor
  coefficients by such an expansion.
* `AnalyticAt.mvTaylorCoeff_comp_update`: fixing a coordinate at any value retains exactly the
  coefficients with exponent zero in that coordinate, based at the updated center.
* `TauCeti.mvTaylorCoeff_prod_pow_smul`, `TauCeti.mvTaylorCoeff_prod_pow`,
  `TauCeti.mvTaylorCoeff_prod_sub_pow_smul`, `TauCeti.mvTaylorCoeff_prod_sub_pow`, and
  `TauCeti.mvTaylorCoeff_apply`: Taylor coefficients of monomials and coordinate projections.
* `AnalyticAt.mvTaylorCoeff_smul` and `AnalyticAt.mvTaylorCoeff_mul`: the Cauchy product rule
  over `Finset.Iic α` for normed-algebra actions and products.
* `AnalyticAt.prod_factorial_smul_mvTaylorCoeff`,
  `AnalyticAt.norm_prod_factorial_smul_mvTaylorCoeff_le`, and
  `AnalyticAt.factorial_smul_mvTaylorCoeff_of_unique`: agreement and norm bound with
  `iteratedFDeriv` and, in one variable, `iteratedDeriv`.
* `AnalyticOnNhd.mvTaylorCoeff`: in characteristic zero, each Taylor coefficient is analytic in
  the centre on the analytic locus of `f`.
* `ContinuousLinearMap.mvTaylorCoeff_comp_left`,
  `ContinuousLinearEquiv.mvTaylorCoeff_comp_left`, and
  `ContinuousLinearMap.mvTaylorCoeff_comp_eq_zero`: postcomposition with continuous linear maps and
  equivalences, and preservation of vanishing in a given total degree under precomposition.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Chapter 4.
* Multi-index Taylor coefficients are also formalized in Michail Karatarakis's development of
  Baker's theorem (`mkaratarakis/mathlib4`, branch `baker`, commit `1d51891b5b`,
  `Mathlib/NumberTheory/Transcendental/Baker/TaylorCoeff.lean`, Apache 2.0).
-/

public section

open Filter Finset Topology
open scoped NNReal ENNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

open Classical in
/-- The **multi-index Taylor coefficient** of `f : (ι → 𝕜) → F` at `x` of index `α : ι → ℕ`: the
coefficient of `∏ i, (z i - x i) ^ α i` in the power series expansion of `f` about `x`, and `0` if
`f` is not analytic at `x`. -/
noncomputable def mvTaylorCoeff (f : (ι → 𝕜) → F) (x : ι → 𝕜) (α : ι → ℕ) : F :=
  if h : AnalyticAt 𝕜 f x then h.choose.mvCoeff α else 0

end TauCeti

/-- **Independence of the chosen power series**: if `f` has the formal multilinear series `p` at
`x`, then `TauCeti.mvTaylorCoeff f x α = p.mvCoeff α`. -/
theorem HasFPowerSeriesAt.mvTaylorCoeff_eq {f : (ι → 𝕜) → F}
    {p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F} {x : ι → 𝕜} (hp : HasFPowerSeriesAt f p x)
    (α : ι → ℕ) : TauCeti.mvTaylorCoeff f x α = p.mvCoeff α := by
  have hf : AnalyticAt 𝕜 f x := ⟨p, hp⟩
  simp only [TauCeti.mvTaylorCoeff, hf, ↓reduceDIte]
  exact hf.choose_spec.mvCoeff_eq_of_eventuallyEq hp EventuallyEq.rfl α

/-- If `f` has the formal multilinear series `p` on a ball around `x`, its Taylor coefficients at
`x` are the multi-index coefficients of `p`. -/
theorem HasFPowerSeriesOnBall.mvTaylorCoeff_eq {f : (ι → 𝕜) → F}
    {p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F} {x : ι → 𝕜} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p x r) (α : ι → ℕ) :
    TauCeti.mvTaylorCoeff f x α = p.mvCoeff α :=
  hp.hasFPowerSeriesAt.mvTaylorCoeff_eq α

namespace AnalyticAt

open TauCeti

/-- **Local multi-index expansion of an analytic function**: if `f` is analytic at `x`, then on
some polydisc of positive radius `ρ` its Taylor coefficients are normally summable and `f (x + y)`
is the sum of `(∏ i, y i ^ α i) • mvTaylorCoeff f x α`. -/
theorem exists_hasSum_mvTaylorCoeff {f : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧
      Summable (fun α : ι → ℕ ↦ ‖mvTaylorCoeff f x α‖ * (ρ : ℝ) ^ (∑ i, α i)) ∧
      ∀ y : ι → 𝕜, ‖y‖ < ρ →
        HasSum (fun α : ι → ℕ ↦ (∏ i, y i ^ α i) • mvTaylorCoeff f x α) (f (x + y)) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr₀ : (0 : ℝ≥0) < r₀ := ENNReal.coe_pos.1 hr₀_pos
  let N : ℝ≥0 := max (Fintype.card ι) 1
  have hN1 : (1 : ℝ≥0) ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ≥0) < N := zero_lt_one.trans_le hN1
  let ρ : ℝ≥0 := r₀ / (2 * N)
  have hρ_pos : 0 < ρ := div_pos hr₀ (mul_pos two_pos hN_pos)
  -- Scale by `2 * max (card ι) 1` so `(card ι) * ρ < r₀ < r ≤ p.radius` even when `ι` is empty.
  have hcard_ρ_lt : (((Fintype.card ι : ℝ≥0) * ρ : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have hle : (Fintype.card ι : ℝ≥0) * ρ ≤ r₀ / 2 := by
      calc (Fintype.card ι : ℝ≥0) * (r₀ / (2 * N))
          ≤ N * (r₀ / (2 * N)) := by gcongr; exact le_max_left _ _
        _ = r₀ / 2 := by
            rw [mul_div_assoc', mul_comm (2 : ℝ≥0) N, mul_div_mul_left _ _ hN_pos.ne']
    have hlt : r₀ / 2 < r₀ := NNReal.half_lt_self hr₀.ne'
    exact (ENNReal.coe_lt_coe.2 (hle.trans_lt hlt)).trans (hr₀_lt.trans_le hp.r_le)
  have hop : Summable fun k ↦ (Fintype.card ι : ℝ) ^ k * ‖p k‖ * (ρ : ℝ) ^ k := by
    refine (p.summable_norm_mul_pow hcard_ρ_lt).congr fun k ↦ ?_
    push_cast
    ring
  have hρ_lt_r : (ρ : ℝ≥0∞) < r := by
    have hle : ρ ≤ r₀ / 2 := by
      rw [div_le_div_iff_of_pos_left hr₀ (mul_pos two_pos hN_pos) two_pos]
      simpa using mul_le_mul_of_nonneg_left hN1 zero_le_two
    exact (ENNReal.coe_lt_coe.2 (hle.trans_lt (NNReal.half_lt_self hr₀.ne'))).trans hr₀_lt
  refine ⟨ρ, hρ_pos, ?_, fun y hy ↦ ?_⟩
  · simp_rw [hp.mvTaylorCoeff_eq]
    exact p.summable_norm_mvCoeff_mul_pow ρ.coe_nonneg hop
  · simp_rw [hp.mvTaylorCoeff_eq]
    have hy_ball : y ∈ Metric.eball (0 : ι → 𝕜) r := by
      have h1 : (‖y‖₊ : ℝ≥0∞) < ρ := ENNReal.coe_lt_coe.2 (by exact_mod_cast hy)
      simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using h1.trans hρ_lt_r
    refine hp.hasSum_mvCoeff hy_ball ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hop
    gcongr

/-- **Analytic-germ vanishing criterion**: an analytic function at `x` vanishes on a neighborhood of
`x` if and only if all of its multi-index Taylor coefficients at `x` vanish. No completeness
assumption on `F` is needed. -/
theorem eventuallyEq_zero_iff_forall_mvTaylorCoeff_eq_zero {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    (hf : AnalyticAt 𝕜 f x) :
    f =ᶠ[𝓝 x] 0 ↔ ∀ α, mvTaylorCoeff f x α = 0 := by
  refine ⟨fun h α ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hf
    rw [hp.mvTaylorCoeff_eq]
    exact hp.mvCoeff_eq_zero_of_eventuallyEq_zero h α
  · obtain ⟨ρ, hρ, -, hexp⟩ := hf.exists_hasSum_mvTaylorCoeff
    filter_upwards [Metric.ball_mem_nhds x (NNReal.coe_pos.2 hρ)] with z hz
    have hy : ‖z - x‖ < ρ := by simpa [dist_eq_norm] using hz
    have hsum := hexp (z - x) hy
    simp_rw [h, smul_zero, add_sub_cancel] at hsum
    exact hsum.unique hasSum_zero

end AnalyticAt

namespace TauCeti

/-- **Coefficients from an expansion**: if `c` is normally summable on a polydisc of positive
radius `ρ` and `(∏ i, y i ^ α i) • c α` has sum `f (x + y)` for `‖y‖ < ρ`, then `c` is the family
of Taylor coefficients of `f` at `x`. No completeness assumption on `F` is needed. -/
theorem mvTaylorCoeff_eq_of_hasSum {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    {c : (ι → ℕ) → F} {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hsum : Summable fun α : ι → ℕ ↦ ‖c α‖ * (ρ : ℝ) ^ (∑ i, α i))
    (h : ∀ y : ι → 𝕜, ‖y‖ < ρ →
      HasSum (fun α : ι → ℕ ↦ (∏ i, y i ^ α i) • c α) (f (x + y)))
    (α : ι → ℕ) : mvTaylorCoeff f x α = c α := by
  obtain ⟨p, hp, hpc⟩ := exists_hasFPowerSeriesOnBall_of_hasSum hρ hsum h
  rw [hp.mvTaylorCoeff_eq, hpc]

/-- Fixing a coordinate at `ζ` keeps precisely the Taylor coefficients at the updated center
whose exponent in that coordinate is zero. Analyticity is needed only at the updated center. -/
@[simp]
theorem _root_.AnalyticAt.mvTaylorCoeff_comp_update [DecidableEq ι]
    {f : (ι → 𝕜) → F} {x : ι → 𝕜} {i : ι} {ζ : 𝕜}
    (hf : AnalyticAt 𝕜 f (Function.update x i ζ)) (α : ι → ℕ) :
    TauCeti.mvTaylorCoeff (fun z ↦ f (Function.update z i ζ)) x α =
      if α i = 0 then TauCeti.mvTaylorCoeff f (Function.update x i ζ) α else 0 := by
  obtain ⟨r, hr, hc, hsum⟩ := hf.exists_hasSum_mvTaylorCoeff
  apply TauCeti.mvTaylorCoeff_eq_of_hasSum hr (ρ := r) ?_ ?_ α
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun β ↦ ?_) hc
    split_ifs <;> simp [mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)]
  · intro y hy
    have hnorm : ‖Function.update y i 0‖ ≤ ‖y‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      simp_rw [Function.apply_update (fun _ (v : 𝕜) ↦ ‖v‖), norm_zero]
      exact (Function.forall_update_iff (fun j ↦ ‖y j‖) (fun _ n ↦ n ≤ ‖y‖)).2
        ⟨norm_nonneg y, fun j _ ↦ norm_le_pi_norm y j⟩
    have hupdate : Function.update x i ζ + Function.update y i 0 =
        Function.update (x + y) i ζ := by
      simpa only [add_zero] using (Function.update_add x y i ζ 0).symm
    rw [← hupdate]
    refine (hsum _ (hnorm.trans_lt hy)).congr_fun fun β ↦ ?_
    simp_rw [Function.apply_update (fun j (v : 𝕜) ↦ v ^ β j)]
    rw [Finset.prod_update_of_mem (mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) (fun j ↦ y j ^ β j)]
    by_cases hβ : β i = 0 <;> simp [hβ]

end TauCeti


