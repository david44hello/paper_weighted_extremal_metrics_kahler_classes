/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Quantitative Sobolev assembly from directional derivatives

Given `W^{k,p}` witnesses for the weak derivatives of an `Lᵖ` function along an orthonormal
basis, quantitative assembly produces a `W^{k+1,p}` witness with the same `Lᵖ` value.
In dimension `n`, the highest weak derivative is bounded by `n^k` times the sum of the
witness norms. The graph norm is bounded by the value norm plus that sum multiplied by
`1 + n + ⋯ + n^k`. These bounds apply for `1 ≤ p ≤ ∞` and give the reconstruction
estimate needed for uniform bounds on Sobolev products and quotients. The highest derivative alone
is bounded by the highest derivatives of the directional derivatives, with no factor depending on
the dimension
(`TauCeti.Wkp.norm_iteratedGradient_succ_le_sum_norm_iteratedGradient_lineDerivL`); in terms of the
Sobolev seminorms, `|u|_{k+1,p} ≤ ∑ᵢ |∂_{bᵢ} u|_{k,p}`
(`TauCeti.Wkp.seminorm_succ_self_le_sum_seminorm_lineDerivL`).

At the exponent `2` the norms combine in square mean, with no factor depending on the dimension
in front of the derivatives: along an orthonormal basis `(bᵢ)` the highest weak derivative
satisfies

`‖D^{k+1} u‖²_{L²} ≤ ∑ᵢ ‖∂_{bᵢ} u‖²_{W^{k,2}}`

(`TauCeti.Wkp.norm_iteratedGradient_sq_le_sum_norm_lineDerivL_sq`), with equality at `k = 0`, where
both sides are `‖∇u‖²_{L²}` (`TauCeti.Wkp.norm_iteratedGradient_zero_sq_eq_sum_norm_lineDerivL_sq`).
These are the Sobolev halves of the Plancherel identity relating `W^{k,2}` to the Bessel-potential
space `H^{k,2}`.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

private theorem norm_iteratedLineDerivZeroL_basis_le (b : OrthonormalBasis ι ℝ E) (k : ℕ)
    (r : Fin k → ι) (u : Wkp μ Ω p k) :
    ‖iteratedLineDerivZeroL k (b ∘ r) u‖ ≤ ‖u‖ := by
  cases k with
  | zero => simp
  | succ k =>
    refine (norm_iteratedLineDerivZeroL_succ_apply_le k (b ∘ r) u).trans ?_
    simpa only [Function.comp_apply, b.orthonormal.1, Finset.prod_const_one, one_mul] using
      norm_iteratedGradient_le k u

/-- The highest derivative of an order-`k+1` Sobolev function is bounded by the sum of the
order-`k` norms of its first directional derivatives, with factor `n^k` in dimension `n`.
The estimate holds for every `1 ≤ p ≤ ∞`. -/
theorem norm_iteratedGradient_le_sum_norm_lineDerivL (b : OrthonormalBasis ι ℝ E) (k : ℕ)
    (u : Wkp μ Ω p (k + 1)) :
    ‖iteratedGradient k u‖ ≤
      (Fintype.card ι : ℝ) ^ k * ∑ i, ‖lineDerivL (b i) k u‖ := by
  classical
  calc
    _ ≤ ∑ r : Fin (k + 1) → ι, ‖iteratedLineDerivZeroL (k + 1) (b ∘ r) u‖ :=
      norm_iteratedGradient_le_sum_norm_iteratedLineDerivZeroL k b u
    _ ≤ ∑ r : Fin (k + 1) → ι, ‖lineDerivL (b (r 0)) k u‖ := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply]
      exact norm_iteratedLineDerivZeroL_basis_le b k (Fin.tail r) _
    _ = ∑ q : ι × (Fin k → ι), ‖lineDerivL (b q.1) k u‖ := by
      symm
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ι))
      intro q
      simp only [Fin.consEquiv_apply, Fin.cons_zero]
    _ = _ := by simp [Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]

/-- The highest weak derivative of `u ∈ W^{k+2,p}(Ω)` is controlled by the highest weak
derivatives of its first directional derivatives along an orthonormal basis:
`‖D^{k+2} u‖_{Lᵖ} ≤ ∑ᵢ ‖D^{k+1} (∂_{bᵢ} u)‖_{Lᵖ}`. Unlike
`TauCeti.Wkp.norm_iteratedGradient_le_sum_norm_lineDerivL`, only the highest derivatives appear on
the right, so the estimate is invariant under dilations. -/
theorem norm_iteratedGradient_succ_le_sum_norm_iteratedGradient_lineDerivL
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (u : Wkp μ Ω p (k + 2)) :
    ‖iteratedGradient (k + 1) u‖ ≤ ∑ i, ‖iteratedGradient k (lineDerivL (b i) (k + 1) u)‖ := by
  set D := fun i => iteratedGradient k (lineDerivL (b i) (k + 1) u)
  -- Pointwise, the operator norm is at most the sum of the norms of the values on the basis.
  have hpt : ∀ᵐ x ∂μ.restrict Ω, ‖iteratedGradient (k + 1) u x‖ ≤ ‖∑ i, ‖D i x‖‖ := by
    filter_upwards [ae_all_iff.2 fun i => iteratedGradient_lineDerivL_ae (b i) k u] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    refine ((iteratedGradient (k + 1) u x).opNorm_le_sum_norm_apply_orthonormalBasis
      b).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [hx i]
  have hsum := eLpNorm_sum_le (μ := μ.restrict Ω) (s := Finset.univ)
    (f := fun i x => ‖D i x‖) (Fact.out : 1 ≤ p)
  rw [Finset.sum_fn] at hsum
  have hn : ∀ i, eLpNorm (fun x => ‖D i x‖) p (μ.restrict Ω) = eLpNorm (D i) p (μ.restrict Ω) :=
    fun i => eLpNorm_norm _ (Lp.aestronglyMeasurable _)
  simp only [hn] at hsum
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => Lp.eLpNorm_ne_top _)
    ((eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt).trans hsum)).trans_eq ?_
  simp only [ENNReal.toReal_sum fun _ _ => Lp.eLpNorm_ne_top _, Lp.norm_def, D]

/-- The top Sobolev seminorm of `u ∈ W^{k+1,p}(Ω)` is at most the sum of the top seminorms of its
first directional derivatives along an orthonormal basis: `|u|_{k+1,p} ≤ ∑ᵢ |∂_{bᵢ} u|_{k,p}`. Only
seminorms of the highest order appear, so the estimate is invariant under dilations. -/
theorem seminorm_succ_self_le_sum_seminorm_lineDerivL (b : OrthonormalBasis ι ℝ E) (k : ℕ)
    (u : Wkp μ Ω p (k + 1)) :
    seminorm (k + 1) (k + 1) le_rfl u ≤ ∑ i, seminorm k k le_rfl (lineDerivL (b i) k u) := by
  rw [seminorm_succ_self_apply]
  cases k with
  | zero => simpa using norm_iteratedGradient_le_sum_norm_lineDerivL b 0 u
  | succ k =>
      refine (norm_iteratedGradient_succ_le_sum_norm_iteratedGradient_lineDerivL b k u).trans_eq
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [seminorm_succ_self_apply]

/-! ### At exponent two -/

end TauCeti.Wkp
