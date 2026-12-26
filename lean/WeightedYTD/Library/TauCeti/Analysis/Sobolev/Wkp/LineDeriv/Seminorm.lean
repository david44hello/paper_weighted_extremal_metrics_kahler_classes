/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Seminorm
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Sobolev seminorms and iterated directional derivatives

The top Sobolev seminorm and the sum of the `Lᵖ` norms of its scalar components in an
orthonormal basis control one another. The comparison allows estimates on scalar
directional derivatives to be used for the full weak derivative. Taking any number of
directional derivatives also bounds each remaining seminorm by the corresponding
higher seminorm of the original function times the product of the direction norms.
Both estimates include `p = ∞`.

The use of scalar components for polynomial approximation follows Brenner and Scott,
*The Mathematical Theory of Finite Element Methods*, 3rd ed., §4.3.
-/

public section

namespace TauCeti.Wkp

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : Type*} [Fintype ι]

/-- The top Sobolev seminorm is bounded by the sum of the `Lᵖ` norms of all iterated
directional derivatives of that order along a finite orthonormal basis. -/
theorem norm_iteratedGradient_le_sum_norm_iteratedLineDerivZeroL (j : ℕ)
    (b : OrthonormalBasis ι ℝ E) (u : Wkp μ Ω p (j + 1)) :
    ‖iteratedGradient j u‖ ≤
      ∑ r : Fin (j + 1) → ι, ‖iteratedLineDerivZeroL (j + 1) (b ∘ r) u‖ := by
  let D (r : Fin (j + 1) → ι) : Lp ℝ p (μ.restrict Ω) :=
    iteratedLineDerivZeroL (j + 1) (b ∘ r) u
  have hD (r : Fin (j + 1) → ι) :
      ∀ᵐ x ∂μ.restrict Ω,
        D r x = IteratedGradient.evalTupleL j (b ∘ r) (iteratedGradient j u x) := by
    have hrev : ((b ∘ r) ∘ Fin.revPerm) ∘ Fin.rev = b ∘ r :=
      funext fun i ↦ congrArg (b ∘ r) (Fin.rev_rev i)
    simpa only [D, iteratedLineDerivZeroL_comp_perm, hrev] using
      iteratedLineDerivZeroL_succ_ae j ((b ∘ r) ∘ Fin.revPerm) u
  calc
    ‖iteratedGradient j u‖ ≤ ‖∑ r, Lp.normLp (D r)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun r ↦ Lp.normLp (D r)),
        ae_all_iff.2 (fun r ↦ Lp.coeFn_normLp (D r)), ae_all_iff.2 hD] with x hsum hnorm hx
      simp only [hsum, hnorm, hx]
      exact (IteratedGradient.norm_le_sum_norm_evalTupleL_apply_orthonormalBasis j
        (iteratedGradient j u x) b).trans (Real.le_norm_self _)
    _ ≤ ∑ r, ‖D r‖ := by simpa only [Lp.norm_normLp] using norm_sum_le _ (fun r ↦ Lp.normLp (D r))

end TauCeti.Wkp
