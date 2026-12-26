/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Contractions and all-order symmetry of iterated directional derivatives on `W^{k,p}`

At positive number of directions, `TauCeti.Wkp.iteratedLineDerivZeroL (j + 1) m u` agrees with
`(IteratedGradient.evalTupleL j (m ∘ Fin.rev)).compLp` applied to `iteratedGradient j u`
(`TauCeti.Wkp.iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp`), so every weak derivative field
`iteratedGradient j u` is symmetric almost everywhere as a continuous multilinear form
(`TauCeti.Wkp.domDomCongr_toContinuousMultilinearMapₗᵢ_iteratedGradient_ae`), and every
directional evaluation `(D^{j+1} u)(m 0, …, m j)` of `u ∈ W^{k+j+1,p}(Ω)` is the value of an
element of `W^{k,p}(Ω)` (`TauCeti.Wkp.value_iteratedLineDerivL_eq_evalTupleL_compLp`).
Differentiating `i` times in a repeated direction `h` contracts the `i` outermost slots of
`iteratedGradient` at `h` (`TauCeti.Wkp.iteratedGradient_iteratedLineDerivL_const`).

No boundedness or boundary regularity of `Ω` is assumed.

## Main declarations

* `TauCeti.Wkp.iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp` and
  `TauCeti.Wkp.iteratedLineDerivZeroL_succ_ae`: identification of `iteratedLineDerivZeroL` with
  tuple evaluation of `Wkp.iteratedGradient`.
* `TauCeti.Wkp.value_iteratedLineDerivL_eq_evalTupleL_compLp`,
  `TauCeti.Wkp.value_iteratedLineDerivL_ae`, and
  `TauCeti.Wkp.value_iteratedLineDerivL_const`: identification of general-order iterated
  directional derivatives with tuple evaluations and full contractions of `Wkp.iteratedGradient`.
* `TauCeti.Wkp.iteratedGradient_iteratedLineDerivL` and
  `TauCeti.Wkp.iteratedGradient_iteratedLineDerivL_const`: arbitrary-tuple and repeated-direction
  outer-slot contraction of `Wkp.iteratedGradient`.
* `TauCeti.Wkp.domDomCongr_toContinuousMultilinearMapₗᵢ_iteratedGradient_ae`: almost-everywhere
  full symmetry of weak derivatives of arbitrary order.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.2.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, §4.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Wkp

section Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-! ### Contraction and multilinear evaluation of iterated derivatives -/

/-- **Iterated directional derivatives evaluate `iteratedGradient`.** Differentiating
`u ∈ W^{j+1,p}(Ω)` along `m : Fin (j + 1) → E` produces
`(IteratedGradient.evalTupleL j (m ∘ Fin.rev)).compLp` applied to `iteratedGradient j u`. -/
theorem iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp :
    ∀ (j : ℕ) (m : Fin (j + 1) → E) (u : Wkp mu Omega p (j + 1)),
      iteratedLineDerivZeroL (j + 1) m u =
        (IteratedGradient.evalTupleL j (m ∘ Fin.rev)).compLp (iteratedGradient j u)
  | 0, m, u => by
      rw [iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply, iteratedLineDerivZeroL_zero,
        ContinuousLinearMap.id_apply, lineDerivL_zero_apply, IteratedGradient.evalTupleL_zero,
        Function.comp_apply, Fin.rev_zero, Fin.last_zero]
  | j + 1, m, u => by
      rw [iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp j (Fin.tail m)
          (lineDerivL (m 0) (j + 1) u),
        iteratedGradient_lineDerivL, ContinuousLinearMap.compLp_compLp]
      congr 1
      ext G
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ← IteratedGradient.evalTupleL_snoc_apply, ← Fin.cons_comp_rev, Fin.cons_self_tail]

/-- Almost-everywhere pointwise form of
`TauCeti.Wkp.iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp`. -/
theorem iteratedLineDerivZeroL_succ_ae (j : ℕ) (m : Fin (j + 1) → E)
    (u : Wkp mu Omega p (j + 1)) :
    ∀ᵐ x ∂mu.restrict Omega,
      iteratedLineDerivZeroL (j + 1) m u x =
        IteratedGradient.evalTupleL j (m ∘ Fin.rev) (iteratedGradient j u x) := by
  rw [iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp]
  exact (IteratedGradient.evalTupleL j (m ∘ Fin.rev)).coeFn_compLp (iteratedGradient j u)

/-- `Lᵖ` bound for `(j + 1)`-fold directional derivatives in terms of the top seminorm. -/
theorem norm_iteratedLineDerivZeroL_succ_apply_le (j : ℕ) (m : Fin (j + 1) → E)
    (u : Wkp mu Omega p (j + 1)) :
    ‖iteratedLineDerivZeroL (j + 1) m u‖ ≤ (∏ r, ‖m r‖) * ‖iteratedGradient j u‖ := by
  rw [iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp]
  refine ((IteratedGradient.evalTupleL j (m ∘ Fin.rev)).norm_compLp_le _).trans_eq ?_
  rw [IteratedGradient.norm_evalTupleL]
  congr 1
  exact Equiv.prod_comp Fin.revPerm (fun r => ‖m r‖)

/-! ### Outer-slot contractions of arbitrary and repeated directions -/

/-! ### Full symmetry of weak derivatives at arbitrary order -/

end Sobolev

end Wkp

end TauCeti
