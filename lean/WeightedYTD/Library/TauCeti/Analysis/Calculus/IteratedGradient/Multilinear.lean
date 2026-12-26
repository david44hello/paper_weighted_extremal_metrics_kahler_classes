/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.IteratedGradient.Multilinear of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Calculus.IteratedGradient.RankOne
import Mathlib.Analysis.Calculus.ContDiff.Operations
import WeightedYTD.Library.TauCeti.Data.Fin.Tuple.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Multilinear evaluation and orthonormal-basis bounds for iterated gradients

An iterated gradient `TauCeti.IteratedGradient E j` has `j` outer continuous-linear direction
slots above a vector in `E`. Evaluating it via `TauCeti.IteratedGradient.evalTupleL` along a
reversed tuple `m ∘ Fin.rev` agrees with left-to-right multilinear evaluation
(`TauCeti.IteratedGradient.toContinuousMultilinearMap_apply`). When `E` is complete, Riesz
representation and left uncurrying assemble this evaluation into a linear isometric equivalence
`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ` between `TauCeti.IteratedGradient E j` and
the space `E [×(j + 1)]→L[ℝ] ℝ` of scalar continuous multilinear maps, sending
`TauCeti.iteratedGradientChain f j x` to `iteratedFDeriv ℝ (j + 1) f x` without any
differentiability hypothesis. Consequently, `TauCeti.iteratedGradientChain f k x` and
`iteratedFDeriv ℝ (k + 1) f x` have the same norm (`TauCeti.norm_iteratedGradientChain`) and the
same difference norm
(`TauCeti.norm_iteratedGradientChain_sub_iteratedGradientChain_eq_norm_iteratedFDeriv_sub`).

Precomposing with a single outer contraction `TauCeti.IteratedGradient.contractL j 1 h` curries `h`
into the first argument of the corresponding continuous multilinear map
(`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_contractL_one`). In uncurried form, the
multilinear map of order `j + 2` is the left uncurrying of the one of order `j + 1` applied to the
outer direction
(`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_succ_eq_curryLeft_symm`), and the one of
order `1` is the left uncurrying of the inner product
(`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_zero_eq_curryLeft_symm`). Along a finite
orthonormal basis `b` of `E`, the operator norm of an iterated gradient and the sum of the norms of
its basis entries are comparable with explicit constants (`1` and `(card ι) ^ (j + 1)`).

## Main declarations

* `TauCeti.IteratedGradient.toContinuousMultilinearMap_apply`: compatibility between
  `toContinuousMultilinearMap` and `evalTupleL` along `Fin.rev`.
* `TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ`: the linear isometric equivalence
  `IteratedGradient E j ≃ₗᵢ[ℝ] (E [×(j + 1)]→L[ℝ] ℝ)` when `E` is complete.
* `TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain`: under this
  equivalence, `iteratedGradientChain f j x` corresponds to `iteratedFDeriv ℝ (j + 1) f x`.
* `TauCeti.norm_iteratedFDeriv_iteratedGradientChain`, `TauCeti.norm_iteratedGradientChain`,
  `TauCeti.iteratedGradientChain_sub`, and
  `TauCeti.norm_iteratedGradientChain_sub_iteratedGradientChain_eq_norm_iteratedFDeriv_sub`:
  pointwise norm and difference comparisons between `iteratedGradientChain` and `iteratedFDeriv`.
* `TauCeti.IteratedGradient.norm_le_sum_norm_evalTupleL_apply_orthonormalBasis` and
  `TauCeti.IteratedGradient.sum_norm_evalTupleL_apply_orthonormalBasis_le`: equivalence between the
  operator norm of an iterated gradient and the `ℓ¹` sum of its entries along a finite orthonormal
  basis.
-/

public section

noncomputable section

namespace TauCeti.IteratedGradient

open scoped InnerProductSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluating `toContinuousMultilinearMap E j G` at `m` agrees with
`evalTupleL j (m ∘ Fin.rev) G`. -/
@[simp]
theorem toContinuousMultilinearMap_apply :
    ∀ (j : ℕ) (G : IteratedGradient E j) (m : Fin (j + 1) → E),
      toContinuousMultilinearMap E j G m = evalTupleL j (m ∘ Fin.rev) G
  | 0, G, m => by
      rw [toContinuousMultilinearMap_zero]
      simp [evalTupleL_zero, real_inner_comm]
  | j + 1, G, m => by
      rw [toContinuousMultilinearMap_succ_apply, toContinuousMultilinearMap_apply j,
        evalTupleL_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        Fin.init_comp_rev, Function.comp_apply, Fin.rev_last]

end InnerProductSpace

section CompleteSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, `toContinuousMultilinearMap E j` is surjective. -/
theorem toContinuousMultilinearMap_surjective :
    (j : ℕ) → Function.Surjective (toContinuousMultilinearMap E j)
  | 0 => by
      rw [toContinuousMultilinearMap_zero, LinearIsometry.coe_comp,
        ← InnerProductSpace.toLinearIsometry_toDual,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry]
      exact (continuousMultilinearCurryFin1 ℝ E ℝ).symm.surjective.comp
        (InnerProductSpace.toDual ℝ E).surjective
  | j + 1 => by
      let e : IteratedGradient E j ≃ₗᵢ[ℝ] (E [×(j + 1)]→L[ℝ] ℝ) :=
        LinearIsometryEquiv.ofSurjective (toContinuousMultilinearMap E j)
          (toContinuousMultilinearMap_surjective j)
      have h : ⇑(toContinuousMultilinearMap E (j + 1)) =
          ⇑(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1 + 1) => E) ℝ).symm ∘
            ⇑((ContinuousLinearEquiv.refl ℝ E).arrowCongr e.toContinuousLinearEquiv) := by
        ext G m
        rw [Function.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
          ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_symm,
          ContinuousLinearEquiv.refl_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          LinearIsometryEquiv.coe_ofSurjective, toContinuousMultilinearMap_succ_apply]
      rw [h]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1 + 1) => E)
        ℝ).symm.surjective.comp
        ((ContinuousLinearEquiv.refl ℝ E).arrowCongr e.toContinuousLinearEquiv).surjective

/-- On a complete real inner product space, `IteratedGradient E j` is linearly isometric to the
space `E [×(j + 1)]→L[ℝ] ℝ` of scalar continuous multilinear maps in `j + 1` arguments. -/
def toContinuousMultilinearMapₗᵢ (j : ℕ) :
    IteratedGradient E j ≃ₗᵢ[ℝ] (E [×(j + 1)]→L[ℝ] ℝ) :=
  LinearIsometryEquiv.ofSurjective (toContinuousMultilinearMap E j)
    (toContinuousMultilinearMap_surjective E j)

variable {E}

/-- As a function, `toContinuousMultilinearMapₗᵢ E j` agrees with
`toContinuousMultilinearMap E j`. -/
@[simp]
theorem coe_toContinuousMultilinearMapₗᵢ (j : ℕ) :
    ⇑(toContinuousMultilinearMapₗᵢ E j) = toContinuousMultilinearMap E j :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- Evaluating `toContinuousMultilinearMapₗᵢ E j G` at `m` agrees with
`evalTupleL j (m ∘ Fin.rev) G`. -/
theorem toContinuousMultilinearMapₗᵢ_apply (j : ℕ) (G : IteratedGradient E j)
    (m : Fin (j + 1) → E) :
    toContinuousMultilinearMapₗᵢ E j G m = evalTupleL j (m ∘ Fin.rev) G := by
  rw [coe_toContinuousMultilinearMapₗᵢ, toContinuousMultilinearMap_apply]

/-- Under `toContinuousMultilinearMapₗᵢ`, the classical `j`th iterated-gradient field of any
scalar function `f` at `x` is `iteratedFDeriv ℝ (j + 1) f x`. No differentiability assumption is
needed: both sides use the `fderiv` junk-value convention at each step, vanishing whenever the
preceding stage fails to be differentiable at `x`. -/
theorem toContinuousMultilinearMapₗᵢ_iteratedGradientChain (f : E → ℝ) (j : ℕ) (x : E) :
    toContinuousMultilinearMapₗᵢ E j (iteratedGradientChain f j x) =
      iteratedFDeriv ℝ (j + 1) f x := by
  induction j generalizing x with
  | zero =>
      ext m
      rw [toContinuousMultilinearMapₗᵢ_apply, evalTupleL_zero, innerSL_apply_apply,
        iteratedGradientChain_zero, iteratedFDeriv_one_apply, gradient, real_inner_comm,
        InnerProductSpace.toDual_symm_apply, Function.comp_apply, Fin.rev_zero, Fin.last_zero]
  | succ j ih =>
      have hfun : (toContinuousMultilinearMapₗᵢ E j ∘ iteratedGradientChain f j) =
          iteratedFDeriv ℝ (j + 1) f := funext ih
      ext m
      have hfd := congrArg (fun g : E → E [×(j + 1)]→L[ℝ] ℝ => fderiv ℝ g x (m 0) (Fin.tail m)) hfun
      rw [LinearIsometryEquiv.comp_fderiv] at hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, toContinuousMultilinearMapₗᵢ_apply] at hfd
      rw [toContinuousMultilinearMapₗᵢ_apply, iteratedGradientChain_succ,
        iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        continuousMultilinearCurryLeftEquiv_symm_apply, evalTupleL_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Fin.init_comp_rev,
        Function.comp_apply, Fin.rev_last]
      exact hfd

end CompleteSpace

section OrthonormalBasisLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator norm of an iterated gradient is bounded by the sum of the norms of its entries
along a finite orthonormal basis `b`. -/
theorem norm_le_sum_norm_evalTupleL_apply_orthonormalBasis {ι : Type*} [Fintype ι] (j : ℕ)
    (G : IteratedGradient E j) (b : OrthonormalBasis ι ℝ E) :
    ‖G‖ ≤ ∑ r : Fin (j + 1) → ι, ‖evalTupleL j (fun k => b (r k)) G‖ := by
  conv_lhs => rw [eq_sum_evalTupleL_rankOne b j G]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [norm_smul, norm_rankOne, b.orthonormal.1, Function.comp_def]

end OrthonormalBasisLowerBound

end TauCeti.IteratedGradient

namespace TauCeti

section Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The nested iterated-gradient field has the same norm as the corresponding multilinear
derivative of the scalar function. -/
@[simp]
theorem norm_iteratedGradientChain (f : E → ℝ) (k : ℕ) (x : E) :
    ‖iteratedGradientChain f k x‖ = ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  rw [← (IteratedGradient.toContinuousMultilinearMapₗᵢ E k).norm_map,
    IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain]

end Classical

end TauCeti
