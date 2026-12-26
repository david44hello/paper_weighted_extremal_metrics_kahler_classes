/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.IteratedGradient.Contraction of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Contractions of iterated gradients

An iterated gradient has continuous-linear direction slots outside a final vector. Evaluating a
specified number of outer slots along a tuple `m : Fin i → E` is `TauCeti.IteratedGradient.applyL`
(which is multilinear in each slot: `TauCeti.IteratedGradient.applyL_update_add`,
`TauCeti.IteratedGradient.applyL_update_smul`, `TauCeti.IteratedGradient.applyL_update_zero`), and
partial contraction `TauCeti.IteratedGradient.contractL` specializes this to a repeated direction
`h`. `TauCeti.IteratedGradient.toContinuousMultilinearMap` embeds `IteratedGradient E j` linearly
and isometrically into `E [×(j + 1)]→L[ℝ] ℝ` without assuming completeness of `E`. Full
contraction (`TauCeti.IteratedGradient.fullContractL`) contracts every outer slot at `h` and pairs
the remaining vector with `h`. These operations turn derivative fields into the directional
Taylor polynomials, without choosing coordinates.

All of these operations are continuous linear in the field. Evaluating `i` outer slots along `m` has
operator norm at most `∏ r, ‖m r‖`; partial contraction of `i` slots is homogeneous of degree `i`
in the direction and has norm at most `‖h‖ ^ i`; full contraction of `IteratedGradient E j` has
degree `j + 1`, has norm at most `‖h‖ ^ (j + 1)`, depends smoothly on the direction
(`TauCeti.IteratedGradient.contDiff_fullContractL`), and on a Hilbert space evaluates
`TauCeti.iteratedGradientChain` to repeated directional derivatives
(`TauCeti.IteratedGradient.fullContractL_iteratedGradientChain_eq_iteratedFDerivAlong`).
-/

public section

noncomputable section

namespace TauCeti.IteratedGradient

open Filter Topology
open scoped ContDiff InnerProductSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped InnerProductSpace

section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear isometric embedding of `IteratedGradient E j` into `E [×(j + 1)]→L[ℝ] ℝ`, without
assuming completeness of `E`. -/
def toContinuousMultilinearMap :
    (j : ℕ) → IteratedGradient E j →ₗᵢ[ℝ] (E [×(j + 1)]→L[ℝ] ℝ)
  | 0 => (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toLinearIsometry.comp
      (InnerProductSpace.toDualMap ℝ E)
  | j + 1 =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1 + 1) => E)
        ℝ).symm.toLinearIsometry.comp ((toContinuousMultilinearMap j).postcomp (E := E))

end

/-- At index `0`, `toContinuousMultilinearMap` is the Riesz isometry composed with `Fin 1`
uncurrying. -/
theorem toContinuousMultilinearMap_zero :
    toContinuousMultilinearMap E 0 =
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toLinearIsometry.comp
        (InnerProductSpace.toDualMap ℝ E) :=
  (rfl)

/-- Unfolding `toContinuousMultilinearMap` at a successor index curries `m 0` into `G` and
applies `toContinuousMultilinearMap E j` to the remaining directions `Fin.tail m`. -/
theorem toContinuousMultilinearMap_succ_apply (j : ℕ) (G : IteratedGradient E (j + 1))
    (m : Fin (j + 1 + 1) → E) :
    toContinuousMultilinearMap E (j + 1) G m =
      toContinuousMultilinearMap E j (G (m 0)) (Fin.tail m) := by
  simp [toContinuousMultilinearMap, continuousMultilinearCurryLeftEquiv_symm_apply,
    LinearIsometry.postcomp]

end InnerProductSpace

-- The gradient and Hessian of the real function x ↦ x² give different degrees in the direction.
-- The numerical calculations below evaluate the contraction recursions directly.

end TauCeti.IteratedGradient
