/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Matrix.ToQuadraticForm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.Algebra.Star.StarProjection
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.QuadraticForm.Radical

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Basic rules for the quadratic form of a matrix

Elementary rules for Mathlib's `Matrix.toQuadraticForm'` — evaluation, its behaviour under
scaling, addition, negation, transposition and on diagonal matrices — together with the
isometries of the attached forms induced by congruence, block diagonals and reindexing. They are
kept apart from the signature theory so that consumers needing only these rules do not import it.

## Main definitions

* `Matrix.isometryEquivCongr`: congruence by a matrix with unit determinant is an isometry.
* `Matrix.isometryEquivFromBlocks`: a block-diagonal matrix gives the product of the forms.
* `Matrix.isometryEquivReindex`: reindexing transports the coordinates of the form.
* `Matrix.isometryEquivFromBlocksOfMulEq`: if `A` is symmetric and `A U = B`, the coordinate
  change `(u, v) ↦ (u + U v, v)` is an isometry from the form of `[[A, B], [Bᵀ, D]]` onto the
  product of the forms of `A` and of `D - Bᵀ U`.

## Main results

* `Matrix.toQuadraticForm'_apply`: the form evaluated at a vector is `x ⬝ᵥ A *ᵥ x`.
* `Matrix.toQuadraticForm'_apply_eq_sum_sum`: the same as the double sum `∑ᵢⱼ Aᵢⱼ xᵢ xⱼ`.
* `Matrix.toQuadraticForm'_smul`: scaling a matrix scales its quadratic form.
* `Matrix.toQuadraticForm'_add`: the quadratic form is additive in the matrix.
* `Matrix.toQuadraticForm'_transpose`: a matrix and its transpose carry the same form.
* `Matrix.toQuadraticForm'_add_transpose`: the form of `A + Aᵀ` is twice the form of `A`.
* `Matrix.toQuadraticForm'_diagonal`: a diagonal matrix gives a weighted sum of squares.
* `Matrix.isometryEquivCongr_apply`, `Matrix.isometryEquivFromBlocks_apply`,
  `Matrix.isometryEquivFromBlocksOfMulEq_apply`,
  `Matrix.isometryEquivFromBlocksOfMulEq_symm_apply`: the coordinate rules of these isometries.
-/

public section

open QuadraticMap

namespace Matrix

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The quadratic form attached to a matrix, evaluated at a vector. -/
theorem toQuadraticForm'_apply (A : Matrix ι ι R) (x : ι → R) :
    A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- Scaling a matrix scales its quadratic form. -/
@[simp]
theorem toQuadraticForm'_smul (c : R) (A : Matrix ι ι R) :
    (c • A).toQuadraticForm' = c • A.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm']

/-- The quadratic form of a sum of matrices is the sum of their quadratic forms. -/
@[simp]
theorem toQuadraticForm'_add (A B : Matrix ι ι R) :
    (A + B).toQuadraticForm' = A.toQuadraticForm' + B.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_add]

end Matrix
