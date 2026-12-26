/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Matrix.BilinearForm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination
import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import WeightedYTD.Library.TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import Mathlib.Algebra.GradedMulAction
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Prod

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Bilinear forms attached to matrices

Mathlib's `Matrix.toBilin'` reads a square matrix `M` over a commutative semiring `R` as the
bilinear form `(x, y) ↦ xᵀ M y` on `n → R`. This file records facts about these forms that
Mathlib lacks. The identity matrix gives the standard form `∑ i, x i * y i`, which takes the value
`1` on every standard basis vector, so over a nontrivial `R` it is alternating only when the index
type is empty (over the trivial semiring `1 = 0` and every form is alternating). Since the identity
matrix is symmetric and invertible, the standard form over a nontrivial `R` is in every positive
dimension a nondegenerate symmetric form that is not alternating, the model for the orthonormal
normal form of such forms.

In the other direction, `LinearMap.BilinForm.toMatrix` reads a bilinear form in a basis as its
Gram matrix. For a nondegenerate form, the Gram matrix in the `B`-dual basis is the inverse
transpose of the Gram matrix in the original basis; for a symmetric form it is the inverse Gram
matrix, which is how the dual of a lattice is described in coordinates. The `B`-dual basis itself
is obtained from the original basis by the inverse Gram matrix. Likewise, the
coordinates of a vector are recovered from its pairings with the basis vectors through the inverse
Gram matrix.

A linearly independent family is a basis of its span. Its Gram determinant therefore differs
from the Gram determinant in any other finite basis of the span by a unit square, even when
the restricted form is degenerate. An isometry
`Matrix.toBilin' G ≅ Matrix.toBilin' G'` turns a family with Gram matrix `G` into one with Gram
matrix `G'` and the same span.

Suppose two finite families indexed by the same type have Gram matrices `c • A` and `c • A'`
and are both left-orthogonal to a common submodule `T`. If `c`, `det A` and `det A'` are
non-zero-divisors, adjoining `T` to their spans gives two submodules whose Gram determinants
in any finite bases are `q * det A` and `q * det A'` up to unit squares, with the same scalar
`q`. The block determinants need not be units, and `T` need not be free.

Gram determinants transform by the square of the coordinate-map determinant, and reindexing a
basis does not change them. Consequently, the Gram determinants of equivalent bilinear forms, in
any finite bases, differ by the square of a unit and their product is a square, without symmetry
or nondegeneracy assumptions. A linear map that carries one symmetric form to another only modulo
`a * r`, with `2 ∣ r`, still relates the two Gram determinants: a square times the determinant
of the target form equals a factor in `1 + 2rR` times the determinant of the source form,
provided the source form has a Gram matrix `G` with a partner `H` satisfying `G * H = a • 1` and a
parity condition holds.

Pullback along a rectangular matrix preserves alternation over a commutative semiring. Over a
commutative ring, alternation is equivalent to skew-symmetry together with a zero diagonal;
the diagonal condition remains necessary in characteristic two. In a basis, the Gram matrix of an
alternating form is `Z - Zᵀ`, with `Z` its strictly upper triangular part.

A ring homomorphism `f` carries the value of `Matrix.toBilin' A` at `v` and `w` to the value of
`Matrix.toBilin' (A.map f)` at `f ∘ v` and `f ∘ w`; this computes scalar extensions of forms given
by a Gram matrix.

## Main results

* `RingHom.map_toBilin'_apply`: a ring homomorphism commutes with evaluating the form of a matrix.
* `Matrix.eq_of_dotProduct_mulVec_eq_of_span_range_comp`: two square matrices are equal if their
  bilinear pairings agree on a family whose images under an injective ring homomorphism span the
  extended coordinate space.
* `Matrix.isAlt_toBilin'_transpose_mul_mul`: rectangular pullback preserves alternation.
* `Matrix.sum_sum_transpose_mul_mul_smul_apply`: a bilinear map summed against the entries of
  `Wᵀ A W` on vectors `eₖ` is the bilinear map summed against the entries of `A` on the vectors
  `∑ₖ Wᵢₖ eₖ`.
* `Matrix.isAlt_toBilin'_iff`: alternation is skew-symmetry and a zero diagonal over any
  commutative ring.
* `Matrix.isAlt_toBilin'_one_iff`: for `R` nontrivial, the standard form on `n → R` is alternating
  exactly when `n` is empty.
* `Matrix.toBilin_apply_basis`, `Matrix.toBilin_one_apply`, `Matrix.nondegenerate_toBilin_one`,
  `Matrix.toBilin_one_apply_self_nonneg`: evaluation on basis vectors, coordinate dot-product
  formula, nondegeneracy, and diagonal nonnegativity for the identity-matrix form in a finite basis.
* `TauCeti.isUnit_det_hyperbolic`: the hyperbolic plane `!![0, 1; 1, 0]` is unimodular over every
  commutative ring.
* `LinearMap.BilinForm.toMatrix_dualBasis`: the Gram matrix of a nondegenerate form in a `B`-dual
  basis is the inverse transpose of its Gram matrix in the original basis.
* `LinearMap.BilinForm.det_toMatrix_dualBasis_mul_det_toMatrix`: the Gram determinants of a
  nondegenerate form in a basis and in its `B`-dual basis are inverse to each other.
* `LinearMap.BilinForm.dualBasis_apply_eq_sum_inv_toMatrix_smul`: the `B`-dual basis is obtained
  from the basis by the inverse Gram matrix.
* `LinearMap.repr_eq_sum_inv_toMatrix₂_mul_apply` and
  `LinearMap.BilinForm.Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply`: the coordinates of a
  vector in a basis are its pairings with the basis, contracted against the inverse Gram matrix.
* `LinearMap.BilinForm.separatingLeft_of_toMatrix_mul_eq_smul` and
  `LinearMap.BilinForm.nondegenerate_of_toMatrix_mul_eq_smul`: a form whose Gram matrix has a right
  inverse up to a non-zero-divisor is left-separating over any commutative semiring, and
  nondegenerate over any commutative ring.
* `LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero`: over a domain, a form on `n → R`
  is nondegenerate exactly when the determinant of its Gram matrix is nonzero.
* `LinearMap.BilinForm.apply_inv_toMatrix'_mulVec`: pairing with the inverse Gram matrix applied
  to `y` is the dot product with `y`.
* `LinearMap.BilinForm.toMatrix_collectedBasis`: the Gram matrix of a form in a basis collected
  from a pairwise orthogonal internal direct sum is block diagonal, with the Gram matrices of the
  summands as blocks.
* `LinearMap.BilinForm.exists_basis_toMatrix_mul_toMatrix_eq_smul_of_isInternal`: Gram matrices
  of two forms on the summands of an orthogonal internal direct sum that multiply to `c • 1` give
  Gram matrices on the whole module with the same product; the same holds for the restrictions to
  the supremum of a finite subfamily that is independent and orthogonal for both forms
  (`LinearMap.BilinForm.exists_basis_restrict_biSup_toMatrix_mul_toMatrix_eq_smul`).
* `LinearMap.BilinForm.equivalent_iff_equivalent_of_toMatrix_mul_eq_smul`: if the Gram matrices of
  `B` and `D` in some basis multiply to `c • 1`, for a non-zero-divisor `c`, then `D` is determined
  up to isometry by `B` and conversely: such pairs `(B₁, D₁)` and `(B₂, D₂)` have `B₁ ≅ B₂` exactly
  when `D₁ ≅ D₂`. On a lattice `D` is the form `c B⁻¹`, read on the dual lattice, so this compares
  isometry classes of lattices with those of their `c`-scaled duals.
* `LinearMap.BilinForm.exists_toMatrix_eq_sub_transpose_of_isAlt`: an alternating form has a Gram
  matrix of the form `Z - Zᵀ`.
* `LinearMap.BilinForm.toMatrix_eq_toMatrix₂`: the Gram matrix of a bilinear form is its matrix
  as a bilinear map, with the same basis in both arguments.
* `LinearMap.BilinForm.det_toMatrix_comp`, `LinearMap.BilinForm.det_toMatrix_eq_det_sq_mul_det`:
  the Gram determinant under a linear map and under a change of basis.
* `LinearMap.BilinForm.toMatrix_reindex`, `LinearMap.BilinForm.det_toMatrix_reindex`: reindexing
  a basis reindexes the Gram matrix and keeps its determinant.
* `LinearMap.BilinForm.Equivalent.exists_det_eq_unit_sq_mul_det`: equivalent forms have Gram
  determinants differing by a unit square, in any finite bases.
* `LinearMap.BilinForm.Equivalent.isSquare_det_mul_det`: hence the product of their Gram
  determinants is a square.
* `LinearMap.BilinForm.isSquare_det_toMatrix_iff`: whether a Gram determinant is a square does not
  depend on the basis.
* `LinearMap.BilinForm.IsSymm.exists_sq_mul_det_toMatrix_eq_of_dvd_sub`: Gram determinants under
  an approximate isometry agree up to a square and a factor in `1 + 2rR`.
* `LinearMap.BilinForm.exists_span_range_eq_of_equivalent_toBilin'`: an isometry of Gram forms
  replaces a family by another of the prescribed Gram matrix with the same span.
* `LinearMap.BilinForm.exists_det_toMatrix_eq_unit_sq_mul_det_of_eq_span`: the Gram determinant
  of a linearly independent family agrees up to a unit square with that of its span in any
  finite basis.
* `LinearMap.BilinForm.exists_det_toMatrix_eq_unit_sq_mul_det_mul_of_eq_sup` and
  `LinearMap.BilinForm.isSquare_mul_det_mul_det_of_eq_span`: for blocks `c • A` and `c • A'`
  left-orthogonal to the same submodule, assume `c`, `det A` and `det A'` are non-zero-divisors.
  The Gram determinants of the sums are `q * det A` and `q * det A'` up to unit squares for
  a common `q`, so the square test on `u * det A * det A'` passes to the sums.
-/

public section

universe u

namespace LinearMap.BilinForm

open Matrix Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a nondegenerate bilinear form in the `B`-dual basis of `b` is the inverse of
the transpose of its Gram matrix in `b`. For a symmetric form this is the inverse Gram matrix. -/
theorem toMatrix_dualBasis (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (b : Basis ι K V) :
    toMatrix (B.dualBasis hB b) B = (toMatrix b B)ᵀ⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  ext i j
  calc (toMatrix (B.dualBasis hB b) B * (toMatrix b B)ᵀ) i j
      = ∑ k, B (b j) (b k) • B (B.dualBasis hB b i) (B.dualBasis hB b k) := by
        simp only [Matrix.mul_apply, toMatrix_apply, transpose_apply, smul_eq_mul, mul_comm]
    _ = (1 : Matrix ι ι K) i j := by
        rw [sum_apply_smul_apply_dualBasis B hB b, apply_dualBasis_left, Matrix.one_apply]
        simp only [eq_comm]

/-- **The dual basis through the inverse Gram matrix**: the `i`-th vector of the `B`-dual basis
of `b` is `∑ⱼ (G⁻¹)ᵢⱼ bⱼ`, where `G = (B (b i) (b j))` is the Gram matrix of `B` in `b`. -/
theorem dualBasis_apply_eq_sum_inv_toMatrix_smul (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (b : Basis ι K V) (i : ι) :
    B.dualBasis hB b i = ∑ j, (toMatrix b B)⁻¹ i j • b j := by
  -- Expand `B.dualBasis hB b i` in `b`: its coefficients are entries of the Gram matrix of the
  -- dual basis, which is the inverse transpose of the Gram matrix in `b`.
  conv_lhs => rw [← sum_apply_dualBasis_smul hB b (B.dualBasis hB b i)]
  simp_rw [← toMatrix_apply, toMatrix_dualBasis, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_apply]

/-! ### Gram determinants -/

end LinearMap.BilinForm
