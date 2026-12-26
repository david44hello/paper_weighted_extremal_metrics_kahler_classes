/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Matrix.Triangular of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.Extension.Linear
import WeightedYTD.Library.TauCeti.Order.Preorder.Finite
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.Monotone.Monovary

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Triangular matrices

Mathlib's `Matrix.BlockTriangular` API computes determinants and inverses of triangular
matrices, but not their individual diagonal entries. This file supplies the facts that
consumers keep needing: on the diagonal, a product of triangular matrices multiplies
entrywise, because `∑ k, A i k * B k i` has a single surviving term — and consequences of
that, such as the diagonal of an inverse. It also proves uniqueness of a lower-triangular Gram
factor with positive diagonal, defines upper-unitriangular matrices, and proves that strictly
upper-triangular matrices are nilpotent, as are, more generally, matrices vanishing wherever a
ranking of the indices (not necessarily injective) fails to increase strictly. A nonzero
submodule invariant under a family of strictly upper-triangular matrices contains a nonzero vector
annihilated by the whole family.

The diagonal results are stated directly for `Matrix.IsUpperTriangular` and
`Matrix.IsLowerTriangular` rather than through membership in the Borel subalgebra, since there is
no Lie theory in them. It is
`Matrix.mul_apply_diag_of_isUpperTriangular` that `TauCeti.Algebra.Lie.GeneralLinear.Borel`
consumes in that form, and all of them are available to modules with no business importing
Lie-algebra theory.

## Main results

* `Matrix.BlockTriangular.det_eq_prod_diag` — a matrix that is block triangular for an injective
  ranking of its indices has the product of its diagonal entries as determinant.
* `Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le` — a matrix that is triangular for a partial
  order on its indices has the product of its diagonal entries as determinant.
* `Matrix.det_eq_one_of_apply_eq_ite_of_le` — a matrix whose entry `(i, j)` is `δ_{ij}` whenever
  `b i ≤ b j`, for a ranking `b` into a linear order, has determinant one.
* `Matrix.BlockTriangular.principalMinor_eq_prod_diag` — a principal minor of a matrix triangular
  for an injective ranking is the product of the chosen diagonal entries.
* `Matrix.BlockTriangular.mul_apply_self` — the diagonal of a product of block triangular
  matrices for an injective ranking is the pointwise product of the diagonals.
* `Matrix.StrictBlockTriangular.exists_apply_eq_ite` — for `M` strictly block triangular, some
  `Z` agrees with `1` on and below the diagonal blocks and above them has entries
  `q ((M * Z.map f) i k)`, by well-founded recursion downward in the level.
* `Matrix.mul_apply_eq_zero_of_not_le` and `Matrix.mul_apply_self_of_triangular` — products of
  matrices triangular for a partial order are triangular, with the pointwise product of the
  diagonals as diagonal.
* `Matrix.mulVec_apply_eq_zero_of_isUpperSet` and `Matrix.mulVec_apply_of_minimal` — a matrix
  triangular for a partial order preserves vectors supported on an upper set, and acts on the
  coordinate of a minimal element of the support by its diagonal entry.
* `Matrix.BlockTriangular.det_toSquareBlockProp_le_eq_mul_lt` — for an injective ranking `o`,
  `(D.toBlock (o · ≤ o k) (o · ≤ o k)).det = D k k * (D.toBlock (o · < o k) (o · < o k)).det`.
* `Matrix.mul_apply_diag_of_isUpperTriangular` — the diagonal of a product of upper-triangular
  matrices is the pointwise product of the diagonals.
* `Matrix.mul_apply_diag_of_isLowerTriangular` — the corresponding formula for lower-triangular
  matrices.
* `Matrix.IsLowerTriangular.eq_one_of_mul_transpose_self_eq_one` — a lower-triangular orthogonal
  matrix with nonnegative diagonal is the identity.
* `Matrix.IsUpperTriangular.submatrix_swap` — permuting rows and columns by an adjacent
  transposition `a ⋖ b` preserves upper triangularity when the `(a, b)` entry vanishes.
* `Matrix.IsLowerTriangular.eq_of_mul_transpose_self_eq` — lower-triangular matrices with positive
  diagonal are determined by their product with their transpose.
* `Matrix.IsLowerTriangular.submatrix_mul` — the rows of `L * U` indexed by a lower set only see
  the principal submatrix of lower-triangular `L` on that set; in particular a leading principal
  submatrix of a lower-triangular Gram matrix is the Gram matrix of the corresponding submatrix.
* `Matrix.mul_apply_eq_sum_Iic_of_isLowerTriangular_of_isUpperTriangular` — an entry of a product
  of lower- and upper-triangular matrices is a sum over the columns at most both indices.
* `Matrix.IsLowerTriangular.mul_transpose_apply_eq_sum_Iic` — the Gram-matrix specialization.
* `Matrix.IsUpperTriangular.submatrix_mul` and `submatrix_pow` — restriction to order-connected
  index sets preserves multiplication and powers.
* `Matrix.pow_apply_diag_of_isUpperTriangular` — the diagonal of a power of an upper-triangular
  matrix is the corresponding power of the diagonal entry.
* `Matrix.isUpperUnitriangular_geom_sum_of_isUpperTriangular_of_diag_eq_zero` — the geometric
  series in a strictly upper-triangular matrix is upper unitriangular, for any truncation that is
  positive whenever the index type is inhabited, and
  `Matrix.isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero` for the
  truncation at the size of the matrix.
* `Matrix.inv_apply_diag_mul_of_isUpperTriangular` — on the diagonal, the inverse inverts
  entrywise: `M⁻¹ i i * M i i = 1`.
* `Matrix.inv_apply_diag_of_isUpperTriangular` — where an upper-triangular matrix carries a `1`
  on the diagonal, so does its inverse.
* `Matrix.inv_apply_diag_mul_of_isLowerTriangular` and
  `Matrix.inv_apply_diag_of_isLowerTriangular` — the corresponding facts for lower-triangular
  matrices.
* `Matrix.IsUpperUnitriangular` — an upper-triangular matrix with diagonal one.
* `Matrix.IsUpperUnitriangular.ext` — upper-unitriangular matrices are determined by their
  entries strictly above the diagonal.
* `Matrix.IsUpperUnitriangular.submatrix` — selecting rows and columns by a strictly increasing
  map preserves upper unitriangularity.
* `Matrix.isUnit_det_of_isUpperTriangular_map` — a matrix whose image under a local ring
  homomorphism is upper triangular with unit diagonal has a unit determinant.
* `Matrix.exists_isUpperUnitriangular_mul_apply` — subtracting a combination of later rows
  from each row is left multiplication by an upper-unitriangular matrix.
* `Matrix.IsUpperUnitriangular.det_eq_one` — an upper-unitriangular matrix has determinant one.
* `Matrix.isLowerTriangular_iff` — a matrix is lower triangular when its entries above the
  diagonal vanish.
* `Matrix.IsLowerTriangular.det_eq_one` — a lower-triangular matrix with diagonal one has
  determinant one.
* `Matrix.abs_inv_apply_le_add_sum_of_isLowerTriangular`,
  `Matrix.sum_abs_inv_apply_le_two_pow_of_isLowerTriangular` — for a lower-triangular matrix over
  an ordered ring with diagonal one and entries below the diagonal of absolute value at most `1`,
  `|(B⁻¹)ₙᵢ| ≤ δₙᵢ + ∑_{k<n} |(B⁻¹)ₖᵢ|`, and column `i` of `B⁻¹` has `ℓ¹` norm at most
  `2^(M−1−i)`.
* `Matrix.IsUpperUnitriangular.diagonal_mul_mul_diagonal` — conjugation by an invertible diagonal
  matrix preserves upper-unitriangular matrices.
* `Matrix.IsUpperUnitriangular.mul` and `Matrix.IsUpperUnitriangular.pow` — upper-unitriangular
  matrices are closed under products and natural powers.
* `Matrix.IsUpperUnitriangular.mul_single_of_isBot`,
  `Matrix.IsUpperUnitriangular.single_mul_of_isTop` — upper-unitriangular factors absorb a matrix
  unit `Eᵢⱼ` whose row is the least index, respectively whose column is the greatest, and
  `Matrix.IsUpperUnitriangular.eq_one_add_single` — an upper-unitriangular matrix vanishing away
  from the diagonal and one off-diagonal position `(i, j)` is `1 + t Eᵢⱼ`.
* `Matrix.isNilpotent_of_apply_eq_zero_of_le` — a matrix that is strictly block triangular for a
  ranking of its indices, not necessarily injective, is nilpotent.
* `Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero` — strict upper triangularity implies
  nilpotence.
* `Matrix.blockDiagonalPart` — the entries of a matrix between indices of equal rank for a
  ranking `b`, and `Matrix.BlockTriangular.isIdempotentElem_blockDiagonalPart`: it is idempotent
  for a block triangular idempotent.
* `Matrix.updateCol_mul_updateCol_apply_of_lt` — replacing the same column of both factors of a
  product with an upper-triangular right factor leaves the earlier columns of the product
  unchanged.
* `Matrix.exists_sum_mul_eq_of_isUpperUnitriangular` — a unitriangular system on a set of rows has
  a solution supported on the rows together with one further index, equal to one there.
* `TauCeti.isUpperTriangular_transvection_iff` — a transvection with its off-diagonal entry
  strictly below the diagonal is upper triangular exactly when its parameter vanishes.
* `TauCeti.vecMul_injective_of_submatrix_isUpperTriangular` — over a ring without zero divisors, a
  rectangular matrix has injective row multiplication when a square column selection is upper
  triangular with nonzero diagonal.
* `TauCeti.unitDiagonalMatrixOfEntries` — the matrix with diagonal entries `1`, prescribed
  entries at the off-diagonal pairs satisfying a predicate and all other entries `0`, with its
  evaluation lemmas `TauCeti.unitDiagonalMatrixOfEntries_apply_of_mem`, `_apply_self` and
  `_apply_of_notMem`, and `TauCeti.isUpperUnitriangular_unitDiagonalMatrixOfEntries` — it is
  upper unitriangular when the pairs satisfying the predicate lie above the diagonal.

## References

`Matrix.StrictBlockTriangular.exists_apply_eq_ite` is adapted from
`New.Grading.exists_matrix_eq_ite_of_sub_one_lowers` in the Lean project grh-lean, also called
riemann-hypothesis (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file `src/Lib/Weil/Periods/BesselIntegral.lean`, for any strictly block triangular matrix,
level and entry map.
-/

public section

namespace Matrix

variable {R : Type*} {m : Type*}

/-- A matrix that is block triangular for an injective ranking of its indices has the product of
its diagonal entries as determinant: an injective ranking cuts it into singleton blocks. -/
theorem BlockTriangular.det_eq_prod_diag {ι α S : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing S] {N : Matrix ι ι S} {b : ι → α} (hN : N.BlockTriangular b)
    (hb : Function.Injective b) : N.det = ∏ i, N i i := by
  rw [hN.det, Finset.prod_image fun x _ y _ hxy ↦ hb hxy]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let _ : Unique {j // b j = b i} := ⟨⟨⟨i, rfl⟩⟩, fun j ↦ Subtype.ext (hb j.property)⟩
  exact det_unique _

variable [NonUnitalNonAssocSemiring R] {n : Type*} [Fintype n] [LinearOrder n]
  {A B : Matrix n n R}

variable {S : Type*} [CommRing S] {M : Matrix n n S}

end Matrix

open scoped Matrix


