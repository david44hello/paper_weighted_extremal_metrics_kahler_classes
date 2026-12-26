/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Matrix.EuclideanLin of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.Topology.Algebra.ProperAction.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The map of a matrix on Euclidean space

Two ingredients of a linear change of variables on `EuclideanSpace 𝕜 ι`.

Pulling the quadratic form `x ↦ ⟪x, B x⟫` of a square matrix `B` back along the linear map of a
rectangular matrix `A` gives the quadratic form of the congruent matrix `Aᴴ * B * A`. This is
the change-of-variables identity behind every computation of a quadratic statistic after a linear
transformation of the underlying vector.

The rank of a matrix is the rank of the linear map it induces, in both the `ℕ`-valued and the
`Cardinal`-valued sense; this is what lets a matrix-rank statement be read off an operator-rank
one. The kernel of the map of the conjugate transpose is the orthogonal complement of the span of
the columns.

Normal square matrices induce normal operators on Euclidean space.
The instance `Matrix.isStarNormal_toEuclideanLin` supplies this normality automatically
from `IsStarNormal A`.

An invertible square matrix induces not just a map but a continuous linear equivalence, whose
inverse is the map of the inverse matrix. That is the form a substitution needs: it supplies the
inverse substitution and, through `LinearMap.det_toLpLin`, the Jacobian.

Conversely, every continuous linear automorphism of Euclidean space is the map of an invertible
matrix. This correspondence is a group isomorphism, and the matrix depends continuously on the
automorphism.

A square matrix is unitary exactly when its continuous linear map preserves the inner product,
and a unitary matrix acts as a linear isometry equivalence of Euclidean space; every linear
isometry equivalence arises in this way.
The rows of a unitary matrix form an orthonormal basis, so the values of the quadratic form of a
matrix `A` on an orthonormal basis are the diagonal entries of a unitary conjugate of `A`; for a
diagonal matrix `diag(w)` the quadratic form `x ↦ ⟪x, diag(w) x⟫` is `x ↦ ∑ᵢ |xᵢ|² wᵢ`.

## Main results

* `Matrix.inner_toEuclideanLin_toEuclideanLin` — the quadratic form of `B` at `A x` is the
  quadratic form of `Aᴴ * B * A` at `x`;
* `Matrix.toEuclideanLinearIsometry` — a matrix with orthonormal columns as a linear isometry;
* `Matrix.inner_toEuclideanLin_toEuclideanLinearIsometry` — the form `y ↦ ⟪A y, y⟫` along that
  isometry is the same form of the compression `Sᴴ * A * S`;
* `Matrix.inner_toEuclideanLin_eq_sum` — for a real matrix, `⟪r, X d⟫ = ∑ⱼ (Xᵀ r)ⱼ dⱼ`;
* `Matrix.inner_toEuclideanLin_piLpExtendByZero` — the form `y ↦ ⟪A y, y⟫` (the conjugate of the
  quadratic form `⟪y, A y⟫`) at a vector extended by zero is the same form of the principal
  submatrix at the original vector;
* `TauCeti.inner_self_toEuclideanLin_diagonal_apply` — the quadratic form `⟪x, diag(w) x⟫` of
  `diag(w)` is `∑ᵢ |xᵢ|² wᵢ`; for real weights the real part of `⟪diag(w) x, x⟫` is the same sum
  (`Matrix.re_inner_toEuclideanLin_diagonal_apply_self`);
* `Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec` — for a real matrix `A`, the form
  `⟪A x, x⟫` on Euclidean space is the coordinate dot product `xᵀAx`;
* `Matrix.innerSL_toLp_row_apply` — the inner product with the row `W j` of a real matrix is the
  `j`-th coordinate of `W *ᵥ y`;
* `Matrix.exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner` — the values of the quadratic
  form of `A` on an orthonormal basis are the diagonal entries of a unitary conjugate `U A Uᴴ`;
* `Matrix.rank_eq_finrank_range_toEuclideanLin`, `Matrix.rank_coe_toEuclideanCLM` — the matrix
  rank is the dimension of the range of the induced map, and the `LinearMap.rank` of the induced
  continuous linear map;
* `Matrix.toEuclideanLin_conjTranspose_mul`, `Matrix.toEuclideanLin_mul_conjTranspose` —
  adjoint-composition bridges for `toEuclideanLin`;
* `Matrix.trace_adjoint_comp_toEuclideanLin` — operator trace of
  `A.toEuclideanLin† ∘ₗ B.toEuclideanLin` equals `(Aᴴ * B).trace`;
* `Matrix.ker_toEuclideanLin_conjTranspose` — the kernel of the map of `Aᴴ` is the orthogonal
  complement of the span of the columns of `A`;
* `Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM` — a matrix is unitary exactly when its
  Euclidean operator preserves the inner product;
* `Matrix.adjoint_toEuclideanCLM`, `Matrix.det_toEuclideanCLM`, `Matrix.trace_toEuclideanCLM`:
  the adjoint, the determinant and the trace of the induced continuous linear map are those of
  the conjugate transpose and of the matrix;
* `Matrix.adjoint_toContinuousLinearMap_toEuclideanLin` — the same adjoint for a rectangular `A`,
  and `Matrix.smul_one_add_adjoint_comp_eq_toEuclideanCLM` — `α • 1 + A† A` as a matrix map;
* `Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose` — the sesquilinear form of `A * B * Aᴴ`
  at `x, y` is that of `B` at `Aᴴ x, Aᴴ y`;
* `Matrix.inner_toEuclideanCLM_left_of_conjTranspose_eq_neg`,
  `Matrix.re_inner_toEuclideanCLM_self_eq_zero_of_conjTranspose_eq_neg` — a skew-Hermitian matrix
  acts by a skew-adjoint operator, whose quadratic form has zero real part;
* `Matrix.UnitaryGroup.toLinearIsometryEquiv` — the group isomorphism from the unitary group to
  the linear isometry group of Euclidean space, acting as the matrix does
  (`Matrix.UnitaryGroup.toLinearIsometryEquiv_apply`); it preserves determinants
  (`Matrix.UnitaryGroup.det_toLinearIsometryEquiv`) and is continuous, with continuous inverse
  isometries, for the operator-norm topology
  (`Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv`,
  `Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_symm`), and its action on the unit
  sphere is jointly continuous
  (`Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere`);
* `Matrix.UnitaryGroup.ofLinearIsometryEquiv` — the inverse group isomorphism, taking a linear
  isometry of Euclidean space to its unitary matrix
  (`Matrix.UnitaryGroup.symm_toLinearIsometryEquiv`), with entries
  `Matrix.UnitaryGroup.ofLinearIsometryEquiv_apply`, continuous in families
  (`Matrix.UnitaryGroup.continuous_ofLinearIsometryEquiv`);
* the actions of the unitary and special unitary groups on the unit sphere of Euclidean space by
  matrix-vector multiplication (`Matrix.UnitaryGroup.coe_smul_unitSphere`,
  `Matrix.coe_specialUnitaryGroup_smul_unitSphere`), which are jointly continuous;
* `Matrix.toEuclideanCLM_apply_apply`, `Matrix.toEuclideanLin_single_basisFun`,
  `Matrix.toEuclideanCLM_single_basisFun` — the coordinate and matrix-unit formulas for the
  continuous linear map of a matrix, whose columns have squared norms
  `Matrix.norm_toEuclideanCLM_single_sq`, and which depends continuously on the matrix
  (`Matrix.continuous_toEuclideanCLM`) and conversely (`Matrix.continuous_toEuclideanCLM_symm`);
* `Matrix.applyEuclideanCLM` — evaluation `A ↦ A v` of matrices at a fixed vector, as a
  continuous linear map to Euclidean space;
* `TauCeti.euclideanEntryCLM` — the entry `(T e_j)_i` of an operator `T` on Euclidean space, as
  a continuous linear functional of `T`, which reads off the matrix entries of
  `Matrix.toEuclideanCLM` (`TauCeti.euclideanEntryCLM_toEuclideanCLM`,
  `TauCeti.euclideanEntryCLM_comp_toEuclideanCLM`);
* `Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply` — the map of an invertible
  matrix undoes the map of its inverse;
* `Matrix.toEuclideanCLE` — the continuous linear equivalence of an invertible matrix, with its
  `apply`, `symm_apply`, coercion and determinant lemmas;
* `Matrix.GeneralLinearGroup.ofEuclideanCLE` — the group isomorphism taking a continuous linear
  automorphism to its invertible matrix, inverse to `Matrix.toEuclideanCLE`; both directions are
  continuous in families
  (`Matrix.GeneralLinearGroup.continuous_ofEuclideanCLE`,
  `Matrix.GeneralLinearGroup.continuous_toEuclideanCLE`);
* `TauCeti.matrixUnitaryContinuousMulEquivEuclidean` — topological group isomorphism induced by
  `Matrix.toEuclideanCLM` identifying unitary matrices with unitary operators on
  `EuclideanSpace 𝕜 ι`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The continuous linear map of a matrix depends continuously on the matrix. -/
theorem continuous_toEuclideanCLM :
    Continuous (toEuclideanCLM (n := ι) (𝕜 := 𝕜) :
      Matrix ι ι 𝕜 → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
  LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).toAlgEquiv.toLinearEquiv.toLinearMap

end Matrix

