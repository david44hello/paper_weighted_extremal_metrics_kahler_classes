/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Realification
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Orthonormal coordinates

This module describes coordinates in an orthonormal basis of an inner product space over
`𝕜 = ℝ` or `ℂ`: coordinates adapted to a given vector, rotated real coordinates in a complex
inner product space, and complex coordinates in an orthonormal frame of an even-dimensional real
inner product space.

For an orthonormal basis `b`, the `i`-th coordinate functional of the underlying basis is the
inner product with `b i`.

In a finite-dimensional inner product space, an orthonormal coordinate system can be chosen so
that the inner product with a given vector is its norm times any prescribed coordinate.

For an orthonormal basis `b` of a complex inner product space `E`, indexed by a finite type `ι`,
and complex scalars `ω j` of modulus one, the real and imaginary parts of the rotated
coordinates `conj (ω j) ⟪b j, v⟫` are real coordinates on `E`: they form a real linear
equivalence `E ≃ₗ[ℝ] (ι ⊕ ι → ℝ)`.
Rotating each coordinate so that `c j ω j²` is real diagonalizes the real quadratic form
`Re (∑ⱼ c j ⟪b j, v⟫²)` in these real coordinates.

## Main definitions

* `OrthonormalBasis.rotatedRealCoords`: the real and imaginary parts of the rotated coordinates
  `conj (ω j) ⟪b j, v⟫`, as a real linear equivalence `E ≃ₗ[ℝ] (ι ⊕ ι → ℝ)`.
* `OrthonormalBasis.complexCoords`: for an orthonormal basis `b` of a real inner product space of
  dimension `2 * n`, the complex coordinates `⟪b (2 * j), v⟫ + ⟪b (2 * j + 1), v⟫ i`, as a real
  linear equivalence `V ≃ₗ[ℝ] ℂⁿ`. In dimension four these are
  `(⟪b₀, v⟫ + ⟪b₁, v⟫ i, ⟪b₂, v⟫ + ⟪b₃, v⟫ i)` (`OrthonormalBasis.complexCoords_two_apply`).
  They preserve norms (`OrthonormalBasis.norm_toLp_complexCoords`) and are natural under linear
  isometries (`OrthonormalBasis.complexCoords_map_apply`).

## Main statements

* `OrthonormalBasis.toBasis_coord`: the coordinate functional `b.toBasis.coord i` is
  `innerₛₗ 𝕜 (b i)`.
* `OrthonormalBasis.toContinuousLinearMap_toBasis_coord`: as a continuous linear map on a
  finite-dimensional space, `b.toBasis.coord i` is `innerSL 𝕜 (b i)`.
* `OrthonormalBasis.toLinearMapₛₗ₂_one_eq_innerₛₗ`: the sesquilinear form making `b.toBasis`
  orthonormal is `innerₛₗ 𝕜`.
* `OrthonormalBasis.exists_clm_norm_le_one_and_repr_eq`: each coordinate of a real orthonormal
  basis is a complex-valued continuous real-linear form of norm at most one.
* `OrthonormalBasis.subsingleton_of_isEmpty`: a space with an orthonormal basis indexed by an
  empty type is trivial.
* `OrthonormalBasis.repr_apply_of_eigenbasis`: in an orthonormal eigenbasis of a linear map `S`,
  the coordinates of `S x` are those of `x` scaled by the eigenvalues.
* `OrthonormalBasis.linearMap_eq_of_forall_inner_ne_zero_imp_eigenvalues_eq`: linear maps
  agree if pairs from a chosen orthonormal eigenbasis of the first map and a chosen
  eigenbasis of the second with nonzero inner product have equal eigenvalues.
* `OrthonormalBasis.eq_of_repr_ne_zero_of_apply_eq_smul`: a nonzero coordinate of an
  eigenvector in an orthonormal eigenbasis identifies its eigenvalue.
* `OrthonormalBasis.norm_sq_smul_eq_inner_smul`: if the coordinates of `x` and `y` satisfy
  `xᵢ yⱼ = xⱼ yᵢ`, then `‖x‖² y = ⟪x, y⟫ x`.
* `OrthonormalBasis.toBasis_equiv_refl`: for two finite orthonormal bases over the same index type,
  `Basis.equiv` along `Equiv.refl` agrees with `d₀.repr.trans c.repr.symm`.
* `LinearMap.toMatrix_orthonormalBasis_apply`: the entries of the matrix of a linear map in
  orthonormal bases `(bⱼ)` and `(cᵢ)` are `⟪cᵢ, T bⱼ⟫`.
* `TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval`: for a vector `v` and a prescribed
  coordinate `i`, there is a linear isometry equivalence `f` with
  `⟪v, x⟫ = ‖v‖ * f x i` for all `x`.
* `LinearIsometryEquiv.symm_apply_eq_sum_inner`: the coordinates of `φ⁻¹ w` in an orthonormal
  basis `(oᵢ)`, for a linear isometric equivalence `φ`, are the inner products `⟪φ oᵢ, w⟫`.
-/

public section

open scoped InnerProductSpace

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The space carrying an orthonormal basis indexed by an empty type is trivial. -/
theorem subsingleton_of_isEmpty [IsEmpty ι] (b : OrthonormalBasis ι 𝕜 E) : Subsingleton E :=
  b.repr.toEquiv.subsingleton

end OrthonormalBasis

open Complex ComplexConjugate


