/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Algebra.Module.Determinant of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Determinants of continuous linear maps: relative determinants and the cofactor contraction

For continuous linear equivalences `T U : M ≃L[R] N` and a continuous linear map `S : M →L[R] N`,
the determinants on `M` of `T⁻¹ ∘ U`, `U⁻¹ ∘ S` and `T⁻¹ ∘ S` satisfy
`det (T⁻¹ ∘ U) * det (U⁻¹ ∘ S) = det (T⁻¹ ∘ S)`, and for endomorphisms `A` of `M` and `B` of `N`,
`det (T⁻¹ ∘ B ∘ S ∘ A) = det B * det (T⁻¹ ∘ S) * det A`. These relative determinants compare the
volumes of the images of a fixed body under maps into `N` without choosing a volume on `N`.

For a continuous linear automorphism `L` of `ι → R`, write `(L⁻¹)ⱼᵢ = L.symm (Pi.single i 1) j`
for the `(j, i)` entry of the matrix of `L⁻¹`, so that `det L • L⁻¹` is the cofactor (adjugate)
matrix of `L`. Contracting a family of continuous linear maps `F' i` precomposed with `L` against
this matrix and taking the trace recovers `det L` times the trace of `F'`:

`∑ j, (det L • ∑ i, (L⁻¹)ⱼᵢ • F' i ∘ L) (Pi.single j 1) = det L • ∑ i, F' i (Pi.single i 1)`,

because `∑ j, (L⁻¹)ⱼᵢ • L (Pi.single j 1) = L (L⁻¹ (Pi.single i 1)) = Pi.single i 1`. With `F' i`
the derivative of the `i`-th component of a flux field, this is the pointwise Piola identity of
the affine cofactor pullback, `ContinuousLinearEquiv.sum_fderiv_affineFluxPullback`.

## Main declarations

* `ContinuousLinearMap.det_id`, `ContinuousLinearMap.det_comp`, `ContinuousLinearMap.det_smul`,
  `ContinuousLinearMap.det_piMap`, `ContinuousLinearMap.det_prodMap`: the determinant of the
  identity, of a composition, of a scalar multiple, of a coordinatewise endomorphism of a finite
  dependent product and of a product of two endomorphisms.
* `ContinuousLinearMap.det_fst_prod_smul_snd`: the map `(x, y) ↦ (x, c • y)` on `M × M'` has
  determinant `c ^ finrank R M'`.
* `ContinuousLinearMap.det_conj`: conjugating by a continuous linear equivalence preserves the
  determinant.
* `ContinuousLinearMap.det_one_sub_comp_comm`: Sylvester's identity
  `det (1 - X ∘L Y) = det (1 - Y ∘L X)` for continuous linear maps between free modules of finite
  rank, read from `LinearMap.det_one_sub_comp_comm`.
* `ContinuousLinearEquiv.det_coe_ne_zero`: a continuous linear automorphism has nonzero
  determinant.
* `ContinuousLinearMap.sign_det_one_sub_prodMap_of_not_hasEigenvalue`,
  `ContinuousLinearMap.det_one_sub_prodMap_ne_zero_of_not_hasEigenvalue`: for `S` with no real
  eigenvalue in `[0, 1]` and `N` with no real eigenvalue `μ ≥ 1`,
  `sgn det (1 - S × N) = (-1) ^ (dim V) * sgn det S`, and this determinant is nonzero.
* `ContinuousLinearEquiv.det_piCongrRight`, `ContinuousLinearEquiv.det_negCoord`: the determinants
  of a coordinatewise continuous linear equivalence and of a single-coordinate negation.
* `ContinuousLinearMap.exists_le_norm_det_id_sub_smul`: over `ℝ` or `ℂ`, the second-order lower
  bound `1 - δ re (trace H) - P δ² ≤ ‖det (1 - δ H)‖` for `0 ≤ δ ≤ 1`.
* `ContinuousLinearMap.det_one_add_ne_zero`: `det (1 + T) ≠ 0` when `‖T‖ < 1`, over a
  nontrivially normed field.
* `TauCeti.det_pos_of_continuous_of_forall_det_ne_zero`: a continuous family of endomorphisms of a
  real normed space over a preconnected space with nonvanishing determinants has positive
  determinants if one of them is positive; for instance the Jacobian determinants of a continuous
  path of diffeomorphisms starting at the identity are positive.
* `ContinuousLinearEquiv.det_symm_comp_mul_det_symm_comp`: relative determinants multiply.
* `ContinuousLinearEquiv.det_symm_comp_comp_comp`: composing with endomorphisms on either side
  multiplies the relative determinant by their determinants.
* `ContinuousLinearEquiv.sum_cofactor_comp_apply_single`: the cofactor contraction identity.
-/

public section

namespace ContinuousLinearMap

variable {R M : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [Module R M]

/-- Conjugating a continuous linear endomorphism by a continuous linear equivalence does not change
its determinant. -/
@[simp]
theorem det_conj {N : Type*} [TopologicalSpace N] [AddCommGroup N] [Module R N] (f : M →L[R] M)
    (e : M ≃L[R] N) : ((e : M →L[R] N) ∘L f ∘L (e.symm : N →L[R] M)).det = f.det :=
  LinearMap.det_conj (f : M →ₗ[R] M) e.toLinearEquiv

end ContinuousLinearMap

namespace ContinuousLinearEquiv

section Relative

variable {R M N : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N]

/-- The determinant of `S : M → N` relative to `T : M ≃L[R] N` is multiplicative under composition
with endomorphisms on either side: for `A : M →L[R] M` and `B : N →L[R] N`, the determinant of
`B ∘ S ∘ A` relative to `T` is `det B * det (T⁻¹ ∘ S) * det A`. -/
theorem det_symm_comp_comp_comp (T : M ≃L[R] N) (B : N →L[R] N) (S : M →L[R] N)
    (A : M →L[R] M) :
    ((T.symm : N →L[R] M).comp (B.comp (S.comp A))).det =
      B.det * ((T.symm : N →L[R] M).comp S).det * A.det := by
  -- Reading `B` in `M` through `T` does not change its determinant.
  have hB : ((T.symm : N →L[R] M).comp (B.comp (T : M →L[R] N))).det = B.det :=
    ContinuousLinearMap.det_conj B T.symm
  have h : (T.symm : N →L[R] M).comp (B.comp (S.comp A)) =
      ((T.symm : N →L[R] M).comp (B.comp (T : M →L[R] N))).comp
        (((T.symm : N →L[R] M).comp S).comp A) := by
    ext v
    simp
  rw [h, ← hB]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    mul_assoc]

end Relative

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]

end ContinuousLinearEquiv

