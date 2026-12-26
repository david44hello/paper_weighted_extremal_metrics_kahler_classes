/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.Nondegenerate of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Gram.Basic
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Bilinear
import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import WeightedYTD.Library.TauCeti.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Nondegeneracy of the real inner product

The real inner product `innerₗ E` is a nondegenerate bilinear form on `E`
(`TauCeti.nondegenerate_inner`): a vector orthogonal to every vector is orthogonal to itself, hence
zero. This is the hypothesis under which Mathlib's bilinear-form constructions, such as the dual
basis `LinearMap.BilinForm.dualBasis`, apply to the inner product. The inner product is also
symmetric (`TauCeti.isSymm_innerₗ`) and positive definite
(`TauCeti.posDef_toQuadraticMap_innerₗ`), and it is the bilinear form of the continuous inner
product `innerSL ℝ` (`TauCeti.toBilinForm_innerSL`). In finite dimension it is
moreover a perfect pairing (`TauCeti.bijective_innerₗ`), as Mathlib's `exteriorPower.hodgeStar`
requires of its bilinear form. Its pullback along an injective linear map, such as the metric
induced by an immersion, is again nondegenerate (`TauCeti.nondegenerate_inner_comp`), so a vector
is determined by its pairings with it (`TauCeti.eq_of_forall_inner_comp`).

The dual basis of a basis `b` for the inner product pairs with a vector to give its coordinates
in `b` (`Module.Basis.inner_dualBasis_left`), and it is obtained from `b` by the inverse of the Gram
matrix (`Module.Basis.dualBasis_innerₗ_eq_sum`). In a coordinate frame `∂ᵢ` of a Riemannian metric
`g`, the `i`-th dual basis vector is thus the image `(dxⁱ)♯ = ∑ⱼ gⁱʲ ∂ⱼ` of the coordinate covector
`dxⁱ` under the sharp isomorphism.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product is a nondegenerate bilinear form. -/
theorem nondegenerate_inner : (innerₗ E).Nondegenerate :=
  ⟨fun x hx ↦ inner_self_eq_zero.mp (hx x), fun y hy ↦ inner_self_eq_zero.mp (hy y)⟩

end TauCeti

namespace Module.Basis

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product with the `i`-th vector of the dual basis of `b` is the `i`-th coordinate
in `b`. -/
@[simp]
theorem inner_dualBasis_left {ι : Type*} [DecidableEq ι] [Finite ι] (b : Basis ι ℝ E) (i : ι)
    (v : E) :
    ⟪LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_inner b i, v⟫ = b.repr v i := by
  rw [LinearMap.BilinForm.repr_apply_eq_apply_dualBasis nondegenerate_inner, innerₗ_apply_apply]

/-- **The dual basis through the inverse Gram matrix**: the `i`-th vector of the dual basis of
`b` is `∑ⱼ (G⁻¹)ᵢⱼ bⱼ`, where `G = (⟪bᵢ, bⱼ⟫)` is the Gram matrix of `b`. -/
theorem dualBasis_innerₗ_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (i : ι) :
    LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_inner b i =
      ∑ j, (Matrix.gram ℝ b)⁻¹ i j • b j := by
  rw [LinearMap.BilinForm.dualBasis_apply_eq_sum_inv_toMatrix_smul,
    LinearMap.BilinForm.toMatrix_innerₗ]

end Module.Basis
