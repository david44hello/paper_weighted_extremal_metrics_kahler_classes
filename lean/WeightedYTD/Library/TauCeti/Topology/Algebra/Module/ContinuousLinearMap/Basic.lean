/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Basic facts about continuous linear maps

A commutative square of continuous (semi)linear maps between topological modules is also a
commutative square of the underlying (semi)linear maps. This lets results about commuting squares
of linear maps, such as the module snake lemma, be applied to continuous linear maps.

A continuous linear map vanishes exactly when its underlying linear map does, and precomposing
with a continuous linear equivalence does not change whether it vanishes. Precomposition with a
surjective continuous linear map is injective. A continuous semilinear map whose scalar ring
homomorphism is surjective vanishes exactly when the submodule range of its underlying semilinear
map is trivial.

A continuous linear map out of `κ → R`, with `κ` finite, is determined by its values on the
coordinate vectors `Pi.single k 1`, and expands as `f x = ∑ k, x k • f (Pi.single k 1)`.

A semilinear family `μ : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃` of continuous semilinear maps becomes a
family of semilinear maps after composing with the coercion `ContinuousLinearMap.coeLMₛₗ`, and
then Mathlib's algebraic flip `LinearMap.flip` applies to it.

## Main results

* `ContinuousLinearMap.toLinearMap_comp_eq`: a commutative square of continuous semilinear maps
  commutes after coercion to semilinear maps.
* `ContinuousLinearMap.toLinearMap_eq_zero`: a continuous semilinear map is zero exactly when its
  underlying semilinear map is.
* `ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff`: `L ∘ e = 0` exactly when `L = 0`,
  for a continuous semilinear equivalence `e`.
* `ContinuousLinearMap.cancel_right`: precomposition with a surjective continuous semilinear map
  is injective.
* `ContinuousLinearMap.range_toLinearMap_eq_bot`: for a surjective scalar ring homomorphism, a
  continuous semilinear map is zero exactly when the submodule range of its underlying semilinear
  map is `⊥`.
* `ContinuousLinearMap.surjective_iff_ne_zero`: a continuous linear functional is surjective
  exactly when it is nonzero.
* `ContinuousLinearMap.pi_ext_single_one`: a continuous linear map out of `κ → R`, `κ` finite, is
  determined by its values on the coordinate vectors.
* `ContinuousLinearMap.apply_eq_sum_smul_single`: the expansion
  `f x = ∑ k, x k • f (Pi.single k 1)` of such a map in the coordinate vectors.
* `ContinuousLinearMap.units_inv_apply_apply`, `ContinuousLinearMap.units_apply_inv_apply`: a
  unit continuous linear endomorphism and its inverse undo each other pointwise.
* `ContinuousLinearMap.mul_self_eq_neg_one_iff_comp_eq_neg_id`: `A * A = -1` in the ring of
  continuous linear endomorphisms is `A ∘ A = -id`.
* `ContinuousLinearMap.involutive_of_mul_self_eq_one`: a continuous linear endomorphism `f` with
  `f * f = 1` is involutive.
* `ContinuousLinearMap.ker_equiv_comp_comp_symm`: the kernel of a conjugate `e ∘ T ∘ f⁻¹` by
  continuous linear equivalences is the image of the kernel of `T` under `f`.
* `LinearMap.flip_coeLMₛₗ_comp_apply`: evaluation of the algebraic flip of such a family `μ`,
  `((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip y x = μ x y`.
* `RingHom.map_apply_map_comm`: for a ring homomorphism `F` from a commutative semiring into the
  continuous linear endomorphisms, the operators `F r` and `F s` commute pointwise.
* `ContinuousLinearMap.indicator_apply`: applying the indicator of a family of continuous
  semilinear maps to a vector gives the indicator of the applied family.
-/

public section

namespace LinearMap

variable {R₁ R₂ R₃ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃]
  {σ₁₃ : R₁ →+* R₃} {σ₂₃ : R₂ →+* R₃} {M₁ M₂ M₃ : Type*}
  [AddCommMonoid M₁] [Module R₁ M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₂ M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R₃ M₃] [ContinuousAdd M₃]
  [ContinuousConstSMul R₃ M₃] [SMulCommClass R₃ R₃ M₃]

/-- Evaluation of the algebraic flip of a semilinear family `μ` of continuous semilinear maps,
with each `μ x` viewed as a semilinear map through `ContinuousLinearMap.coeLMₛₗ`: it sends `y`
and then `x` to `μ x y`. -/
theorem flip_coeLMₛₗ_comp_apply (μ : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃) (y : M₂) (x : M₁) :
    ((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip y x = μ x y := by
  rw [flip_apply, comp_apply, ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe]

end LinearMap

