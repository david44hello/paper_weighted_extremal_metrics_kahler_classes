/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Algebra.Module.FiniteDimension of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Star
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Star
import Mathlib.LinearAlgebra.Dual.Lemmas
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1
-- Private: `Subspace.dual_finrank_eq` is used only inside proofs.

/-!
# Finite-dimensional topological vector spaces

A compatible star operation on a finite-dimensional Hausdorff topological vector space over a
complete trivially starred field is continuous (`FiniteDimensional.continuousStar`).

The linear-map conversion API preserves composition and recovers a continuous linear map after
forgetting continuity. `LinearMap.toContinuousLinearMap_coe` only needs finite dimension on the
source. `LinearMap.toContinuousLinearMap_comp` needs finite dimension on the source and
intermediate space; the target may be any topological vector space.
`Module.End.toContinuousLinearMap_apply` identifies the values of an endomorphism and its
continuous version.
A linear map `T` on the algebraic dual of a finite-dimensional normed space is read as the
continuous linear map `LinearMap.compCoeStrongDual T` on the continuous dual
(`LinearMap.compCoeStrongDual_apply`).

Since every linear functional on a finite-dimensional Hausdorff topological vector space is
continuous, the continuous dual `E →L[𝕜] 𝕜` has the same dimension as `E`:
`ContinuousLinearMap.dual_finrank_eq`.
For a basis `b` of the continuous dual, `Module.Basis.predualVector` represents coordinate `i`
as evaluation at a primal vector (`Module.Basis.apply_predualVector`), through the inverse
double-dual evaluation map. Every vector `v` is the combination `∑ᵢ bᵢ(v) • b.predualVector i` of
these vectors (`Module.Basis.sum_apply_smul_predualVector`).

A continuous linear map into a finite-dimensional Hausdorff topological vector space, from a space
of the same `finrank`, is invertible as soon as it is injective
(`ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`): the inverse is linear on a
finite-dimensional Hausdorff space, hence continuous.

Continuous `𝕜`-linear maps from a finite-dimensional space into a space that is finite-dimensional
over a second division ring `𝕜'`, acting continuously and commuting with `𝕜`, form a
finite-dimensional space over `𝕜'`, for instance over `ℂ` for real-linear maps into a complex
space (`ContinuousLinearMap.finiteDimensional_of_smulCommClass`). No topology on the scalars and
no relation between `𝕜` and `𝕜'` is needed.

A multilinear map `f : MultilinearMap (RingHom.id
𝕜) M N` on finitely many finite-dimensional Hausdorff
topological vector spaces over a complete nontrivially normed field is continuous when addition
and scalar multiplication are continuous in the codomain:
`MultilinearMap.continuous_of_finiteDimensional`. The codomain need only be an additive
commutative monoid. No norm is required on the domain modules or codomain, and no bound on the
map is assumed.

This is the multilinear companion of `LinearMap.continuous_of_finiteDimensional`. Mathlib's
`MultilinearMap.continuous_of_bound` asks for an explicit bound, which is exactly what one does
not have when the multilinear map arrives from algebra — a tensor or symmetric-power
construction, say — rather than from analysis. In particular alternating maps on such a space
are the same as continuous alternating maps: `AlternatingMap.toContinuousAlternatingMap` is the
alternating companion of `LinearMap.toContinuousLinearMap`.

Continuous multilinear and continuous alternating maps between finite free modules over a
Noetherian ring form finite modules, `ContinuousMultilinearMap.instModuleFinite` and
`ContinuousAlternatingMap.instModuleFinite`, the multilinear and alternating companions of
Mathlib's `ContinuousLinearMap.instModuleFinite`. No topological assumption beyond what makes them
a module is needed: they embed linearly into the finite module of multilinear maps. Over a field
this says that spaces of continuous multilinear maps between finite-dimensional spaces are
finite-dimensional.

In the same setting every seminorm on a finite-dimensional Hausdorff topological vector space is
continuous: `Seminorm.continuous_of_finiteDimensional`. Such a seminorm is dominated by a multiple
of the sup norm of the coordinates in a basis, and those coordinates are continuous. This is how a
norm defined by algebra, such as the spectral norm of a finite field extension, is compared with a
topology given in advance.

The inverse of the continuous coordinate equivalence `Module.Basis.equivFunL` of a finite
basis `v` sends a coordinate vector `x` to the linear combination `∑ i, x i • v i`:
`Module.Basis.equivFunL_symm_apply`, the continuous counterpart of
`Module.Basis.equivFun_symm_apply`. Over a field with a continuous star, the conjugation of the
coordinates `Module.Basis.coordConj` is continuous: `Module.Basis.coordConjL`.
The matrix of a continuous endomorphism in a finite basis `b` is a continuous linear map
`ContinuousLinearMap.toMatrixCLM b : (E →L[𝕜] E) →L[𝕜] Matrix ι ι 𝕜`, whose determinant is the
determinant of the endomorphism (`ContinuousLinearMap.det_toMatrixCLM`). On a finite free module
over a stably finite semiring, a right inverse of a continuous endomorphism is a left inverse:
`ContinuousLinearMap.comp_eq_one_comm`, the continuous companion of `LinearMap.comp_eq_id_comm`.
A composition `S ∘ T` of continuous linear maps expands in the products `b l ∘ a k` of finite
bases `b` and `a` of the spaces of continuous linear maps containing `S` and `T`, with the products
of their coordinates as coefficients: `ContinuousLinearMap.comp_eq_sum_coord`.
Every continuous linear map `L : E →L[𝕜] G` out of a finite-dimensional space is the finite sum
of the rank-one maps `eᵏ ⊗ L(eₖ)`, `w ↦ eᵏ(w) L(eₖ)` (`ContinuousLinearMap.smulRight`), over a
basis `(eₖ)` of `E` with coordinate functionals `(eᵏ)` (`Module.Basis.sum_coord_smulRight`). So a
linear map out of `E →L[𝕜] G` is determined by its values on the rank-one maps `ξ ⊗ v`
(`LinearMap.ext_smulRight`), and a linear map out of `E →L[𝕜] E' →L[𝕜] G` by its values on the
rank-one maps `ξ ⊗ η ⊗ v` (`LinearMap.ext_smulRight_smulRight`). A continuous functional `ξ` is
`∑ₖ ξ(eₖ) eᵏ` (`Module.Basis.sum_apply_smul_coord_toContinuousLinearMap`). Likewise a continuous
multilinear map `A : E × ⋯ × E → G` is the sum of the rank-one maps
`e^{k₁} ⊗ ⋯ ⊗ e^{kₘ} ⊗ A(e_{k₁}, …, e_{kₘ})` (`ContinuousMultilinearMap.sum_smulRight_apply_basis`,
also for different spaces in each argument), so a linear map out of these multilinear maps is
determined by its values on the rank-one maps `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v`, built with
`ContinuousMultilinearMap.mkPiRing` (`LinearMap.ext_mkPiRing_compContinuousLinearMap`).

A closed subspace `S` of finite codimension has a topological complement inside every dense
subspace `D`: `Submodule.exists_le_isTopCompl_of_dense`. Consequently `S ⊔ D` is the whole space
(`Submodule.sup_eq_top_of_dense`) and `S ⊓ D` is dense in `S`
(`Submodule.closure_inf_eq_of_dense`). For instance, an ideal of finite codimension in a Banach
algebra all of whose ideals are closed is generated by its intersection with a dense subalgebra.

A linear map with dense range out of a finite-dimensional space into a Hausdorff topological
vector space is surjective, since its range is finite-dimensional and therefore closed:
`LinearMap.surjective_of_denseRange`. For an algebra map `f : A → B` with dense range into a
topological `K`-algebra, this makes `A ⧸ (J ∩ A) → B ⧸ J` bijective whenever `B ⧸ J` is Hausdorff
and `A ⧸ (J ∩ A)` is finite over `K`: `Ideal.quotientMapₐ_bijective_of_denseRange`.
A dense-range linear map into a finite-dimensional Hausdorff space sends spanning sets to
spanning sets over the larger field, even when it is only linear over the smaller ring:
`DenseRange.span_image_eq_top`.

A linear map `Λ` vanishing on the kernel of a continuous linear map `J` into a finite-dimensional
Hausdorff topological vector space is continuous, since it factors through the finite-dimensional
range of `J`: `LinearMap.continuous_of_ker_le_ker`. No topological assumption on the domain is
needed.

An injective continuous affine map with finite-dimensional domain is a closed embedding, hence
proper: `ContinuousAffineMap.isClosedEmbedding_of_injective`, the affine companion of Mathlib's
`LinearMap.isClosedEmbedding_of_injective`.

Every action by `𝕜`-linear maps on a finite-dimensional Hausdorff topological vector space over a
complete nontrivially normed field `𝕜` is by continuous maps:
`FiniteDimensional.continuousConstSMul`. This is not an instance, since the field cannot be inferred
from the action. It is one for the action of the linear automorphisms themselves, where the type
`E ≃ₗ[𝕜] E` names the field (`LinearEquiv.continuousConstSMul`), and so, through
`TauCeti.Subgroup.continuousConstSMul`, for any of their subgroups.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]

/-- The matrix in a basis `b` of a continuous endomorphism of a finite-dimensional space, as a
continuous linear map. -/
noncomputable def toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) : (E →L[𝕜] E) →L[𝕜] Matrix ι ι 𝕜 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM 𝕜))

/-- The determinant of the matrix of `f` in any basis is the determinant of `f`. -/
theorem det_toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E)
    (f : E →L[𝕜] E) : (toMatrixCLM b f).det = LinearMap.det (f : E →ₗ[𝕜] E) :=
  LinearMap.det_toMatrix b _

end ContinuousLinearMap

namespace MultilinearMap

variable {𝕜 ι : Type*} {M : ι → Type*} {N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Finite ι] [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsTopologicalAddGroup (M i)] [∀ i, ContinuousSMul 𝕜 (M i)] [∀ i, T2Space (M i)]
  [∀ i, FiniteDimensional 𝕜 (M i)] [AddCommMonoid N] [Module 𝕜 N] [TopologicalSpace N]
  [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- A multilinear map on finitely many finite-dimensional Hausdorff topological vector spaces
over a complete nontrivially normed field is continuous when its codomain is an additive
commutative monoid with continuous addition and scalar multiplication. No bound is required. -/
theorem continuous_of_finiteDimensional (f : MultilinearMap (RingHom.id 𝕜) M N) :
    Continuous f :=
  have := fun i ↦ isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := M i)
  IsModuleTopology.continuous_multilinearMap f

end MultilinearMap

namespace AlternatingMap

variable {𝕜 ι M N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Finite ι]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul 𝕜 M] [T2Space M] [FiniteDimensional 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- On a finite-dimensional Hausdorff topological vector space over a complete nontrivially
normed field, every alternating map is continuous, so alternating maps and continuous alternating
maps form linearly equivalent spaces. -/
def toContinuousAlternatingMap : (M [⋀^ι]→ₗ[𝕜] N) ≃ₗ[𝕜] M [⋀^ι]→L[𝕜] N where
  toFun f := { f with cont := f.toMultilinearMap.continuous_of_finiteDimensional }
  invFun f := f.toAlternatingMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- An alternating map and its continuous version have the same values. -/
@[simp]
theorem coe_toContinuousAlternatingMap (f : M [⋀^ι]→ₗ[𝕜] N) :
    ⇑(toContinuousAlternatingMap f) = f :=
  (rfl)

end AlternatingMap

namespace ContinuousMultilinearMap

variable {R ι N : Type*} {M : ι → Type*} [CommRing R] [IsNoetherianRing R] [Finite ι]
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, Module.Finite R (M i)] [∀ i, Module.Free R (M i)] [AddCommGroup N] [Module R N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N] [Module.Finite R N]
  [Module.Free R N]

/-- The space of continuous multilinear maps between finite free modules over a Noetherian ring
is a finite module. -/
instance instModuleFinite : Module.Finite R (ContinuousMultilinearMap R M N) :=
  .of_injective toMultilinearMapLinear toMultilinearMap_injective

end ContinuousMultilinearMap


