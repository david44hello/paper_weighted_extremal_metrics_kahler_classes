/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.VectorBundle.Trivialization of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.FiniteDimensional
import WeightedYTD.Library.TauCeti.Topology.FiberBundle.Trivialization
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Homotopy.Equiv

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Trivializations over the whole base

A trivialization `e` of a fibre bundle `E` whose base set is the whole base is a homeomorphism
`E ≃ₜ B × F` (`Bundle.Trivialization.toHomeomorphOfBaseSetEqUniv`), which is `e` with inverse
the partial inverse of `e` (`Bundle.Trivialization.coe_toHomeomorphOfBaseSetEqUniv`,
`Bundle.Trivialization.coe_toHomeomorphOfBaseSetEqUniv_symm`).
Read through `Bundle.Trivial.homeomorphProd`, it is a homeomorphism of total spaces
`E ≃ₜ TotalSpace F (Bundle.Trivial B F)` onto the trivial bundle
(`Bundle.Trivialization.homeomorphTrivial`). It covers the identity of the base, sends `v` to the
fibre coordinate of `e v`, and its inverse is the partial inverse of `e`
(`Bundle.Trivialization.homeomorphTrivial_apply`,
`Bundle.Trivialization.homeomorphTrivial_symm_apply`). For a linear trivialization of a
vector bundle over a nontrivially normed field `𝕜`, on the fibre over `b` it is the continuous
linear equivalence `e.continuousLinearEquivAt 𝕜 b`, with inverse its symmetric
(`Bundle.Trivialization.homeomorphTrivial_apply_eq_continuousLinearEquivAt`,
`Bundle.Trivialization.homeomorphTrivial_symm_apply_eq_continuousLinearEquivAt`).

For scalar coordinates `q : F ≃L[𝕜] 𝕜` of a rank-one model,
`Bundle.Trivialization.scalarCoordChange` computes the actual scalar transition. Its
application, nonvanishing, identity and cocycle laws follow from the native linear changes.
For a bundle modelled on a division semiring `𝕜` equipped with a topology,
`Bundle.Trivialization.coordRatio` reads the ratio of two vectors in a fibre through a linear
trivialization. For `v ≠ 0` over the base set, it gives the unique scalar `c` with `w = c • v`
(`Bundle.Trivialization.eq_coordRatio_smul`, `Bundle.Trivialization.coordRatio_eq_of_eq_smul`).
So over the base sets of two trivializations the ratio is the same in both
(`Bundle.Trivialization.coordRatio_eq_coordRatio`).

The fibre coordinate of a continuous section in any trivialization is continuous on its base set
(`Bundle.Trivialization.continuousOn_snd_apply_mk`). A vector in the source of a trivialization is
recovered from its image (`Bundle.Trivialization.mk_symm_apply_self`), it depends continuously on
its coordinates over the base set (`Bundle.Trivialization.continuousAt_mk_symm`), and there a
linear trivialization sends the zero coordinate to the zero vector
(`Bundle.Trivialization.mk_symm_zero`).

Any linear trivialization sends a vector over its base set to a nonzero vector
exactly when the vector is nonzero (`Bundle.Trivialization.snd_apply_ne_zero_iff`,
`Bundle.Trivialization.snd_apply_eq_zero_iff`), and likewise
for its inverse over the base set (`Bundle.Trivialization.symm_apply_ne_zero_iff`); both commute
with scalar multiplication over the base set (`Bundle.Trivialization.snd_apply_mk_smul`,
`Bundle.Trivialization.symm_apply_smul`). Near a point whose image under a map continuous there
lies in the base set, a linear pretrivialization, in particular a linear trivialization, carries a
fibrewise operation on sections along that map to an operation on their coordinates, provided every
linear equivalence from a fibre to the model fibre carries the first operation to the second; the
sum and the difference are examples
(`Bundle.Pretrivialization.snd_apply_mk_op_eventuallyEq_and_eq`). Over the base set, the
fibrewise linear inverse `e.symmₗ R b` of a linear trivialization is the inverse of the fibrewise
linear equivalence (`Bundle.Trivialization.coe_linearEquivAt_symm`), hence injective
(`Bundle.Trivialization.symmₗ_injective`). For two linear
trivializations whose base sets contain `b`, the fibre equivalence `E_b ≃ F` of the second is that
of the first followed by the coordinate change from the first to the second
(`Bundle.Trivialization.continuousLinearEquivAt_trans_coordChangeL`). Over the base set, the
continuous fibre equivalence forgets to the linear one
(`Bundle.Trivialization.continuousLinearEquivAt_toLinearEquiv`). Linear coordinate changes
satisfy the identity and cocycle laws over the relevant base sets
(`Bundle.Trivialization.coordChangeL_same_apply`,
`Bundle.Trivialization.coordChangeL_coordChangeL_apply`), equal the identity outside the overlap
(`Bundle.Trivialization.coordChangeL_of_notMem`), and send the coordinate of a point in
the first trivialization to its coordinate in the second
(`Bundle.Trivialization.coordChangeL_apply_snd`); in finite dimension over a complete nontrivially
normed field, the coordinate change between any two linear trivializations is continuous on the
overlap as a map into `F →L[𝕜] F` (`Bundle.Trivialization.continuousOn_coordChangeL`); the
fibrewise inverse of the second, after the
coordinate change from the first, is the fibrewise inverse of the first
(`Bundle.Trivialization.symmL_coordChangeL`). Convergence in the total space of a vector bundle
is convergence of base points and of fibre coordinates in any linear trivialization over the limit
point (`Bundle.Trivialization.tendsto_mk_nhds_mk_iff`). Over the base set, pulling continuous
linear maps on the model fibre back to a fibre through a linear trivialization is injective
(`Bundle.Trivialization.injective_comp_continuousLinearMapAt`), and a linear map between the
fibres of two vector bundles is determined by its readings in linear trivializations of both
(`Bundle.Trivialization.linearMap_ext`); endomorphisms of a fibre that commute still commute
when read in such a trivialization
(`Bundle.Trivialization.continuousLinearMapAt_symm_comm_of_commute`). Between Banach model fibres,
a continuous linear map reading a bijective linear map of fibres in such frames is invertible, and
its inverse reads the inverse of the fibre map
(`Bundle.Trivialization.isInvertible_of_bijective_conj`,
`Bundle.Trivialization.inverse_apply_of_bijective_conj`); conversely, a fibre map read by an
invertible map is bijective (`Bundle.Trivialization.bijective_of_isInvertible_conj`).

Transport through a preferred fibre equivalence also shows that a family spanning a fibre with
nontrivial model has a nonzero member (`VectorBundle.exists_ne_zero_of_span_range_eq_top`).
The family and fibre may be infinite, with no continuity or manifold assumption on the family.

Membership in both chart base sets gives membership in their product base set
(`Bundle.Trivialization.mem_prod_baseSet`), also for pulled-back charts
(`Bundle.Trivialization.mem_prod_pullback_baseSet`). For linear product charts the fibre
linear equivalence is the product of the two chart equivalences
(`Bundle.Trivialization.linearEquivAt_prod`).

We also record the product trivialization's fibrewise inverse
(`Bundle.Trivialization.prod_symm_apply'`), the preferred trivialization of a direct-sum fibre
bundle (`FiberBundle.trivializationAt_prod`), and scalar restriction of linear trivializations
and coordinate changes (`Bundle.Trivialization.isLinear_restrictScalars`,
`Bundle.Trivialization.restrictScalars_coordChangeL`). A trivialization that is linear over two
fields has the same continuous linear map at every point over either field
(`Bundle.Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt`); when the two
scalar actions are compatible, the one over `𝕜'` is the scalar restriction of the one over `𝕜`,
including its zero extension off the base set
(`Bundle.Trivialization.restrictScalars_continuousLinearMapAt`); over the base set its
continuous `𝕜`-linear inverse commutes with the scalars of `𝕜'`
(`Bundle.Trivialization.symmL_apply_smul`). Subspaces of the fibres of a
vector bundle with finite-dimensional model fibre are closed (`VectorBundle.isClosed_submodule`).

Reconstruction at equal base points agrees with the equality cast between fibres
(`Bundle.Trivialization.symmL_continuousLinearMapAt_eq_cast`), and over the base set a fibre
vector is the combination of the frame vectors `e⁻¹ bⱼ` with the coordinates of its reading in a
basis `(bⱼ)` of the model fibre (`Bundle.Trivialization.sum_repr_smul_symmL`). Likewise a linear
map between the fibres of two vector bundles is reassembled from its matrix entries in two
trivializations (`Bundle.Trivialization.sum_sum_coord_smul_symm`). In finite dimension, the reading
`e'_b ∘ L ∘ e_b⁻¹` of such a linear map `L` in two linear trivializations is a continuous linear
map of model fibres, linear in `L` (`Bundle.Trivialization.frameReading`), and changing the
trivializations conjugates it by the coordinate changes
(`Bundle.Trivialization.frameReading_apply_eq_coordChangeL`).

A vector bundle whose model fibre `F` has dimension one (`hF : finrank 𝕜 F = 1`) is a line bundle.
In a fibre `E b` a nonzero vector `v` is a basis, and `TauCeti.VectorBundle.lineCoord hF hv :
E b ≃L[𝕜] 𝕜` is the coordinate along it, so that `w = lineCoord hF hv w • v`. Along a continuous
section `s` that vanishes nowhere these coordinates form a continuous function on the total space
(`TauCeti.VectorBundle.continuous_lineCoord`). For the model fibre `𝕜` they give a linear
trivialization over the whole base (`TauCeti.VectorBundle.sectionTrivialization`), with inverse
`(b, c) ↦ c • s b`. Conversely, a linear trivialization `e` over the whole base of a bundle with
nontrivial model fibre gives the nowhere-vanishing continuous section `b ↦ e.symm b v₀` for any
nonzero `v₀` (`Bundle.Trivialization.exists_continuous_forall_ne_zero_of_baseSet_eq_univ`).
So a vector bundle with model fibre `𝕜` has a linear trivialization over the whole base exactly
when it has a continuous section that vanishes nowhere
(`TauCeti.VectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_continuous_forall_ne_zero`).
-/

public section

noncomputable section

open Bundle
open scoped Topology

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B] {F : Type*} [TopologicalSpace F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E))

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]

/-- In finite dimension over a complete nontrivially normed field, the coordinate change between
any two linear trivializations is continuous on the overlap of their base sets as a map into
`F →L[𝕜] F`. -/
theorem continuousOn_coordChangeL [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜] :
    ContinuousOn (fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F)) (e.baseSet ∩ e'.baseSet) :=
  continuousOn_clm_apply.2 fun v ↦
    ((e.continuousOn_coordChange e').comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, Set.mem_univ _⟩).congr fun _ hx ↦ e.coordChangeL_apply' e' hx v

end Bundle.Trivialization


