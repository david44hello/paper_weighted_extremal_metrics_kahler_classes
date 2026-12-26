/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.VectorBundle.Coordinates of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.Determinant

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Changing the coordinates of a bundle homomorphism

`ContinuousLinearMap.inCoordinates_eq_coordChangeL_comp` changes both preferred
trivializations used to read a continuous semilinear map between vector-bundle fibres.
The source and target bundles may have different bases. This formula permits regularity
proved in coordinates centred at a point to be transported to fixed trivializations.
The corresponding range-transport theorem identifies the subspaces in different
charts, as required for quotient-bundle coordinate changes.
`ContinuousLinearMap.inCoordinates_inverse` reads the inverse of a fibre map in coordinates
as the inverse of its coordinate expression, which reduces smoothness of fibrewise inverses
to smoothness of inversion of continuous linear maps.
`ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv` reads an endomorphism of a fibre
in coordinates as its conjugate by the fibre equivalence of the trivialization, an algebra
isomorphism, so that coordinate expressions of algebraic expressions in fibre endomorphisms are
the same algebraic expressions in their coordinate expressions;
`ContinuousLinearMap.hom_trivializationAt_apply_snd_eq_conjContinuousAlgEquiv` says the same of
the preferred trivialization of Mathlib's Hom bundle `End(V)`.
Since conjugation preserves invertibility, invertibility of `1 + A` is an open condition on the
total space of `End(V)` (`ContinuousLinearMap.isOpen_setOf_isUnit_one_add_snd`).
`ContinuousLinearMap.isInvertible_inCoordinates_iff` reads invertibility of a fibre map
off its coordinate expression, and `ContinuousLinearMap.hasLeftInverse_inCoordinates_iff` reads
split injectivity (a continuous linear left inverse) the same way.
`ContinuousLinearMap.inCoordinates_comp` reads a composite
of fibre maps as the composite of their coordinate expressions, and
`ContinuousLinearMap.inCoordinates_id` and `ContinuousLinearMap.inCoordinates_smul` read the
identity map and scalar multiples in a compatible target vector-bundle structure, and
`ContinuousLinearMap.inCoordinates_finset_sum` and `ContinuousLinearMap.inCoordinates_finsum` read
finite and finitely supported sums of fibre maps.
`ContinuousLinearMap.continuousAt_inCoordinates_of_trivializationAt_apply` shows that fibre maps
over a continuous base map which are the identity of the model fibre in the preferred
trivializations are continuous in coordinates.
`ContinuousLinearMap.mem_ker_inCoordinates_iff`, `ContinuousLinearMap.mem_range_inCoordinates_iff`
and `ContinuousLinearMap.finrank_range_inCoordinates` read the kernel, the range and the rank of
a fibre map off its coordinate expression, and `ContinuousLinearMap.range_inCoordinates`
identifies the coordinate range with the trivialized range.
Among these `ContinuousLinearMap` statements, those about inverses, invertibility, left inverses,
the identity and endomorphisms concern continuous linear maps; the rest hold for continuous
semilinear fibre maps.

Every core trivialization lies in the trivialization atlas
(`VectorBundleCore.memTrivializationAtlas_localTriv`).
`VectorBundleCore.localTriv_coordChangeL` and
`VectorBundleCore.trivializationAt_coordChangeL` identify transitions between actual
trivializations with their core coordinate-change maps,
`VectorBundleCore.coordChange_self_eq_id` states the self-transition as an operator identity,
`VectorBundleCore.coordChange_comp_coordChange_eq_id` states that the transitions between two
charts are mutually inverse, and
`VectorBundleCore.isInvertible_coordChange` and `VectorBundleCore.coordChange_bijective` record
invertibility and bijectivity of core transition operators on chart overlaps.
`VectorBundleCore.det_coordChangeL_localTriv_eq_det_coordChange` gives such a transition the
determinant of the core transition, and for a core with model fibre the scalar field,
`VectorBundleCore.det_coordChangeL_localTriv` computes it as the scalar transition function.
The fibre instances `VectorBundleCore.isTopologicalAddGroupFiber` and
`VectorBundleCore.continuousSMulFiber` make Mathlib's Hom bundle between two cores available.
`VectorBundleCore.inChartCoordinates` expresses a fibre map between two cores in an arbitrary
pair of source and target charts, not only the preferred charts of base points, and
`VectorBundleCore.inChartCoordinates_comp` composes these expressions through any intermediate
chart containing the base point.
On the common domain of the two charts, `VectorBundleCore.inChartCoordinates_eq_localTriv_comp`
reads the chart expression through the local trivializations of the two cores.

The construction follows Mathlib's `ContinuousLinearMap.inCoordinates` and
`Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change`.
-/

public section

open Bundle

namespace VectorBundleCore

variable {𝕜 B F κ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A transition between core trivializations is the core coordinate-change map. -/
@[simp] theorem localTriv_coordChangeL (Z : VectorBundleCore 𝕜 B F κ) {i j : κ} {x : B}
    (hx : x ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :
    ((Z.localTriv i).coordChangeL 𝕜 (Z.localTriv j) x : F →L[𝕜] F) = Z.coordChange i j x :=
  ContinuousLinearMap.ext (Z.localTriv_coordChange_eq i j hx)

/-- Preferred core trivializations use their selected core coordinate-change maps. -/
@[simp] theorem trivializationAt_coordChangeL (Z : VectorBundleCore 𝕜 B F κ)
    {α β x : B} (hx : x ∈ (trivializationAt F Z.Fiber α).baseSet ∩
      (trivializationAt F Z.Fiber β).baseSet) :
    ((trivializationAt F Z.Fiber α).coordChangeL 𝕜
      (trivializationAt F Z.Fiber β) x : F →L[𝕜] F) =
        Z.coordChange (Z.indexAt α) (Z.indexAt β) x :=
  ContinuousLinearMap.ext (Z.trivializationAt_coordChange_eq hx)

end VectorBundleCore

namespace ContinuousLinearMap

section Semilinear

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {σ : 𝕜 →+* 𝕜'}
  {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜' F']
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : B' → Type*} [∀ x, AddCommMonoid (W x)] [∀ x, Module 𝕜' (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜' F' W]

section Comp

variable {𝕜'' : Type*} [NontriviallyNormedField 𝕜''] {τ : 𝕜' →+* 𝕜''} {ρ : 𝕜 →+* 𝕜''}
  [RingHomCompTriple σ τ ρ]
  {B'' : Type*} [TopologicalSpace B''] {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜'' F'']
  {U : B'' → Type*} [∀ x, AddCommMonoid (U x)] [∀ x, Module 𝕜'' (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F'' U)]
  [FiberBundle F'' U] [VectorBundle 𝕜'' F'' U]

/-- The coordinate expression of a composite is the composite of the coordinate expressions,
provided the trivialization of the middle bundle contains the middle fibre base point. -/
theorem inCoordinates_comp {x₀ x : B} {y₀ y : B'} {z₀ z : B''}
    (ψ : W y →SL[τ] U z) (ϕ : V x →SL[σ] W y) (hy : y ∈ (trivializationAt F' W y₀).baseSet) :
    inCoordinates F V F'' U x₀ x z₀ z (ψ.comp ϕ) =
      (inCoordinates F' W F'' U y₀ y z₀ z ψ).comp (inCoordinates F V F' W x₀ x y₀ y ϕ) := by
  ext v
  simp only [inCoordinates, comp_apply, Trivialization.symmL_continuousLinearMapAt _ hy]

end Comp

end Semilinear

end ContinuousLinearMap
