/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Algebra.SmoothFunctions of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Algebraic operations on smooth maps

This file complements Mathlib's algebraic structures on spaces of smooth maps with the pointwise
evaluation of finite sums, with the iterated derivatives of a difference of `C^n` maps between
normed spaces, with the pullback of smooth functions along a smooth map, and with the transport of
pointwise identities between scalar-valued smooth functions to identities in the algebra of smooth
functions. It also bundles the coordinate functions of a basis of a finite-dimensional space as
smooth functions.

## Main definitions

* `Module.Basis.smoothCoord`: the `i`-th coordinate function of a basis, as a smooth function.

## Main results

* `ContMDiffMap.coe_sum`, `ContMDiffMap.coe_prod`, `ContMDiffMap.coe_zpow`: the coercion of a
  finite sum or product, or of an integer power, of smooth maps is computed pointwise.
* `ContMDiffMap.coe_smul'`: the coercion of a scalar-valued smooth map multiplying a vector-valued
  one is the pointwise scalar product of their coercions.
* `ContMDiffMap.restrictMonoidHom_apply` and `ContMDiffMap.restrictAddMonoidHom_apply`: pointwise
  evaluation of restriction of smooth maps between open subsets.
* `ContMDiffMap.algebraMap_apply`: the scalars of the algebra of `C^n` functions are the constant
  functions.
* `ContMDiffMap.iteratedFDeriv_sub_apply`: the iterated derivatives of order at most `n` of a
  difference of `C^n` maps are the differences of their iterated derivatives.
* `ContMDiffMap.compRightAlgHom`: precomposition with a smooth map `φ : N → M`, as an algebra
  homomorphism `C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮J, N; 𝓘(𝕜, A), A⟯`.
* `ContMDiffMap.evalAlgHom`: evaluation at a point, as an algebra homomorphism
  `C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] A`.
* `ContMDiffMap.evalUnitsHom`: evaluation at a point of the units of `C^n⟮I, M; 𝓘(𝕜, A), A⟯`,
  as a group homomorphism to `Aˣ`.
* `ContMDiffMap.eq_zero_of_forall_mem_ker_evalAlgHom_smul_top`: the points of `M` separate the
  scalar `C^n` functions.
* `ContMDiffMap.instIsReduced`, `ContMDiffMap.instHasUniqueDiv`: the `C^n` maps into a reduced
  monoid with zero are reduced, and those into an additive monoid with unique division by
  positive integers inherit this property.
* `Diffeomorph.compRightAlgEquiv`: precomposition with a diffeomorphism, as an algebra
  isomorphism.
* `TauCeti.sub_algebraMap_eq_sum_mul_sub_algebraMap`: the bundled form of a pointwise
  factorization of `g - g x` in the algebra of smooth functions.
-/

public section

open scoped ContDiff Manifold

namespace ContMDiffMap

/-- The coercion of a finite sum of smooth maps into a commutative additive Lie group is the
pointwise sum. -/
@[simp]
theorem coe_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    {G : Type*} [AddCommMonoid G] [TopologicalSpace G] [ChartedSpace H' G] [ContMDiffAdd I' n G]
    {ι : Type*} (s : Finset ι) (f : ι → C^n⟮I, N; I', G⟯) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum coeFnAddMonoidHom f s

end ContMDiffMap


