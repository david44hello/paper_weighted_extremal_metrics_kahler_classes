/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.Space of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Restricting the scalars of maps between tangent spaces

Let `E` and `E'` be normed spaces over two fields `𝕜` and `𝕜'`, compatibly: for instance `𝕜'` is an
algebra over `𝕜` and the actions form scalar towers. For a boundaryless model `I` over `𝕜'`, the
tangent spaces `TangentSpace I x` and `TangentSpace (I.restrictScalars 𝕜) x` are both
definitionally the model space `E`, so their vectors can be compared directly, but their module
instances are over different fields: the second is only a `𝕜`-module. This file compares maps and
vectors in the two tangent spaces, fibre by fibre; the derivatives of maps between manifolds are
compared in `TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars`.

`ContinuousLinearMap.restrictScalarsTangent` turns a `𝕜'`-linear map between tangent spaces for
boundaryless models `I` and `I'` into the same map, `𝕜`-linear between the tangent spaces for their
scalar restrictions. Like `ContinuousLinearMap.restrictScalars`, it and its laws assume
`LinearMap.CompatibleSMul`, which scalar towers provide. The two scalar laws also assume a scalar
tower `IsScalarTower 𝕜 𝕜' E'` on the target model space, and either an algebra `Algebra 𝕜 𝕜'` (for
scalars `algebraMap 𝕜 𝕜' c`) or an action of `𝕜` on the `𝕜'`-linear maps factoring through `𝕜'`
(for scalars `c : 𝕜`).

For the self models, a separate fibrewise linear equivalence identifies the tangent space over the
larger field, with scalars restricted through `RestrictScalars`, with the native tangent space over
the smaller field. It needs only an algebra `Algebra R A` (not a normed algebra) and a scalar tower
`IsScalarTower R A E` on the model space. It intertwines every map between self-model tangent
spaces with the map's scalar restriction.

## Main definitions

* `ContinuousLinearMap.restrictScalarsTangent`: the scalar restriction of a map between tangent
  spaces, as a map between the tangent spaces for the scalar restrictions of the models.
* `TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv`: the comparison of
  `RestrictScalars R A (TangentSpace 𝓘(A, E) x)` with the native smaller-field self-model tangent
  fibre `TangentSpace 𝓘(R, E) x`.

## Main results

* `ContinuousLinearMap.coe_restrictScalarsTangent`: as a function, the scalar restriction of a map
  between tangent spaces is the map.
* `ContinuousLinearMap.restrictScalarsTangent_inj`: restricting the scalars of maps between tangent
  spaces is injective; `ContinuousLinearMap.restrictScalarsTangent_eq_zero_iff` and
  `ContinuousLinearMap.restrictScalarsTangent_eq_id_iff` cancel it in equations with the zero map
  and the identity.
* `ContinuousLinearMap.tangentSpaceCastModel_comp_restrictScalarsTangent_comp`: read in the model
  spaces, it is `ContinuousLinearMap.restrictScalars`.
* `ContinuousLinearMap.restrictScalarsTangent_comp`, `_id`, `_zero`, `_add`, `_neg`, `_sub`: it
  preserves composition, identities, zero, addition, negation and subtraction.
* `ContinuousLinearMap.restrictScalarsTangent_algebraMap_smul`: given an algebra `Algebra 𝕜 𝕜'`
  and a scalar tower `IsScalarTower 𝕜 𝕜' E'` on the target model space, it sends multiplication
  by `algebraMap 𝕜 𝕜' c` to multiplication by `c : 𝕜`.
* `ContinuousLinearMap.restrictScalarsTangent_smul`: given an action `SMul 𝕜 𝕜'`, an action of `𝕜`
  on the `𝕜'`-linear maps factoring through `𝕜'` (`IsScalarTower 𝕜 𝕜'` on the maps) and a scalar
  tower `IsScalarTower 𝕜 𝕜' E'` on the target model space, it preserves multiplication by `c : 𝕜`.
* `ContinuousLinearMap.restrictScalarsTangent_modelWithCornersSelf`: for the self models it is
  `ContinuousLinearMap.restrictScalars`.
* `ContinuousLinearMap.restrictScalarsTangent_tangentSpaceRestrictScalarsSelfLinearEquiv`: the
  self-model fibre equivalence intertwines a map between self-model tangent spaces with its scalar
  restriction.
-/

public section

open scoped Manifold

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedSpace 𝕜' E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜' E H} {I' : ModelWithCorners 𝕜' E' H'} [I.Boundaryless] [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] {x : M}

variable (𝕜)

/- As for `ContinuousLinearMap.restrictScalars`, the scalar restriction of tangent maps only needs
`𝕜`-scalars to commute with `𝕜'`-linear maps; scalar towers provide this. -/
variable [LinearMap.CompatibleSMul E E' 𝕜 𝕜']

/-- The scalar restriction to `𝕜` of a `𝕜'`-linear map between tangent spaces for boundaryless
models over `𝕜'`, as a `𝕜`-linear map between the tangent spaces for their scalar restrictions.
The tangent spaces for a model and for its scalar restriction are both the model space, and
`f'.restrictScalarsTangent 𝕜` is `f'` with scalars restricted to `𝕜`
(`ContinuousLinearMap.restrictScalarsTangent_apply`). -/
noncomputable def ContinuousLinearMap.restrictScalarsTangent {y : N}
    (f' : TangentSpace I x →L[𝕜'] TangentSpace I' y) :
    TangentSpace (I.restrictScalars 𝕜) x →L[𝕜] TangentSpace (I'.restrictScalars 𝕜) y :=
  (ContinuousLinearEquiv.arrowCongrEquiv (tangentSpaceCastModel (I.restrictScalars 𝕜) x)
      (tangentSpaceCastModel (I'.restrictScalars 𝕜) y)).symm
    ((ContinuousLinearEquiv.arrowCongrEquiv (tangentSpaceCastModel I x)
      (tangentSpaceCastModel I' y) f').restrictScalars 𝕜)

variable {𝕜} in
/-- As a function, the scalar restriction of a map between tangent spaces is the map: both tangent
spaces are the model space. -/
@[simp]
theorem ContinuousLinearMap.coe_restrictScalarsTangent {y : N}
    (f' : TangentSpace I x →L[𝕜'] TangentSpace I' y) :
    ⇑(f'.restrictScalarsTangent 𝕜) = ⇑f' :=
  (rfl)

variable {𝕜} in
/-- The scalar restriction of a map between tangent spaces acts as the map: both tangent spaces
are the model space. -/
theorem ContinuousLinearMap.restrictScalarsTangent_apply {y : N}
    (f' : TangentSpace I x →L[𝕜'] TangentSpace I' y) (v : TangentSpace (I.restrictScalars 𝕜) x) :
    f'.restrictScalarsTangent 𝕜 v = f' v :=
  congrFun (coe_restrictScalarsTangent f') v

/-- Read in the model spaces through `tangentSpaceCastModel`, the scalar restriction of a map
between tangent spaces is the ordinary scalar restriction `ContinuousLinearMap.restrictScalars` of
the map read in the model spaces. -/
theorem ContinuousLinearMap.tangentSpaceCastModel_comp_restrictScalarsTangent_comp {y : N}
    (f' : TangentSpace I x →L[𝕜'] TangentSpace I' y) :
    (tangentSpaceCastModel (I'.restrictScalars 𝕜) y : _ →L[𝕜] E') ∘L f'.restrictScalarsTangent 𝕜 ∘L
        ((tangentSpaceCastModel (I.restrictScalars 𝕜) x).symm : E →L[𝕜] _) =
      ((tangentSpaceCastModel I' y : _ →L[𝕜'] E') ∘L f' ∘L
        ((tangentSpaceCastModel I x).symm : E →L[𝕜'] _)).restrictScalars 𝕜 :=
  (ContinuousLinearEquiv.arrowCongrEquiv _ _).apply_symm_apply _

/- The composition, identity, zero, addition, negation and subtraction laws below rewrite both
sides to the underlying functions with `coe_restrictScalarsTangent`. Both are then the same
function, read on the tangent spaces of a model and of its scalar restriction, which are both the
model space, so `rfl` closes the goal. The two scalar laws simplify both sides pointwise and finish
with the scalar tower on the target model space. -/

/-- For the self models `𝓘(𝕜', E)` and `𝓘(𝕜', E')`, whose tangent spaces are `E` and `E'`, the
scalar restriction of a map between tangent spaces is its ordinary scalar restriction
`ContinuousLinearMap.restrictScalars`. This is not a simp lemma: `simp` would leave the
`restrictScalarsTangent` API, whose composition, identity and cancellation laws have no counterparts
for `ContinuousLinearMap.restrictScalars`. -/
theorem ContinuousLinearMap.restrictScalarsTangent_modelWithCornersSelf {M₀ : Type*}
    [TopologicalSpace M₀] [ChartedSpace E M₀] {N₀ : Type*} [TopologicalSpace N₀]
    [ChartedSpace E' N₀] {x₀ : M₀} {y₀ : N₀} (f' : E →L[𝕜'] E') :
    ContinuousLinearMap.restrictScalarsTangent (I := 𝓘(𝕜', E)) (I' := 𝓘(𝕜', E')) (x := x₀)
      (y := y₀) 𝕜 f' = f'.restrictScalars 𝕜 :=
  ContinuousLinearMap.ext fun v ↦
    (restrictScalarsTangent_apply (I := 𝓘(𝕜', E)) (I' := 𝓘(𝕜', E')) (x := x₀) (y := y₀) f' v).trans
      (congrFun (coe_restrictScalars' (R := 𝕜) f') v).symm

