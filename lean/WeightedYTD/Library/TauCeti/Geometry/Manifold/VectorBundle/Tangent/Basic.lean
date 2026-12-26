/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Prod
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Submersion.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Tangent-bundle trivializations, coordinate changes on `T(TM)`, and open submanifolds

The canonical tangent-bundle trivialization at a point `x` is built from the chart at `x`, so on
the fibre over `x` itself it is the identity.  This file records that fact in both directions, and
notes that reading a tangent vector through the preferred trivializations of two charts is the
tangent coordinate change between them, which is `C^n` in the base point. Consequently the
differential of the preferred chart at `x` undoes the extension `FiberBundle.extend` of a tangent
vector at `x`, so differentiating a function along that extension near `x` is differentiating its
coordinate expression.

It then computes the coordinate changes of the tangent bundle of the tangent bundle: a tangent
vector `(u, w)` to `TM` at a point with `x`-coordinates `u`, read in the tangent-bundle chart
centred at the zero vector over `x₀`, has base component the tangent coordinate change of `u`, and
fibre component the product-rule sum of the derivative of that coordinate change in the base point
and the coordinate change applied to `w`.  This is the transformation law obeyed by a second-order
vector field on `TM`, such as a geodesic spray, when it is carried between tangent-bundle charts.
On a boundaryless manifold the change of charts of `TM` itself is `(q, u) ↦ (φ q, Dφ_q u)`, for
the change of base charts `φ`.

It then identifies the tangent spaces of an open submanifold with those of its ambient manifold
and shows that, near each point, the inverse tangent-bundle trivializations agree under that
identification.

It then identifies the tangent space of a product manifold with the product of the tangent
spaces of the factors and shows that differentials of product maps act componentwise.
`TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic` treats product tangent coordinate
changes and trivializations. For disjoint unions see
`TauCeti.Geometry.Manifold.VectorBundle.Tangent.Sum`.

## Main results

* `TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source` and
  `TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet`: the source of the extended chart
  at `x`, and the image of its target under the inverse chart, lie in the base set of the
  canonical trivialization at `x`.
* `TangentBundle.chartFrame`: the canonical tangent trivialization of the intrinsic chart source
  at its centre, which covers the whole source
  (`TangentBundle.trivializationAt_chartSource_baseSet`).
* `TangentBundle.trivializationAt_snd_eq_tangentCoordChange`: the fibre coordinate at `x` of a
  vector at `y` is the tangent coordinate change from the chart at `y` to the chart at `x`, applied
  to that vector, and `TangentBundle.coe_chartAt_snd` is the same statement for the chart of the
  tangent bundle at a vector.
* `TangentBundle.mdifferentiableAt_trivializationAt_symm_apply` and
  `TangentBundle.trivializationAt_symm_apply_self`: a vector field with constant coordinates in
  the canonical trivialization at `x` is differentiable at `x` and takes the value `u` there.
* `TauCeti.Manifold.mfderiv_atlas_eq_continuousLinearMapAt`: the derivative of an atlas chart
  is the actual continuous linear map of its tangent-core trivialization.
* `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self` and
  `TauCeti.Manifold.symmL_trivializationAt_self`: the canonical trivialization at `x` and its
  inverse act as the identity on the fibre over `x`.
* `TauCeti.Manifold.extChartAt_tangent_self_snd`: in the tangent-bundle chart at `v`, the fibre
  coordinate of `v` is `v` itself.
* `TangentBundle.extChartAt_modelSpace_apply` and `TangentBundle.extChartAt_modelSpace_symm_apply`:
  the charts of the tangent bundle of a model space `E` identify `w ∈ T_q E` with `(q, w)`.
* `TauCeti.Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd`: a point with coordinates `y` in
  the tangent-bundle chart at `v` lies over the base set of the trivialization at `v.proj`, with
  fibre coordinate `y.2` there.
* `TauCeti.Manifold.extend_eq_trivializationAt_symm`: the extension of a tangent vector `w` at `x`
  is the vector field with constant coordinates `w` in the canonical trivialization at `x`.
* `TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq`: a field of linear maps read in the tangent
  coordinates of a point with the same base points is unchanged, and
  `TauCeti.Manifold.inCoordinates_tangentSpace_self` is the same statement for a single map;
  `TauCeti.Manifold.inCoordinates_tangentSpace_congr` replaces the target base points by equal
  points.
* `TauCeti.Manifold.localFrame_trivializationAt_self`: consequently its local frame at `x` is the
  chosen basis of the model space.
* `TauCeti.Manifold.inverse_mfderiv_extChartAt`: the inverse of the differential of an extended
  chart is the inverse of the canonical tangent-bundle trivialization at its centre.
* `TauCeti.Manifold.mfderiv_extChartAt_extend`: the differential of the preferred chart at `x`
  sends the extension `FiberBundle.extend E w` of a tangent vector at `x` back to `w`.
* `TauCeti.Manifold.mvfderiv_extend_eventuallyEq`: consequently, near `x`, differentiating a
  function along that extension is differentiating its coordinate expression along `w`.
* `TauCeti.Manifold.contDiffOn_tangentCoordChange`: the tangent coordinate change between the
  charts at two points is `C^n` on the overlap of their sources, read in the chart at the first
  point.
* `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm`: the coordinate expression, in the
  preferred trivialization at `a` and through the inverse extended chart, of a `C^n` tangent
  vector field is `C^n`.
* `TauCeti.Manifold.contMDiffAt_tangentCoordChange`: that coordinate change is `C^n` at the base
  point of its first chart, as a map of manifolds into the linear endomorphisms of the model
  space.
* `TauCeti.Manifold.extChartAt_tangent_eq_fderiv` and
  `TauCeti.Manifold.extChartAt_tangent_symm_eventuallyEq`: on a boundaryless manifold, the change
  of tangent-bundle charts is `(q, u) ↦ (φ q, Dφ_q u)` for the change of base charts `φ`.
* `TauCeti.Manifold.tangentCoordChange_tangent_apply`: the coordinate-change formula on the
  tangent bundle of the tangent bundle.
* `TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange`: reading a tangent vector through the
  preferred trivializations of two charts is the tangent coordinate change between them.
* `TauCeti.Manifold.tangentCoordChange_toMatrix`: in a finite basis, this coordinate change is the
  change-of-basis matrix between the corresponding chart-local frames.
* `TauCeti.Manifold.tangentSpaceOpenEquiv`: the canonical continuous linear equivalence between
  the tangent space of an open submanifold and the ambient tangent space.
* `TauCeti.Manifold.mfderiv_subtype_val`: the differential of the inclusion is the canonical
  tangent-space equivalence, it is injective (`TauCeti.Manifold.mfderiv_subtype_val_injective`),
  and the inclusion of nested open submanifolds has the identity of the model space as its
  differential (`TauCeti.Manifold.mfderiv_inclusion_apply`, and
  `TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply` under `tangentSpaceOpenEquiv`).
* `TauCeti.Manifold.tangentMap_subtype_val`: the tangent map of the inclusion under this
  equivalence.
* `TauCeti.Manifold.mvfderiv_subtype_val_apply` and
  `TauCeti.Manifold.injective_mvfderiv_subtype_val`: for an open subset of a normed space, the
  derivative of the inclusion, read in the normed space, fixes each tangent vector.
* `TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq`: the differential of a map between open
  submanifolds is that of any ambient map it restricts; in particular one is the identity exactly
  when the other is (`TauCeti.Manifold.mfderiv_eq_id_iff_of_comp_subtype_val`).
* `TauCeti.Manifold.instT2SpaceTangentBundleModelSpace`: a model space has a Hausdorff tangent
  bundle. It is an instance in the `TauCeti` scope, for model spaces `H` whose Hausdorffness is
  not already an instance; over a Hausdorff manifold the tangent bundle is Hausdorff by the general
  instance `TauCeti.FiberBundle.t2Space_totalSpace`.
* `TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq`: near a point, the
  inverse tangent-bundle trivializations agree through this equivalence.
* `TauCeti.Manifold.restrictOpenTangentSpaceBilinear`: restriction of a field of bilinear maps on
  the tangent spaces to an open submanifold, and
  `TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear`: restriction preserves `C^n`
  regularity.
* `TauCeti.Manifold.tangentSpaceProdEquiv`: the canonical continuous linear equivalence between
  the tangent space of a product and the product of the tangent spaces, and
  `TauCeti.Manifold.mk_tangentSpaceProdEquiv_symm`: a point of the tangent bundle of a product is
  the image of the pair of its components under Mathlib's `equivTangentBundleProd`.
* `TauCeti.Manifold.mfderiv_prodMap_apply`: differentials of product maps act componentwise
  under this equivalence.
* `TauCeti.Manifold.isInvertible_mfderiv_prodMap`: the differential of a product map is invertible
  where the differentials of both factors are, and
  `TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_right` is the case `(x, y) ↦ (f x, y)`.
* `TauCeti.Manifold.contMDiff_prod_right_comm` and
  `TauCeti.Manifold.isInvertible_mfderiv_prod_right_comm`: the map `((x, y), z) ↦ ((x, z), y)`
  exchanging the last two factors of a triple product is smooth with invertible differential;
  `TauCeti.Manifold.hasMFDerivAt_prod_right_comm` and
  `TauCeti.Manifold.mfderiv_prod_right_comm_apply` compute that differential as the same exchange
  of the components of a tangent vector.
* `TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMap_id` and
  `TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_left`: the differential of `(x, t) ↦ (x, φ t)`
  on `M × 𝕜` multiplies the `𝕜`-component by `φ' t`, so it is invertible where `φ' t ≠ 0`.
* `TauCeti.Manifold.tangentEndomorphismOfModel`: a `Cⁿ` field of continuous linear maps on a
  normed space is a `Cⁿ` section of the tangent endomorphism bundle of the model manifold.
-/

public section

open Bundle Filter Manifold Module Set TopologicalSpace
open scoped Bundle Manifold Topology ContDiff

noncomputable section

namespace TangentBundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The fibre coordinate at `x` of a vector `v` at `y`, read in the canonical tangent-bundle
trivialization at `x`, is the tangent coordinate change from the chart at `y` to the chart at `x`,
evaluated at `y` and applied to `v`. -/
theorem trivializationAt_snd_eq_tangentCoordChange [IsManifold I 1 M] {x y : M}
    (v : TangentSpace I y) :
    (trivializationAt E (TangentSpace I) x ⟨y, v⟩).2 =
      tangentCoordChange I y x y v := by
  rw [TangentBundle.trivializationAt_apply, tangentCoordChange_def]
  rfl

/-- A point of the source of the extended chart at `x` lies in the base set of the canonical
tangent-bundle trivialization at `x`. -/
theorem mem_trivializationAt_baseSet_of_mem_extChartAt_source [IsManifold I 1 M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) :
    y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
  rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]

/-- The inverse of the extended chart at `x` sends its target into the base set of the canonical
tangent-bundle trivialization at `x`. -/
theorem extChartAt_symm_mem_trivializationAt_baseSet [IsManifold I 1 M] {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    (extChartAt I x).symm z ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
  mem_trivializationAt_baseSet_of_mem_extChartAt_source ((extChartAt I x).map_target hz)

end TangentBundle

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section BasePoint

variable [IsManifold I 1 M]

/-- The derivative of an atlas chart reads tangent vectors in that chart's core trivialization. -/
theorem mfderiv_atlas_eq_continuousLinearMapAt (e : atlas H M) {x : M}
    (hx : x ∈ e.val.source) :
    mfderiv I I e.val x =
      ((tangentBundleCore I M).localTriv e).continuousLinearMapAt 𝕜 x := by
  rw [(tangentBundleCore I M).localTriv_continuousLinearMapAt hx,
    (mdifferentiableAt_atlas e.property hx).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_self_eq]
  rw [tangentBundleCore_coordChange, tangentBundleCore_indexAt, achart_val]
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_assoc]
  -- At this foundational bridge, both implementation casts identify the tangent fibre with E.
  ext v
  simp only [ContinuousLinearMap.comp_apply, tangentSpaceCastModel]
  rfl

/-- Read in the canonical trivialization at `x`, a tangent vector at `x` itself is its own
coordinate vector: the trivialization is built from the chart at `x`, whose transition function
with itself has derivative the identity. -/
@[simp]
theorem continuousLinearMapAt_trivializationAt_self (x : M) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x v = v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

/-- The extension `FiberBundle.extend E w` of a tangent vector `w` at `x` is the vector field with
constant coordinates `w` in the canonical trivialization of the tangent bundle at `x`. -/
theorem extend_eq_trivializationAt_symm {x : M} (w : TangentSpace I x) :
    FiberBundle.extend E w = fun y ↦ (trivializationAt E (TangentSpace I) x).symm y w := by
  have hw : (trivializationAt E (TangentSpace I) x ⟨x, w⟩).2 = w := by
    rw [← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := 𝕜)
      (FiberBundle.mem_baseSet_trivializationAt' x)]
    exact continuousLinearMapAt_trivializationAt_self x w
  funext y
  simp only [FiberBundle.extend, hw]

/-- The differential of the extended chart at `x₀`, at a point `x` of its source, is inverted by
the inverse of the canonical tangent-bundle trivialization at `x₀`.  This is the inverse form of
`TangentBundle.symmL_trivializationAt`. -/
theorem inverse_mfderiv_extChartAt (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    (mfderiv% (extChartAt I x₀) x).inverse =
      (trivializationAt E (TangentSpace I) x₀).symmL 𝕜 x := by
  rw [ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx),
    ← TangentBundle.symmL_trivializationAt (by simpa using hx)]

end BasePoint

section TangentChart

/-! ### Coordinate changes on the tangent of the tangent bundle -/

section TangentReading

variable [IsManifold I 1 M]

/-- The matrix of a tangent coordinate change in a finite basis of the model space is the
change-of-basis matrix between the corresponding chart-local frames. -/
theorem tangentCoordChange_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : M)
    (b : Basis ι 𝕜 E) {x : M}
    (hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hβ : x ∈ (trivializationAt E (TangentSpace I) β).baseSet) :
    LinearMap.toMatrix b b (tangentCoordChange I α β x).toLinearMap =
      ((trivializationAt E (TangentSpace I) β).basisAt b hβ).toMatrix
        ((trivializationAt E (TangentSpace I) α).basisAt b hα) := by
  rw [← coordChangeL_toMatrix b hα hβ]
  congr 1
  ext v
  exact (VectorBundleCore.trivializationAt_coordChange_eq
    (Z := tangentBundleCore I M) ⟨hα, hβ⟩ v).symm

end TangentReading

end TangentChart

/-- The canonical identification between the tangent space of an open submanifold and the ambient
tangent space. Both are Mathlib's type synonym for the common model vector space.

This is deliberately a named equivalence rather than `ContinuousLinearEquiv.refl 𝕜 E`: because
`TangentSpace` is not reducible, a statement phrased with `refl` is type-correct only after
unfolding it, so `rw` and `simp` fail on such statements. Mathlib introduces
`NormedSpace.fromTangentSpace` for the analogous identification for the same reason. -/
def tangentSpaceOpenEquiv {U : Opens M} (x : U) :
    TangentSpace I x ≃L[𝕜] TangentSpace I (x : M) where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- The canonical equivalence between the tangent spaces of an open submanifold and its ambient
manifold is the identity on vectors. -/
@[simp]
theorem tangentSpaceOpenEquiv_apply {U : Opens M} (x : U) (v : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) x v = v := by
  exact (rfl)

/-- The differential of the inclusion of an open submanifold is the canonical tangent-space
identification. -/
@[simp]
theorem mfderiv_subtype_val {U : Opens M} (x : U) :
    mfderiv I I (Subtype.val : U → M) x =
      (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap := by
  ext v
  rw [ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply, mfderiv]
  simp only [contMDiff_subtypeVal.mdifferentiableAt one_ne_zero, ↓reduceIte]
  have h : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[
      nhdsWithin (extChartAt I x x) (Set.range I)] id := by
    have hmem : I.symm ⁻¹' (chartAt H x).target ∩ Set.range I ∈
        nhdsWithin (extChartAt I x x) (Set.range I) := by
      rw [← I.image_eq (chartAt H x).target]
      exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source H x)
    filter_upwards [hmem] with y hy
    rcases hy with ⟨hyT, ⟨z, rfl⟩⟩
    have hzT : z ∈ (chartAt H x).target := by
      simpa only [Set.mem_preimage, I.left_inv] using hyT
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, I.left_inv, id_eq]
    -- The chart of `U` at `x` is by definition the subtype restriction of the ambient chart, so
    -- its inverse followed by the inclusion is the ambient inverse chart on the restricted target.
    have hsymm : ((chartAt H x).symm z : M) = (chartAt H (x : M)).symm z := by
      rw [Opens.chartAt_eq]
      exact (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hzT
    rw [hsymm]
    simp only [(chartAt H (x : M)).right_inv
        ((chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hzT)]
  have hxRange : extChartAt I x x ∈ Set.range I :=
    ⟨chartAt H x x, rfl⟩
  rw [h.fderivWithin_eq_of_mem hxRange,
    fderivWithin_id
      (I.uniqueDiffOn.uniqueDiffWithinAt hxRange)]
  rfl

/-- The differential of the inclusion of an open submanifold fixes every tangent vector, the
tangent spaces of the open submanifold and of the ambient manifold being the same. -/
theorem mfderiv_subtype_val_apply {U : Opens M} (x : U) (v : TangentSpace I x) :
    mfderiv I I (Subtype.val : U → M) x v = v := by
  rw [mfderiv_subtype_val]
  exact tangentSpaceOpenEquiv_apply x v

/-- The tangent bundle of a model space is Hausdorff. -/
theorem instT2SpaceTangentBundleModelSpace :
    T2Space (TangentBundle I H) := by
  let _ : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  let _ : T2Space (ModelProd H E) := Prod.t2Space
  exact (tangentBundleModelSpaceHomeomorph I).symm.t2Space

scoped[TauCeti] attribute [instance] Manifold.instT2SpaceTangentBundleModelSpace

end TauCeti.Manifold
