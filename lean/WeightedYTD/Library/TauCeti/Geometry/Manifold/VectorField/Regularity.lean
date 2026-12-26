/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorField.Regularity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Prod
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Regularity of tangent-bundle-valued maps and directional derivatives

This file records reusable regularity facts for maps into a tangent bundle and for applying the
manifold differential of a function to tangent vectors whose base point varies.

## Main results

* `contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const`: a constant model vector gives a
  smooth section of the tangent bundle of a model space.
* `contMDiff_tangentBundle_mk_zero`: smoothness of the zero tangent vector over a varying point.
* `contMDiff_tangentBundle_mk_constBase`: smoothness of a varying model vector over a fixed point.
* `contMDiff_tangentBundle_mk_modelSpace`: smoothness of a varying model vector over a varying
  point of the model space.
* `ContMDiff.contDiff_tangentBundle_mk_constBase`: a `C^n` function on the tangent bundle is `C^n`
  along each tangent fibre.
* `TauCeti.mdifferentiableAt_mvfderiv_apply`: a directional derivative of a `C²` function
  along a differentiable vector field is differentiable at the point.
* `ContMDiffAt.contMDiffAt_mvfderiv_apply`: applying the differential of a function that is
  `C^n` at a point is `C^m` at every tangent vector over that point, when `m + 1 ≤ n`.
* `ContMDiff.contMDiff_mvfderiv_apply`: applying the differential of a `C^n` function on the
  tangent bundle is `C^m` when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_mvfderiv_apply`: the derivative of a `C^n` function along a `C^m`
  vector field is `C^m` on an open set, when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_mvfderiv_snd_apply`: the partial derivative in the second variable of
  a `C^n` function on a product, along a `C^m` family of tangent vectors, is jointly `C^m` on an
  open set, when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_snd_apply`: the lifted partial differential
  `q ↦ (f q, d(f (q.1, ·))_{q.2} (A q))` of a `C^n` map from a product into a manifold, along a
  `C^m` family of tangent vectors, is `C^m` into the tangent bundle on an open set, when
  `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply`: the lifted directional derivative
  `z ↦ (f z, df_z ξ)` of a `C^n` map from an open subset of a normed space into a manifold is
  `C^m` into the tangent bundle, when `m + 1 ≤ n`.
* `VectorField.mpullbackWithin_extChartAt_symm_apply`: inverse-chart pullbacks are the
  tangent-bundle coordinate expressions of vector fields.
* `VectorField.continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm`: the
  same statement with the trivialization read as a continuous linear map on the fibre.
* `VectorField.eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem`: near any point of the
  chart domain, a vector field is the chart pullback of its inverse-chart pullback.
* `VectorField.mpullbackWithin_extChartAt_symm_self`: at the chart centre, the inverse-chart
  pullback is the value of the field.
* `VectorField.mpullbackWithin_extChartAt_symm_trivializationAt_symm_eventuallyEq`: a vector
  field with constant coordinates in the tangent-bundle trivialization at `x` pulls back to a
  constant field near the chart centre.
* `VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv`: where the model range is a
  neighbourhood, the inverse-chart pullback is the image of the field under the differential of
  the chart.
* `ContMDiffOn.contDiffOn_mpullback_extChartAt_symm`: the inverse-chart pullback of a `C^m` vector
  field is `C^m` on the interior of the chart target, when `m + 1 ≤ n`.
* `ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm`: on a boundaryless model, the
  inverse-chart pullbacks of a jointly `C^m` time-dependent vector field are jointly `C^m`, when
  `m + 1 ≤ n`.
* `VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm`: near the
  chart centre, these pullbacks are the coordinates in the tangent-bundle trivialization.
* `TauCeti.snd_writtenInExtChartAt_eventuallyEq_mpullback_extChartAt_symm`: on a boundaryless
  model, the fibre coordinate of a vector field read in the tangent-bundle chart is its
  inverse-chart pullback.
* `MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm`:
  differentiability of these coordinate expressions without a completeness assumption.
* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm`: the same within
  `range I` for a vector field differentiable at the point.
* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem`: the same at
  the chart image of any point of the chart domain, on a `C²` manifold.
* `MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm`: on a boundaryless model,
  these coordinate expressions are differentiable at the chart image of the point.
* `TauCeti.mdifferentiableAt_section_iff_differentiableAt_mpullbackWithin_extChartAt_symm`: on a
  boundaryless model, this differentiability characterizes differentiability of the section.
* `ContMDiffWithinAt.contDiffWithinAt_mpullbackWithin_extChartAt_symm`: `C^n` regularity of
  these coordinate expressions, over any model with corners.
* `HasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin`: a curve moving with the velocity of a
  vector field, read in an extended chart containing its value, moves with the coordinate velocity
  of the field.
* `TauCeti.eventually_hasDerivAt_extChartAt_family`: read in the chart at `y`, the points near `y`
  of a family of maps which is the identity at time `t` move with the coordinate velocity of the
  field.
* `TauCeti.fderivWithin_chart_apply_mpullbackWithin`: the chain rule identifies coordinate
  directional derivatives with manifold directional derivatives.
* `TauCeti.eventuallyEq_fderivWithin_chart_apply_mpullbackWithin`: this identification holds near
  the chart centre within the model range.
* `TauCeti.fderivWithin_fderivWithin_chart_apply_mpullbackWithin`: the chart derivative of a
  coordinate directional derivative, applied to a pulled-back field, is the manifold
  directional derivative of the directional derivative.
* `TauCeti.mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt` and its `At` and `On`
  forms: a vector field on a normed space is differentiable in the manifold sense exactly when it
  is differentiable as a map of the space.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n m : ℕ∞ω}

section TangentBundleInputs

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The zero tangent vector over a smoothly varying manifold point varies smoothly. -/
theorem contMDiff_tangentBundle_mk_zero {f : N → M} (hf : ContMDiff J I n f) :
    ContMDiff J I.tangent n
      (fun p => TotalSpace.mk' E (f p) 0 : N → TangentBundle I M) :=
  (contMDiff_zeroSection 𝕜 (TangentSpace I : M → Type _)).comp hf

end TangentBundleInputs

/-- If `f` is `C^n` at a point, its differential evaluated on tangent vectors is `C^m` at
every vector over that point, provided `m + 1 ≤ n`. -/
theorem ContMDiffAt.contMDiffAt_mvfderiv_apply {f : M → F} {p : TangentBundle I M}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f p.proj) (hmn : m + 1 ≤ n) :
    ContMDiffAt I.tangent 𝓘(𝕜, F) m
      (fun q : TangentBundle I M ↦ mvfderiv I f q.proj q.snd) p := by
  have h := (contMDiff_snd_tangentBundle_modelSpace F 𝓘(𝕜, F) (n := m)).contMDiffAt.comp p
    (hf.contMDiffAt_tangentMap hmn)
  -- `NormedSpace.fromTangentSpace` is definitionally the identity on `F`, identifying
  -- `TangentSpace 𝓘(𝕜, F) (f q.1)` with `F` in the equality below.
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f q.proj q.snd).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans tangentMap_snd.symm)

/-- The map that applies the differential of a `C^n` function to tangent vectors is `C^m` on the
tangent bundle when `m + 1 ≤ n`. -/
theorem ContMDiff.contMDiff_mvfderiv_apply {f : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) n f)
    (hmn : m + 1 ≤ n) :
    ContMDiff I.tangent 𝓘(𝕜, F) m
      (fun p : TangentBundle I M => mvfderiv I f p.proj p.snd) :=
  fun p ↦ (hf p.proj).contMDiffAt_mvfderiv_apply hmn

/-- The derivative of a `C^n` function along a `C^m` vector field is `C^m` on an open set, when
`m + 1 ≤ n`. This is the set-local form of `ContMDiff.contMDiff_mvfderiv_apply`: only the germ of
`f` on the open set `s` enters, so it applies to functions built from sections that are smooth on
a chart domain only. It is the open-set case of `ContMDiffOn.mvfderivWithin`. -/
theorem ContMDiffOn.contMDiffOn_mvfderiv_apply {f : M → F} {s : Set M}
    {A : Π y : M, TangentSpace I y}
    (hf : ContMDiffOn I 𝓘(𝕜, F) n f s) (hs : IsOpen s)
    (hA : ContMDiffOn I I.tangent m (fun y ↦ (TotalSpace.mk' E y (A y) : TangentBundle I M)) s)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn I 𝓘(𝕜, F) m (fun y ↦ mvfderiv I f y (A y)) s :=
  (hf.mvfderivWithin hA hmn hs.uniqueMDiffOn).congr fun y hy ↦ by
    simp [mvfderivWithin, mvfderiv, mfderivWithin_of_isOpen hs hy]

section Partial

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- The partial derivative in the second variable of a `C^n` function on a product, applied to a
`C^m` family of tangent vectors, is jointly `C^m` on an open set, when `m + 1 ≤ n`. For a
parameter manifold `N`, this is the joint regularity of the derivative along `M` of a family of
functions on `M`, as the parameter varies. -/
theorem ContMDiffOn.contMDiffOn_mvfderiv_snd_apply {f : N × M → F} {W : Set (N × M)}
    {A : Π q : N × M, TangentSpace I q.2}
    (hf : ContMDiffOn (J.prod I) 𝓘(𝕜, F) n f W) (hW : IsOpen W)
    (hA : ContMDiffOn (J.prod I) I.tangent m
      (fun q ↦ (TotalSpace.mk' E q.2 (A q) : TangentBundle I M)) W)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn (J.prod I) 𝓘(𝕜, F) m (fun q ↦ mvfderiv I (fun y ↦ f (q.1, y)) q.2 (A q)) W := by
  -- The tangent vector `(0, A q)` to the product, which has no component along `N`.
  have hlift : ContMDiffOn (J.prod I) (J.prod I).tangent m
      (fun q ↦ (equivTangentBundleProd J N I M).symm (⟨q.1, 0⟩, ⟨q.2, A q⟩)) W :=
    contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
      ((contMDiff_tangentBundle_mk_zero contMDiff_fst).contMDiffOn.prodMk hA)
  refine (hf.contMDiffOn_mvfderiv_apply hW hlift hmn).congr fun q hq ↦ ?_
  have hfq : MDifferentiableAt (J.prod I) 𝓘(𝕜, F) f q :=
    ((hf q hq).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt
      (ne_of_gt (lt_of_lt_of_le (by simp) hmn))
  -- Currying fixes `q.1`; the second-factor inclusion sends `A q` to `(0, A q)`.
  exact congrArg (· (A q)) (TauCeti.mvfderiv_curry_right q.1 q.2 hfq)

end Partial

namespace VectorField

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

/-- The pullback of a vector field along an inverse extended chart is its tangent-bundle
coordinate expression on the chart source. -/
theorem mpullbackWithin_extChartAt_symm_apply (V : (x : M) → TangentSpace I x) {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
      (extChartAt I x y) =
        (trivializationAt E (TangentSpace I) x (V y)).2 := by
  rw [VectorField.mpullbackWithin_apply, (extChartAt I x).left_inv hy]
  apply (isInvertible_mfderivWithin_extChartAt_symm
    ((extChartAt I x).map_source hy)).inverse_apply_eq.mpr
  have hy' : y ∈ (chartAt H x).source := by simpa only [extChartAt_source] using hy
  rw [← TangentBundle.symmL_trivializationAt hy']
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜)
    (trivializationAt E (TangentSpace I) x)
    (by simpa using hy')]
  exact (Trivialization.symmL_continuousLinearMapAt (R := 𝕜)
    (trivializationAt E (TangentSpace I) x) (by simpa using hy') _).symm

open scoped Topology in
omit [IsManifold I 1 M] in
/-- At the centre of the preferred chart, the inverse-chart pullback of a vector field is the
value of the field. Only the chart at `x` enters, so no compatibility of the atlas is needed. -/
theorem mpullbackWithin_extChartAt_symm_self (V : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
      (extChartAt I x x) = V x := by
  -- Read in the chart at `x`, the inverse chart is the identity near the chart point.
  have h : HasMFDerivWithinAt 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (extChartAt I x x)
      (ContinuousLinearMap.id 𝕜 E) := by
    refine ⟨(continuousAt_extChartAt_symm'' (mem_extChartAt_target x)).continuousWithinAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt_to_inv, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, preimage_id, modelWithCornersSelf_coe,
      range_id, inter_univ]
    have hev : (extChartAt I x ∘ (extChartAt I x).symm ∘ id) =ᶠ[𝓝[range I] (extChartAt I x x)]
        id := by
      filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (mem_extChartAt_target x)] with u hu
      exact (extChartAt I x).right_inv hu
    exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev
      ((extChartAt I x).right_inv (mem_extChartAt_target x))
  have hu : UniqueMDiffWithinAt 𝓘(𝕜, E) (range I) (extChartAt I x x) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
  rw [VectorField.mpullbackWithin_apply, extChartAt_to_inv, h.mfderivWithin hu]
  exact congrArg (fun L : E →L[𝕜] E ↦ L (V x)) ContinuousLinearMap.inverse_id

end VectorField

open Filter
open scoped Topology

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

/-- **Joint regularity of the chart expression of a time-dependent vector field.** On a `C^n`
manifold with a boundaryless model, let `X` be a time-dependent vector field which is jointly `C^m`
at `(t, y)`, with `m + 1 ≤ n`, and let `q` be the chart image of `y` in an extended chart. Then the
chart expressions `(u, z) ↦ X^e_u(z)` of the fields `X u`, their pullbacks along the inverse chart,
form a jointly `C^m` map at `(t, q)`. -/
theorem ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm [I.Boundaryless]
    [IsManifold I n M] {X : 𝕜 → (x : M) → TangentSpace I x} {t : 𝕜} {q : E}
    (hX : ContMDiffAt (𝓘(𝕜, 𝕜).prod I) I.tangent m
      (fun p : 𝕜 × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (t, (extChartAt I x).symm q))
    (hmn : m + 1 ≤ n) (hq : q ∈ (extChartAt I x).target) :
    ContDiffAt 𝕜 m (fun p : 𝕜 × E ↦
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X p.1) (range I) p.2)
      (t, q) := by
  have : IsManifold I (m + 1) M := IsManifold.of_le hmn
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  have htarget : (extChartAt I x).target ∈ 𝓝 q := (isOpen_extChartAt_target x).mem_nhds hq
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I m (extChartAt I x).symm q :=
    ((contMDiffOn_extChartAt_symm (n := n) x).contMDiffAt htarget).of_le (le_self_add.trans hmn)
  -- The values of `X` along the inverse chart, as a jointly `C^m` map into the tangent bundle.
  have hF : ContMDiffAt (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, E)) I.tangent m
      (fun p : 𝕜 × E ↦ (⟨(extChartAt I x).symm p.2, X p.1 ((extChartAt I x).symm p.2)⟩ :
        TangentBundle I M)) (t, q) :=
    hX.comp (t, q) (contMDiffAt_fst.prodMk (hsymm.comp (t, q) contMDiffAt_snd))
  have hmem : (⟨(extChartAt I x).symm q, X t ((extChartAt I x).symm q)⟩ : TangentBundle I M) ∈
      (trivializationAt E (TangentSpace I) x).source := by
    have h := (extChartAt I x).map_target hq
    rw [extChartAt_source] at h
    simpa using h
  -- Its fibre coordinates in the trivialization at `x` are `C^m`, and they are the chart field.
  have hcoord := (((trivializationAt E (TangentSpace I) x).contMDiffAt_iff
    (f := fun p : 𝕜 × E ↦ (⟨(extChartAt I x).symm p.2, X p.1 ((extChartAt I x).symm p.2)⟩ :
      TangentBundle I M)) hmem).1 hF).2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcoord
  refine hcoord.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds htarget] with p hp
  have h := VectorField.mpullbackWithin_extChartAt_symm_apply (X p.1)
    ((extChartAt I x).map_target hp)
  rw [(extChartAt I x).right_inv hp] at h
  exact h

/-- Near the chart image of `x`, within the model range, the inverse-chart pullback of a vector
field is its coordinate expression in the tangent-bundle trivialization at `x`. -/
theorem VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm
    (V : (x : M) → TangentSpace I x) (x : M) :
    (fun z ↦ (trivializationAt E (TangentSpace I) x
      (V ((extChartAt I x).symm z))).2) =ᶠ[𝓝[range I] (extChartAt I x x)]
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  have hh := VectorField.mpullbackWithin_extChartAt_symm_apply V ((extChartAt I x).map_target hz)
  rw [(extChartAt I x).right_inv hz] at hh
  exact hh.symm

/-- Differentiability of a vector field as a tangent-bundle section implies differentiability
of its inverse-chart pullback within the corresponding chart set. No completeness of the model
space is needed: the pullback agrees with the vector bundle's preferred fibre coordinates. -/
theorem MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    (hV : MDifferentiableWithinAt I I.tangent
      (fun y ↦ (V y : TangentBundle I M)) s x) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
  have hc := (mdifferentiableWithinAt_section_iff I V).mp hV
  have hd := hc.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.comp_def, id_eq] at hd
  have heq := VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm V x
  exact hd.congr_of_eventuallyEq
    (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.symm.self_of_nhdsWithin (mem_range_self (chartAt H x x)))

/-- A vector field which is differentiable at `x` as a tangent-bundle section has an
inverse-chart pullback differentiable within `range I` at the chart image of `x`. -/
theorem MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    (hV.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_extChartAt_symm

/-- On a boundaryless model, a vector field which is differentiable at `x` as a tangent-bundle
section has an inverse-chart pullback differentiable at the chart image of `x`. -/
theorem MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm [I.Boundaryless]
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    DifferentiableAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (extChartAt I x x) :=
  hV.differentiableWithinAt_mpullbackWithin_extChartAt_symm.differentiableAt
    (by rw [I.range_eq_univ]; exact univ_mem)

/-- A vector field which is `C^n` as a tangent-bundle section within a set has a `C^n`
inverse-chart pullback within the corresponding chart set. Unlike
`ContMDiffOn.contDiffOn_mpullback_extChartAt_symm`, which concerns the unrestricted pullback on the
interior of the chart target, this holds at the chart centre even when `x` is a boundary point,
and it needs no extra regularity of the manifold: the pullback within `range I` agrees with the
vector bundle's preferred fibre coordinates. -/
theorem ContMDiffWithinAt.contDiffWithinAt_mpullbackWithin_extChartAt_symm
    (hV : ContMDiffWithinAt I I.tangent n (fun y ↦ (V y : TangentBundle I M)) s x) :
    ContDiffWithinAt 𝕜 n
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
  have hc := contMDiffWithinAt_section_iff.mp hV
  rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
    Function.comp_def] at hc
  have heq := VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm V x
  exact hc.congr_of_eventuallyEq
    (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (by
      rw [extChartAt_to_inv]
      exact VectorField.mpullbackWithin_extChartAt_symm_apply V (mem_extChartAt_source x))

namespace TauCeti

section ChartDirectionalDerivatives

open VectorField

/-- In inverse-chart coordinates, applying the differential to the pullback of a vector field
agrees with the manifold directional derivative. -/
theorem fderivWithin_chart_apply_mpullbackWithin
    {p : M → F} {U : ∀ y : M, TangentSpace I y} {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    (fderivWithin 𝕜 (p ∘ (extChartAt I x).symm) (Set.range I) z)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z) =
      mvfderiv I p ((extChartAt I x).symm z) (U ((extChartAt I x).symm z)) := by
  by_cases hpz : MDiffAt p ((extChartAt I x).symm z)
  swap
  · -- off differentiability both sides vanish, by the junk-value conventions
    have hsrc : (extChartAt I x).symm z ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hz
    have hnd : ¬ DifferentiableWithinAt 𝕜 (p ∘ (extChartAt I x).symm) (Set.range I) z := by
      rwa [mdifferentiableAt_iff_source_of_mem_source (x := x)
        (by simpa only [extChartAt_source] using hsrc), (extChartAt I x).right_inv hz,
        mdifferentiableWithinAt_iff_differentiableWithinAt] at hpz
    have h0 : mfderiv% p ((extChartAt I x).symm z) = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hpz
    rw [fderivWithin_zero_of_not_differentiableWithinAt hnd, mvfderiv, h0,
      ContinuousLinearMap.comp_zero]
    exact zero_apply _
  -- `TangentSpace I _` is definitionally the model space `E`; no public rewrite lemma exposes the
  -- coordinate composition in the form needed by the chain rule.
  suffices h : (mfderiv[Set.range I] (p ∘ (extChartAt I x).symm) z)
      ((mfderiv[Set.range I] (extChartAt I x).symm z).inverse
        (U ((extChartAt I x).symm z))) =
      (mfderiv% p ((extChartAt I x).symm z)) (U ((extChartAt I x).symm z)) by
    rw [mfderivWithin_eq_fderivWithin] at h
    exact h
  have hunique : UniqueMDiffAt[Set.range I] z := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range x hz)
  rw [mfderiv_comp_mfderivWithin
    (I := 𝓘(𝕜, E)) (I' := I) (I'' := 𝓘(𝕜, F))
    (f := (extChartAt I x).symm) (g := p) (s := Set.range I) z hpz
    (mdifferentiableWithinAt_extChartAt_symm hz) hunique]
  rw [ContinuousLinearMap.comp_apply]
  exact congrArg (mfderiv% p ((extChartAt I x).symm z))
    ((isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _)

/-- Near the chart centre within the model range, the coordinate directional derivative
agrees with the manifold directional derivative composed with the inverse chart. -/
theorem eventuallyEq_fderivWithin_chart_apply_mpullbackWithin
    {f : M → F} {U : ∀ y : M, TangentSpace I y} {x : M} :
    (fun z ↦ (fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (Set.range I) z)
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z)) =ᶠ[
      𝓝[Set.range I] (extChartAt I x x)]
    (fun y ↦ mvfderiv I f y (U y)) ∘ (extChartAt I x).symm := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  exact fderivWithin_chart_apply_mpullbackWithin hz

end ChartDirectionalDerivatives

end TauCeti

end

namespace TauCeti

section DirectionalDerivative

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

open VectorField in
/-- The chart derivative of the directional derivative `y ↦ mvfderiv I f y (U y)`, applied to the
pulled-back field `V`, is the manifold counterpart `mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x`
applied to `V x`. -/
theorem fderivWithin_fderivWithin_chart_apply_mpullbackWithin {f : M → F}
    {U V : ∀ x : M, TangentSpace I x} {x : M} :
    fderivWithin 𝕜 (fun z ↦ fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (Set.range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z))
      (Set.range I) (extChartAt I x x)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (Set.range I) (extChartAt I x x)) =
      mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x (V x) := by
  rw [(TauCeti.eventuallyEq_fderivWithin_chart_apply_mpullbackWithin (I := I) (U := U)
    (f := f) (x := x)).fderivWithin_eq (by
      simpa only [Function.comp_apply, extChartAt_to_inv] using
        TauCeti.fderivWithin_chart_apply_mpullbackWithin
          (I := I) (p := f) (U := U) (mem_extChartAt_target x))]
  have h := TauCeti.fderivWithin_chart_apply_mpullbackWithin
    (I := I) (p := fun y ↦ mvfderiv I f y (U y)) (U := V) (mem_extChartAt_target x)
  rw [extChartAt_to_inv] at h
  exact h

end DirectionalDerivative

end TauCeti
