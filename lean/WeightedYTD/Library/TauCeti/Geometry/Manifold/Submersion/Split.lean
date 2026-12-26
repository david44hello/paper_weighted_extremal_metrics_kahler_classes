/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Submersion.Split of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Submersion.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import WeightedYTD.Library.TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Logic.Function.Const
import WeightedYTD.Library.TauCeti.LinearAlgebra.Dimension.Submodule
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Split differentials and submersion normal forms

`TauCeti.IsDiffSubmersionAt` means that the manifold derivative has a continuous linear right
inverse. It is meaningful for arbitrary models with corners, without a smoothness hypothesis.
Over a complete scalar field, for a finite-dimensional target it is equivalent to surjectivity,
hence to being a regular point. Precomposing with a `C^n` submersion (`n ≠ 0`) with boundaryless
source preserves and reflects regular points
(`Manifold.IsSubmersionAt.isRegularPoint_comp_iff`), and precomposing with a surjective one
preserves and reflects regular values (`Manifold.IsSubmersion.isRegularValue_comp_iff`).

For maps between finite-dimensional real or complex manifolds with boundaryless source, a split
differential and smoothness on a neighbourhood give Mathlib's submersion normal form. The complement
can be chosen uniformly as `Fin (dim E - dim F) → 𝕜`, even when the source is empty. Consequently
a smooth map is a submersion exactly when its differentials split, a composite of submersions is a
submersion (`Manifold.IsSubmersion.comp`), and a smooth map whose composite with a smooth surjection
is a submersion is itself one; in particular, a submersion precomposed with a diffeomorphism is a
submersion. No separation or countability
hypothesis on either manifold is needed. These comparisons allow constructions using submersion
charts to be applied to maps specified by their differentials. In particular, a map between
finite-dimensional normed spaces that is `C¹` with surjective Fréchet derivative at a point has the
normal form there.

The normal-form construction uses `ContinuousLinearMap.implicitCoordEquiv` to identify the source
model with the target model times the derivative kernel, then applies the manifold inverse function
theorem to the map consisting of the target coordinates and the kernel projection.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem for submersions).
-/

public section

open Function Set Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

section NormalForm

variable {𝕜 E F G H M N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {x : M}

omit [I.Boundaryless] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- The coordinate map `y ↦ L.symm (c (f y), P (e y))` built from the implicit coordinates of a
split surjective derivative has the identity as derivative at the base point. -/
private theorem mfderiv_implicitCoord_symm_eq_id [CompleteSpace E] [CompleteSpace F]
    (hf : ContMDiffAt I J n f x) (hn : 1 ≤ n)
    (D : E →L[𝕜] F) (hDf : mfderiv I J f x = D) (hD : D.range = ⊤)
    (hker : D.ker.ClosedComplemented) :
    mfderiv I 𝓘(𝕜, E) (fun y ↦ (D.implicitCoordEquiv hD hker).symm
      (extChartAt J (f x) (f y), Classical.choose hker (extChartAt I x y))) x =
        ContinuousLinearMap.id 𝕜 E := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have : IsManifold I 1 M := .of_le hn
  have : IsManifold J 1 N := .of_le hn
  let L := D.implicitCoordEquiv hD hker
  let P := Classical.choose hker
  let c := extChartAt J (f x)
  let e := extChartAt I x
  have hc : ContMDiffAt J 𝓘(𝕜, F) n c (f x) := contMDiffAt_extChartAt
  have he : ContMDiffAt I 𝓘(𝕜, E) n e x := contMDiffAt_extChartAt
  let q : M → F × D.ker := fun y ↦ (c (f y), P (e y))
  have hq := (hc.comp x hf).prodMk_space (P.contMDiff.contMDiffAt.comp x he)
  -- The product self-model and the product of self-models give the same differential.
  -- `erw` identifies the chart-centre tangent spaces with their model spaces.
  have hpair : mfderiv I 𝓘(𝕜, F × D.ker) q x = D.prod P := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    dsimp only [q]
    erw [mfderiv_prodMk ((hc.comp x hf).mdifferentiableAt hn0)
      ((P.contMDiff.contMDiffAt.comp x he).mdifferentiableAt hn0),
      mfderiv_comp x (hc.mdifferentiableAt hn0) (hf.mdifferentiableAt hn0),
      mfderiv_comp x P.mdifferentiableAt (he.mdifferentiableAt hn0)]
    simp only [c, e, mfderiv_extChartAt_self, mfderiv_eq_fderiv, P.fderiv]
    subst hDf
    rfl
  -- Undoing `L` makes the derivative the identity. The normed-space tangent identifications
  -- in `mfderiv_eq_fderiv` are identities on vectors, as used in the final extensionality step.
  erw [mfderiv_comp x L.symm.mdifferentiableAt (hq.mdifferentiableAt hn0)]
  erw [hpair, mfderiv_eq_fderiv, L.symm.fderiv, ← D.coe_implicitCoordEquiv hD hker]
  ext v
  exact L.symm_apply_apply v

omit [I.Boundaryless] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- The coordinate map `y ↦ L.symm (c (f y), P (e y))` from the implicit coordinates of a split
derivative is smooth on any set where `f` is smooth and both charts are defined. -/
private theorem contMDiffOn_implicitCoord_symm [CompleteSpace E] [CompleteSpace F] {U W : Set M}
    (hfU : ContMDiffOn I J n f U)
    (D : E →L[𝕜] F) (hD : D.range = ⊤) (hker : D.ker.ClosedComplemented)
    (hWU : W ⊆ U) (hWf : W ⊆ f ⁻¹' (chartAt G (f x)).source) (hWe : W ⊆ (chartAt H x).source) :
    ContMDiffOn I 𝓘(𝕜, E) n (fun y ↦ (D.implicitCoordEquiv hD hker).symm
      (extChartAt J (f x) (f y), Classical.choose hker (extChartAt I x y))) W :=
  (D.implicitCoordEquiv hD hker).symm.contDiff.contMDiff.comp_contMDiffOn <|
    ((contMDiffOn_extChartAt (I := J)).comp (hfU.mono hWU) hWf).prodMk_space
      ((Classical.choose hker).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt.mono hWe))

/-- Around a regular point `x`, a map smooth on an open neighbourhood admits a chart `φ` in the
maximal atlas of `M` sending `φ.source` into `(chartAt G (f x)).source` in which `f` reads against
the preferred target chart `chartAt G (f x)` as the first projection `(L ·).1` with standard
complement `Fin (dim E - dim F) → 𝕜`. The source model is boundaryless; neither manifold needs to
be Hausdorff or second-countable. -/
theorem _root_.ContMDiffOn.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv {U : Set M}
    (hfU : ContMDiffOn I J n f U) (hU : IsOpen U) (hxU : x ∈ U) (hn : 1 ≤ n)
    (hs : Surjective (mfderiv I J f x)) :
    ∃ (φ : OpenPartialHomeomorph M H)
      (L : E ≃L[𝕜] F × (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜)),
      x ∈ φ.source ∧ φ ∈ IsManifold.maximalAtlas I n M ∧
      φ.source ⊆ f ⁻¹' (chartAt G (f x)).source ∧
      EqOn ((chartAt G (f x)).extend J ∘ f ∘ (φ.extend I).symm) (Prod.fst ∘ L)
        (φ.extend I).target := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  have hf := hfU.contMDiffAt (hU.mem_nhds hxU)
  -- Split the derivative into target and kernel coordinates.
  let D : E →L[𝕜] F := mfderiv I J f x
  have hD : D.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hker : D.ker.ClosedComplemented :=
    D.ker_closedComplemented_of_finiteDimensional_range
  let L := D.implicitCoordEquiv hD hker
  let P := Classical.choose hker
  let c := extChartAt J (f x)
  let e := extChartAt I x
  let g : M → E := fun y ↦ L.symm (c (f y), P (e y))
  have hderiv : mfderiv I 𝓘(𝕜, E) g x = ContinuousLinearMap.id 𝕜 E :=
    mfderiv_implicitCoord_symm_eq_id hf hn D rfl hD hker
  let W := (U ∩ f ⁻¹' (chartAt G (f x)).source) ∩ (chartAt H x).source
  have hW : IsOpen W := (hfU.continuousOn.isOpen_inter_preimage hU
    (chartAt G (f x)).open_source).inter (chartAt H x).open_source
  have hxW : x ∈ W := ⟨⟨hxU, mem_chart_source _ _⟩, mem_chart_source _ _⟩
  have hgW : ContMDiffOn I 𝓘(𝕜, E) n g W :=
    contMDiffOn_implicitCoord_symm hfU D hD hker (fun y (h : y ∈ W) ↦ h.1.1)
      (fun y (h : y ∈ W) ↦ h.1.2) (fun y (h : y ∈ W) ↦ h.2)
  -- The inverse function theorem supplies a smooth chart for `g`.
  -- The identity linear equivalence acts between the model copies of the tangent spaces.
  have hlocal : IsLocalDiffeomorphAt I 𝓘(𝕜, E) n g x :=
    isLocalDiffeomorphAt_of_mfderiv_eq hgW hW hxW BoundarylessManifold.isInteriorPoint hn
      (e := ContinuousLinearEquiv.refl 𝕜 E) (by rw [hderiv]; rfl)
  let Φ := hlocal.localInverse.symm
  have hxΦ : x ∈ Φ.source := hlocal.localInverse_mem_target
  obtain ⟨V, hVc, hV, hxV⟩ := mem_nhds_iff.1 <|
    hf.continuousAt.preimage_mem_nhds (chart_source_mem_nhds G (f x))
  let φ₀ := Φ.toOpenPartialHomeomorph.restrOpen V hV
  let φ := φ₀.transHomeomorph I.toHomeomorph.symm
  have hφ : φ ∈ IsManifold.maximalAtlas I n M :=
    φ₀.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas (Φ.contMDiffOn.mono inter_subset_left)
      (Φ.symm.contMDiffOn.mono inter_subset_left)
  -- A fixed standard complement lets the pointwise constructions assemble globally.
  let K : D.ker ≃L[𝕜] (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜) :=
    ContinuousLinearEquiv.ofFinrankEq <| by
      rw [D.toLinearMap.finrank_ker_eq_sub_of_surjective hs, Module.finrank_fin_fun]
  refine ⟨φ, L.trans ((ContinuousLinearEquiv.refl 𝕜 F).prodCongr K), ⟨hxΦ, hxV⟩, hφ,
    fun y hy ↦ hVc hy.2, fun v hv ↦ ?_⟩
  -- Extending `φ` cancels its final `I.symm`, recovering `φ₀`.
  simp only [φ, OpenPartialHomeomorph.extend_transHomeomorph_toHomeomorph_symm] at hv ⊢
  have hgv : g (φ₀.symm v) = v := hlocal.localInverse_right_inv hv.1
  have hvL := congrArg (fun z ↦ (L z).1) hgv
  -- The first coordinate of `L g` is exactly the target-chart expression for `f`.
  simpa [g, c, extChartAt] using hvL

/-- A map smooth on an open neighbourhood of a regular point has the submersion normal form,
with the standard vector space of dimension `dim E - dim F` as complement. The source model is
boundaryless; neither manifold needs to be Hausdorff or second-countable. -/
theorem _root_.ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv {U : Set M}
    (hfU : ContMDiffOn I J n f U) (hU : IsOpen U) (hxU : x ∈ U) (hn : 1 ≤ n)
    (hs : Surjective (mfderiv I J f x)) :
    IsSubmersionAtOfComplement (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜)
      I J n f x := by
  obtain ⟨φ, L, hxφ, hφ, hsub, hEq⟩ :=
    hfU.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv hU hxU hn hs
  exact IsSubmersionAtOfComplement.mk_of_charts L φ (chartAt G (f x))
    hxφ (mem_chart_source _ _) hφ (IsManifold.chart_mem_maximalAtlas _) hsub hEq

end NormalForm

end TauCeti
