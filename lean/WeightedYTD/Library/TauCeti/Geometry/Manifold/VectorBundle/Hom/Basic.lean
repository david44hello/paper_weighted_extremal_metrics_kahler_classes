/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Trace
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Coordinates
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Trivialization
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Coordinates
public import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Trivialization

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Testing smooth bundle homomorphisms on sections

A section of a hom bundle with finite-dimensional source fibres is smooth if and only if
it sends every globally smooth section to a smooth section. This turns smoothness of
tensorial operations on sections into smoothness of the associated tensor field, by
applying the criterion once for each argument. Its sufficient direction also holds for `C^n`
smoothness on a set (`TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff`).

The criterion applies over arbitrary smooth finite-dimensional manifolds, including
noncompact manifolds and manifolds with boundary, and places no finite-dimensionality
assumption on the target fibres.

Composition of differentiable Hom-bundle sections is differentiable, including within
parameter sets (`MDifferentiableWithinAt.clm_bundle_comp`).

The file also records that pulling back a fixed continuous bilinear form on the model fibre
along a trivialization gives a `C^n` field of bilinear forms over its base set
(`TauCeti.Manifold.contMDiffOn_trivializationAt_pullbackForm`), conversely that a field of
bilinear forms which is `C^n` at a point reads in the trivialization at that point as a family of
bilinear forms on the model fibre which is `C^n` there
(`TauCeti.Manifold.exists_contMDiffAt_apply_eq_apply_symm`). Over the whole base set of an atlas
trivialization of a `C^n` vector bundle, a `C^n` field of bilinear forms reads as a `C^n` family of
bilinear forms on the model fibre (`Bundle.Trivialization.contMDiffOn_compl₁₂_symmₗ`). Fibrewise
inversion preserves smoothness of a hom-bundle section at every point where the section is
invertible (`ContMDiffWithinAt.clm_bundle_inverse` and its variants). The latter is the bundle
form of the smoothness of inversion of continuous linear maps between Banach spaces; in
particular the inverses of a `C^n` family of equivalences are `C^n`
(`ContMDiff.clm_bundle_equiv_symm`). A constant
bilinear pairing between trivial bundles is a smooth hom-bundle section
(`TauCeti.contMDiff_const_bundlePairing`). A hom-bundle section whose coordinate expressions are
constant on the common frame domains is smooth
(`TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const`); in particular so is a constant linear
map between trivial bundles (`TauCeti.contMDiff_const_trivialHom`), and a constant linear map
between the model fibres of two vector bundle cores over `M` with the same chart domains and
preferred charts which intertwines their coordinate changes
(`VectorBundleCore.contMDiff_hom_const_of_coordChange`). A fibrewise map whose
expressions in the preferred trivializations are `C^n` families of continuous linear maps of the
model fibres is `C^n` on total spaces (`TauCeti.contMDiff_bundleMap_of_contMDiffOn_coordinates`, and
`TauCeti.contMDiff_bundleMap_of_contMDiffOn_symm` with the expressions read through the inverse
trivializations).

Fibrewise composition preserves joint `Cⁿ` regularity along any common base map
(`ContMDiff.clm_bundle_comp`, and `ContMDiffWithinAt.clm_bundle_comp` within a set). The
corresponding native section operation is `ContMDiffSection.clmComp`; it requires no finite rank
or completeness assumption. It is associative (`ContMDiffSection.clmComp_assoc`) with unit the
identity bundle map `ContMDiffSection.clmId`, and a `C^n` bundle map `φ` over the identity sends a
`C^n` section `s` to the `C^n` section `x ↦ φ x (s x)` (`ContMDiffSection.clmApply`).
Multiplying a `C^n` hom-bundle section by a constant scalar acting on the target fibres gives a
`C^n` section (`TauCeti.Manifold.contMDiffOn_hom_const_smul`), with no finiteness or regularity
assumption on the bundles.

Negation of a hom-bundle section along any base map preserves its regularity
(`ContMDiff.clm_bundle_neg`). Taking the ordinary trace of an endomorphism family along a
base map preserves its regularity, including within sets
(`ContMDiffWithinAt.trace_clm_bundle` and `MDifferentiableWithinAt.trace_clm_bundle`), without any
differentiability assumption on the bundle transition maps and no finite-dimensionality
assumption on the model fibre (the trace of an endomorphism of a fibre without a finite basis is
`0`).

Finally, a family of fibrewise linear maps with finite-dimensional model source is a `C^n`
section of the hom bundle exactly when the map of total spaces it induces is `C^n`
(`TauCeti.contMDiff_hom_bundle_iff`, with a pointwise version
`TauCeti.contMDiffAt_hom_bundle_iff`); this needs neither bundle to be a `C^n` vector bundle.
The same holds for families depending on a parameter in a manifold `P`, as sections along the
projection `P × B → B` and maps `P × TotalSpace F₁ E₁ → TotalSpace F₂ E₂`
(`TauCeti.contMDiff_hom_bundle_prod_iff`, `TauCeti.contMDiffAt_hom_bundle_prod_iff`).
Combined with fibrewise inversion, a `C^n` family of fibrewise linear equivalences therefore
induces a `C^n` diffeomorphism of total spaces (`TauCeti.bundleDiffeomorph`, or
`TauCeti.bundleDiffeomorphOfHom` from a `C^n` Hom-bundle section), whose inverse is
automatically `C^n`. Over the model `𝓘(ℂ, EB)` with `n = ∞`, these are the holomorphic bundle
morphisms and equivalences of holomorphic vector bundles. They are the `C^n` counterparts of
`TauCeti.continuous_hom_bundle_iff`, `TauCeti.bundleHomeomorph`, and
`TauCeti.bundleHomeomorphOfHom`. A family of fibrewise linear
maps is realized by a `C^n` diffeomorphism of total spaces exactly when its total-space map is
`C^n` and its fibre maps are bijective (`TauCeti.exists_bundleDiffeomorph_iff`).

For the tangent bundle, a parametrized family of endomorphisms of the tangent spaces that is a
`C^n` Hom-bundle section along `P × M → M`, read at a fixed base point `x`, is a `C^n` family of
endomorphisms of `T_x M`, which is the model space `E` by definition
(`TauCeti.contMDiff_apply_prodMk_const_of_contMDiff_hom_bundle`).
-/

public section

open Bundle FiberBundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {n : WithTop ℕ∞}

/-- A constant bilinear pairing is a smooth section of the hom bundle between trivial
coefficient bundles. -/
theorem contMDiff_const_bundlePairing (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂ →L[ℝ] F₃)
        (E := fun z ↦ Trivial M F₁ z →L[ℝ] Trivial M F₂ z →L[ℝ] Trivial M F₃ z) y μ) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have heq : (fun y ↦ ContinuousLinearMap.inCoordinates F₁ (Trivial M F₁)
      (F₂ →L[ℝ] F₃) (fun z ↦ Trivial M F₂ z →L[ℝ] Trivial M F₃ z) x y x y μ) =
      fun _ ↦ μ := by
    funext y
    ext v w
    rw [inCoordinates_apply_eq₂ (by simp [Trivial.eq_trivialization M F₁])
      (by simp [Trivial.eq_trivialization M F₂])
      (by simp [Trivial.eq_trivialization M F₃])]
    simp [Trivial.eq_trivialization M F₁, Trivial.eq_trivialization M F₂,
      Trivial.eq_trivialization M F₃]
  rw [heq]
  exact contMDiffAt_const

end TauCeti

section Composition

variable {𝕜 B M F₁ F₂ F₃ EB HB EM HM : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {V₁ V₂ V₃ : B → Type*}
  [∀ b, AddCommGroup (V₁ b)] [∀ b, Module 𝕜 (V₁ b)] [∀ b, TopologicalSpace (V₁ b)]
  [∀ b, AddCommGroup (V₂ b)] [∀ b, Module 𝕜 (V₂ b)] [∀ b, TopologicalSpace (V₂ b)]
  [∀ b, AddCommGroup (V₃ b)] [∀ b, Module 𝕜 (V₃ b)] [∀ b, TopologicalSpace (V₃ b)]
  [∀ b, IsTopologicalAddGroup (V₂ b)] [∀ b, ContinuousSMul 𝕜 (V₂ b)]
  [∀ b, IsTopologicalAddGroup (V₃ b)] [∀ b, ContinuousSMul 𝕜 (V₃ b)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  {n : WithTop ℕ∞} {b : M → B}
  {A : ∀ y, V₂ (b y) →L[𝕜] V₃ (b y)} {C : ∀ y, V₁ (b y) →L[𝕜] V₂ (b y)}

/-- Composing two hom-bundle fields along the same base map preserves their regularity within a
set at a point. -/
theorem ContMDiffWithinAt.clm_bundle_comp {s : Set M} {x : M}
    (hA : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (A y)) s x)
    (hC : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (C y)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((A y).comp (C y))) s x := by
  have hAx := (contMDiffWithinAt_hom_bundle _).mp hA
  have hCx := (contMDiffWithinAt_hom_bundle _).mp hC
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨hAx.1, (hAx.2.clm_comp hCx.2).congr_of_eventuallyEq ?_
    (ContinuousLinearMap.inCoordinates_comp (A x) (C x)
      (mem_baseSet_trivializationAt F₂ V₂ (b x)))⟩
  filter_upwards [hAx.1.continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt F₂ V₂ (b x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F₂ V₂ (b x)))] with y hy
  exact ContinuousLinearMap.inCoordinates_comp (A y) (C y) hy

/-- Composing two hom-bundle fields along the same base map preserves their regularity at a
point. -/
theorem ContMDiffAt.clm_bundle_comp {x : M}
    (hA : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (A y)) x)
    (hC : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (C y)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((A y).comp (C y))) x :=
  contMDiffWithinAt_univ.1 <|
    (contMDiffWithinAt_univ.2 hA).clm_bundle_comp (contMDiffWithinAt_univ.2 hC)

/-- Composing two hom-bundle fields along the same base map preserves their regularity. -/
theorem ContMDiff.clm_bundle_comp
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (A y)))
    (hC : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (C y))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((A y).comp (C y))) :=
  fun x ↦ (hA x).clm_bundle_comp (hC x)

/-- Composition of native `Cⁿ` hom-bundle sections. -/
def ContMDiffSection.clmComp
    (A : Cₛ^n⟮IB; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (C : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    Cₛ^n⟮IB; F₁ →L[𝕜] F₃, fun x ↦ V₁ x →L[𝕜] V₃ x⟯ :=
  ⟨fun x ↦ (A x).comp (C x), A.contMDiff.clm_bundle_comp C.contMDiff⟩

@[simp]
theorem ContMDiffSection.clmComp_apply
    (A : Cₛ^n⟮IB; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (C : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (x : B) :
    A.clmComp C x = (A x).comp (C x) := (rfl)

end Composition

namespace TauCeti

section BundleMap

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜 EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- For a finite-dimensional model source, a family of fibrewise linear maps depending on a
parameter in a manifold `P`, that is a Hom-bundle section along the projection `P × B → B`, is
`C^n` at `(p, x)` exactly when the induced map `P × TotalSpace F₁ E₁ → TotalSpace F₂ E₂` is `C^n`
at every point `(p, v)` with `v` in the fibre over `x`. The target need not have finite rank. -/
theorem contMDiffAt_hom_bundle_prod_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    (ϕ : ∀ q : P × B, E₁ q.2 →L[𝕜] E₂ q.2) (q : P × B) :
    ContMDiffAt (IP.prod IB) (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun y : P × B ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y.2
          (ϕ y)) q ↔
      ∀ v : E₁ q.2, ContMDiffAt (IP.prod (IB.prod 𝓘(𝕜, F₁))) (IB.prod 𝓘(𝕜, F₂)) n
        (fun p : P × TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.2.proj (ϕ (p.1, p.2.proj) p.2.snd))
        (q.1, ⟨q.2, v⟩) := by
  constructor
  · intro hϕ v
    have h : ContMDiffAt (IP.prod (IB.prod 𝓘(𝕜, F₁))) (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun p : P × TotalSpace F₁ E₁ ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
          (E := fun y ↦ E₁ y →L[𝕜] E₂ y) p.2.proj (ϕ (p.1, p.2.proj))) (q.1, ⟨q.2, v⟩) :=
      hϕ.comp (x := (q.1, (⟨q.2, v⟩ : TotalSpace F₁ E₁)))
        (contMDiffAt_fst.prodMk ((contMDiffAt_proj E₁).comp _ contMDiffAt_snd))
    exact h.clm_bundle_apply contMDiffAt_snd
  · intro hϕ
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_snd, contMDiffAt_clm_apply.2 fun w ↦ ?_⟩
    let e₁ := trivializationAt F₁ E₁ q.2
    let e₂ := trivializationAt F₂ E₂ q.2
    have h₁ : q.2 ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ E₁ q.2
    have h₂ : q.2 ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ E₂ q.2
    -- The section `y ↦ e₁.symm y w` is `C^n` near `q.2`: read in `e₁`, it is constant.
    have hs : ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁)) n
        (fun y ↦ TotalSpace.mk' F₁ y (e₁.symm y w)) q.2 := by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
      filter_upwards [e₁.open_baseSet.mem_nhds h₁] with y hy
      exact congr(Prod.snd $(e₁.apply_mk_symm hy w))
    -- Applying the total-space map to this section, with the parameter, and reading the result
    -- in `e₂` gives the coordinate expression of `ϕ` applied to `w`.
    have ht := (contMDiffAt_totalSpace_iff.1 ((hϕ (e₁.symm q.2 w)).comp q
      (contMDiffAt_fst.prodMk (hs.comp q contMDiffAt_snd)))).2
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (e₁.open_baseSet.mem_nhds h₁), continuous_snd.continuousAt.preimage_mem_nhds
      (e₂.open_baseSet.mem_nhds h₂)] with y hy₁ hy₂
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [e₁.symmL_apply hy₁, Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hy₂]
    -- `TotalSpace.mk'` is the total-space constructor; the second component of
    -- `e₂` applied to this point is precisely its fibre coordinate.
    rfl

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]

end BundleMap

end TauCeti


