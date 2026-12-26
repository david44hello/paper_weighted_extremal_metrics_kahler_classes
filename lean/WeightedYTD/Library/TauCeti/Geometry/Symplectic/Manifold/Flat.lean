/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.Flat of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.TwoForm
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Curry
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.BilinearForm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The flat map of a two-form on a manifold

A two-form `σ` on a manifold `M` gives at each point its **flat map**
`σ♭_x : T_x M → T_x^* M`, `v ↦ ι_v σ = σ(v, ·)` (`TauCeti.SmoothTwoForm.flat`), the continuous
form of the algebraic bilinear form `TauCeti.SmoothForm.bilinFormAt`. The flat maps of a smooth
two-form form a smooth section of the bundle `Hom(TM, Hom(TM, ℝ))`
(`TauCeti.SmoothTwoForm.contMDiff_flat`). On a finite-dimensional manifold, the form is
nondegenerate exactly when every flat map is invertible
(`TauCeti.SmoothTwoForm.isNondegenerate_iff_isInvertible_flat`); the inverse maps then form a
smooth section as well, by `ContMDiff.clm_bundle_inverse`.

Inverting the flat map turns covector fields into vector fields: a Hamiltonian vector field is
`(σ♭)⁻¹ df`, and the Liouville field of a primitive `α` is `(σ♭)⁻¹ α`. For a nondegenerate form,
in any dimension, a vector field is determined by its contraction with the form
(`TauCeti.SmoothTwoForm.IsNondegenerate.interior_injective`), and a linear map between two tangent
spaces of `M` that preserves the form is surjective in finite dimensions
(`TauCeti.SmoothTwoForm.IsNondegenerate.surjective_of_eval₂_map`).

On smooth sections, contraction `X ↦ ι_X σ` is a linear map from smooth vector fields to smooth
one-forms (`TauCeti.SmoothTwoForm.interiorₗ`). For a nondegenerate form on a finite-dimensional
manifold it is a linear equivalence (`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv`), whose
inverse sends a one-form `α` to the vector field `(σ♭)⁻¹ α`.

Inverting the flat map also projects an endomorphism `C` of a tangent space to its `σ`-skew part
`(σ♭)⁻¹ ∘ (β + βᵀ) / 2`, where `β = σ(C ·, ·)` (`TauCeti.SmoothTwoForm.skewPartAt`), a smooth
map of the total space of `End(TM)`, and so a section of `End(TM)` to the section of its skew
parts (`TauCeti.SmoothTwoForm.IsNondegenerate.skewPart`). Skew-adjointness for a varying form is
a pointwise condition, so this is how a section with a skew-adjoint value at one point is made
skew-adjoint everywhere without changing that value.

## Main declarations

* `TauCeti.SmoothTwoForm.flat`: the flat map `v ↦ σ(v, ·)` at a point.
* `TauCeti.SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat`: the interior product `ι_X σ` is
  the flat map applied to `X`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.interior_injective`: for a nondegenerate form,
  `X ↦ ι_X σ` is injective.
* `TauCeti.SmoothTwoForm.contMDiff_flat`: the flat maps form a smooth section.
* `TauCeti.SmoothTwoForm.contMDiff_precomp_comp_flat_comp`: the pullback of a two-form to a
  smooth vector bundle along `C^m` fibrewise linear maps into the tangent bundle is a `C^m` section
  of bilinear forms.
* `TauCeti.SmoothTwoForm.contMDiffAt_sectionAlong_flatL` and
  `TauCeti.SmoothTwoForm.contMDiffAt_sectionAlong_flat`: the flat maps of a smooth family of
  two-forms along a map depend smoothly on the parameter.
* `TauCeti.SmoothTwoForm.isNondegenerate_iff_isInvertible_flat`,
  `TauCeti.SmoothTwoForm.isInvertible_flat_iff`: nondegeneracy is invertibility of the flat maps,
  globally and at each point, in finite dimensions.
* `TauCeti.SmoothTwoForm.IsNondegenerate.surjective_of_eval₂_map`: a linear map between tangent
  spaces preserving a nondegenerate form is surjective, in finite dimensions.
* `TauCeti.SmoothTwoForm.flat_const_apply_apply`,
  `TauCeti.SmoothTwoForm.surjective_flat_const_iff`: the flat maps of the constant two-form of a
  bilinear form `B` are `B`, and they are onto the continuous dual exactly when `B` is.
* `TauCeti.SmoothTwoForm.interiorₗ`: contraction of smooth vector fields, as a linear map to smooth
  one-forms.
* `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv`: for a nondegenerate form in finite
  dimensions, contraction identifies smooth vector fields with smooth one-forms. The vector field
  `(σ♭)⁻¹ α` vanishes exactly where `α` does
  (`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv_symm_apply_eq_zero_iff`).
* `TauCeti.SmoothTwoForm.flatComp`: the bilinear forms `σ(C ·, ·)` of a section of `End(TM)`.
* `TauCeti.SmoothTwoForm.skewPartAt`: the `σ`-skew part of an endomorphism of a tangent space,
  smooth on the total space of `End(TM)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_skewPartAt`).
* `TauCeti.SmoothTwoForm.IsNondegenerate.skewPart`: the `σ`-skew part of a section of `End(TM)`,
  skew-adjoint at every point and equal to `C` wherever `C` is already skew-adjoint.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- The **flat map** of a two-form at a point: the contraction `v ↦ ι_v σ = σ(v, ·)`, as a
continuous linear map from the tangent space to its dual. -/
def flat (σ : SmoothTwoForm I M) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  -- The tangent space is the model space `E`, whose norm gives continuous currying.
  ContinuousAlternatingMap.flatL ℝ E ℝ (σ.val x)

/-- The flat map evaluates as the two-form. -/
@[simp]
theorem flat_apply (σ : SmoothTwoForm I M) (x : M) (v w : TangentSpace I x) :
    σ.flat x v w = SmoothBundleForm.eval₂ σ x v w := by
  rw [SmoothBundleForm.eval₂_apply]
  exact ContinuousAlternatingMap.flatL_apply_apply (E := E) (σ.val x) v w

/-- **Flat maps of a smooth family of two-forms.** Let `σ m` be alternating two-forms on the
tangent spaces `T_(b m) M` along a map `b : N → M`, depending `C^n` on `m`. Then their flat maps
`v ↦ σ m (v, ·)` depend `C^n` on `m`, as a section of `Hom(TM, Hom(TM, ℝ))` along `b`. -/
theorem contMDiffAt_sectionAlong_flatL {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} {b : N → M}
    {σ : (m : N) → TangentSpace I (b m) [⋀^Fin 2]→L[ℝ] Trivial M ℝ (b m)} {m₀ : N}
    (hσ : ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) (b m) (σ m)) m₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (b m)
        (ContinuousAlternatingMap.flatL ℝ E ℝ (σ m))) m₀ := by
  rw [contMDiffAt_hom_bundle]
  have hσ' := (contMDiffAt_continuousAlternatingMap_bundle _).1 hσ
  refine ⟨hσ'.1, ?_⟩
  -- In coordinates, the flat map is `flatL` applied to the coordinate expression of the form.
  refine ((ContinuousAlternatingMap.flatL ℝ E ℝ).contDiff.comp_contMDiffAt
    hσ'.2).congr_of_eventuallyEq ?_
  filter_upwards [hσ'.1.continuousAt.preimage_mem_nhds
    ((trivializationAt E (TangentSpace I) (b m₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) (b m₀)))] with m
    (hm : b m ∈ (trivializationAt E (TangentSpace I) (b m₀)).baseSet)
  ext v w
  -- `flatL ℝ E ℝ (σ m)` is typed over the model space `E`, while the bundle lemmas apply maps of
  -- tangent fibres `TangentSpace I (b m)`. These are definitionally `E`, so the map is passed
  -- explicitly to `inCoordinates_apply_eq₂`, and its evaluation `flatL_apply_apply` on fibre
  -- vectors is applied by unification.
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ)
    (ϕ := ContinuousAlternatingMap.flatL ℝ E ℝ (σ m)) hm hm (Set.mem_univ _),
    Function.comp_apply, ContinuousAlternatingMap.flatL_apply_apply]
  simp only [Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.inCoordinates, ContinuousLinearMap.id_compContinuousAlternatingMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, LinearMap.id_coe, id_eq]
  refine (ContinuousAlternatingMap.flatL_apply_apply (E := E) (F := ℝ) (σ m) _ _).trans ?_
  congr 1
  ext i
  fin_cases i <;> exact (Trivialization.symmL_apply _ hm _).symm

/-- **The flat maps of a two-form form a smooth section** of the bundle `Hom(TM, Hom(TM, ℝ))`. -/
theorem contMDiff_flat (σ : SmoothTwoForm I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (σ.flat x)) :=
  fun x₀ ↦ contMDiffAt_sectionAlong_flatL (b := id) (σ.contMDiff x₀)

/-! ### Pulling a two-form back to a vector bundle -/

/-! ### Flat maps of constant two-forms -/

/-! ### Contraction of smooth vector fields -/

/-! ### The skew part of an endomorphism field -/

section SkewPart

/-- The bilinear forms `σ(C ·, ·)` of a section `C` of `End(TM)`, as a smooth section of
`Hom(TM, Hom(TM, ℝ))`. -/
def flatComp (σ : SmoothTwoForm I M)
    (C : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯ :=
  (⟨σ.flat, σ.contMDiff_flat⟩ : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯).clmComp C

/-- The bilinear form `σ(C ·, ·)` at a point is the flat map composed with `C`. -/
@[simp]
theorem flatComp_apply (σ : SmoothTwoForm I M)
    (C : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    σ.flatComp C x = (σ.flat x).comp (C x) :=
  ContMDiffSection.clmComp_apply _ C x

variable [FiniteDimensional ℝ E]

end SkewPart

end SmoothTwoForm

end TauCeti
