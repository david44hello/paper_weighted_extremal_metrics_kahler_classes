/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.AlmostComplex

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smooth almost complex structures on manifolds

This file lifts the pointwise linear algebra of `TauCeti.AlmostComplexStructure` to smooth
manifolds. A smooth almost complex structure is a smooth section of the endomorphism bundle of the
tangent bundle whose square is fiberwise minus the identity. Its value at each point is a pointwise
almost complex structure on that tangent space.

The smoothness is part of the structure itself, while relations to a symplectic form are not fields
of it. Tameness and compatibility with a smooth two-form are `TauCeti.SmoothTwoForm.Tames` and
`TauCeti.SmoothTwoForm.Compatible` in `TauCeti.Geometry.Symplectic.Manifold.TwoForm`. For a
fiberwise nondegenerate form, `TauCeti.SmoothTwoForm.IsNondegenerate.tames_iff` and
`TauCeti.SmoothTwoForm.IsNondegenerate.compatible_iff` reduce them to the pointwise
`TauCeti.SymplecticForm.Tames` and `TauCeti.SymplecticForm.Compatible` for the tangent-fiber
structures produced by `almostComplexStructureAt`. Manifold-valued `J`-holomorphic maps
(`TauCeti.Geometry.Symplectic.Manifold.JHolomorphic`) are stated with this definition.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure`: a smooth tangent-bundle endomorphism squaring to `-1`.
* `TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt`: the pointwise almost complex
  structure on a tangent space, with model-space complex-linearity bridge
  `TauCeti.SmoothAlmostComplexStructure.isComplexLinearMap_almostComplexStructureAt_model_iff`.
* `TauCeti.SmoothAlmostComplexStructure.tangentEquiv`: the structure as a fibrewise continuous
  linear automorphism of the tangent spaces, a `C^n` section of the endomorphism bundle by
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_tangentEquiv`, with inverse the automorphism of
  `-J` (`TauCeti.SmoothAlmostComplexStructure.neg_tangentEquiv`).
* `TauCeti.trans_symm_apply_map_of_intertwine`: the change between two real frames of tangent
  spaces at equal points that intertwine a model map `j` with the same maps of the tangent spaces
  commutes with `j`, and `TauCeti.map_trans_symm_eq_of_map_eq`: if both frames carry a subspace
  of the model onto the same subspaces of the tangent spaces, the change preserves it.
* `TauCeti.SmoothAlmostComplexStructure.trans_symm_I_smul`: the change between two real frames of
  a tangent space that carry multiplication by `i` to `J` is complex linear.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_apply`: applying the structure to a `C^n` vector
  field along a `C^n` map gives a `C^n` vector field along that map.
* `TauCeti.SmoothAlmostComplexStructure.mdifferentiableAt_apply`: the pointwise differentiable
  counterpart.
* `TauCeti.SmoothAlmostComplexStructure.neg`: the negative of a smooth almost complex structure.
* `TauCeti.SmoothAlmostComplexStructure.const`: a continuous endomorphism of a real normed space
  squaring to `-1` gives the constant smooth almost complex structure on that model manifold.
* `TauCeti.SmoothAlmostComplexStructure.contDiff_toEndomorphism`: on a self-modelled normed space,
  the endomorphism section is `C^∞` in the normed-space sense.
* `TauCeti.AlmostComplexStructure.constSmooth`: a pointwise almost complex structure on a
  finite-dimensional real normed space gives the constant smooth almost complex structure on that
  model manifold.
* `TauCeti.SmoothAlmostComplexStructure.product`: the standard smooth almost complex structure on
  `V × V`, sending `(v, w)` to `(-w, v)`.
* `TauCeti.SmoothAlmostComplexStructure.product_eq_constSmooth`: for finite-dimensional `V` it is
  the constant structure of `TauCeti.AlmostComplexStructure.product V`.
* `TauCeti.SmoothAlmostComplexStructure.ofTangentCoordChangeISMul`: multiplication by `i` on the
  tangent spaces of a manifold modelled on a complex normed space, as a smooth almost complex
  structure, when the tangent coordinate changes commute with multiplication by `i`. The almost
  complex structures of a complex manifold and of a Riemann surface with boundary are built from
  it.

The definition follows McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.2.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth almost complex structure on a manifold is a smooth tangent-bundle endomorphism
whose square is fiberwise minus the identity.

The endomorphism is bundled as a smooth section of `End(TM)`. Tameness, compatibility with a
symplectic form, and integrability are deliberately not fields of this structure. -/
structure SmoothAlmostComplexStructure (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toEndomorphism :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  /-- The defining identity `J² = -1` on every tangent fiber. -/
  square_neg : ∀ x, (toEndomorphism x).comp (toEndomorphism x) = -ContinuousLinearMap.id ℝ _

namespace SmoothAlmostComplexStructure

variable {J K : SmoothAlmostComplexStructure I M}

/-- A smooth almost complex structure is applied as `J x v`, evaluating its endomorphism of the
tangent space at `x` on the tangent vector `v`. -/
instance : CoeFun (SmoothAlmostComplexStructure I M) fun _ =>
    (x : M) → TangentSpace I x → TangentSpace I x :=
  ⟨fun J x ↦ J.toEndomorphism x⟩

/-- The value of a smooth almost complex structure at a point, as a pointwise
`AlmostComplexStructure` on that tangent space. -/
def almostComplexStructureAt (J : SmoothAlmostComplexStructure I M) (x : M) :
    AlmostComplexStructure (TangentSpace I x) where
  toLinearMap := (J.toEndomorphism x).toLinearMap
  square_neg := by
    ext v
    have h := congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v)
      (J.square_neg x)
    simpa using h

@[simp]
lemma almostComplexStructureAt_toLinearMap (J : SmoothAlmostComplexStructure I M) (x : M) :
    (J.almostComplexStructureAt x).toLinearMap = (J.toEndomorphism x).toLinearMap :=
  (rfl)

/-- Evaluating the pointwise almost complex structure agrees with evaluating the smooth one. -/
-- This is not a `simp` lemma: `simp` already rewrites the left-hand side through
-- `almostComplexStructureAt_toLinearMap`.
lemma almostComplexStructureAt_apply (J : SmoothAlmostComplexStructure I M) (x : M)
    (v : TangentSpace I x) :
    J.almostComplexStructureAt x v = J x v :=
  (rfl)

/-- Applying a smooth almost complex structure twice gives the negative tangent vector. -/
@[simp]
lemma apply_apply (J : SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    J x (J x v) = -v :=
  (J.almostComplexStructureAt x).apply_apply v

section ContMDiffApply

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Applying a smooth almost complex structure to a vector field along a map `b`, differentiable at
`y₀` as a map into the tangent bundle, gives a vector field along `b` differentiable at `y₀`.
Taking `b = id` this says that `J` preserves vector fields differentiable at a point. -/
lemma mdifferentiableAt_apply (J : SmoothAlmostComplexStructure I M) {b : N → M} {y₀ : N}
    {V : ∀ y : N, TangentSpace I (b y)}
    (hV : MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (V y)) y₀) :
    MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (J (b y) (V y))) y₀ :=
  ((J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)).comp y₀
    ((mdifferentiableAt_totalSpace_iff _ _).1 hV).1).clm_bundle_apply hV

end ContMDiffApply

/-- Negating a smooth almost complex structure gives another smooth almost complex structure. -/
def neg (J : SmoothAlmostComplexStructure I M) : SmoothAlmostComplexStructure I M where
  toEndomorphism := -J.toEndomorphism
  square_neg := by
    intro x
    ext v
    simp

instance : Neg (SmoothAlmostComplexStructure I M) :=
  ⟨neg⟩

@[simp]
lemma neg_toEndomorphism (J : SmoothAlmostComplexStructure I M) :
    (-J).toEndomorphism = -J.toEndomorphism :=
  (rfl)

end SmoothAlmostComplexStructure

/-! ### Multiplication by `i` on a manifold modelled on a complex normed space -/

namespace SmoothAlmostComplexStructure

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- In the tangent coordinates of the chart at `x₀`, multiplication by `i` on the tangent spaces
is multiplication by `i`, on the whole chart domain, when the tangent coordinate changes commute
with multiplication by `i`. -/
private theorem inTangentCoordinates_I_smul_id
    (h : ∀ {x y z : N}, z ∈ (chartAt H' x).source ∩ (chartAt H' y).source → ∀ v : E',
      tangentCoordChange I' x y z (Complex.I • v) = Complex.I • tangentCoordChange I' x y z v)
    {x₀ x : N} (hx : x ∈ (chartAt H' x₀).source) :
    inTangentCoordinates I' I' id id
        (fun x : N ↦ (Complex.I • ContinuousLinearMap.id ℝ E' :
          TangentSpace I' x →L[ℝ] TangentSpace I' x)) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E' := by
  refine (inTangentCoordinates_eq (I := I') (I' := I') id id _ hx hx).trans
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have hx' : x ∈ (extChartAt I' x₀).source ∩ (extChartAt I' x).source ∩
      (extChartAt I' x₀).source := by
    simp [hx]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  exact (h ⟨mem_chart_source H' x, hx⟩ _).trans
    (congrArg (Complex.I • ·)
      ((tangentCoordChange_comp hx').trans (tangentCoordChange_self (by simp [hx]))))

/-- Multiplication by `i` on the tangent spaces of a manifold `N` modelled on a complex normed
space `E'`, as a smooth almost complex structure, when the tangent coordinate changes of `N`
commute with multiplication by `i`. -/
def ofTangentCoordChangeISMul
    (h : ∀ {x y z : N}, z ∈ (chartAt H' x).source ∩ (chartAt H' y).source → ∀ v : E',
      tangentCoordChange I' x y z (Complex.I • v) = Complex.I • tangentCoordChange I' x y z v) :
    SmoothAlmostComplexStructure I' N where
  toEndomorphism :=
    ⟨fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ E', fun x₀ ↦ by
      -- In the tangent coordinates at `x₀`, the section is constantly multiplication by `I` near
      -- `x₀`, since the tangent coordinate changes commute with multiplication by `I`.
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, (contMDiffAt_const (c := Complex.I • ContinuousLinearMap.id ℝ E'))
        |>.congr_of_eventuallyEq ?_⟩
      filter_upwards [(chartAt H' x₀).open_source.mem_nhds (mem_chart_source H' x₀)] with x hx
      exact inTangentCoordinates_I_smul_id I' N h hx⟩
  square_neg x := ContinuousLinearMap.ext fun v ↦ by
    simp only [ContinuousLinearMap.comp_apply]
    -- The tangent space at `x` is the model space `E'`, where `I • I • w = -w`.
    have h (w : E') : Complex.I • Complex.I • w = -w := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    exact h v

variable {I' N}
variable (h : ∀ {x y z : N}, z ∈ (chartAt H' x).source ∩ (chartAt H' y).source → ∀ v : E',
  tangentCoordChange I' x y z (Complex.I • v) = Complex.I • tangentCoordChange I' x y z v)

/-- The almost complex structure `ofTangentCoordChangeISMul` is multiplication by `i` on every
tangent space. -/
@[simp]
theorem ofTangentCoordChangeISMul_apply (x : N) (v : E') :
    ofTangentCoordChangeISMul I' N h x v = Complex.I • v :=
  (rfl)

end SmoothAlmostComplexStructure

end TauCeti

end
