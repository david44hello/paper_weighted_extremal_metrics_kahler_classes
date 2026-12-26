/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.TwoForm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.TwoForm.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Nondegenerate, tame, and compatible two-forms on manifolds

This file supplies the fiberwise part of a symplectic structure on a smooth manifold. A smooth
two-form is nondegenerate when its value on every tangent space is a nondegenerate alternating
bilinear form. Such a value is therefore a `TauCeti.SymplecticForm`, so the pointwise linear theory
can be reused without restating it.

Tameness and compatibility with a smooth almost complex structure are kept as unbundled
predicates. They are pointwise exactly `SymplecticForm.Tames` and `SymplecticForm.Compatible`.
In particular, tameness already forces fiberwise nondegeneracy. The constant construction shows
that every finite-dimensional symplectic vector space, and especially the standard doubled model,
gives a non-vacuous manifold-level example.

Closedness is the separate predicate `TauCeti.SmoothForm.IsClosed` of
`TauCeti/Geometry/Manifold/DifferentialForm/Closed/Basic.lean`, defined through the exterior
derivative of the coordinate expressions of the form. A **symplectic form** on a manifold is a
smooth two-form which is both closed and fiberwise nondegenerate;
`TauCeti.SmoothTwoForm.IsSymplectic` bundles the two conditions, and a constant symplectic form
on a finite-dimensional vector space is the basic example.

## Main declarations

* `TauCeti.SmoothTwoForm.IsNondegenerate`: fiberwise nondegeneracy of a smooth two-form.
* `TauCeti.SmoothTwoForm.IsSymplectic`: a closed, fiberwise nondegenerate smooth two-form.
* `TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt`: the symplectic form on a tangent fiber.
* `TauCeti.SmoothTwoForm.inChartAt_extChartAt_self_nondegenerate`: nondegeneracy at a point passes
  to the coordinate expression in the preferred chart at that point.
* `TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_transport`: transport of tangent-fiber
  symplectic forms by the differential of a symplectomorphism.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectomorphism_mfderivToContinuousLinearEquiv`: the
  differential of a symplectomorphism is a linear symplectomorphism of the tangent-fiber forms.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph`: a local
  diffeomorphism pulls a nondegenerate form back to a nondegenerate form.
* `IsLocalDiffeomorph.eq_zero_of_isNondegenerate_mpullback`: a two-form whose pullback along a
  local diffeomorphism `f` is nondegenerate is nondegenerate at every point of the image of `f`.
* `IsLocalDiffeomorph.isNondegenerate_mpullback_iff`: for a surjective
  local diffeomorphism the converse holds as well.
* `IsLocalDiffeomorph.isSymplectic_mpullback_iff`: a surjective local diffeomorphism pulls a
  two-form back to a symplectic form exactly when the form is symplectic.
* `TauCeti.SmoothTwoForm.isNondegenerate_iff_forall_ker_bilinFormAt_mpullback`: nondegeneracy
  characterized by pullback kernels along a surjective smooth map with surjective derivatives.
* `TauCeti.SmoothTwoForm.isSymplectic_iff_of_mpullback_eq`: a form on the base of such a map is
  symplectic exactly when its pullback is closed and has kernel equal to the derivative’s kernel.
* `TauCeti.SmoothTwoForm.Tames` and `TauCeti.SmoothTwoForm.Compatible`: the unbundled pointwise
  relations to a smooth almost complex structure.
* `TauCeti.SmoothTwoForm.IsNondegenerate.tames_iff`, `invariant_iff`, and `compatible_iff`: these
  relations characterized fiber by fiber through the linear theory.
* `TauCeti.SmoothTwoForm.Tames.isUnit_one_sub_toEndomorphism_mul`: for two structures tamed by the
  same form, `1 - J₁ J₀` is invertible on every tangent space.
* `TauCeti.SmoothTwoForm.IsNondegenerate.injective_mvfderiv`: a map into a vector space pulling a
  constant symplectic form back to a nondegenerate form at a point, such as a Darboux chart, is an
  immersion there.
* `TauCeti.SmoothTwoForm.IsNondegenerate.tames_of_isComplexLinearMap_mvfderiv`: such a map with
  surjective differential carries a tamed almost complex structure to one tamed by the constant
  form; `TauCeti.SmoothTwoForm.IsNondegenerate.tames_of_mem_image` is the version for a smooth
  partial diffeomorphism over a set of its source.
* `TauCeti.SmoothTwoForm.isNondegenerate_const_iff`: the constant two-form of an alternating
  continuous bilinear form `B`, in any dimension, is nondegenerate exactly when `B` separates
  points on the left.
* `TauCeti.SymplecticForm.constSmooth`: a symplectic form as a constant smooth two-form, which is
  symplectic (`TauCeti.SymplecticForm.isSymplectic_constSmooth`), together with its `mvfderiv`,
  continuous linear map and partial-diffeomorphism pullback characterizations
  (`TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq`,
  `TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_continuousLinearMap`,
  `TauCeti.SmoothTwoForm.mpullback_constSmooth_eq_mpullback_subtype_val_iff`).
* `TauCeti.SymplecticForm.mpullback_smul_id_constSmooth`: the dilation `v ↦ a v` pulls a constant
  symplectic form back to `a²` times itself.
* `TauCeti.SymplecticForm.mpullback_const_add_constSmooth`: every translation of `V` preserves a
  constant symplectic form.
* `TauCeti.SymplecticForm.IsSymplectomorphism.mpullback_constSmooth`: a linear symplectomorphism
  pulls one constant symplectic form back to the other.

The definitions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.2.
-/

public section

open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- A smooth two-form is fiberwise nondegenerate when its algebraic bilinear form on every tangent
space is nondegenerate. Closedness is a separate condition. -/
def IsNondegenerate (form : SmoothTwoForm I M) : Prop :=
  ∀ x, (form.bilinFormAt x).Nondegenerate

/-- Fiberwise nondegeneracy in terms of vectors annihilating every vector on the right. For an
alternating form this one-sided condition implies the corresponding condition on the other side. -/
lemma isNondegenerate_iff_separatingLeft :
    form.IsNondegenerate ↔
      ∀ (x : M) (v : TangentSpace I x),
        (∀ w, SmoothBundleForm.eval₂ form x v w = 0) → v = 0 := by
  constructor
  · intro h x v hv
    apply (h x).1 v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w
  · intro h x
    have hrefl := (SmoothForm.isAlt_bilinFormAt form x).isRefl
    apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr
    intro v hv
    apply h x v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w

/-- On a manifold of positive dimension, a fiberwise nondegenerate smooth two-form vanishes
nowhere. -/
theorem IsNondegenerate.apply_ne_zero [Nontrivial E] (h : form.IsNondegenerate) (x : M) :
    form.val x ≠ 0 := by
  -- `TangentSpace I x` is the model space `E` by definition
  have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  rw [ne_eq, ← SmoothForm.bilinFormAt_eq_zero_iff]
  exact (h x).ne_zero

/-- A smooth two-form is **symplectic** when it is closed and fiberwise nondegenerate. This is the
manifold-level notion of a symplectic form; a symplectic manifold is a manifold carrying one. -/
structure IsSymplectic (form : SmoothTwoForm I M) : Prop where
  /-- A symplectic form is closed. -/
  isClosed : form.IsClosed
  /-- A symplectic form is fiberwise nondegenerate. -/
  isNondegenerate : form.IsNondegenerate

/-- A fiberwise nondegenerate smooth two-form gives a symplectic form on each tangent space. -/
def IsNondegenerate.symplecticFormAt (h : form.IsNondegenerate) (x : M) :
    SymplecticForm (TangentSpace I x) where
  toBilinForm := form.bilinFormAt x
  isAlt := SmoothForm.isAlt_bilinFormAt form x
  nondegenerate := h x

/-- The tangent-space symplectic form evaluates as the original smooth two-form. -/
@[simp]
lemma IsNondegenerate.symplecticFormAt_apply (h : form.IsNondegenerate) (x : M)
    (v w : TangentSpace I x) :
    h.symplecticFormAt x v w = SmoothBundleForm.eval₂ form x v w :=
  SmoothForm.bilinFormAt_apply form x v w

/-- A smooth two-form tames a smooth almost complex structure when
`form_x(v, J_x v) > 0` for every nonzero tangent vector. -/
def Tames (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ (x : M) (v : TangentSpace I x),
    v ≠ 0 → 0 < SmoothBundleForm.eval₂ form x v (J x v)

/-- Tameness is positivity on each nonzero tangent vector and its complex rotation. -/
theorem tames_iff : form.Tames J ↔
    ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < form.eval₂ x v (J x v) :=
  Iff.rfl

/-- A taming form is nonnegative on every tangent vector and its complex rotation, including the
zero vector. -/
theorem Tames.eval₂_nonneg (h : form.Tames J) (x : M) (v : TangentSpace I x) :
    0 ≤ form.eval₂ x v (J x v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (h x v hv).le

/-- Manifold-level tameness is the pointwise linear tameness condition once nondegeneracy has
identified each tangent-space form as a `SymplecticForm`. -/
lemma IsNondegenerate.tames_iff (h : form.IsNondegenerate) :
    form.Tames J ↔ ∀ x, (h.symplecticFormAt x).Tames (J.almostComplexStructureAt x) := by
  constructor <;> intro htame x v hv
  · simpa only [IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using htame x v hv
  · simpa only [IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using htame x v hv

/-- A tame smooth two-form is fiberwise nondegenerate. -/
lemma Tames.isNondegenerate (h : form.Tames J) : form.IsNondegenerate := by
  rw [isNondegenerate_iff_separatingLeft]
  intro x v hv
  by_contra hv0
  exact (h x v hv0).ne' (hv (J x v))

/-- A smooth two-form is invariant under a smooth almost complex structure when applying the
structure in both tangent arguments leaves the form unchanged. -/
def Invariant (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    SmoothBundleForm.eval₂ form x (J x v) (J x w) =
      SmoothBundleForm.eval₂ form x v w

/-- Invariance is preservation of the form on each tangent fibre. -/
theorem invariant_iff : form.Invariant J ↔ ∀ (x : M) (v w : TangentSpace I x),
    form.eval₂ x (J x v) (J x w) = form.eval₂ x v w :=
  Iff.rfl

/-- Apply invariance at a point and two tangent vectors. -/
lemma Invariant.apply (h : form.Invariant J) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ form x (J x v) (J x w) =
      SmoothBundleForm.eval₂ form x v w :=
  h x v w

/-- Compatibility is the conjunction of invariance and tameness. Neither relation is stored in
the smooth two-form or almost complex structure. -/
structure Compatible (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop where
  /-- Applying the almost complex structure in both entries preserves the two-form. -/
  invariant : form.Invariant J
  /-- The two-form is positive on every complex line. -/
  tames : form.Tames J

/-- Compatibility implies fiberwise nondegeneracy. -/
lemma Compatible.isNondegenerate (h : form.Compatible J) : form.IsNondegenerate :=
  h.tames.isNondegenerate

end SmoothTwoForm

end TauCeti

end
