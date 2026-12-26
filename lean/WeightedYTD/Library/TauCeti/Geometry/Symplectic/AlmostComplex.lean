/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.AlmostComplex of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Almost complex structures and compatible symplectic forms

This file records almost complex structures on real modules, symplectic bilinear forms, and the
standard tameness and compatibility predicates between them.

These are the fiberwise definitions used before introducing smooth bundles, almost complex
manifolds, and `J`-holomorphic maps. The smooth manifold layer should reuse these predicates
on tangent fibers rather than restating the linear algebra.

## Main declarations

* `TauCeti.AlmostComplexStructure`: a real-linear endomorphism `J` with `J^2 = -1`.
* `TauCeti.IsComplexLinearMap`: a real-linear map intertwining two almost complex structures.
* `TauCeti.SymplecticForm`: an alternating, nondegenerate real bilinear form.
* `TauCeti.SymplecticForm.apply_smul_add_smul`: evaluation of a symplectic form on the plane
  spanned by two vectors, `TauCeti.SymplecticForm.apply_smul_add_smul_det`: its coefficient
  for the images of the coordinate directions under a linear map of `ℝ × ℝ` is the
  determinant, and `TauCeti.SymplecticForm.exists_apply_eq_one`: existence of a
  hyperbolic partner for every nonzero vector.
* `TauCeti.SymplecticForm.Tames`: the positivity condition `0 < ω v (J v)` for `v ≠ 0`.
* `TauCeti.SymplecticForm.ofTames`: an alternating form `B` with `B v (J v) > 0` for every
  nonzero `v` is a symplectic form, which tames `J` (`TauCeti.SymplecticForm.tames_ofTames`).
* `TauCeti.SymplecticForm.Compatible`: `J`-invariance plus positivity of `ω(·, J ·)`.
* `TauCeti.SymplecticForm.exists_tames_not_compatible`: a tame pair on `ℝ⁴` which is not
  compatible, so taming is strictly weaker than compatibility.
* `TauCeti.AlmostComplexStructure.product`: the standard almost complex structure on
  `V × V`, sending `(x, y)` to `(-y, x)`.
* `TauCeti.cayleyFormula`: the Cayley coordinate expression `-(1 + A B)(1 - A B)⁻¹` in any ring,
  and `TauCeti.AlmostComplexStructure.cayley`: the Cayley transform
  `-(1 + J₀ J)(1 - J₀ J)⁻¹` of `J` relative to `J₀`, which is this expression on endomorphisms.
* `TauCeti.AlmostComplexStructure.bilinForm_apply_left_eq_neg_apply_right` and
  `TauCeti.AlmostComplexStructure.bilinForm_apply_apply_self_eq_zero`: a bilinear form preserved
  by `J` satisfies `g (J v, w) = -g (v, J w)`, and `g (v, J v) = 0` when it is symmetric.
* `TauCeti.AlmostComplexStructure.bilinForm_apply_left_symm`: an alternating form `B` preserved by
  `J` satisfies `B (J v, w) = B (J w, v)`.
* `TauCeti.AlmostComplexStructure.restrict`: the restriction of `J` to a `J`-invariant subspace.
* `TauCeti.AlmostComplexStructure.restrictEigenspace`: the restriction of `J` to an eigenspace of an
  endomorphism commuting with it.
* `TauCeti.AlmostComplexStructure.ofEigenspace`: the almost complex structure on an eigenspace of
  an endomorphism induced by a commuting endomorphism squaring to `-1` there.
* `TauCeti.AlmostComplexStructure.involutive_comp_of_commute`: the composite `σ = J K` of commuting
  almost complex structures is an involution, and on its `-1`- and `1`-eigenspaces `K = J` and
  `K = -J` (`TauCeti.AlmostComplexStructure.restrictEigenspace_neg_one_eq_of_commute`,
  `TauCeti.AlmostComplexStructure.restrictEigenspace_one_eq_neg_of_commute`). A map complex linear
  for two pairs of structures intertwines their composites
  (`TauCeti.IsComplexLinearMap.comp_eq_comp_of_isComplexLinearMap`).
* `TauCeti.IsComplexLinearMap.restrict`: a complex-linear map preserving a `J`-invariant subspace
  restricts to a complex-linear map of the restricted structure.
* `TauCeti.isComplexLinearMap_comp_iff_of_surjective`: along a complex-linear surjection `F`,
  `G ∘ F` is complex-linear exactly when `G` is.
* `TauCeti.IsComplexLinearMap.apply_apply_eq_of_apply_eq`: a complex-linear map acting on `v` by
  `a + b i` acts on `J v` by the same number.
* `TauCeti.SymplecticForm.sq_add_sq_eq_one_of_apply_eq`: complex-linear symplectic maps rotate
  their complex eigenlines by complex numbers of modulus one.
* `TauCeti.SymplecticForm.Invariant.apply_add_apply_eq_zero`: invariance of `ω` under `J` in the
  form `ω (J v) w + ω v (J w) = 0`, which is linear in `J`, and
  `TauCeti.SymplecticForm.Invariant.apply_apply_eq_neg`: `ω (J v) w = -ω v (J w)`.
* `TauCeti.AlmostComplexStructure.tangentSpace J`: the tangent condition `Y J + J Y = 0` for
  variations `Y` of `J`, and `TauCeti.SymplecticForm.compatibleTangentSpace ω J`: the variations
  that are moreover skew-adjoint for `ω`. Among variations anticommuting with `J`, skew-adjointness
  for `ω` is self-adjointness for `ω(·, J ·)`
  (`TauCeti.SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint`). The variations of `J` are
  its complex-antilinear endomorphisms
  (`TauCeti.AlmostComplexStructure.tangentSpace_eq_complexAntilinearMaps`). The smooth
  characterizations of these spaces as velocities of curves of tame, respectively compatible,
  structures are in `TauCeti.Geometry.Symplectic.Cayley.Tangent`.
* `TauCeti.AlmostComplexStructure.add_mul_mul_mem_tangentSpace` and
  `TauCeti.SymplecticForm.Invariant.add_mul_mul_mem_compatibleTangentSpace_of_skew`: averaging an
  endomorphism `Y` with `J Y J` gives a variation of `J`, compatible if `Y` is skew-adjoint for a
  `J`-invariant `ω`; `TauCeti.AlmostComplexStructure.mul_mul_eq_of_mem_tangentSpace`: variations
  are fixed by this averaging.
* `TauCeti.AlmostComplexStructure.exists_mem_tangentSpace_apply_eq` and
  `TauCeti.SymplecticForm.Compatible.exists_mem_compatibleTangentSpace_apply_eq`: variations, and
  for a compatible `J` compatible variations, reach every vector at every nonzero vector. This is
  the pointwise range statement for variations of the almost complex structure in transversality
  arguments (McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, Section 3.2); the
  localized version along a map is in `TauCeti.Geometry.Symplectic.AlmostComplex.Variation`.

The definitions follow the standard conventions in McDuff--Salamon,
*J-holomorphic Curves and Symplectic Topology*, Section 2.2, specialized here to the
pointwise real-linear setting.
-/

public section

namespace TauCeti

open LinearMap

variable {V W X : Type*}

/-- A pointwise almost complex structure is a real-linear endomorphism whose square is `-1`.

This is the fiberwise object underlying an almost complex structure on a real vector bundle or
manifold. Smoothness is deliberately not bundled here: the linear algebra applies separately on each
tangent space. -/
structure AlmostComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The real-linear endomorphism usually denoted `J`. -/
  toLinearMap : V →ₗ[ℝ] V
  /-- The defining identity `J ∘ J = -1`. -/
  square_neg : toLinearMap.comp toLinearMap = -LinearMap.id

namespace AlmostComplexStructure

variable [AddCommGroup V] [Module ℝ V]

instance : CoeFun (AlmostComplexStructure V) fun _ => V → V :=
  ⟨fun J => J.toLinearMap⟩

/-- Applying `J` twice gives `-v`. -/
@[simp]
lemma apply_apply (J : AlmostComplexStructure V) (v : V) : J (J v) = -v := by
  have h := LinearMap.congr_fun J.square_neg v
  simpa using h

/-- A bilinear form preserved by `J` is antisymmetric under moving `J` across:
`g (J v, w) = -g (v, J w)`. -/
theorem bilinForm_apply_left_eq_neg_apply_right (J : AlmostComplexStructure V)
    {g : LinearMap.BilinForm ℝ V} (hgJ : ∀ v w, g (J v) (J w) = g v w) (v w : V) :
    g (J v) w = -g v (J w) := by
  have h := hgJ v (J w)
  rw [apply_apply, map_neg] at h
  rw [← h, neg_neg]

end AlmostComplexStructure

section ComplexLinearMap

variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup X] [Module ℝ X]

/-- A real-linear map is complex-linear with respect to two fixed pointwise
almost complex structures if it intertwines them. -/
@[expose] def IsComplexLinearMap (J : AlmostComplexStructure V) (J' : AlmostComplexStructure W)
    (F : V →ₗ[ℝ] W) : Prop :=
  F.comp J.toLinearMap = J'.toLinearMap.comp F

/-- Rewrite complex-linearity of a real-linear map as the pointwise equation
`F (J v) = J' (F v)`. -/
lemma isComplexLinearMap_iff_apply (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W) (F : V →ₗ[ℝ] W) :
    IsComplexLinearMap J J' F ↔ ∀ v, F (J v) = J' (F v) :=
  LinearMap.ext_iff

end ComplexLinearMap

/-- A symplectic form on a real module is an alternating, nondegenerate bilinear form.

This is the pointwise linear-algebra notion. Closedness of a differential form belongs to the
manifold layer and is not bundled here. -/
structure SymplecticForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying real bilinear form. -/
  toBilinForm : LinearMap.BilinForm ℝ V
  /-- Symplectic forms are alternating. -/
  isAlt : toBilinForm.IsAlt
  /-- Symplectic forms are nondegenerate. -/
  nondegenerate : toBilinForm.Nondegenerate

namespace SymplecticForm

variable [AddCommGroup V] [Module ℝ V]

instance : CoeFun (SymplecticForm V) fun _ => V → V → ℝ :=
  ⟨fun ω v w => ω.toBilinForm v w⟩

/-- A symplectic form vanishes on the diagonal. -/
@[simp]
lemma self_eq_zero (ω : SymplecticForm V) (v : V) : ω v v = 0 :=
  ω.isAlt.self_eq_zero v

/-- A symplectic form is skew-symmetric in the usual additive form. -/
lemma neg_eq (ω : SymplecticForm V) (v w : V) :
    -ω v w = ω w v :=
  ω.isAlt.neg_eq v w

/-- A symplectic form is reflexive as an orthogonality relation. -/
lemma isRefl (ω : SymplecticForm V) : ω.toBilinForm.IsRefl :=
  ω.isAlt.isRefl

/-- `ω` tames `J` if `ω(v, Jv)` is positive on every nonzero vector. -/
@[expose] def Tames (ω : SymplecticForm V) (J : AlmostComplexStructure V) : Prop :=
  ∀ v, v ≠ 0 → 0 < ω v (J v)

/-! ### A tame structure which is not compatible -/

end SymplecticForm

end TauCeti
