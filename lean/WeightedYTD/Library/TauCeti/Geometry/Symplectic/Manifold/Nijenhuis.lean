/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.Nijenhuis of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.LieBracket
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Flat.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The Nijenhuis tensor of a smooth almost complex structure

For a smooth almost complex structure `J` on a finite-dimensional manifold, the Nijenhuis
expression on vector fields is
`N_J(X, Y) = [JX, JY] - [X, Y] - J[JX, Y] - J[X, JY]`,
with Mathlib's Lie bracket `VectorField.mlieBracket`. It is linear over differentiable functions
in each argument, so on vector fields differentiable at `x` it is a tensor: its value at `x`
depends only on `X x` and `Y x`. This file constructs that tensor as a continuous bilinear map on
each tangent space, through Mathlib's tensoriality criterion `TensorialAt.mkHom₂`, and proves its
basic algebraic identities. The construction follows Mathlib's torsion tensor
`IsCovariantDerivativeOn.torsion`.

The Nijenhuis tensor is the obstruction to integrability of `J`: the Newlander–Nirenberg
theorem says that, on a manifold without boundary, `J` comes from a complex atlas exactly when it
vanishes. Its vanishing is
equivalent to involutivity of the `±i` eigenbundles of `J` in the complexified tangent bundle,
and it controls the components of the exterior derivative outside the bidegrees `(1,0)` and
`(0,1)`. The identities `N_J(Jv, w) = -J N_J(v, w)` proved here are the real form of the type
statement that `N_J` maps two `(0,1)` vectors to a `(1,0)` vector. Extended complex-bilinearly to
the complexified tangent spaces `ℂ ⊗[ℝ] T_x M`, the tensor indeed maps two vectors of type `(0,1)`
to a vector of type `(1,0)`, two vectors of type `(1,0)` to a vector of type `(0,1)`, and vanishes
on a vector of type `(1,0)` and one of type `(0,1)`; on parts of real tangent vectors,
`N_J(v^(0,1), w^(0,1)) = N_J(v, w)^(1,0)`.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.nijenhuis`: the Nijenhuis tensor at a point.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply`: its value on differentiable vector
  fields is the Nijenhuis expression in Lie brackets.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_zero_iff`: the tensor vanishes exactly
  when `[JX, JY] = [X, Y] + J[JX, Y] + J[X, JY]` for all differentiable vector fields.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_antisymm`: skew-symmetry.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply_left`,
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply_right`,
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply_both`: anti-commutation with `J` in each
  argument, and sign reversal under applying `J` to both arguments.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_neg`: `-J` has the same Nijenhuis tensor.
* `SmoothAlmostComplexStructure.baseChange_nijenhuis_antiholomorphicPart_antiholomorphicPart`,
  `SmoothAlmostComplexStructure.baseChange_nijenhuis_holomorphicPart_holomorphicPart`:
  `N_J(v^(0,1), w^(0,1)) = N_J(v, w)^(1,0)` and `N_J(v^(1,0), w^(1,0)) = N_J(v, w)^(0,1)` for the
  complex-bilinear extension to the complexified tangent space.
* `TauCeti.SmoothAlmostComplexStructure.baseChange_nijenhuis_mem_eigenspace_neg_of_mem_left`,
  `SmoothAlmostComplexStructure.baseChange_nijenhuis_eq_zero_of_mem_eigenspace_I_of_mem_neg_I`
  and their companions: the type identities of the complex-bilinear extension on the eigenspaces
  `T^(1,0)_x M` and `T^(0,1)_x M` of the complexified `J`.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply_eq_fderivWithin_inChart`: the Nijenhuis
  tensor through the derivative of `J` read in a chart,
  `N_J(v, w) = A (J v) w + A v (J w) - A (J w) v - A w (J v)`. The proof evaluates the Lie
  brackets of the vector fields with constant coordinates in that chart and of their images
  under `J`.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_fderiv`: on a vector space, compute the
  tensor from a local formula for `J` using real derivatives and Mathlib's bracket sign.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_model_eq_zero_iff`: on a vector space,
  tensor vanishing is equivalent to pointwise vanishing in the model-space instances.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_const`: a constant almost complex structure on
  a vector space has vanishing Nijenhuis tensor.
* `TauCeti.AlmostComplexStructure.nijenhuis_constSmooth`: the same for the constant structure
  `AlmostComplexStructure.constSmooth` of a pointwise almost complex structure.

## Conventions

The tensor is normalised as `N_J(X, Y) = [JX, JY] - [X, Y] - J[JX, Y] - J[X, JY]`, with no factor
`1/4` (some sources use `N_J / 4` instead). The normalisation and the overall sign vary between
sources. Kobayashi and Nomizu define `N(X, Y) = 2 {[JX, JY] - [X, Y] - J[X, JY] - J[JX, Y]}`, which
is twice `N_J` here, and the opposite overall sign `[X, Y] + J[JX, Y] + J[X, JY] - [JX, JY]` is also
in common use. Statements about `N_J`, in this file and downstream, refer to this normalisation and
change accordingly under the others: for instance, for a one-form `α` of type `(1,0)`, the
`(0,2)`-part of `dα` is `α ∘ N_J / 4`
(`TauCeti.SmoothForm.IsOfType.typeProjection_zero_two_mextDerivₗ_apply`, in
`TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis`). The vanishing of the tensor does not
depend on the convention.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
* Shoshichi Kobayashi and Katsumi Nomizu, *Foundations of Differential Geometry, Volume II*,
  Wiley, 1969, Chapter IX, Section 2.
-/

public noncomputable section

open FiberBundle VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) {x : M}

/-- The Nijenhuis expression `[JX, JY] - [X, Y] - J[JX, Y] - J[X, JY]` on vector fields, as a bare
function. Use the tensor `SmoothAlmostComplexStructure.nijenhuis` instead. -/
private def nijenhuisAux (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x - mlieBracket I X Y x -
    J x (mlieBracket I (fun y ↦ J y (X y)) Y x) - J x (mlieBracket I X (fun y ↦ J y (Y y)) x)

private lemma nijenhuisAux_swap (X Y : Π x : M, TangentSpace I x) :
    J.nijenhuisAux X Y x = -J.nijenhuisAux Y X x := by
  simp only [nijenhuisAux]
  rw [mlieBracket_swap_apply (V := fun y ↦ J y (X y)), mlieBracket_swap_apply (V := X),
    mlieBracket_swap_apply (V := fun y ↦ J y (X y)) (W := Y),
    mlieBracket_swap_apply (V := X) (W := fun y ↦ J y (Y y)), map_neg, map_neg]
  abel

/-- `J` preserves vector fields differentiable at `x`, in the form used by the Lie bracket
lemmas. -/
private lemma mdifferentiableAt_apply_field {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) : MDiffAt (T% (fun y ↦ J y (X y))) x :=
  J.mdifferentiableAt_apply hX

section Complete

variable [CompleteSpace E]

private theorem nijenhuisAux_tensorial₁ (Y : Π x : M, TangentSpace I x) :
    TensorialAt I E (J.nijenhuisAux · Y x) x where
  smul {f X} hf hX := by
    have hJX := J.mdifferentiableAt_apply_field hX
    have hJfX : (fun y ↦ J y ((f • X) y)) = f • fun y ↦ J y (X y) := by
      ext y
      simp
    simp only [nijenhuisAux, hJfX, mlieBracket_smul_left hf hX, mlieBracket_smul_left hf hJX,
      map_add, map_smul, apply_apply]
    module
  add {X X'} hX hX' := by
    have hJX := J.mdifferentiableAt_apply_field hX
    have hJX' := J.mdifferentiableAt_apply_field hX'
    have hJXX' : (fun y ↦ J y ((X + X') y)) = (fun y ↦ J y (X y)) + fun y ↦ J y (X' y) := by
      ext y
      simp
    simp only [nijenhuisAux, hJXX', mlieBracket_add_left hX hX', mlieBracket_add_left hJX hJX',
      map_add]
    abel

private theorem nijenhuisAux_tensorial₂ (X : Π x : M, TangentSpace I x) :
    TensorialAt I E (J.nijenhuisAux X · x) x where
  smul {f Y} hf hY := by
    rw [J.nijenhuisAux_swap X, (J.nijenhuisAux_tensorial₁ X).smul hf hY,
      J.nijenhuisAux_swap Y X]
    simp
  add {Y Y'} hY hY' := by
    rw [J.nijenhuisAux_swap X, (J.nijenhuisAux_tensorial₁ X).add hY hY',
      J.nijenhuisAux_swap Y X, J.nijenhuisAux_swap Y' X]
    abel

end Complete

variable [FiniteDimensional ℝ E]

/-- The Nijenhuis tensor of a smooth almost complex structure `J` at a point `x`: the continuous
bilinear map on `T_x M` whose value on the values at `x` of differentiable vector fields `X` and
`Y` is `[JX, JY] - [X, Y] - J[JX, Y] - J[X, JY]` at `x` (`nijenhuis_apply`). -/
def nijenhuis (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  TensorialAt.mkHom₂ (J.nijenhuisAux · · x) x
    (fun Y _ ↦ J.nijenhuisAux_tensorial₁ Y) (fun X _ ↦ J.nijenhuisAux_tensorial₂ X)

private lemma nijenhuis_apply_eq_nijenhuisAux {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    J.nijenhuis x (X x) (Y x) = J.nijenhuisAux X Y x :=
  TensorialAt.mkHom₂_apply _ _ hX hY

/-- On vector fields differentiable at `x`, the Nijenhuis tensor is
`N_J(X, Y) = [JX, JY] - [X, Y] - J[JX, Y] - J[X, JY]`. -/
theorem nijenhuis_apply {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    J.nijenhuis x (X x) (Y x) =
      mlieBracket I (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x - mlieBracket I X Y x -
        J x (mlieBracket I (fun y ↦ J y (X y)) Y x) -
        J x (mlieBracket I X (fun y ↦ J y (Y y)) x) :=
  J.nijenhuis_apply_eq_nijenhuisAux hX hY

/-- Tangent vectors at `x` are values at `x` of vector fields differentiable there, so statements
about the Nijenhuis tensor at `x` reduce to statements about the Nijenhuis expression. -/
private lemma nijenhuis_apply_extend (v w : TangentSpace I x) :
    J.nijenhuis x v w = J.nijenhuisAux (extend E v) (extend E w) x := by
  unfold nijenhuis
  apply TensorialAt.mkHom₂_apply_eq_extend

/-- The Nijenhuis tensor vanishes everywhere exactly when
`[JX, JY] = [X, Y] + J[JX, Y] + J[X, JY]` for all vector fields differentiable at the point. -/
theorem nijenhuis_eq_zero_iff :
    J.nijenhuis = 0 ↔ ∀ {X Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
        mlieBracket I (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x =
          mlieBracket I X Y x + J x (mlieBracket I (fun y ↦ J y (X y)) Y x) +
            J x (mlieBracket I X (fun y ↦ J y (Y y)) x) := by
  constructor
  · intro h X Y x hX hY
    have h' := J.nijenhuis_apply hX hY
    rw [h, Pi.zero_apply, zero_apply, zero_apply] at h'
    rw [← sub_eq_zero, ← sub_sub, ← sub_sub, ← h']
  · intro h
    ext x v w
    rw [nijenhuis_apply_extend, nijenhuisAux,
      h (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)]
    simp only [Pi.zero_apply, zero_apply]
    abel

/-! ### Type identities on the complexified tangent space

Extend the Nijenhuis tensor complex-bilinearly to the complexification `ℂ ⊗[ℝ] T_x M`. By its
anti-commutation with `J` in each argument, it maps two vectors of type `(0,1)` to a vector of
type `(1,0)` and two vectors of type `(1,0)` to a vector of type `(0,1)`, and it vanishes on a
vector of type `(1,0)` and one of type `(0,1)`. On the `(0,1)`- and `(1,0)`-parts of real
tangent vectors, `N_J(v^(0,1), w^(0,1)) = N_J(v, w)^(1,0)` and
`N_J(v^(1,0), w^(1,0)) = N_J(v, w)^(0,1)`. -/

end SmoothAlmostComplexStructure

end TauCeti
