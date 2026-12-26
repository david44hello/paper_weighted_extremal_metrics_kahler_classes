/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Orientation.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Lift
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Orientations of manifolds with corners

A manifold orientation is a source-indexed orientation lift modulo simultaneous reversal of its
model orientation and all chart signs. It induces an actual, locally constant orientation of the
tangent bundle. This definition includes boundary and corner points.
Orientability records existence; every model with corners is orientable.

Reindexing along an equivalence of index types (`TauCeti.Manifold.Orientation.reindex`) reindexes
every tangent orientation. It compares orientations indexed by `Fin (m + n)` and `Fin (n + m)`,
such as the products of two oriented manifolds taken in either order.

Orientability records existence; every model with corners is orientable, and
`TauCeti.Manifold.Orientation.congrModel` casts manifold orientations along an equality of models.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- An orientation of a manifold, including its boundary and corners. -/
def Orientation (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (ι : Type*) [Fintype ι] : Type _ :=
  Quotient (OrientationLift.setoid (I := I) (M := M) (ι := ι))

namespace Orientation

variable {I}

/-- The orientation represented by a lift. -/
def mk (o : OrientationLift I M ι) : Orientation I M ι := Quotient.mk _ o

/-- Two lifts represent the same orientation exactly when they agree or differ by the
simultaneous reversal of model orientation and source signs. -/
theorem mk_eq_mk_iff (a b : OrientationLift I M ι) :
    mk a = mk b ↔ a = b ∨ a = b.flip := by
  constructor
  · intro h
    have hr := Quotient.exact h
    rcases (OrientationLift.setoid_rel a b).mp hr with h | h
    · exact .inl h.symm
    · exact .inr (by rw [h, OrientationLift.flip_flip])
  · rintro (rfl | rfl)
    · rfl
    · apply Quotient.sound
      apply (OrientationLift.setoid_rel b.flip b).mpr
      exact .inr b.flip_flip.symm

/-- Define a function on orientations from a function on lifts invariant under diagonal flip. -/
def lift {α : Sort*} (f : OrientationLift I M ι → α)
    (hflip : ∀ l, f l.flip = f l) : Orientation I M ι → α :=
  Quotient.lift f (fun a b h ↦ by
    rcases (OrientationLift.setoid_rel a b).mp h with rfl | rfl
    · rfl
    · exact (hflip a).symm)

/-- Every manifold orientation has a source-indexed lift. -/
theorem exists_lift (o : Orientation I M ι) : ∃ l : OrientationLift I M ι, mk l = o :=
  Quotient.inductionOn o fun l ↦ ⟨l, rfl⟩

/-- Every manifold orientation has a lift with any prescribed model orientation, obtained by
flipping an arbitrary lift if necessary. -/
theorem exists_lift_modelOrientation_eq (o : Orientation I M ι)
    (m : _root_.Orientation ℝ E ι) :
    ∃ l : OrientationLift I M ι, mk l = o ∧ l.modelOrientation = m := by
  obtain ⟨l, rfl⟩ := o.exists_lift
  rcases _root_.Orientation.eq_or_eq_neg l.modelOrientation m
    (Nat.card_eq_fintype_card.trans l.card_eq) with h | h
  · exact ⟨l, rfl, h⟩
  · exact ⟨l.flip, (mk_eq_mk_iff _ _).mpr (.inr rfl), by
      rw [OrientationLift.flip_modelOrientation, h]
      exact _root_.neg_neg m⟩

/-- Prove a property of orientations by proving it for every source-indexed lift. -/
@[elab_as_elim]
theorem inductionOn {p : Orientation I M ι → Prop} (o : Orientation I M ι)
    (h : ∀ l : OrientationLift I M ι, p (mk l)) : p o :=
  Quotient.inductionOn o h

/-- The index type has the dimension of the model space. -/
theorem card_eq (o : Orientation I M ι) : Fintype.card ι = Module.finrank ℝ E :=
  Quotient.inductionOn o OrientationLift.card_eq

/-- The tangent space has the dimension encoded by the orientation index. -/
theorem finrank_tangentSpace_eq (o : Orientation I M ι) (x : M) :
    Module.finrank ℝ (TangentSpace I x) = Fintype.card ι :=
  (TauCeti.finrank_tangentSpace (I := I) x).trans o.card_eq.symm

/-- The orientation index supplies the tangent-space finrank as a `Fact` instance. -/
theorem fact_finrank_tangentSpace {m : ℕ} (o : Orientation I M (Fin m)) (x : M) :
    Fact (Module.finrank ℝ (TangentSpace I x) = m) :=
  ⟨by simpa using o.finrank_tangentSpace_eq x⟩

/-- Reindex a manifold orientation along an equivalence of index types. -/
def reindex {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (o : Orientation I M ι) : Orientation I M ι' :=
  lift (fun l ↦ mk (l.reindex e)) (fun l ↦ by
    rw [OrientationLift.reindex_flip]
    exact (mk_eq_mk_iff _ _).mpr (.inr rfl)) o

@[simp]
theorem reindex_mk {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (o : OrientationLift I M ι) :
    (mk o).reindex e = mk (o.reindex e) := (rfl)

/-- Reindexing along the identity equivalence does not change an orientation. -/
@[simp]
theorem reindex_refl (o : Orientation I M ι) : o.reindex (Equiv.refl ι) = o := by
  induction o using Orientation.inductionOn with | h l =>
    rw [reindex_mk]
    congr 1
    ext α x <;> simp

variable [IsManifold I 1 M]

/-- The induced orientation of the tangent bundle. -/
def toVectorBundleOrientation (o : Orientation I M ι) :
    TauCeti.VectorBundleOrientation E (TangentSpace I : M → Type _) ι :=
  lift OrientationLift.toVectorBundleOrientation (fun l ↦ by
    ext x
    simpa only [OrientationLift.toVectorBundleOrientation_apply] using l.orientationAt_flip x) o

@[simp]
theorem toVectorBundleOrientation_mk (o : OrientationLift I M ι) :
    (mk o).toVectorBundleOrientation = o.toVectorBundleOrientation := (rfl)

end Orientation

variable [IsManifold I 1 M]

variable {I}

namespace Orientation

/-- The orientation of a tangent space induced by a manifold orientation. -/
def orientationAt (o : Orientation I M ι) (x : M) :
    _root_.Orientation ℝ (TangentSpace I x) ι := o.toVectorBundleOrientation x

/-- Evaluation of the tangent-bundle interpretation is the manifold's tangent orientation. -/
@[simp]
theorem toVectorBundleOrientation_apply (o : Orientation I M ι) (x : M) :
    o.toVectorBundleOrientation x = o.orientationAt x := (rfl)

/-- The tangent orientation of a represented manifold orientation is the representative's
intrinsic tangent orientation, including at boundary and corner points. -/
@[simp]
theorem orientationAt_mk (o : OrientationLift I M ι) (x : M) :
    orientationAt (Orientation.mk o) x = o.orientationAt x := by
  simp only [orientationAt, Orientation.toVectorBundleOrientation_mk,
    OrientationLift.toVectorBundleOrientation_apply]

/-- Reindexing a manifold orientation reindexes each of its tangent orientations. -/
@[simp]
theorem orientationAt_reindex {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (o : Orientation I M ι)
    (x : M) :
    orientationAt (o.reindex e) x =
      _root_.Orientation.reindex ℝ (TangentSpace I x) e (orientationAt o x) := by
  induction o using Orientation.inductionOn with | h l =>
    rw [reindex_mk, orientationAt_mk, orientationAt_mk, OrientationLift.orientationAt_reindex]

/-- A manifold orientation is determined by its actual tangent orientations. -/
@[ext]
theorem ext {o o' : Orientation I M ι}
    (h : ∀ x, orientationAt o x = orientationAt o' x) : o = o' := by
  induction o using Orientation.inductionOn with | _ a =>
    induction o' using Orientation.inductionOn with | _ b =>
      simp only [orientationAt_mk] at h
      exact (mk_eq_mk_iff a b).mpr (OrientationLift.eq_or_eq_flip_of_orientationAt h)

/-- Construct a manifold orientation from a locally constant orientation of its tangent bundle.
The choice of model orientation affects only its representative lift. -/
def ofVectorBundleOrientation (model : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E)
    (o : TauCeti.VectorBundleOrientation E (TangentSpace I : M → Type _) ι) :
    Orientation I M ι := mk (OrientationLift.ofVectorBundleOrientation model hι o)

@[simp]
theorem orientationAt_ofVectorBundleOrientation (model : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E)
    (o : TauCeti.VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (x : M) :
    orientationAt (ofVectorBundleOrientation model hι o) x = o x := by
  simp only [ofVectorBundleOrientation, orientationAt, toVectorBundleOrientation_mk,
    OrientationLift.toVectorBundleOrientation_apply,
    OrientationLift.orientationAt_ofVectorBundleOrientation]

/-- The constant orientation of a model with corners. -/
def model (o : _root_.Orientation ℝ E ι) (hι : Fintype.card ι = Module.finrank ℝ E) :
    Orientation I H ι := mk (OrientationLift.ofHasGroupoid (I := I) (M := H) o hι)

/-- The constant model orientation is represented by its actual constant orientation lift. -/
theorem model_eq_mk (o : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E) :
    model (I := I) o hι = mk (OrientationLift.ofHasGroupoid (I := I) (M := H) o hι) := (rfl)

@[simp]
theorem orientationAt_model (o : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E) (x : H) :
    orientationAt (model (I := I) o hι) x = o := by
  simp only [model, orientationAt, toVectorBundleOrientation_mk,
    OrientationLift.toVectorBundleOrientation_apply, OrientationLift.orientationAt_ofHasGroupoid]
  -- The tangent space of the model uses its model-space scalar structure.
  rfl

end Orientation
end TauCeti.Manifold

