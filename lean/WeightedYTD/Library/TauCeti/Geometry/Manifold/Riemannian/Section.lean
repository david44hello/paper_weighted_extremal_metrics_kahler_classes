/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.Section of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.BilinearForm
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

namespace TauCeti.Manifold
end TauCeti.Manifold

/-!
# Riemannian metrics as positive symmetric sections

The native `Bundle.ContMDiffRiemannianMetric` carrier embeds into the vector space of `C^n`
bilinear sections. Its image is exactly the positive-definite symmetric sections when the model
fibre is finite-dimensional. Thus the linear space of sections provides an ambient carrier for
studying spaces of metrics, with no choice of a background metric on the fibres.

`TauCeti.Manifold.positiveDefiniteBilinearSections` is the convex cone of such sections, and
`Bundle.ContMDiffRiemannianMetric.positiveDefiniteSectionEquiv` gives the comparison in both
directions. The reverse construction proves the native bounded-unit-set condition from finite
dimensionality; positivity alone would not suffice in infinite dimensions. The forward map and
convexity do not require finite dimensionality. All results allow boundary charts and arbitrary
regularity `n`.

The same comparison holds in the vector bundle `fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ` of
symmetric bilinear forms, which for the tangent bundle is `Sym²(T*M)`.
`TauCeti.Manifold.positiveDefiniteSymmetricSections` is the convex cone of its positive-definite
`C^n` sections, and `Bundle.ContMDiffRiemannianMetric.positiveDefiniteSymmetricSectionEquiv`
identifies it with the native metrics, through the identification
`TauCeti.Manifold.symmetricBilinearSectionEquiv` of `C^n` sections of the symmetric bundle with
symmetric `C^n` bilinear sections.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable (IB n F V) in
/-- The cone of symmetric `C^n` bilinear sections positive on every nonzero diagonal vector. -/
def positiveDefiniteBilinearSections : Set (BilinearSection IB F V ℝ n) :=
  {b | b ∈ symmetricBilinearSections ∧ ∀ x v, v ≠ 0 → 0 < b x v v}

/-- Membership in the metric cone consists of symmetry and strict diagonal positivity. -/
@[simp]
theorem mem_positiveDefiniteBilinearSections (b : BilinearSection IB F V ℝ n) :
    b ∈ positiveDefiniteBilinearSections IB n F V ↔
      b ∈ symmetricBilinearSections ∧ ∀ x v, v ≠ 0 → 0 < b x v v :=
  Iff.rfl

/-! ### The cone in the bundle of symmetric bilinear forms -/

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.Manifold

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [FiniteDimensional ℝ F]

/-- A positive-definite symmetric section determines a native Riemannian metric.
The bounded-unit-set condition follows from finite dimensionality of the model fibre. -/
def ofPositiveDefiniteSection (b : BilinearSection IB F V ℝ n)
    (hb : b ∈ positiveDefiniteBilinearSections IB n F V) :
    ContMDiffRiemannianMetric IB n F V where
  inner := b
  symm := (mem_symmetricBilinearSections _).1 hb.1
  pos := hb.2
  isVonNBounded x := by
    let e := VectorBundle.continuousLinearEquivAt ℝ F V x
    let : IsNormableSpace ℝ (V x) := e.isNormableSpace
    let c := (b x).bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
    have hc : Bornology.IsVonNBounded ℝ {v : F | c v v < 1} :=
      c.isVonNBounded_setOf_lt_one_of_pos fun v hv ↦ hb.2 x (e.symm v) (by simpa using hv)
    refine (hc.image e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    exact ⟨e v, by simpa [c] using hv, by simp⟩
  contMDiff := b.contMDiff

@[simp]
theorem ofPositiveDefiniteSection_inner (b : BilinearSection IB F V ℝ n)
    (hb : b ∈ positiveDefiniteBilinearSections IB n F V) (x : B) (v w : V x) :
    (ofPositiveDefiniteSection b hb).inner x v w = b x v w :=
  (rfl)

end Bundle.ContMDiffRiemannianMetric
