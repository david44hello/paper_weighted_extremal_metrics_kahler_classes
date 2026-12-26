/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DeRham.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Basic
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.OfAssociative

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The de Rham complex and its cohomology

The exterior derivative on smooth real-valued forms defines the nonnegative de Rham cochain
complex. Its cohomology is Mathlib's categorical homology, with a concrete linear class map from
closed forms, `HomologicalComplex.moduleCatHomologyClass` of their inclusion. This map is
surjective and its kernel consists exactly of exact forms; exact forms in degree zero are zero,
and exact one-forms are differentials of smooth real functions.
On a manifold modelled on a finite-dimensional space every alternating form of degree above the
dimension is zero, so de Rham cohomology vanishes there, and every top form on an oriented
manifold is closed (`TauCeti.mem_closedForms_top`).

The construction applies to manifolds of class `C²` with corners and does not require finite
dimensionality, separation, or completeness of the model space.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17.
* Mathlib's `CochainComplex.of` provides the complex.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

variable (M) in
/-- The submodule of smooth forms whose exterior derivative vanishes. -/
def closedForms (k : ℕ) : Submodule ℝ (SmoothForm I M ℝ k) :=
  LinearMap.ker (mextDerivₗ I (F := ℝ) k)

/-- A smooth form is closed precisely when its exterior derivative vanishes. -/
@[simp]
theorem mem_closedForms {k : ℕ} (φ : SmoothForm I M ℝ k) :
    φ ∈ closedForms I M k ↔ mextDeriv φ.val = 0 := by
  simp only [closedForms, LinearMap.mem_ker, ← Subtype.val_inj, mextDerivₗ_apply,
    Submodule.coe_zero]

/-- A smooth form is closed precisely when its exterior derivative, as a smooth form, vanishes. -/
theorem mem_closedForms_iff_mextDerivₗ_eq_zero {k : ℕ} (φ : SmoothForm I M ℝ k) :
    φ ∈ closedForms I M k ↔ mextDerivₗ I (F := ℝ) k φ = 0 :=
  LinearMap.mem_ker

variable (M) in
/-- Exact forms are exterior derivatives of smooth forms in positive degree, and zero in
 degree zero. -/
def exactForms : (k : ℕ) → Submodule ℝ (SmoothForm I M ℝ k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (mextDerivₗ I (F := ℝ) k)

/-- There are no nonzero exact forms in degree zero. -/
@[simp]
theorem exactForms_zero : exactForms I M 0 = ⊥ := (rfl)

/-- In positive degree, exact forms are the range of the exterior derivative. -/
@[simp]
theorem exactForms_succ (k : ℕ) :
    exactForms I M (k + 1) = LinearMap.range (mextDerivₗ I (F := ℝ) k) := (rfl)

/-- An exact smooth form is closed. -/
theorem exactForms_le_closedForms (k : ℕ) : exactForms I M k ≤ closedForms I M k := by
  cases k with
  | zero => simp
  | succ k =>
    exact LinearMap.range_le_ker_iff.mpr (mextDerivₗ_comp_mextDerivₗ I (F := ℝ) k)

end TauCeti
