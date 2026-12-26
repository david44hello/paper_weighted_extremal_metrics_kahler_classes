/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Density.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.LinearAlgebra.Density.Orientation
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Rough densities on manifolds and the density of an oriented top form

A rough density of degree `m` on a manifold assigns to each point a density of degree `m` on
its tangent space, with no regularity in the base point; in top degree these are sections of
the density line bundle `TauCeti.DensityBundle`. On an oriented manifold, a top form `φ`
determines the rough density `φ.toDensity o`. At each point it agrees with `φ` on positively
oriented bases of the tangent space and with `-φ` on negatively oriented ones. It is additive
and homogeneous in `φ`, negated by reversing the orientation, and determines `φ` once the
orientation is fixed. This is the comparison through which oriented integration of top forms
becomes a special case of the orientation-free integration of densities.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16,
  Densities.
-/

public section

noncomputable section

open Module

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A rough density of degree `m`: a density of degree `m` on each tangent space, with no
regularity in the base point. -/
abbrev RoughDensity (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (m : ℕ) : Type _ :=
  (x : M) → Density (TangentSpace I x) m

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {m : ℕ}

namespace RoughForm

/-- The density of a top form on an oriented manifold: at each point, the density of the
form with respect to the tangent orientation. -/
def toDensity (φ : RoughForm I M ℝ m) (o : Manifold.Orientation I M (Fin m)) :
    RoughDensity I M m := fun x ↦
  haveI := o.fact_finrank_tangentSpace x
  (φ x).toAlternatingMap.toDensity (o.orientationAt x)

/-- The density of a top form on a basis of a tangent space is the value of the form, weighted by
the sign of the basis relative to the tangent orientation. -/
theorem toDensity_apply_basis (φ : RoughForm I M ℝ m) (o : Manifold.Orientation I M (Fin m))
    (x : M) (b : Basis (Fin m) ℝ (TangentSpace I x)) :
    φ.toDensity o x b = ((o.orientationAt x).signBasis b : ℝ) * φ x b :=
  have := o.fact_finrank_tangentSpace x
  AlternatingMap.toDensity_apply_basis (φ x).toAlternatingMap (o.orientationAt x) b

/-- The density of a top form multiplied pointwise by a function is the density multiplied
pointwise by that function. -/
@[simp]
theorem toDensity_fun_smul (f : M → ℝ) (φ : RoughForm I M ℝ m)
    (o : Manifold.Orientation I M (Fin m)) :
    RoughForm.toDensity (fun x ↦ f x • φ x) o = fun x ↦ f x • φ.toDensity o x := by
  funext x
  have := o.fact_finrank_tangentSpace x
  simp only [toDensity, ContinuousAlternatingMap.toAlternatingMap_smul,
    AlternatingMap.toDensity_smul]

/-- The density of a top form has the topological support of the form. -/
@[simp]
theorem tsupport_toDensity (o : Manifold.Orientation I M (Fin m)) (φ : RoughForm I M ℝ m) :
    _root_.tsupport (α := Density E m) (φ.toDensity o) =
      _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ := by
  have h (x : M) : φ.toDensity o x = 0 ↔ φ x = 0 := by
    let c : Basis (Fin m) ℝ (TangentSpace I x) :=
      finBasisOfFinrankEq ℝ _ (o.fact_finrank_tangentSpace x).out
    rw [← Density.apply_basis_eq_zero_iff _ c, φ.toDensity_apply_basis o x c,
      mul_eq_zero_iff_left (Int.cast_ne_zero.mpr (Units.ne_zero _)),
      ContinuousAlternatingMap.map_basis_eq_zero_iff]
  unfold _root_.tsupport
  congr 1
  ext x
  -- Membership in a support is the negated vanishing condition.
  exact not_congr (h x)

end RoughForm

end TauCeti
