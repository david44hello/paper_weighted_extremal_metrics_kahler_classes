/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DeRham.DegreeZero of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Homotopy.LocallyContractible

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# De Rham cohomology in degree zero

A `0`-form is a function, and its exterior derivative is the differential of that function.
A differentiable function has zero differential exactly when it is locally constant, so the
closed smooth `0`-forms are the locally constant real functions. Since there are no exact forms
in degree zero, this identifies `H⁰_dR(M)` with `LocallyConstant M ℝ`; on a connected manifold
it is one-dimensional, and in general its dimension is the number of connected components.

On a preconnected noncompact manifold a locally constant function is constant, and a nonzero
constant does not have compact support, so compactly supported cohomology `H⁰_c(M)` vanishes.

Everything holds on `C²` manifolds with boundary or corners, without finite dimensionality,
separation or completeness hypotheses on the model.

## Main declarations

* `TauCeti.mem_closedForms_zero_iff`: a smooth `0`-form is closed exactly when its
  function is locally constant.
* `TauCeti.mextDerivₗ_ofFunction_const`: the differential of a constant function vanishes.
* `TauCeti.closedFormsZeroEquiv`: closed smooth `0`-forms are locally constant functions.
* `TauCeti.deRhamCohomologyZeroEquiv`: `H⁰_dR(M) ≃ₗ[ℝ] LocallyConstant M ℝ`.
* `TauCeti.deRhamCohomology.const`: the degree-zero class of a constant real function.
* `TauCeti.deRhamCohomology.exists_eq_const`: on a preconnected manifold, every degree-zero
  class is constant.
* `TauCeti.deRhamCohomology.const_injective`: on a nonempty manifold, distinct constants have
  distinct degree-zero classes.
* `TauCeti.finrank_deRhamCohomology_zero_eq_natCard_connectedComponents`: `H⁰_dR(M)` has
  dimension the number of connected components of `M` (both sides are `0` when there are
  infinitely many).
* `TauCeti.finrank_deRhamCohomology_zero`: `H⁰_dR(M)` has dimension one when `M` is connected.
* `TauCeti.finrank_deRhamCohomology_zero_of_discreteTopology`: on a discrete manifold,
  `finrank ℝ H⁰_dR(M) = Nat.card M`, so `H⁰_dR(M)` has dimension the number of points when `M` is
  finite (both sides are `0` when `M` is infinite).
* `TauCeti.mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const`: a function constant outside
  a compact closed set has compactly supported exact differential.
* `TauCeti.subsingleton_compactlySupportedDeRhamCohomology_zero`: `H⁰_c(M) = 0` when `M` is
  preconnected and noncompact.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, cohomology in
  degree zero, and section *Cohomology with Compact Support*.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- A smooth real `0`-form is closed exactly when its function is locally constant. -/
theorem mem_closedForms_zero_iff (φ : SmoothForm I M ℝ 0) :
    φ ∈ closedForms I M 0 ↔ IsLocallyConstant fun x ↦ φ.val x 0 := by
  have hφ : IsSmoothForm I ∞ (RoughForm.ofFunction I fun x ↦ φ.val x 0) := by
    rw [← RoughForm.eq_ofFunction, isSmoothForm_def]
    exact φ.contMDiff
  have h := mextDeriv_ofFunction_eq_zero_iff
    ((isSmoothForm_ofFunction_iff.mp hφ).mdifferentiable (by simp))
  rwa [← RoughForm.eq_ofFunction, ← mem_closedForms] at h

end TauCeti
