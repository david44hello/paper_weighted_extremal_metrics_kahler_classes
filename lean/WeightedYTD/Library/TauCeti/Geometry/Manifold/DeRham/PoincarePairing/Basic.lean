/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.Wedge
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.CategoryTheory.Limits.Lattice
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Atlas
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.TopForm
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integration on compactly supported cohomology and the Poincaré pairing

On an oriented boundaryless manifold, Stokes' theorem says that the exterior derivative of a
compactly supported form integrates to zero. Hence integration of compactly supported closed
top forms descends to a linear map `∫_M : H^n_c(M) → ℝ` on compactly supported de Rham
cohomology, computed on classes by integrating a representative.

Composing it with the wedge product `H^k_dR(M) → H^l_c(M) → H^(k+l)_c(M)` gives the Poincaré
pairing `⟨[φ], [ψ]⟩ = ∫_M φ ∧ ψ` between de Rham cohomology and compactly supported de Rham
cohomology in complementary degrees `k + l = n`. Poincaré duality asserts that this pairing
identifies `H^k_dR(M)` with the dual of `H^l_c(M)`; it is proved in
`TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality` (`TauCeti.bijective_poincarePairing`).

Both maps need the manifold to be boundaryless. On `M = [0, 1]` the form `dx` is exact, yet the
representative formula pairs it with the class of the constant function `1` to give
`∫₀¹ dx = 1`; integration does not descend to cohomology there.

## Main definitions and results

* `TauCeti.integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms`: on a boundaryless
  manifold, the exterior derivative of a compactly supported form integrates to zero.
* `TauCeti.integralTopForm_eq_zero_of_mem_exactForms`: on a compact boundaryless manifold, every
  exact top form integrates to zero.
* `TauCeti.integralTopForm_wedge_eq_zero_of_mem_exactForms`: the wedge of an exact form with a
  compactly supported closed form integrates to zero.
* `TauCeti.integralTopForm_add_of_mem_compactlySupportedForms` and
  `TauCeti.integralTopForm_sub_of_mem_compactlySupportedForms`: the integral is additive on
  compactly supported smooth top forms.
* `TauCeti.integralTopForm_wedge_sub_left`: wedging with a fixed compactly supported form and
  integrating is additive in the other form, `∫ (A - B) ∧ θ = ∫ A ∧ θ - ∫ B ∧ θ`.
* `TauCeti.integralTopForm_wedge_eq_of_sub_mem_exactForms`: forms whose difference is exact have
  the same pairing `∫ A ∧ φ = ∫ B ∧ φ` with a compactly supported closed form `φ`.
* `TauCeti.integralTopForm_cast_mextDerivₗ_wedge`: integration by parts,
  `∫ dα ∧ a = -(-1)^k ∫ α ∧ da` for a compactly supported form `a`.
* `TauCeti.integralTopForm_wedge_extendByZero`: for open subsets `U ≤ W`,
  `∫_W φ ∧ ext ψ = ∫_U φ|_U ∧ ψ`, from `φ ∧ ext ψ = ext (φ|_U ∧ ψ)`
  (`TauCeti.RoughForm.extendByZero_mpullback_inclusion_wedge`).
* `TauCeti.compactlySupportedDeRhamCohomology.integral`: integration `H^n_c(M) → ℝ`, computed on
  classes by `TauCeti.compactlySupportedDeRhamCohomology.integral_mk`.
* `TauCeti.compactlySupportedDeRhamCohomology.integral_extendByZero` and
  `TauCeti.compactlySupportedDeRhamCohomology.integral_extendByZeroTop`: integration commutes with
  extension by zero `H^n_c(U) → H^n_c(W)` along open subsets `U ≤ W`, and with extension by zero
  `H^n_c(U) → H^n_c(M)` into the whole manifold.
* `TauCeti.compactlySupportedDeRhamCohomology.integral_map_diffeomorph`: integration is
  preserved by orientation-preserving diffeomorphisms.
* `TauCeti.deRhamCohomology.integral`: integration `H^n_dR(M) → ℝ` on a compact manifold, where
  the comparison map `H^n_c(M) → H^n_dR(M)` is bijective, computed on classes by
  `TauCeti.deRhamCohomology.integral_mk`.
* `TauCeti.poincarePairing`: the pairing `H^k_dR(M) → H^l_c(M) → ℝ`, the wedge product followed
  by integration (`TauCeti.poincarePairing_apply`), computed on classes by
  `TauCeti.poincarePairing_mk`.
* `TauCeti.poincarePairing_extendByZero`: for open subsets `U ≤ W`, the pairing intertwines
  restriction `H^k_dR(W) → H^k_dR(U)` and extension by zero `H^l_c(U) → H^l_c(W)`.
* `TauCeti.poincarePairing_map_map`: an orientation-preserving diffeomorphism intertwines the
  Poincaré pairings.
* `TauCeti.bijective_poincarePairing_iff_of_diffeomorph`: the pairing of `M` is bijective exactly
  when that of an orientation-preservingly diffeomorphic manifold is.
* `TauCeti.integralTopForm_wedge_self_eq_of_sub_mem_exactForms`: in every middle degree, the
  integral `∫_M φ ∧ φ` of a compactly supported closed form depends only on its de Rham class.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, the integration map on
  compactly supported top-degree cohomology, and Problems 18-6 to 18-8 (Poincaré duality).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] {k l n : ℕ}

omit [SigmaCompactSpace M] in
/-- **Stokes' theorem on a closed manifold**: on a compact oriented boundaryless manifold, every
exact top form integrates to zero. -/
theorem integralTopForm_eq_zero_of_mem_exactForms [CompactSpace M]
    (o : Manifold.Orientation I M (Fin n)) {φ : SmoothForm I M ℝ n}
    (hφ : φ ∈ exactForms I M n) : integralTopForm o φ.val = 0 := by
  cases n with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ]
    exact integralTopForm_zero o
  | succ n =>
    rw [exactForms_succ] at hφ
    obtain ⟨β, rfl⟩ := hφ
    rw [← SmoothForm.integralTopFormₗ_apply]
    exact SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o β

end TauCeti

