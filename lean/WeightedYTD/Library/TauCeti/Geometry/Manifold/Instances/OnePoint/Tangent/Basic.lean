/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.Orientation
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti.ComplexManifold
end TauCeti.ComplexManifold

/-!
# Tangent coordinate changes of the Riemann sphere

The Riemann sphere `OnePoint ℂ`, regarded as a real surface through its holomorphic charts, has
two charts whose transition map is `w ↦ w⁻¹`. This file computes the resulting tangent coordinate
change from the chart at `∞` to the affine chart: at a nonzero finite point `z` it is
multiplication by `-z²` (`OnePoint.tangentCoordChange_infty_coe`).

For the complex tangent bundle, it also reads tangent vectors in the preferred trivializations:
at a finite point in the affine chart and at `∞` in the inverted chart a tangent vector reads as
itself, while a tangent vector `v` at a nonzero finite point `z` reads in the trivialization at `∞`
as `-z⁻² v` (`OnePoint.trivializationAt_infty_apply_coe`). The base point of such a reading can be
rewritten along an equality of points with `OnePoint.trivializationAt_snd_congr`.

Read in the affine chart, the inclusion `ℂ → OnePoint ℂ` is the identity, so its derivative at
every point is the identity of `ℂ` (`OnePoint.hasMFDerivAt_coe`); read on the plane `ℝ × ℝ`, the
plane `s + it` has the identification `ℝ × ℝ ≃ ℂ` as derivative
(`OnePoint.mfderiv_coe_comp_equivRealProdCLM_symm`). The inverses of both charts, the
inclusion and `w ↦ w⁻¹`, are smooth for the real structure (`OnePoint.contMDiff_coe_real`,
`OnePoint.contMDiff_invChart_symm_real`), since they are holomorphic. Hence a map `v` of the
Riemann sphere into a manifold is `Cⁿ` exactly when its restriction to the plane is, and its
expression `v ∘ invChart.symm` in the inverted chart is at `0`, the coordinate of `∞`
(`TauCeti.contMDiff_onePoint_iff`).
-/

public section

open scoped Manifold TauCeti.ComplexManifold

noncomputable section

namespace OnePoint

/-- On the Riemann sphere regarded as a real surface, the inclusion `ℂ → OnePoint ℂ`, the inverse
of the affine chart, is smooth. -/
theorem contMDiff_coe_real {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ((↑) : ℂ → OnePoint ℂ) := by
  simpa using ((contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le le_top

/-- On the Riemann sphere regarded as a real surface, the inverse of the inverted chart,
`0 ↦ ∞` and `w ↦ w⁻¹` for `w ≠ 0`, is smooth. -/
theorem contMDiff_invChart_symm_real {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (invChart.symm : ℂ → OnePoint ℂ) := by
  simpa using ((contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars ℝ).of_le le_top

/-- On the Riemann sphere regarded as a real surface, the inclusion `ℂ → OnePoint ℂ`, the inverse
of the affine chart, has the identity of `ℂ` as derivative at every point. -/
theorem hasMFDerivAt_coe (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨continuous_coe.continuousAt, ?_⟩
  -- In the preferred charts, the affine chart at `z` and the identity of the model, the
  -- inclusion reads as the identity.
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ((↑) : ℂ → OnePoint ℂ) = id :=
    funext fun _ ↦ by simp [writtenInExtChartAt]
  rw [h]
  exact (hasFDerivAt_id _).hasFDerivWithinAt

/-- On the Riemann sphere regarded as a real surface, the tangent coordinate change from the chart
at `∞` to the chart at a nonzero finite point `z` is multiplication by `-z²`, the derivative of
the chart transition `w ↦ w⁻¹` at `w = z⁻¹`. -/
theorem tangentCoordChange_infty_coe {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    tangentCoordChange 𝓘(ℝ, ℂ) (∞ : OnePoint ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) v =
      -z ^ 2 * v := by
  have h : HasFDerivAt (fun w : ℂ ↦ w⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(z⁻¹ ^ 2)⁻¹)).restrictScalars ℝ) z⁻¹ :=
    (hasDerivAt_inv (inv_ne_zero hz)).hasFDerivAt.restrictScalars ℝ
  simp [affineChart_comp_invChart_symm, h.fderiv, mul_comm]

end OnePoint

