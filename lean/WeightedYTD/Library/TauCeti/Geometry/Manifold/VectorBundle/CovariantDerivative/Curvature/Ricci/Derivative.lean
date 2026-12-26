/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Derivative of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The covariant derivative of Ricci curvature

The derivative of the Ricci tensor is the covariant derivative of its bilinear field.
This file records the direction-last convention, evaluation on differentiable sections,
and the relation to the induced bilinear connection.
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The covariant derivative of Ricci curvature, with the direction of differentiation last:
`derivRicciTensor x u v w = (∇_w Ric)(u, v)`. -/
def derivRicciTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.derivBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x

/-- The covariant derivative of Ricci curvature uses the native bilinear-tensor derivative. -/
theorem derivRicciTensor_def (x : M) :
    cov.derivRicciTensor x =
      cov.derivBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x :=
  (rfl)

/-- On vector fields differentiable at `x`, the derivative of Ricci curvature is the
directional derivative of its evaluation minus the two connection corrections. -/
theorem derivRicciTensor_apply {σ τ : Π y : M, TangentSpace I y} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (v : TangentSpace I x) :
    cov.derivRicciTensor x (σ x) (τ x) v =
      mvfderiv I (fun y ↦ cov.ricciTensor y (σ y) (τ y)) x v -
        cov.ricciTensor x (cov σ x v) (τ x) - cov.ricciTensor x (σ x) (cov τ x v) := by
  rw [derivRicciTensor_def]
  exact cov.derivBilinearTensor_apply
    (fun _ _ h₁ h₂ ↦ cov.mdifferentiableAt_ricciTensor_apply h₁ h₂) hσ hτ v

end CovariantDerivative
