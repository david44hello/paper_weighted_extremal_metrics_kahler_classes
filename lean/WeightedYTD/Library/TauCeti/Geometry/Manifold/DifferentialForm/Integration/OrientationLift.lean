/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Integration.OrientationLift of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.CompactSupport
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Operations
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Lift

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Chart integrals against actual orientation lifts

An orientation lift determines an actual signed chart functional, expressed using an arbitrary
model basis and its normalized Haar measure. The relative basis sign makes the functional
independent of the basis, including in dimension zero. Actual lift compatibility then gives
agreement between charts containing the compact support of the form.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti.Manifold.OrientationLift

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {k : ℕ}

/-- The chart integral against a lift, with actual source-indexed chart signs and normalized
Haar measure. Its basis choice is removed by `chartIntegral_eq_integral`. -/
def chartIntegral (l : OrientationLift I M (Fin k)) (φ : TauCeti.RoughForm I M ℝ k)
    (α : M) : ℝ :=
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
  (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
    ∫ y, φ.signedInChartAt b α (fun x ↦ l.signAt α x) y ∂b.addHaar

omit [IsManifold I 1 M] in
/-- Any model basis gives the actual chart integral, with its relative orientation sign. -/
theorem chartIntegral_eq_integral (l : OrientationLift I M (Fin k))
    (φ : TauCeti.RoughForm I M ℝ k) (b : Module.Basis (Fin k) ℝ E) (α : M) :
    l.chartIntegral φ α = (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
      ∫ y, φ.signedInChartAt b α (fun x ↦ l.signAt α x) y ∂b.addHaar := by
  rw [chartIntegral]
  exact φ.integral_signedInChartAt_basis_eq l.modelOrientation _ b α (fun x ↦ l.signAt α x)

omit [IsManifold I 1 M] in
/-- Simultaneous reversal of the model orientation and source signs preserves the actual
chart integral, so the functional depends only on the manifold orientation. -/
theorem chartIntegral_flip (l : OrientationLift I M (Fin k))
    (φ : TauCeti.RoughForm I M ℝ k) (α : M) : l.flip.chartIntegral φ α = l.chartIntegral φ α := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
  rw [chartIntegral_eq_integral l.flip φ b α, chartIntegral_eq_integral l φ b α]
  have hs : (fun x : (extChartAt I α).source ↦ l.flip.signAt α x) =
      fun x : (extChartAt I α).source ↦ -l.signAt α x := by
    funext x
    exact l.flip_signAt_of_mem (by simpa only [extChartAt_source] using x.property)
  rw [flip_modelOrientation, hs]
  exact φ.integral_signedInChartAt_diagonal_flip l.modelOrientation b α (fun x ↦ l.signAt α x)

omit [IsManifold I 1 M] in
/-- A lift sign constant on the support factors out of its genuine normalized chart integral. -/
theorem chartIntegral_eq_const_mul_unsigned
    (l : OrientationLift I M (Fin k)) (ψ : TauCeti.RoughForm I M ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (α : M) (c : ℤˣ)
    (hσ : ∀ x ∈ (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) ψ), l.signAt α x = c) :
    l.chartIntegral ψ α = (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
      (c : ℝ) * ∫ y, ψ.signedInChartAt b α (fun _ ↦ 1) y ∂b.addHaar := by
  rw [l.chartIntegral_eq_integral ψ b α,
    ψ.signedInChartAt_eq_const_mul_unsigned b α (fun x ↦ l.signAt α x) c (fun x hx ↦ hσ x hx),
    MeasureTheory.integral_const_mul, mul_assoc]

end TauCeti.Manifold.OrientationLift
