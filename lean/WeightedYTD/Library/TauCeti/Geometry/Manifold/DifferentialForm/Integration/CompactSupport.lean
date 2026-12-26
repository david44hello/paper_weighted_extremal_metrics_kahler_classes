/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Integration.CompactSupport of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Chart.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Support
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Continuity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integrability of chart-supported signed top forms

The signed coordinate coefficient of a form supported compactly within one chart has support
in the compact coordinate image of its manifold support. Continuity on the chart target gives
actual Haar integrability; extending by zero outside the target causes no boundary assumption.
-/

public section

noncomputable section

open Set _root_.MeasureTheory
open scoped Manifold

namespace TauCeti.RoughForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ}

private def coordinateSign (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) (y : E) : ℝ := by
  classical
  exact if hy : y ∈ (extChartAt I α).target then
    (σ ⟨(extChartAt I α).symm y, (extChartAt I α).map_target hy⟩ : ℝ) else 0

private theorem continuousOn_coordinateSign (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) (hσ : Continuous σ) :
    ContinuousOn (coordinateSign α σ) (extChartAt I α).target := by
  let τ : (extChartAt I α).target → (extChartAt I α).source :=
    fun y ↦ ⟨(extChartAt I α).symm y, (extChartAt I α).map_target y.property⟩
  have hτ : Continuous τ :=
    (continuousOn_extChartAt_symm (I := I) α).domRestrict.subtype_mk _
  have hcast : Continuous (fun u : ℤˣ ↦ (u : ℝ)) := continuous_of_discreteTopology
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (extChartAt I α).target.domRestrict (coordinateSign α σ) =
      fun y ↦ (σ (τ y) : ℝ) := by
    funext y
    exact dite_eq_left y.property
  rw [he]
  exact hcast.comp (hσ.comp hτ)

private theorem signedInChartAt_eq_mul_coordinateSign (φ : RoughForm I M ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) (y : E) :
    φ.signedInChartAt b α σ y = coordinateSign α σ y * φ.inChartAt α y b := by
  classical
  rw [signedInChartAt_apply]
  dsimp only [coordinateSign]
  split_ifs <;> simp

/-- Source-continuous chart signs preserve continuity of the coefficient on the chart target. -/
theorem continuousOn_signedInChartAt (φ : RoughForm I M ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) (hσ : Continuous σ)
    (hφ : ContinuousOn (φ.inChartAt α) (extChartAt I α).target) :
    ContinuousOn (φ.signedInChartAt b α σ) (extChartAt I α).target := by
  have he : φ.signedInChartAt b α σ = fun y ↦ coordinateSign α σ y * φ.inChartAt α y b :=
    funext (signedInChartAt_eq_mul_coordinateSign φ b α σ)
  rw [he]
  exact (continuousOn_coordinateSign α σ hσ).mul
    ((continuous_eval_const (b : Fin k → E)).comp_continuousOn hφ)

/-- Signed coefficients vanish outside the actual coordinate target. -/
theorem support_signedInChartAt_subset_target (φ : RoughForm I M ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) :
    Function.support (φ.signedInChartAt b α σ) ⊆ (extChartAt I α).target := by
  intro y hy
  by_contra hn
  exact Function.mem_support.mp hy (by rw [signedInChartAt_apply, dite_eq_right hn])

variable [MeasurableSpace E] [BorelSpace E]

/-- Actual continuous source signs do not change integrability of a rough coefficient.
No continuity of the form or measurable structure on the manifold is assumed. -/
theorem integrable_signedInChartAt_iff_unsigned (φ : RoughForm I M ℝ k)
    (b : Module.Basis (Fin k) ℝ E) (α : M)
    (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) (hσ : Continuous σ)
    (μ : Measure E) :
    Integrable (φ.signedInChartAt b α σ) μ ↔
      Integrable (φ.signedInChartAt b α (fun _ ↦ 1)) μ := by
  classical
  let S := (extChartAt I α).target
  have hm : MeasurableSet S := measurableSet_extChartAt_target α
  have hmeas : AEStronglyMeasurable (coordinateSign α σ) (μ.restrict S) :=
    (continuousOn_coordinateSign α σ hσ).aestronglyMeasurable hm
  have hbound : ∀ᵐ y ∂μ.restrict S, ‖coordinateSign α σ y‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem hm] with y hy
    dsimp only [coordinateSign]
    rw [dite_eq_left hy]
    rcases Int.units_eq_one_or (σ ⟨(extChartAt I α).symm y, (extChartAt I α).map_target hy⟩)
      with h | h <;> rw [h] <;> norm_num
  have hmul : ∀ᵐ y ∂μ.restrict S,
      coordinateSign α σ y * φ.signedInChartAt b α (fun _ ↦ 1) y =
        φ.signedInChartAt b α σ y := by
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [signedInChartAt_apply, signedInChartAt_apply, dite_eq_left hy, dite_eq_left hy]
    dsimp only [coordinateSign]
    rw [dite_eq_left hy]
    simp
  have hinv : ∀ᵐ y ∂μ.restrict S,
      coordinateSign α σ y * φ.signedInChartAt b α σ y =
        φ.signedInChartAt b α (fun _ ↦ 1) y := by
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [signedInChartAt_apply, signedInChartAt_apply, dite_eq_left hy, dite_eq_left hy]
    dsimp only [coordinateSign]
    rw [dite_eq_left hy]
    rcases Int.units_eq_one_or (σ ⟨(extChartAt I α).symm y, (extChartAt I α).map_target hy⟩)
      with h | h <;> rw [h] <;> simp
  rw [← integrableOn_iff_integrable_of_support_subset
      (φ.support_signedInChartAt_subset_target b α σ),
    ← integrableOn_iff_integrable_of_support_subset
      (φ.support_signedInChartAt_subset_target b α (fun _ ↦ 1))]
  exact ⟨fun hi ↦ (hi.bdd_mul hmeas hbound).congr hinv,
    fun hi ↦ (hi.bdd_mul hmeas hbound).congr hmul⟩

end TauCeti.RoughForm

