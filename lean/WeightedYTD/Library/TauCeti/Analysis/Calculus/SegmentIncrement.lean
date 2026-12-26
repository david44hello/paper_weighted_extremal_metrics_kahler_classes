/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.SegmentIncrement of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The increment of a function along a segment

This file bounds the increment of a function between `x` and `x + h` by the integral of its
directional derivative along the segment joining them. It is the multi-dimensional form of the
one-dimensional estimate for the composite with the affine parametrization `t ↦ x + t • h` of the
segment.

The first estimate needs only differentiability of the function at each point of the closed
segment, with no continuity of its derivative. The normalized real-valued estimate instead assumes
continuity of the function along the unit-speed parameterized segment, differentiability at
interior parameters, and interval integrability of the norm of the full Fréchet derivative; for a
zero-length segment these hypotheses hold trivially.

## Main declarations

* `TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply`: the segment increment estimate.
* `TauCeti.norm_sub_le_integral_norm_fderiv_along_segment`: the corresponding normalized
  real-integral estimate.
* `TauCeti.enorm_sub_le_lintegral_fderiv_smul`: for a `C¹` function, the increment between two
  points `a • ω` and `b • ω` of the line through a unit vector `ω`.
* `TauCeti.enorm_apply_smul_le_lintegral_Ici`, `TauCeti.enorm_apply_smul_le_lintegral_Ioc`: the
  bounds of a `C¹` function along a ray by the integral of the norm of its derivative.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, where this is the starting point of the
difference-quotient characterization of Sobolev functions.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}

/-- **The segment increment estimate**: the norm of `u (x + h) - u x` is at most the integral
along the segment from `x` to `x + h` of the norm of the directional derivative
`Du(x + t • h) h`. -/
theorem enorm_sub_le_lintegral_enorm_fderiv_apply (x h : E)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (x + t • h)) :
    ‖u (x + h) - u x‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ := by
  set G : ℝ → F := fun s => u (x + s • h)
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ G t :=
    fun t ht => (hd t ht).comp t (by fun_prop)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv G t = fderiv ℝ u (x + t • h) h := fun t ht =>
    (hd t ht).deriv_comp_add_smul
  by_cases hJ : ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ = ∞
  · rw [hJ]
    exact le_top
  -- Measurability of the derivative is checked in the completion of `F`.
  obtain ⟨Gc, hGcdef⟩ : ∃ Gc : ℝ → UniformSpace.Completion F,
      Gc = ((↑) : F → UniformSpace.Completion F) ∘ G := ⟨_, rfl⟩
  have hGc : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv Gc t‖ = ‖fderiv ℝ u (x + t • h) h‖ := by
    intro t ht
    have hcoe : HasFDerivAt (𝕜 := ℝ) ((↑) : F → UniformSpace.Completion F)
        UniformSpace.Completion.toComplL (G t) := by
      rw [← UniformSpace.Completion.coe_toComplL (S := ℝ)]
      exact (UniformSpace.Completion.toComplL (α := F) (S := ℝ)).hasFDerivAt
    rw [hGcdef, (hcoe.comp_hasDerivAt t (hline t ht).hasDerivAt).deriv,
      UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe, hderiv t ht]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ‖deriv Gc t‖) volume :=
    (aestronglyMeasurable_deriv Gc volume).norm
  have hint : IntegrableOn (fun t : ℝ => ‖fderiv ℝ u (x + t • h) h‖) (Ioc (0 : ℝ) 1) := by
    have hnorm : IntegrableOn (fun t : ℝ => ‖deriv Gc t‖) (Ioc (0 : ℝ) 1) := by
      refine ⟨hmeas.restrict, ?_⟩
      simp only [HasFiniteIntegral, eNorm_norm]
      refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hJ)
      refine (lintegral_mono_set Ioc_subset_Icc_self).trans_eq' ?_
      exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [← ofReal_norm, ← ofReal_norm (deriv Gc t), hGc t (Ioc_subset_Icc_self ht)]
    exact hnorm.congr_fun (fun t ht => hGc t (Ioc_subset_Icc_self ht)) measurableSet_Ioc
  have hmain := norm_sub_le_integral_of_norm_deriv_le_of_le (f := G) (a := 0) (b := 1)
    (B := fun t => ‖fderiv ℝ u (x + t • h) h‖) zero_le_one
    (fun t ht => (hline t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hline t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
    (.of_forall fun t ht => by rw [hderiv t (Ioo_subset_Icc_self ht)])
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint)
  rw [intervalIntegral.integral_of_le zero_le_one] at hmain
  calc ‖u (x + h) - u x‖ₑ = ENNReal.ofReal ‖G 1 - G 0‖ := by simp [G]
    _ ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun t => norm_nonneg _)]
        simp only [ofReal_norm]
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ :=
        lintegral_mono_set Ioc_subset_Icc_self

open Metric

variable {ω : E}

end TauCeti
