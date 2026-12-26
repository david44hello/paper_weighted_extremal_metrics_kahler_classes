/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Integral

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Compactly supported divergence on a vector space

The divergence of a globally `C¹`, compactly supported vector field is integrable and has zero
integral over the whole space: each summand is a directional derivative of a compactly supported
component, so it integrates to zero by
`TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable`.

It also localizes the divergence integral over a set of unique differentiability to a box
containing the part of the support inside that set, which the half-space and quadrant divergence
theorems share.
-/

public section

noncomputable section

open Set

namespace MeasureTheory

/-- The divergence of a globally `C¹`, compactly supported coordinate vector field, with
components in a real normed space `F`, is integrable and has zero integral on the whole space. -/
theorem integral_divergence_eq_zero {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → F)}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun x ↦ ∑ i : Fin (n + 1), fderiv ℝ f x (Pi.single i 1) i) ∧
      (∫ x, ∑ i : Fin (n + 1), fderiv ℝ f x (Pi.single i 1) i) = 0 := by
  -- Each summand is continuous with compact support, hence integrable.
  have hint (i : Fin (n + 1)) : Integrable fun x ↦ fderiv ℝ f x (Pi.single i 1) i :=
    ((continuous_apply i).comp ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ _).comp_left rfl)
  refine ⟨integrable_finsetSum _ fun i _ ↦ hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  -- The `i`-th summand is the derivative of the `i`-th component `x ↦ f x i` in direction
  -- `Pi.single i 1`, whose integral vanishes.
  have h := TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable (μ := volume)
    (D := fun x ↦ (ContinuousLinearMap.proj i).comp (fderiv ℝ f x)) countable_empty
    ((continuous_apply i).comp hf.continuous) (hc.comp_left rfl)
    (fun x _ ↦ hasFDerivAt_pi'.1 (hf.differentiable one_ne_zero x).hasFDerivAt i) (Pi.single i 1)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using h

end MeasureTheory
