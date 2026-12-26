/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.DifferentialForm.Wedge of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smoothness and differentiation of paired wedges

Families of alternating maps can be wedged without loss of regularity. The pairing itself may
vary: differentiating the paired wedge gives three terms, one for each input. For a fixed pairing
the first term vanishes. The relative statements apply to arbitrary sets, including chart ranges
of manifolds with boundary or corners.

For a fixed pairing, alternatizing this derivative gives the Leibniz rule for the exterior
derivative, `d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • φ ∧ dψ` for a `k`-form `φ`
(`TauCeti.extDerivWithin_pairedWedge`).

The construction uses `ContinuousAlternatingMap.pairedWedgeCLM` and Mathlib's calculus of
application of continuous linear maps; `ContDiff.wedge` specializes the regularity statement to
the real wedge of real-valued forms. A paired wedge with a compactly supported second factor is
compactly supported (`HasCompactSupport.pairedWedge_left`, `HasCompactSupport.wedge_left`).
These results provide the coefficient calculus for wedge products of smooth bundle-valued forms.
The wedge normalization follows John M. Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 14.
-/

public section

noncomputable section

namespace TauCeti

open ContinuousAlternatingMap

variable {X E F₁ F₂ F₃ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ} {n : WithTop ℕ∞} {s : Set X} {x : X}
  {μ : X → F₁ →L[ℝ] F₂ →L[ℝ] F₃}
  {φ : X → E [⋀^Fin k]→L[ℝ] F₁} {ψ : X → E [⋀^Fin l]→L[ℝ] F₂}

/-- Derivative witnesses for a pairing and two forms give the three-term derivative of their
paired wedge within an arbitrary set. -/
theorem _root_.HasFDerivWithinAt.pairedWedge
    {μ' : X →L[ℝ] F₁ →L[ℝ] F₂ →L[ℝ] F₃}
    {φ' : X →L[ℝ] E [⋀^Fin k]→L[ℝ] F₁} {ψ' : X →L[ℝ] E [⋀^Fin l]→L[ℝ] F₂}
    (hμ : HasFDerivWithinAt μ μ' s x) (hφ : HasFDerivWithinAt φ φ' s x)
    (hψ : HasFDerivWithinAt ψ ψ' s x) :
    HasFDerivWithinAt (fun y ↦ pairedWedge (μ y) (μ y).continuous₂ (φ y) (ψ y))
      ((pairedWedgeCLM (μ x) (φ x)).comp ψ' +
        ((pairedWedgeCLM (μ x)).comp φ' +
          ((pairedWedgeCLM (E := E) (k := k) (l := l)).comp μ').flip
            (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E' := X) (F' := E [⋀^Fin k]→L[ℝ] F₁)
            (G' := (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] E [⋀^Fin (k + l)]→L[ℝ] F₃)
            (φ x)).flip (ψ x)) s x := by
  -- Cache canonical operator-space instances for the nested continuous-linear-map calculus.
  let : NormedAddCommGroup
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  let : NormedSpace ℝ
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  let : NormedAddCommGroup
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  let : NormedSpace ℝ
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  let : NormedAddCommGroup (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
  let : NormedSpace ℝ (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
  let W := pairedWedgeCLM (E := E) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) (k := k) (l := l)
  have h := ((W.hasFDerivAt.comp_hasFDerivWithinAt x hμ).clm_apply
    (H := (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃))
    hφ).clm_apply (H := E [⋀^Fin (k + l)]→L[ℝ] F₃) hψ
  simpa only [W, Function.comp_apply, pairedWedgeCLM_apply] using h

/-- Differentiating a paired wedge within a unique-differentiability set gives one term for
each of the pairing and the two forms. -/
theorem fderivWithin_pairedWedge_apply (hs : UniqueDiffWithinAt ℝ s x)
    (hμ : DifferentiableWithinAt ℝ μ s x) (hφ : DifferentiableWithinAt ℝ φ s x)
    (hψ : DifferentiableWithinAt ℝ ψ s x) (v : X) :
    fderivWithin ℝ (fun y ↦ pairedWedge (μ y) (μ y).continuous₂ (φ y) (ψ y)) s x v =
      pairedWedge (fderivWithin ℝ μ s x v) (fderivWithin ℝ μ s x v).continuous₂ (φ x) (ψ x) +
        pairedWedge (μ x) (μ x).continuous₂ (fderivWithin ℝ φ s x v) (ψ x) +
        pairedWedge (μ x) (μ x).continuous₂ (φ x) (fderivWithin ℝ ψ s x v) := by
  -- Cache canonical operator-space instances for the nested continuous-linear-map calculus.
  let : NormedAddCommGroup
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  let : NormedSpace ℝ
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  let : NormedAddCommGroup
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  let : NormedSpace ℝ
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  let : NormedAddCommGroup (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
  let : NormedSpace ℝ (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
  rw [(hμ.hasFDerivWithinAt.pairedWedge hφ.hasFDerivWithinAt hψ.hasFDerivWithinAt).fderivWithin hs]
  simp [ContinuousLinearMap.flip_apply, add_comm, add_left_comm, add_assoc]

section Leibniz

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ} {s : Set E} {x : E}
  {φ : E → E [⋀^Fin k]→L[ℝ] F₁} {ψ : E → E [⋀^Fin l]→L[ℝ] F₂}

/-- The Leibniz rule for the exterior derivative of a paired wedge within a set:
`d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • φ ∧ dψ` for a `k`-form `φ` and a fixed continuous bilinear
pairing. The degrees `k + 1 + l` and `k + (l + 1)` are identified with `k + l + 1` by `Fin.cast`. -/
theorem extDerivWithin_pairedWedge (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hs : UniqueDiffWithinAt ℝ s x)
    (hφ : DifferentiableWithinAt ℝ φ s x) (hψ : DifferentiableWithinAt ℝ ψ s x)
    (v : Fin (k + l + 1) → E) :
    extDerivWithin (fun y ↦ pairedWedge μ μ.continuous₂ (φ y) (ψ y)) s x v =
      pairedWedge μ μ.continuous₂ (extDerivWithin φ s x) (ψ x)
          (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • pairedWedge μ μ.continuous₂ (φ x) (extDerivWithin ψ s x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  have hderiv : fderivWithin ℝ (fun y ↦ pairedWedge μ μ.continuous₂ (φ y) (ψ y)) s x =
      ((pairedWedgeCLM μ).flip (ψ x)).comp (fderivWithin ℝ φ s x) +
        (pairedWedgeCLM μ (φ x)).comp (fderivWithin ℝ ψ s x) := by
    ext1 w
    rw [fderivWithin_pairedWedge_apply (μ := fun _ ↦ μ) hs
      (differentiableWithinAt_const μ) hφ hψ w]
    simp
  rw [extDerivWithin, hderiv, alternatizeUncurryFin_add, add_apply,
    alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply,
    alternatizeUncurryFin_pairedWedgeCLM_comp_apply, extDerivWithin, extDerivWithin]

end Leibniz

end TauCeti
