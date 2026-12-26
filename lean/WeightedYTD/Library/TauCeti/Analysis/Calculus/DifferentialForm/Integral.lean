/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.DifferentialForm.Integral of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Coordinates
public import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Compactly supported exact top forms on a vector space

A compactly supported C1 form has an integrable exterior derivative whose top-degree
coefficient integrates to zero against the Haar measure of any basis. The coordinate proof
uses the compact-support specialization of Mathlib's
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`, exported as
`MeasureTheory.integral_divergence_eq_zero`: a bounding box contains the support, and compact
support eliminates all its boundary faces.

Applied to a wedge `φ ∧ ψ` of real-valued forms, together with the Leibniz rule
`d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k φ ∧ dψ`, this is integration by parts for forms: when `ψ` has
compact support, `∫ dφ ∧ ψ = -(-1) ^ k ∫ φ ∧ dψ`
(`Module.Basis.integral_extDeriv_wedge_eq_integral_wedge_extDeriv`).

The integral of a wedge `ω ∧ η` with `η` vanishing outside a set `K` is bounded by a constant
depending only on the evaluation vectors times `sup ‖η‖ ∫_K ‖ω‖`
(`TauCeti.abs_integral_wedge_apply_le`, `Module.Basis.exists_abs_integral_wedge_le`).
So when the mass `∫_K ‖ω_i‖` of a family of forms on a compact set `K` tends to `0`, their pairings
with a fixed form vanishing off `K` tend to `0` (`TauCeti.tendsto_integral_wedge_apply_nhds_zero`).
Such pairings of continuous forms, one of them compactly supported, are integrable
(`TauCeti.integrable_wedge_apply`).
-/

public section

noncomputable section

open _root_.MeasureTheory Set

namespace TauCeti

private theorem integral_extDeriv_coordinate_eq_zero {n : ℕ}
    {ω : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) :
    Integrable (fun x ↦ extDeriv ω x (Pi.basisFun ℝ (Fin (n + 1)))) ∧
      (∫ x, extDeriv ω x (Pi.basisFun ℝ (Fin (n + 1)))) = 0 := by
  let e := Pi.basisFun ℝ (Fin (n + 1))
  let L := ContinuousAlternatingMap.signedRemoveNth (𝕜 := ℝ) (F := ℝ) e
  have hr := integral_divergence_eq_zero (L.contDiff.comp hω) (hc.comp_left L.map_zero)
  have hd (x) : (∑ i : Fin (n + 1),
      fderiv ℝ (L ∘ ω) x (Pi.single i 1) i) = extDeriv ω x e := by
    simpa only [fderivWithin_univ, extDerivWithin_univ, e, Pi.basisFun_apply] using
      DifferentiableWithinAt.sum_fderivWithin_signedRemoveNth
        ((hω.differentiable one_ne_zero x).differentiableWithinAt (s := Set.univ))
        uniqueDiffWithinAt_univ e
  simpa only [hd] using hr

/-- A compactly supported C1 form has an integrable exterior derivative, and the top-degree
coefficient integrates to zero for every basis and its normalized Haar measure. -/
theorem _root_.Module.Basis.integral_extDeriv_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℝ E) {ω : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) :
    Integrable (fun x ↦ extDeriv ω x b) b.addHaar ∧
      (∫ x, extDeriv ω x b ∂b.addHaar) = 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let L := b.equivFun.symm.toContinuousLinearEquiv
  let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin n)
    L.toContinuousLinearMap
  let η := C ∘ ω ∘ L
  have hη : ContDiff ℝ 1 η := C.contDiff.comp (hω.comp L.contDiff)
  have hcη : HasCompactSupport η :=
    (hc.comp_homeomorph L.toHomeomorph).comp_left C.map_zero
  have hr := integral_extDeriv_coordinate_eq_zero hη hcη
  have hmap : (Pi.basisFun ℝ (Fin (n + 1))).map L.toLinearEquiv = b := by
    ext i
    simp [L]
  have hp : MeasurePreserving L volume b.addHaar := by
    refine ⟨L.continuous.measurable, ?_⟩
    rw [← Module.Basis.addHaar_basisFun, Module.Basis.map_addHaar, hmap]
  have hd (x) : extDeriv η x (Pi.basisFun ℝ (Fin (n + 1))) = extDeriv ω (L x) b := by
    have h := L.toContinuousLinearMap.extDerivWithin_pullback
      (uniqueDiffWithinAt_univ) ((hω.differentiable one_ne_zero) (L x)).differentiableWithinAt
      (mapsTo_univ _ _)
    simp only [extDerivWithin_univ] at h
    have he := congrArg (fun A ↦ A (Pi.basisFun ℝ (Fin (n + 1)))) h
    -- Unfold the local pullback η to match the evaluated linear-pullback identity.
    change extDeriv η x (Pi.basisFun ℝ (Fin (n + 1))) =
      extDeriv ω (L x) (fun i ↦ L (Pi.basisFun ℝ (Fin (n + 1)) i)) at he
    convert he using 1
    exact congrArg (fun b : Module.Basis (Fin (n + 1)) ℝ E ↦ extDeriv ω (L x) b) hmap.symm
  have he := L.toHomeomorph.measurableEmbedding
  refine ⟨(hp.integrable_comp_emb he (g := fun x ↦ extDeriv ω x b)).mp (hr.1.congr (by
    filter_upwards [] with x using hd x)), ?_⟩
  rw [← hp.integral_comp he (fun x ↦ extDeriv ω x b)]
  simpa only [← hd] using hr.2

end TauCeti
