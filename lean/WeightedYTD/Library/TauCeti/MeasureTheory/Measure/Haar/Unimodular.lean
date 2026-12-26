/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Measure.Haar.Unimodular of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Right invariant Haar measures

On a second countable locally compact group whose left Haar measure `μ` is also right invariant,
every s-finite right invariant measure is a multiple of `μ`
(`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`). On any measurable group, an
s-finite measure that is left and right invariant, such as this `μ`, is invariant under inversion
(`MeasureTheory.Measure.isInvInvariant_of_isMulRightInvariant`). Mathlib's uniqueness
theorem for Haar measures on second countable groups (`MeasureTheory.Measure.haarMeasure_unique`)
asks for a σ-finite left invariant measure; the first statement weakens σ-finiteness to
s-finiteness and is about right invariant measures.

## References

The first statement and its proof are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/Adelic/QuotientMeasure/Basic.lean` (`New.exists_eq_smul_haar`). The second statement
generalises the instance there for `IsInvInvariant` of a right invariant Haar measure, with a
different proof.
-/

public section

open Set

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

/-- An s-finite measure on a group that is left and right invariant is invariant under inversion.
No topology on the group is needed. On a commutative group, right invariance follows from left
invariance. -/
@[to_additive /-- An s-finite measure on an additive group that is left and right invariant is
invariant under negation. No topology on the group is needed. On a commutative group, right
invariance follows from left invariance. -/]
theorem isInvInvariant_of_isMulRightInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  -- Fubini's theorem compares the masses of `s` and `s⁻¹`; this decides every `s` whose mass is
  -- neither `0` nor `∞`, and null sets are preserved by inversion.
  have key {s : Set G} (hs : MeasurableSet s) : μ s * μ s⁻¹ = μ s * μ s := by
    let f : G → ℝ≥0∞ := s.indicator 1
    have hf : Measurable f := measurable_one.indicator hs
    have h := lintegral_lintegral_mul_inv μ μ (fun x y ↦ f x * f y) (by fun_prop)
    have hμ : ∫⁻ x, f x ∂μ = μ s := lintegral_indicator_one hs
    have hμ' : ∫⁻ x, f x⁻¹ ∂μ = μ s⁻¹ := lintegral_indicator_one hs.inv
    have hy (x : G) : ∫⁻ y, f (y * x) * f x⁻¹ ∂μ = μ s * f x⁻¹ := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_right_eq_self f x, hμ]
    simp_rw [hy, lintegral_const_mul _ hf, hμ] at h
    rwa [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ hf, hμ, hμ'] at h
  refine ⟨Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.inv_apply]
  by_cases h0 : μ s = 0
  · rw [h0, measure_inv_null, h0]
  have h0' : μ s⁻¹ ≠ 0 := mt (measure_inv_null μ).1 h0
  by_cases htop : μ s = ∞
  · by_contra h
    have h' := (ENNReal.mul_right_inj h0' (htop ▸ h)).1 (key hs.inv)
    rw [inv_inv] at h'
    exact h h'.symm
  · exact (ENNReal.mul_right_inj h0 htop).1 (key hs)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

end MeasureTheory.Measure
