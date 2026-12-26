/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.LpSeminorm.Support of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.AEStronglyMeasurable

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# `Lᵖ` norms of functions supported in a set

A function bounded by `C` and vanishing almost everywhere outside a set `s` has
`eLpNorm f p μ ≤ μ s ^ (1/p) C` (`MeasureTheory.eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero`).
This sharpens Mathlib's `MeasureTheory.eLpNorm_le_of_ae_bound`, which has the measure of the
whole space in place of `μ s`, and is the usual way to bound the `Lᵖ` norm of a compactly
supported function. It is derived from the bound `eLpNorm f p μ ≤ C μ s ^ (1/p)` for a bound
`C : ℝ≥0∞` on the extended norm (`MeasureTheory.eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero`),
which sharpens `MeasureTheory.eLpNorm_le_of_ae_eNorm_bound` in the same way. The same bound for
the real-valued norm `MeasureTheory.lpNorm`, when `μ s` is finite, is
`MeasureTheory.lpNorm_le_of_ae_bound_of_ae_compl_eq_zero`, and for the norm of the class in
`Lᵖ(μ)` it is `MeasureTheory.MemLp.norm_toLp_le_of_ae_compl_eq_zero`.

A function vanishing almost everywhere outside a set `s` has the same `Lᵖ` norm for `μ` and for
`μ.restrict s` (`MeasureTheory.eLpNorm_restrict_eq_of_ae_compl_eq_zero`), the almost-everywhere
version of Mathlib's `MeasureTheory.eLpNorm_restrict_eq_of_support_subset`. For classes in `Lᵖ`
this says that restricting an element of `Lᵖ(μ|t)` vanishing off `s ⊆ t` to `Lᵖ(μ|s)` preserves
its norm (`MeasureTheory.Lp.norm_eq_norm_of_ae_eq_restrict`). Applying Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` to `μ.restrict s` gives Hölder's comparison
`eLpNorm f p μ ≤ eLpNorm f q μ μ(s)^(1/p - 1/q)`, `p ≤ q`, for such a function
(`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero`).

For `0 < p < ∞` the `p`-th power of the `Lᵖ` seminorm is additive on functions whose supports are
almost everywhere disjoint (`MeasureTheory.AEDisjoint.eLpNorm_add_rpow`), also over a finite
family with pairwise almost everywhere disjoint supports
(`MeasureTheory.eLpNorm_finsetSum_rpow_of_pairwise_aedisjoint`), and likewise for the norms
of classes in `Lᵖ` (`MeasureTheory.Lp.norm_add_rpow_of_aedisjoint`). For `p = 1` this says that
the `L¹` seminorm itself is additive on them (`MeasureTheory.AEDisjoint.eLpNorm_one_add`), in
particular on functions with disjoint supports (`Disjoint.eLpNorm_one_add`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}

/-- A function vanishing almost everywhere outside a set `s` has the same `Lᵖ` seminorm for `μ` and
for `μ.restrict s`. Neither `f` nor `s` needs to be measurable. -/
theorem eLpNorm_restrict_eq_of_ae_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α} {p : ℝ≥0∞}
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    eLpNorm f p (μ.restrict s) = eLpNorm f p μ := by
  by_cases hfm : AEStronglyMeasurable f μ
  · -- Pass to a strongly measurable representative `g`. Its `Lᵖ` seminorm for any measure is
    -- carried by the measurable set `u` where `‖g‖ₑ ≠ 0`, and `μ`-almost all of `u` lies in `s`.
    obtain ⟨g, hg, hfg⟩ := hfm
    set u := {x | ‖g x‖ₑ ≠ 0}
    have hu : MeasurableSet u := hg.eNorm (measurableSet_singleton 0).compl
    have key (ν : Measure α) : eLpNorm g p (ν.restrict u) = eLpNorm g p ν := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hu.nullMeasurableSet]
      refine eLpNorm_congr_eNorm_ae (hg.indicator hu).aestronglyMeasurable
        hg.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ u
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, eNorm_zero]
        exact (not_not.1 hx).symm
    have hus : (u ∩ s : Set α) =ᵐ[μ] u := by
      filter_upwards [hf, hfg] with x hx hxg
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_not.1 fun hxs ↦ h ?_⟩⟩
      rw [← hxg, hx hxs, eNorm_zero]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hfg), eLpNorm_congr_ae hfg, ← key (μ.restrict s),
      ← key μ, Measure.restrict_restrict hu, Measure.restrict_congr_set hus]
  · -- Both sides are `∞`, since `f` is not a.e. strongly measurable for `μ.restrict s` either.
    rw [eLpNorm_of_not_aestronglyMeasurable hfm, eLpNorm_of_not_aestronglyMeasurable
      fun h ↦ hfm (h.of_restrict_of_ae_compl_eq aestronglyMeasurable_const hf)]

/-- A function bounded by `C` almost everywhere in extended norm and vanishing almost everywhere
outside a set `s` has `Lᵖ` seminorm at most `C μ(s)^(1/p)`. -/
theorem eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α} {C : ℝ≥0∞} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    eLpNorm f p μ ≤ C * μ s ^ p.toReal⁻¹ := by
  rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero hfs, ← Measure.restrict_apply_univ, ← smul_eq_mul]
  exact eLpNorm_le_of_ae_eNorm_bound hf.restrict (ae_restrict_of_ae hfC)

/-- A function bounded by `C` almost everywhere and vanishing almost everywhere outside a set `s`
has `Lᵖ` seminorm at most `μ(s)^(1/p) C`. -/
theorem eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero {E : Type*} [SeminormedAddGroup E] {f : α → E}
    {s : Set α} {C : ℝ} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f p μ ≤ μ s ^ p.toReal⁻¹ * ENNReal.ofReal C := by
  rw [mul_comm]
  refine eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero hf hfs (hfC.mono fun x hx ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

end MeasureTheory
