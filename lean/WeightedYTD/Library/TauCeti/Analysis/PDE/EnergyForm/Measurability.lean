/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.EnergyForm.Measurability of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Measurability of pointwise PDE energy integrands

The weak formulation of a divergence-form equation is stated for bounded measurable
coefficients.  Before the pointwise jet integrand
`x ↦ energyIntegrand (a x) (b x) (c x)` can be integrated over a domain, it must be available as a
strongly measurable field of continuous bilinear forms, and its scalar evaluations on measurable
jet fields must be a.e. strongly measurable.

This file supplies that finite-dimensional bookkeeping.  It does not introduce a bundled
bounded-measurable-coefficient predicate; coefficient regularity remains stated inline,
following Mathlib style.

## Main declarations

* `stronglyMeasurable_energyIntegrand` and `aestronglyMeasurable_energyIntegrand`: measurable
  coefficient fields give a measurable field of pointwise energy integrands.
* `stronglyMeasurable_energyIntegrand_apply`, `stronglyMeasurable_energyIntegrand_apply₂`,
  `aestronglyMeasurable_energyIntegrand_apply`, and
  `aestronglyMeasurable_energyIntegrand_apply₂`: scalar evaluations on fixed or measurable jet
  fields are measurable.
* `aestronglyMeasurable_matrixBilinearForm_apply`: the principal part `a(x)(η(x), ξ(x))` on
  measurable vector fields is measurable.
* `memLp_top_matrixBilinearForm`: a measurable coefficient field bounded by `Λ` gives an
  essentially bounded field of bilinear forms.
* `memLp_energyIntegrand_of_forall_memLp_top`: measurable coefficients with essentially bounded
  entries, drift and mass give an essentially bounded field of pointwise energy integrands.
-/

public section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory

variable {α n : Type*} [MeasurableSpace α] [Fintype n]

variable {μ : MeasureTheory.Measure α}

/-- A.e. strongly measurable coefficient fields give an a.e. strongly measurable field of
pointwise energy integrands. -/
lemma aestronglyMeasurable_energyIntegrand {a : α → Matrix n n ℝ}
    {b : α → EuclideanSpace ℝ n} {c : α → ℝ}
    (ha : MeasureTheory.AEStronglyMeasurable a μ) (hb : MeasureTheory.AEStronglyMeasurable b μ)
    (hc : MeasureTheory.AEStronglyMeasurable c μ) :
    AEStronglyMeasurable (fun x => PDE.energyIntegrand (a x) (b x) (c x)) μ :=
  continuous_energyIntegrand.comp_aestronglyMeasurable (ha.prodMk (hb.prodMk hc))

/-- An a.e. strongly measurable field of matrix bilinear forms gives an a.e. strongly measurable
scalar field `x ↦ a(x)(η(x), ξ(x))` on a.e. strongly measurable vector fields `η`, `ξ`. -/
lemma aestronglyMeasurable_matrixBilinearForm_apply {a : α → Matrix n n ℝ}
    {η ξ : α → EuclideanSpace ℝ n}
    (ha : AEStronglyMeasurable (fun x => matrixBilinearForm (a x)) μ)
    (hη : AEStronglyMeasurable η μ) (hξ : AEStronglyMeasurable ξ μ) :
    AEStronglyMeasurable (fun x => matrixBilinearForm (a x) (η x) (ξ x)) μ := by
  have hc : Continuous fun q : (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ) ×
      EuclideanSpace ℝ n × EuclideanSpace ℝ n => q.1 q.2.1 q.2.2 := by fun_prop
  exact hc.comp_aestronglyMeasurable (ha.prodMk (hη.prodMk hξ))

/-- An a.e. strongly measurable coefficient field whose entries `aⁱʲ` are essentially bounded,
together with an essentially bounded drift and mass, gives an essentially bounded field of
pointwise energy integrands. -/
lemma memLp_energyIntegrand_of_forall_memLp_top {a : α → Matrix n n ℝ}
    {b : α → EuclideanSpace ℝ n} {c : α → ℝ} (ha : AEStronglyMeasurable a μ)
    (ha_mem : ∀ i j, MemLp (fun x => a x i j) ⊤ μ) (hb : MemLp b ⊤ μ) (hc : MemLp c ⊤ μ) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ μ := by
  refine memLp_top_of_bound (f := fun x => energyIntegrand (a x) (b x) (c x))
    (aestronglyMeasurable_energyIntegrand ha hb.aestronglyMeasurable hc.aestronglyMeasurable)
    (∑ i, ∑ j, lpNorm (fun x => a x i j) ⊤ μ + lpNorm b ⊤ μ + lpNorm c ⊤ μ) ?_
  -- Almost everywhere, each entry is bounded by its `L^∞` norm.
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    ae_le_lpNorm_exponent_top (ha_mem i j), ae_le_lpNorm_exponent_top hb,
    ae_le_lpNorm_exponent_top hc] with x hx hbx hcx
  refine opNorm_energyIntegrand_le_of_bounds
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (fun eta xi => ?_)
    hbx hcx
  simpa [Real.norm_eq_abs] using (matrixBilinearForm (a x)).le_of_opNorm₂_le_of_le
    ((norm_matrixBilinearForm_le_sum_abs (a x)).trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (Real.norm_eq_abs (a x i j)) ▸ hx i j)) le_rfl le_rfl

end PDE

end TauCeti
