/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.W1p.ContDiff of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fin.Tuple.Take

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Continuously differentiable representatives of Sobolev functions

For a continuously differentiable function on an open set, first-order Sobolev membership is
determined by integrability of the function and its classical gradient. Conversely the weak
gradient of a Sobolev function agrees almost everywhere with the classical gradient of any
continuously differentiable representative.

* `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn`: a `C¹` function on `Ω` with `u` and
  `∇u` in `Lᵖ(Ω)` is an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.gradient_ae_eq_of_contDiffOn`: conversely, the weak gradient of an element of
  `W^{1,p}(Ω)` with a `C¹` representative is the classical gradient of the representative;
  `TauCeti.W1p.memLp_fderiv_of_contDiffOn`: in particular its derivative lies in `Lᵖ(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact`: a function of class
  `C¹` on an open set `U` is an element of `W^{1,p}(Ω)` for every `Ω` inside a compact subset
  of `U`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_hasFDerivAt_of_continuousOn_closure`: on `Ω` with
  compact closure, a function differentiable on `Ω` whose value and derivative are continuous on
  the closure is an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap`: on a bounded `Ω`, a continuous
  linear functional is an element of `W^{1,p}(Ω)` whose weak gradient is its dual vector.
* `TauCeti.W1p.exists_value_gradient_ae_eq_apply`: on a bounded `Ω` in Euclidean space, the
  coordinate `x ↦ xᵢ` is an element of `W^{1,p}(Ω)` with weak gradient `eᵢ`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport`: a compactly supported `C¹`
  function is an element of `W^{1,p}(E)`, with the `Lᵖ` norms of the function and its gradient.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
-/

public section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
variable {mu : Measure E} {Omega : Opens E} {p : ENNReal}
variable [InnerProductSpace ℝ E] [Fact (1 ≤ p)]

section

variable [BorelSpace E] [mu.IsAddHaarMeasure] [FiniteDimensional ℝ E]

open scoped Gradient in
/-- **A `C¹` function with integrable gradient is a Sobolev function.** If `u` is `C¹` on the open
set `Ω` and both `u` and its classical gradient `∇u` lie in `Lᵖ(Ω)`, then `u` is represented by an
element of `W^{1,p}(Ω)` whose weak gradient is `∇u`. Nothing is assumed about `u` at the boundary
of `Ω`. -/
theorem W1p.exists_value_gradient_ae_eq_of_contDiffOn {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Omega)
    (hv : MemLp u p (mu.restrict Omega)) (hg : MemLp (∇ u) p (mu.restrict Omega)) :
    ∃ U : W1p mu Omega p, W1p.value U =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient U =ᵐ[mu.restrict Omega] ∇ u := by
  refine ⟨W1p.mk (hv.toLp u) (hg.toLp _)
    (((hasWeakFDerivOn_gradient_of_contDiffOn hu).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv ?_),
    ?_, ?_⟩
  · filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  · rw [W1p.value_mk]
    exact hv.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hg.coeFn_toLp

open scoped Gradient in
/-- **A `C¹` function is a Sobolev function on compactly contained subdomains.** If `u` is `C¹`
on an open set `U` and `Ω` lies in a compact subset `K` of `U`, then `u` is represented by an
element of `W^{1,p}(Ω)` whose weak gradient is the classical gradient `∇u`. -/
theorem W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact {u : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hK : IsCompact K) (hΩK : (Omega : Set E) ⊆ K)
    (hKU : K ⊆ U) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] ∇ u := by
  have hgrad : ContinuousOn (∇ u) U :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hU le_rfl)
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn (hu.mono (hΩK.trans hKU))
    ((hu.continuousOn.mono hKU).memLp_restrict_of_subset_isCompact hK Omega.isOpen.measurableSet
      hΩK p)
    ((hgrad.mono hKU).memLp_restrict_of_subset_isCompact hK Omega.isOpen.measurableSet hΩK p)

end

end TauCeti
