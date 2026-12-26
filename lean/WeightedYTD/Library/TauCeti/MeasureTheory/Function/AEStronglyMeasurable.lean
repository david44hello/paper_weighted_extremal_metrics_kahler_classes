/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.AEStronglyMeasurable of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Order.Filter.IndicatorFunction
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.MetricSeparated

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Almost everywhere strong measurability

This file provides lemmas for establishing `AEStronglyMeasurable` with respect to infima of
antitone sequences of σ-algebras, as needed for tail σ-algebras and reverse martingales.
Precomposition lemmas cover maps with absolutely continuous pushforwards and measurable families
of translations, and star-scalar-product lemmas show that replacing a scalar multiplier `f` by
`star ∘ f` preserves a.e. strong measurability of `f • u` without any measurability hypothesis on
`f`.
## Main results

- `aestronglyMeasurable_of_tendsto_ae'`: an a.e. pointwise limit of `AEStronglyMeasurable[m]`
  functions is `AEStronglyMeasurable[m]`, for an arbitrary measurable space `m` on `α`, unrelated to
  the measure's ambient σ-algebra `m₀` (Mathlib's `aestronglyMeasurable_of_tendsto_ae` covers only
  the `m = m₀` case).
- `aestronglyMeasurable_iInf_of_antitone`: if a function is `AEStronglyMeasurable` with respect to
  each σ-algebra in an antitone sequence, then it is `AEStronglyMeasurable` with respect to their
  infimum.
- `aestronglyMeasurable_iInf_of_tendsto_ae_antitone`: an a.e. limit of a sequence adapted to an
  antitone family `𝔽` is `AEStronglyMeasurable[⨅ n, 𝔽 n]`.
- `MeasureTheory.AEStronglyMeasurable.congr_inseparable`: a function almost everywhere pointwise
  inseparable from an `AEStronglyMeasurable[m]` function is `AEStronglyMeasurable[m]`, the
  `Inseparable` analogue of `AEStronglyMeasurable.congr` for codomains that are not T₀.
- `MeasureTheory.AEStronglyMeasurable.indicator'`: extending an `AEStronglyMeasurable[m]`
  function by zero outside an `m`-measurable set, for an arbitrary measurable space `m`.
- `MeasureTheory.aestronglyMeasurable_of_forall_restrict`: on a σ-finite measure space, a function
  that is a.e. strongly measurable on every measurable set of finite measure is a.e. strongly
  measurable.
- `MeasureTheory.AEStronglyMeasurable.comp_aemeasurable_of_map_absolutelyContinuous`: if
  `μ.map f ≪ ν`, precomposition with an a.e.-measurable `f` preserves almost-everywhere strong
  measurability.
- `MeasureTheory.AEStronglyMeasurable.of_restrict_of_ae_compl_eq`: a function that is a.e.
  strongly measurable for `μ.restrict s` and agrees almost everywhere off `s` with an a.e.
  strongly measurable function is a.e. strongly measurable for `μ`, even if `s` is not measurable.
- `MeasureTheory.AEStronglyMeasurable.comp_prod_sub`: a measurable family of translations
  preserves a.e. strong measurability for the product measure.
- `MeasureTheory.aestronglyMeasurable_uncurry_sum_indicator`: a function of two variables that is
  piecewise in the first variable on a finite measurable family, with a.e. strongly measurable
  slices, is a.e. strongly measurable for the product measure.
- `MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_ae_eq_norm_le`: an a.e. strongly
  measurable function with `‖f‖ ≤ C` almost everywhere agrees almost everywhere with a strongly
  measurable function bounded everywhere by `max C 0`.
- `MeasureTheory.AEStronglyMeasurable.comap_self`: an a.e. strongly measurable function is a.e.
  strongly measurable for the σ-algebra it generates.
- `MeasureTheory.AEStronglyMeasurable.of_smul_restrict_norm_ne_zero`: over a seminormed ring `𝕜`
  acting on a seminormed module `E` with `‖c • x‖ = ‖c‖ * ‖x‖`, if `t ↦ f t • u t` and `u` are
  a.e. strongly measurable, then `f` is a.e. strongly measurable on `{t | ‖u t‖ ≠ 0}`, with no
  measurability hypothesis on `f`.
- `MeasureTheory.aestronglyMeasurable_star_smul_of_aestronglyMeasurable` and
  `MeasureTheory.aestronglyMeasurable_star_smul_iff`: over a seminormed ring `𝕜` with a
  continuous star involution and a seminormed `𝕜`-module `E` with `‖c • x‖ = ‖c‖ * ‖x‖` (for
  instance a normed space over a normed field, or a quaternionic module), for an a.e. strongly
  measurable `u : α → E`, `t ↦ star (f t) • u t` is a.e. strongly measurable if and only if
  `t ↦ f t • u t` is, with no measurability hypothesis on `f`.
- `MeasureTheory.AEStronglyMeasurable.of_id_mul`: a real function `f` is a.e. strongly
  measurable whenever `x ↦ x * f x` is, including for measures with an atom at zero.
- `MeasureTheory.AEStronglyMeasurable.exists_isSeparable_submodule_ae_mem`: two a.e. strongly
  measurable functions take values almost everywhere in a common closed separable submodule.
- `TauCeti.not_aestronglyMeasurable_restrict_of_pairwise_le_dist`: under a null-singleton measure, a
  map sending a set of nonzero measure to pairwise `ε`-separated points (`ε > 0`) is not a.e.
  strongly measurable on that set.

The antitone σ-algebra results hold for a codomain in any second-countable conditionally complete
linear order with the order topology (`ℝ` qualifies); no σ-algebra on the codomain is needed, since
a.e. strong measurability is topological. The witness σ-algebras `m N` need not be related to the
measure's ambient σ-algebra `m₀`.

Adapted from `cameronfreer/exchangeability` (`Probability/SigmaAlgebraHelpers.lean`, pin
`e0532e59ceff23edab44dda9ab0655debbc9cc22`); the two a.e.-limit lemmas
(`aestronglyMeasurable_of_tendsto_ae'`, `aestronglyMeasurable_iInf_of_tendsto_ae_antitone`) are
adapted from the same source. These general-`m` / antitone statements have no Mathlib equivalent.
Written Mathlib-shaped for eventual upstreaming.
-/

public section

noncomputable section

open _root_.MeasureTheory Filter

open scoped Topology

namespace MeasureTheory

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace F]
  {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → F}

/-- A function `u` that is almost everywhere strongly measurable for `μ.restrict s`, and agrees
almost everywhere outside `s` with a function `v` almost everywhere strongly measurable for `μ`,
is almost everywhere strongly measurable for `μ`. The set `s` need not be measurable. -/
theorem AEStronglyMeasurable.of_restrict_of_ae_compl_eq {u v : α → F} {s : Set α}
    (hu : AEStronglyMeasurable u (μ.restrict s)) (hv : AEStronglyMeasurable v μ)
    (huv : ∀ᵐ x ∂μ, x ∉ s → u x = v x) : AEStronglyMeasurable u μ := by
  classical
  -- Glue a representative `u'` of `u` on `μ.restrict s` and a representative `v'` of `v` along a
  -- measurable hull `M` of `{u ≠ u'}` for `μ.restrict s`: use `v'` on `M` and `u'` off `M`.
  -- Almost every point of `M` lies outside `s`, where `u = v`.
  obtain ⟨u', hu', huu'⟩ := hu
  obtain ⟨v', hv', hvv'⟩ := hv
  set M := toMeasurable (μ.restrict s) {x | u x ≠ u' x}
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hMs : ∀ᵐ x ∂μ, x ∉ M ∩ s := by
    rw [← measure_eq_zero_iff_ae_notMem, ← Measure.restrict_apply hM, measure_toMeasurable]
    exact ae_iff.1 huu'
  refine ⟨M.piecewise v' u', hv'.piecewise hM hu', ?_⟩
  filter_upwards [huv, hvv', hMs] with x hx hxv hxM
  by_cases hxM' : x ∈ M
  · rw [Set.piecewise_eq_of_mem _ _ _ hxM', ← hxv]
    exact hx fun hxs ↦ hxM ⟨hxM', hxs⟩
  · rw [Set.piecewise_eq_of_notMem _ _ _ hxM']
    by_contra h
    exact hxM' (subset_toMeasurable _ _ h)

end MeasureTheory


