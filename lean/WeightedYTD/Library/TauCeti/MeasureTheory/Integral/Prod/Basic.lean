/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Prod.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Product-measure helpers

Small pieces of product-measure theory with no `L²` or inner-product content.

* `MeasureTheory.lintegral_prod_mul_le` bounds the lower integral of a separated product
  of finite-valued nonnegative factors without assuming measurability.
* `TauCeti.ae_of_ae_fst` / `TauCeti.ae_of_ae_snd` transfer an a.e. statement about one factor to the
  product measure, along `Measure.quasiMeasurePreserving_fst` / `_snd`.
* `TauCeti.integral_integral_eq_integral_prod` is Fubini's theorem `∫ x, ∫ y, F (x, y) ∂ν ∂μ =
  ∫ z, F z ∂μ.prod ν` for `F` integrable for `μ.prod ν` when only `ν` is s-finite.
* `TauCeti.ae_eq_zero_of_ae_lintegral_eq_zero`: when only `ν` is s-finite, an almost everywhere
  measurable `g : α × β → ℝ≥0∞` vanishes `μ.prod ν`-almost everywhere if almost every section of
  `g` has zero lower integral.
* `TauCeti.integrable_left_of_mul_prod_of_ae_ne_zero`: integrability of a separated product whose
  right factor is nonzero almost everywhere implies integrability of its left factor.
* `TauCeti.exists_ae_eq_const_of_ae_prod_eq`: if `f x = g y` for almost every `(x, y)` in a product
  of nonzero measures, then `f` and `g` are almost everywhere the same constant. This is the
  uniqueness of a function of the form `f(x) + g(y)` up to one additive constant.
* `TauCeti.measurable_setLIntegral_of_measurableSet` proves measurability of a set integral whose
  truncating relation is jointly measurable, and
  `TauCeti.aestronglyMeasurable_setIntegral_of_measurableSet` is its Bochner form for a jointly
  measurable integrand, such as the retarded Duhamel integral `t ↦ ∫_{s < t} K t s ds`.
* `TauCeti.measurable_setLIntegral_closedBall`: for a measurable `g` on `X × X`, the integral of
  `g (x, ·)` over `closedBall x t` is measurable in `x`.
* `MeasureTheory.Integrable.integral_norm_mul_mul_prod_le`: the integrated norm of a separated
  product `k z.1 * g z.2` times an a.e. bounded weight is at most the weight bound times the
  product of the integrated norms of the factors.
* `TauCeti.lintegral_mul_setLIntegral_eq` exchanges a weighted integral of set integrals over an
  arbitrary parameter measure with the corresponding integral over the sections of the truncating
  relation.
* `MeasureTheory.Measure.lintegral_prod_three` writes the lower integral over a product with two
  s-finite factors as three successive lower integrals.
* `TauCeti.lintegral_lintegral_lintegral_rotate` moves the innermost of three iterated integrals
  outermost.
* `TauCeti.lintegral_cond_prod_le` bounds a lower Lebesgue integral over a product of two
  conditional laws by any bound the integrand satisfies on the rectangle conditioned on. Use it to
  estimate an integral against two independently conditioned coordinates when the integrand is
  controlled only on the pair of sets being conditioned on.
* `TauCeti.norm_integral_prod_sub_integral_prod_le_of_ae`: if the integrals over the second factor
  differ by at most `C` almost everywhere, the product integrals differ by at most `C` times the
  mass of the common finite first factor.
* `TauCeti.integrable_prod_restrict_of_continuous`: a continuous function on `α × β` vanishing on
  `(α \ K) × D` for compact `K` and `D` is integrable for `μ × ν|_D`, the integrability needed to
  apply Fubini's theorem to a compactly supported integrand over a compact parameter set.
* `TauCeti.integrable_uncurry_mul_of_norm_le`: a kernel `P x y` bounded on `s ×ˢ t`, with
  `μ s < ∞`, times a function `h y` integrable on `t` is integrable for `μ|_s × ν|_t`, the
  domination needed to apply Fubini's theorem to `∫_s ∫_t P x y * h y dy dx`.
* `TauCeti.setIntegral_eq_zero_of_forall_prod` is the binary-product specialization of the Dynkin
  (π-λ) step for Bochner integrals: a function whose integral vanishes on every measurable rectangle
  has vanishing integral on every measurable set. Rectangles are a π-system generating the product
  σ-algebra (`MeasureTheory.isPiSystem_prod`, `MeasureTheory.generateFrom_prod`), so this is the
  general `TauCeti.setIntegral_eq_zero_of_isPiSystem` instantiated at that π-system; the only work
  left here is extracting the whole-space hypothesis from the rectangle `univ ×ˢ univ`.
* `MeasureTheory.Measure.ae_eq_zero_of_marginal_right_eq_zero` transfers zeros of an
  a.e. nonnegative, a.e.-strongly measurable function's marginal to the function itself,
  assuming a.e. integrable sections.
* `MeasureTheory.Measure.ae_nonneg_integral_prod_right` preserves a.e. nonnegativity in the
  second marginal.
* `MeasureTheory.Measure.integrable_mul_comp_snd_of_integrable_marginal_mul` derives integrability
  of an a.e. nonnegative, a.e.-strongly measurable function times an arbitrary second-factor
  weight from integrability of its weighted marginal, assuming a.e. integrable sections.
* `TauCeti.enorm_integral_setIntegral_le_lintegral_lintegral` bounds an iterated integral
  truncated to a region `s ∈ S t` (such as `s < t`) by the iterated integral of the norm, as used
  to pass from bilinear to retarded estimates.
* `TauCeti.integral_setIntegral_Iio_eq_setIntegral` writes the iterated integral
  `∫ ∫_{s < t} f(s, t) ds dt` as the integral of `f` over the region `{(s, t) | s < t}`.
* `TauCeti.continuous_integral_of_hasCompactSupport_uncurry` and
  `TauCeti.hasCompactSupport_integral_of_hasCompactSupport_uncurry`: integrating a continuous
  compactly supported function of `(x, y)` in `y` gives a continuous compactly supported function
  of `x`.
* `TauCeti.integrable_and_integral_prod_le` deduces product-measure integrability and an integral
  bound for an a.e.-nonnegative kernel from a.e. slice integrability and an integrable slice
  majorant.
* `TauCeti.mul_integral_le_integral_prod_of_forall` integrates a slicewise lower bound
  `c F x ≤ ∫ g (x, y) dy` over the first factor: `c ∫ F ≤ ∫ g` over the product measure.
* `TauCeti.ae_eq_zero_prod_of_forall_integral_mul_eq_zero`: completeness passes from a countable
  complete system in the first variable of a product to the whole product, slice by slice.
* `TauCeti.integral_Ioi_integral_Ioi_pow_smul`: Fubini on the region `t < s < τ` of a half-line,
  `∫_t^∞ ∫_s^∞ (τ - s)^j g(τ) dτ ds = (j + 1)⁻¹ ∫_t^∞ (τ - t)^(j + 1) g(τ) dτ`, with the
  integrability of the integrand on `(t, ∞)²` (`TauCeti.integrable_indicator_lt_pow_smul`). This
  is Cauchy's formula for repeated integration from `+∞`.
* `MeasureTheory.MeasurePreserving.integral_integral_comp`: Fubini's theorem along a
  measure-preserving map `T : W × Z → Y` carrying `ν.prod μ` to `ρ` (for s-finite `μ`, `ν`).
* `MeasureTheory.integrable_integral_skew_product` and
  `MeasureTheory.integral_integral_skew_product`: integrability and Fubini identity for a
  skew-product substitution `(k, g) ↦ (S k, T k g)` between product measure spaces where `S`
  preserves `ν → ν'` and `μ.map (T k) = μ'` for `ν`-a.e. `k`.
* `MeasureTheory.integral_eq_of_probability_mean`: averaging a `μ`-integrable function over a
  probability space of `ν`-a.e. `μ`-preserving transformations leaves its Bochner integral
  unchanged.

## References

* `MeasureTheory.MeasurePreserving.integral_integral_comp`,
  `MeasureTheory.integrable_integral_skew_product`, and
  `MeasureTheory.integral_integral_skew_product` are adapted from
  `grh/src/Lib/General/Measure/IdempotentKernel.lean`
  (https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/IdempotentKernel.lean)
  of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to substitutions between
  distinct product measure spaces and `∀ᵐ k ∂ν, μ.map (T k) = μ'`.
* `MeasureTheory.integral_eq_of_probability_mean` generalizes `New.integral_eq_of_circle_mean` in
  `src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC)
  from the Haar measure on `UnitAddCircle` to an arbitrary probability measure.

-/

public section

namespace TauCeti

open _root_.MeasureTheory _root_.MeasureTheory.Measure Set
open scoped ENNReal ProbabilityTheory

variable {α β γ E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {κ : Measure γ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The truncated integral `t ↦ ∫⁻ x in {x | R t x}, g x ∂μ` of an a.e.-measurable integrand is
measurable when the truncating relation is jointly measurable. -/
theorem measurable_setLIntegral_of_measurableSet [SFinite μ] {g : α → ℝ≥0∞}
    {R : γ → α → Prop} (hR : MeasurableSet {z : γ × α | R z.1 z.2})
    (hg : AEMeasurable g μ) :
    Measurable fun t => ∫⁻ x in {x | R t x}, g x ∂μ := by
  let g' := hg.mk g
  have hRx : ∀ t : γ, MeasurableSet {x | R t x} := fun t => measurable_prodMk_left hR
  have heq : (fun t => ∫⁻ x in {x | R t x}, g x ∂μ) =
      fun t => ∫⁻ x in {x | R t x}, g' x ∂μ := by
    funext t
    exact lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk)
  rw [heq]
  have hind : ∀ t : γ, ∫⁻ x in {x | R t x}, g' x ∂μ =
      ∫⁻ x, {z : γ × α | R z.1 z.2}.indicator (fun z => g' z.2) (t, x) ∂μ := by
    intro t
    rw [← lintegral_indicator (hRx t)]
    rfl
  simp_rw [hind]
  exact ((hg.measurable_mk.comp measurable_snd).indicator hR).lintegral_prod_right'

end TauCeti


