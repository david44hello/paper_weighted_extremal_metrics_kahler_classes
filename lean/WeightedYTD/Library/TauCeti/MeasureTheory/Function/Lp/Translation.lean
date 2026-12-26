/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.Translation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Calculus.SegmentIncrement
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Prod
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.Support
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import WeightedYTD.Library.TauCeti.Topology.MetricSpace.Holder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The `Lᵖ` translation estimate

This file develops continuous translation of `Lᵖ` functions on a space with continuous addition
carrying a right-invariant measure, translation equivalences on additive groups, and the
quantitative translation estimate for `C¹` functions on a real normed space:

`‖u(· + h) - u‖_p ≤ ‖h‖ ‖Du‖_p`.

Translation of `Lᵖ` classes is a linear isometric equivalence, it is an action of the additive
group, and for `1 ≤ p < ∞` it is strongly continuous. The translation increments of any `Lᵖ`
function tend to zero for every `p < ∞`, including the quasi-normed range `p < 1`, by density of
simple functions. The translation estimate is the quantitative form of this continuity
for a `C¹` function, and needs no integrability of the function itself.

## Main declarations

* `MeasureTheory.Lp.continuous_compMeasurePreserving_add_right`: strong continuity of translation
  of `Lᵖ` classes for `p < ∞`.
* `MeasureTheory.Measure.translateLp`: translation by a group element as a linear
  isometric equivalence of `Lᵖ`.
* `MeasureTheory.Measure.coeFn_translateLp`, `MeasureTheory.MemLp.coeFn_translateLp_toLp`:
  translation is almost everywhere precomposition by addition.
* `MeasureTheory.Measure.coeFn_translateLp_ae_eq`: translates of almost everywhere equal
  functions are almost everywhere equal, also between different exponents.
* `MeasureTheory.MemLp.restrict_Ici_indicator_comp_sub`: the translate
  `u ↦ f(u - t₀) 1_{u ≥ t₀}`, for `t₀ ≥ 0`, of a function in `Lᵖ` on `[0, ∞)` is again in `Lᵖ` on
  `[0, ∞)`.
* `ContinuousLinearMap.compLpL_translateLp`: translation commutes with postcomposition by a
  continuous linear map.
* `MeasureTheory.Measure.translateLp_zero`, `MeasureTheory.Measure.translateLp_symm`,
  `MeasureTheory.Measure.translateLp_add`: translation is an action of the additive group.
* `MeasureTheory.Measure.integral_translateLp`: change of variables in a pairing with a translated
  `Lᵖ` class.
* `MeasureTheory.Measure.continuous_translateLp`: strong continuity of `translateLp` for `p < ∞`.
* `TauCeti.integrable_smul_translateLp`: for `p < ∞`, the translates of an `Lᵖ` function weighted
  by an integrable kernel form a Bochner-integrable `Lᵖ`-valued function.
* `MeasureTheory.Measure.tendsto_translateLp_of_tendsto`: translates of convergent `Lᵖ` classes
  by vanishing translations converge to the same limit.
* `MeasureTheory.Measure.enorm_translateLp_sub`: identifies the norm of an `Lᵖ` translation
  increment with its pointwise `eLpNorm`.
* `MeasureTheory.Measure.setLIntegral_eNorm_translateLp_sub_ne_top`,
  `MeasureTheory.Measure.lintegral_eNorm_mul_eLpNorm_sub_le`,
  `MeasureTheory.Measure.toReal_setLIntegral_eNorm_translateLp_sub`: integrals of the translation
  increments over a set: they are finite over a set of finite measure, they bound the increments
  integrated against a bounded kernel supported in the set, and over a ball they are a multiple of
  the average increment.
* `MeasureTheory.MemLp.comp_add_right_restrict_of_mapsTo`: translation preserves `Lᵖ` on a smaller
  domain whose translate stays in the original domain.
* `Filter.EventuallyEq.comp_add_right_restrict_of_mapsTo`: the same for almost everywhere
  equality.
* `MeasureTheory.tendsto_eLpNorm_indicator_const_comp_add_sub`: translation increments of the
  indicator of a set of finite measure tend to zero, for every `p < ∞`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub`: translation increments of an `Lᵖ` function
  tend to zero, for every `p < ∞`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_restrict_closedBall`: translates escaping to
  infinity tend to zero in `Lᵖ` on every ball, for `p < ∞`.
* `MeasureTheory.MemLp.ae_eq_zero_of_tendsto_eLpNorm_comp_add_sub`: translates of a nonzero `Lᵖ`
  function escaping to infinity have no `Lᵖ` limit, for `0 < p < ∞`.
* `MeasureTheory.eLpNorm_comp_add_right`, `MeasureTheory.eLpNorm_comp_sub_right`: translation
  invariance of the `Lᵖ` seminorm.
* `MeasureTheory.Measure.eLpNorm_translateLp`: translation of an `Lᵖ` class preserves its
  `Lᵠ` seminorm for every exponent `q`.
* `MeasureTheory.eLpNorm_comp_add_sub_le_two_mul`: a translation increment is at most twice the
  function.
* `TauCeti.eLpNorm_sum_comp_add_le`: a sum of translates `∑_{i ∈ s} g(· + v i)` has `Lᵖ` seminorm
  at most `N ^ (1/p - 1)₊ #s ‖g‖_p`, where `N` is the number of distinct shifts.
* `ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply`: the local translation estimate,
  bounding the increment on a set `K` by the directional derivative on a set containing the
  segments `[x, x + h]`, `x ∈ K`.
* `ContDiff.lintegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`: the global translation estimate.
* `ContDiff.tendsto_eLpNorm_comp_add_sub`: continuity of translation in `Lᵖ` for a `C¹` function
  with `Lᵖ` derivative.
* `ContDiff.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv`: the second-order
  translation estimate, bounding a mixed second difference by the second derivative.
* `HasCompactSupport.tendsto_eLpNorm_inv_smul_comp_add_smul_sub_sub_fderiv`: difference quotients
  of a compactly supported `C¹` function converge in `Lᵖ` to its directional derivative.
* `LipschitzWith.eLpNorm_comp_add_sub_le`, `LipschitzWith.eLpNorm_inv_smul_comp_add_smul_sub_le`:
  the translation increments and difference quotients of a Lipschitz function are bounded in every
  `Lᵖ` by the measure of its support.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Proposition 9.3; L. C. Evans, *Partial Differential Equations*, Chapter 5.
-/

public section

noncomputable section

open _root_.MeasureTheory Set
open scoped ENNReal NNReal symmDiff

namespace MeasureTheory

namespace Lp

variable {E F : Type*} [Add E] [MeasurableSpace E] [TopologicalSpace E] [ContinuousAdd E]
  [BorelSpace E] [R1Space E] [NormedAddCommGroup F] {mu : Measure E} [mu.IsAddRightInvariant]
  [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation of a fixed `Lᵖ` class depends continuously on the translation parameter when
`p < ∞`. -/
theorem continuous_compMeasurePreserving_add_right (hp : p ≠ ∞) (f : Lp F p mu) :
    Continuous fun h : E ↦ compMeasurePreserving (· + h) (measurePreserving_add_right mu h) f := by
  let T : E → C(E, E) := fun h ↦ ⟨(· + h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  exact continuous_const.compMeasurePreservingLp hT
    (fun h ↦ measurePreserving_add_right mu h) hp

end Lp

namespace Measure

section LpTranslation

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation by `h` on `Lᵖ`, as a linear isometric equivalence: almost everywhere it sends `f`
to `f (· + h)`, and its inverse is translation by `-h`. -/
def translateLp (mu : Measure E) [mu.IsAddRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : E) : Lp F p mu ≃ₗᵢ[ℝ] Lp F p mu :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_add_right mu h)
    (measurePreserving_add_right mu (-h))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

/-- Translation by `h` is almost everywhere precomposition by addition of `h`. -/
theorem coeFn_translateLp (h : E) (f : Lp F p mu) :
    ⇑(translateLp mu p h f) =ᵐ[mu] ⇑f ∘ (· + h) := by
  rw [translateLp]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Translation by zero is the identity on `Lᵖ`. -/
@[simp]
theorem translateLp_zero (f : Lp F p mu) : translateLp mu p 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translateLp (mu := mu) 0 f] with x hx
  simpa only [Function.comp_apply, add_zero] using hx

/-- Translation of a fixed `Lᵖ` class depends continuously on the translation parameter when
`p < ∞`. -/
theorem continuous_translateLp [TopologicalSpace E] [ContinuousAdd E] [BorelSpace E] [R1Space E]
    [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] (hp : p ≠ ∞) (f : Lp F p mu) :
    Continuous fun h : E ↦ translateLp mu p h f := by
  simpa only [translateLp, Lp.compMeasurePreservingₗᵢEquiv_apply] using
    Lp.continuous_compMeasurePreserving_add_right hp f

end LpTranslation

end Measure

namespace MemLp

/-- The translate of the `Lᵖ` class of `f` by `h` is almost everywhere `f (· + h)`. -/
theorem coeFn_translateLp_toLp {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E}
    [mu.IsAddRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → F} (hf : MemLp f p mu) (h : E) :
    ⇑(mu.translateLp p h (hf.toLp f)) =ᵐ[mu] fun x ↦ f (x + h) :=
  (Measure.coeFn_translateLp h (hf.toLp f)).trans
    ((measurePreserving_add_right mu h).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

section

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

/-- An `Lᵖ` function remains `Lᵖ` after translation on any set whose translate lies in the
original domain. This is the restricted-domain counterpart of precomposition by
`MeasureTheory.Measure.translateLp`. -/
theorem comp_add_right_restrict_of_mapsTo [TopologicalSpace F] [ContinuousENorm F]
    {Omega V : Set E} {h : E} {f : E → F}
    (hf : MemLp f p (mu.restrict Omega)) (hVO : MapsTo (· + h) V Omega) :
    MemLp (fun x => f (x + h)) p (mu.restrict V) :=
  (hf.comp_measurePreserving ((measurePreserving_add_right mu h).restrict_preimage_emb
    (measurableEmbedding_addRight h) Omega)).mono_measure
    (Measure.restrict_mono_set mu hVO.subset_preimage)

end

variable {E F : Type*} [AddZeroClass E] [MeasurableSpace E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

end MemLp

/-- For `p < ∞`, weighting the translates `f(· - y)` of an `Lᵖ` function by an integrable kernel
gives a Bochner-integrable `Lᵖ`-valued function of `y`. The kernel may take values in any normed
field acting on `F`, for instance `ℝ` or `ℂ`. -/
theorem _root_.TauCeti.integrable_smul_translateLp {G F 𝕜 : Type*} [AddGroup G]
    [TopologicalSpace G] [ContinuousAdd G] [ContinuousNeg G] [R1Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedField 𝕜] [NormedSpace 𝕜 F] {μ : Measure G} [μ.IsAddRightInvariant]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {k : G → 𝕜} (hk : Integrable k μ) (f : Lp F p μ) :
    Integrable (fun y ↦ k y • μ.translateLp p (-y) f) μ :=
  hk.smul_of_top_left <| memLp_top_of_bound
    ((Measure.continuous_translateLp hp f).comp continuous_neg).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)

end MeasureTheory

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}

/-- **The powered segment estimate in the direction of the increment.** For a `C¹` function and
`r ≥ 1`, the `r`-th power of `‖u(x + h) - u(x)‖` is bounded by the integral along `[x, x + h]`
of the `r`-th power of the directional derivative `Du · h`. -/
theorem ContDiff.enorm_sub_rpow_le_lintegral_fderiv_apply (hu : ContDiff ℝ 1 u)
    {r : ℝ} (hr : 1 ≤ r) (x h : E) :
    ‖u (x + h) - u x‖ₑ ^ r ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ ^ r := by
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
  have huniv : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have hsegment := TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply x h
    (fun t _ => (hu.differentiable one_ne_zero) (x + t • h))
  -- Jensen's inequality costs no measure factor because `Icc 0 1` has volume one.
  calc ‖u (x + h) - u x‖ₑ ^ r
      ≤ (∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ) ^ r :=
        ENNReal.rpow_le_rpow hsegment hr0.le
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ ^ r := by
        simpa [huniv] using TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
          (μ := volume.restrict (Icc (0 : ℝ) 1)) (u := fun t : ℝ => ‖fderiv ℝ u (x + t • h) h‖ₑ) hr

end Calculus

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [SFinite mu] [mu.IsAddRightInvariant]
  {u : E → F}

/-- **The local translation estimate in `∫⁻` form**: for a `C¹` function and `1 ≤ r`, if every
segment `[x, x + h]` starting in `K` lies in the measurable set `T`, then

`∫_K ‖u(x + h) - u(x)‖ ^ r dx ≤ ∫_T ‖Du(x) h‖ ^ r dx`.

Only the directional derivative `Du · h` enters, and only on `T`. -/
theorem ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le (hu : ContDiff ℝ 1 u) {r : ℝ}
    (hr : 1 ≤ r) (h : E) {K T : Set E} (hT : MeasurableSet T)
    (hKT : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ T) :
    ∫⁻ x in K, ‖u (x + h) - u x‖ₑ ^ r ∂mu ≤ ∫⁻ x in T, ‖fderiv ℝ u x h‖ₑ ^ r ∂mu := by
  -- Cut the derivative off to `T` before exchanging the integrals over `x` and the segment.
  set g : E → ℝ≥0∞ := T.indicator fun y => ‖fderiv ℝ u y h‖ₑ ^ r
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const.comp (((hu.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).eNorm)).measurable.indicator hT
  have hjoint : Measurable fun z : E × ℝ => g (z.1 + z.2 • h) :=
    hg.comp (by fun_prop : Continuous fun z : E × ℝ => z.1 + z.2 • h).measurable
  calc ∫⁻ x in K, ‖u (x + h) - u x‖ₑ ^ r ∂mu
      ≤ ∫⁻ x in K, (∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h)) ∂mu := by
        refine setLIntegral_mono hjoint.lintegral_prod_right' fun x hx => ?_
        refine (hu.enorm_sub_rpow_le_lintegral_fderiv_apply hr x h).trans
          (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
        simp [g, indicator_of_mem (hKT x hx t ht)]
    _ ≤ ∫⁻ x, (∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h)) ∂mu := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Icc (0 : ℝ) 1, (∫⁻ x, g (x + t • h) ∂mu) :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ x in T, ‖fderiv ℝ u x h‖ₑ ^ r ∂mu := by
        rw [setLIntegral_congr_fun measurableSet_Icc fun t _ =>
          lintegral_add_right_eq_self g (t • h), lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Icc, lintegral_indicator hT]
        simp

/-- **The local `Lᵖ` translation estimate**: for a `C¹` function and `1 ≤ p ≤ ∞`, if every
segment `[x, x + h]` starting in `K` lies in the measurable set `T`, then

`‖u(· + h) - u‖_{Lᵖ(K)} ≤ ‖Du · h‖_{Lᵖ(T)}`.

Unlike `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`, the right-hand side sees only the
derivative in the direction `h`, and only on `T`: this is the form in which translation increments
of a function defined on a domain are controlled away from the boundary. -/
theorem ContDiff.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply [SecondCountableTopology E]
    (hu : ContDiff ℝ 1 u) {p : ℝ≥0∞} (hp : 1 ≤ p) (h : E) {K T : Set E}
    (hT : MeasurableSet T) (hKT : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ T) :
    eLpNorm (fun x => u (x + h) - u x) p (mu.restrict K)
      ≤ eLpNorm (fun x => fderiv ℝ u x h) p (mu.restrict T) := by
  have hsub : Continuous fun x => u (x + h) - u x := by fun_prop
  have hfd : Continuous fun x => fderiv ℝ u x h :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  by_cases hp' : p = ∞
  · subst p
    rw [eLpNorm_exponent_top hsub.aestronglyMeasurable,
      eLpNorm_exponent_top hfd.aestronglyMeasurable]
    let C := eLpNormEssSup (fun x => fderiv ℝ u x h) (mu.restrict T)
    let g : E → ℝ≥0∞ := T.indicator fun x => ‖fderiv ℝ u x h‖ₑ
    have hg : Measurable g := hfd.eNorm.measurable.indicator hT
    have hgC : ∀ᵐ x ∂mu, g x ≤ C := by
      filter_upwards [(ae_restrict_iff' hT).1
        (ae_le_eLpNormEssSup (f := fun x => fderiv ℝ u x h))] with x hx
      by_cases hxT : x ∈ T
      · simpa only [g, indicator_of_mem hxT] using hx hxT
      · simp only [g, indicator_of_notMem hxT, zero_le]
    have hjoint : Measurable fun z : E × ℝ => g (z.1 + z.2 • h) :=
      hg.comp (by fun_prop : Continuous fun z : E × ℝ => z.1 + z.2 • h).measurable
    -- Fubini transports the essential bound to almost every segment starting point.
    have hsegments : ∀ᵐ x ∂mu, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        g (x + t • h) ≤ C :=
      (Measure.ae_ae_comm (μ := mu) (ν := volume.restrict (Icc (0 : ℝ) 1))
        (p := fun x t => g (x + t • h) ≤ C)
        (measurableSet_le hjoint measurable_const)).2
        (Filter.Eventually.of_forall fun t =>
          (measurePreserving_add_right mu (t • h)).quasiMeasurePreserving.tendsto_ae.eventually hgC)
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    refine (ae_restrict_iff (measurableSet_le hsub.eNorm.measurable measurable_const)).2 ?_
    filter_upwards [hsegments] with x hx hxK
    calc ‖u (x + h) - u x‖ₑ
        ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ := by
          simpa only [ENNReal.rpow_one] using
            hu.enorm_sub_rpow_le_lintegral_fderiv_apply (r := 1) le_rfl x h
      _ = ∫⁻ t in Icc (0 : ℝ) 1, g (x + t • h) :=
        setLIntegral_congr_fun measurableSet_Icc fun t ht =>
          (indicator_of_mem (hKT x hxK t ht) (fun y => ‖fderiv ℝ u y h‖ₑ)).symm
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, C := lintegral_mono_ae hx
      _ = C := by simp [Real.volume_Icc]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hsub.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hfd.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (hu.setLIntegral_enorm_comp_add_sub_rpow_le hr h hT hKT)
      (by positivity)

end Translation
