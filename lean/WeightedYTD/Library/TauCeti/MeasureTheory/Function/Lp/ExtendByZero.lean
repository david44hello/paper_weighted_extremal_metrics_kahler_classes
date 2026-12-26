/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.ExtendByZero of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Restrict
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Extension by zero between restricted `Lᵖ` spaces

An `Lᵖ` function on a null-measurable set `s` extends by zero to any larger set `t ⊇ s`, and the
extension has the *same* `Lᵖ` norm, because the added region contributes nothing.  This file
bundles that extension as a linear isometry

`TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs hst : Lp F p (μ.restrict s) →ₗᵢ[𝕜] Lp F p (μ.restrict t)`,

together with the almost-everywhere description of its values, `TauCeti.coeFn_extendByZeroLpₗᵢ`.

The one point that needs care is that `Lᵖ` elements are equivalence classes: `s.indicator ⇑f`
depends on the chosen representative `⇑f`, which is only pinned down `μ.restrict s`-almost
everywhere, whereas the answer must be pinned down `μ.restrict t`-almost everywhere.
`MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq₀` reconciles the two: an identity holding
`μ.restrict s`-almost everywhere survives multiplication by the indicator of `s` as an identity
against `μ`, hence against every restriction of `μ`.

## Main declarations

* `TauCeti.extendByZeroLpₗᵢ`: extension by zero as a linear isometry.
* `TauCeti.coeFn_extendByZeroLpₗᵢ` and `TauCeti.coeFn_extendByZeroLpₗᵢ_restrict`: the values of
  the extension, on `t` and back on `s`.
* `TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem` and `TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem`:
  the same values, split pointwise into the cases `x ∈ s` and `x ∉ s`.
* `TauCeti.extendByZeroLpₗᵢ_self` and `TauCeti.extendByZeroLpₗᵢ_extendByZeroLpₗᵢ`: extending
  along `s ⊆ s` is the identity, and extending twice is extending once.
* `TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq` and `TauCeti.coeFn_extendByZeroLpₗᵢ_comp`: the two ways
  an extension is recognised in practice — from a representative that already vanishes off `s`,
  and through pointwise postcomposition by a map fixing `0`.
* `TauCeti.setIntegral_extendByZeroLpₗᵢ`: integrating against the extension over `t` is
  integrating against the original function over `s`.
* `MeasureTheory.MemLp.of_restrict_of_support_subset`: the unbundled form for the whole space, a
  function supported in `s` and in `Lᵖ(s)` is in `Lᵖ`.
* `TauCeti.extendByZeroRestrict` and `TauCeti.coeFn_extendByZeroRestrict`: extension by zero
  from `μ.restrict s` to `μ` as a linear isometry, and its almost-everywhere values.
* `TauCeti.LpToLpRestrictCLM_castLpₗᵢ_extendByZeroLpₗᵢ` and
  `TauCeti.castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero`: extension by zero to
  the whole space and restriction (`LpToLpRestrictCLM`) undo each other, the second on functions
  vanishing off `s`.
* `TauCeti.castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM`: in general, restricting to `s` and then
  extending by zero to the whole space gives the class of `s.indicator f`.
* `TauCeti.extendByZeroRestrict_LpToLpRestrictCLM_eq_self`,
  `TauCeti.extendByZeroRestrict_surjective` and `TauCeti.extendByZeroRestrictEquiv`: for `p < ∞`,
  if every measurable subset of `sᶜ` has measure `0` or `∞`, every `Lᵖ(μ)` function vanishes off
  `s`, and extension by zero is a linear isometric equivalence `Lᵖ(μ.restrict s) ≃ Lᵖ(μ)` whose
  inverse is restriction; `TauCeti.coeFn_extendByZeroRestrictEquiv` and
  `TauCeti.coeFn_extendByZeroRestrictEquiv_symm` describe both directions almost everywhere.
* `TauCeti.tendsto_sub_castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM`: along a directed monotone
  open cover `U k` of a locally compact space, `f - 1_{U k} f → 0` in `Lᵖ` for `p < ∞`.
* `MeasureTheory.Lp.norm_le_of_ae_eq_indicator`: a representative of the zero extension from a
  measurable set `s` has `Lᵖ` norm at most the original one, even when the target set does not
  contain `s`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set

open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {F : Type*} [NormedAddCommGroup F] (𝕜 : Type*)
  [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p : ℝ≥0∞} {μ : Measure α} {s t : Set α}

/-- The indicator of `s` applied to an `Lᵖ(s)` function is in `Lᵖ(t)`, for every set `t`. -/
private theorem memLp_indicator_coeFn (hs : NullMeasurableSet s μ) (f : Lp F p (μ.restrict s)) :
    MemLp (s.indicator f) p (μ.restrict t) :=
  ((memLp_indicator_iff_restrict hs).2 (Lp.memLp f)).mono_measure Measure.restrict_le_self

/-- Extension by zero as a linear map; `TauCeti.extendByZeroLpₗᵢ` upgrades it to an isometry. -/
private def extendByZeroLpₗ (hs : NullMeasurableSet s μ) :
    Lp F p (μ.restrict s) →ₗ[𝕜] Lp F p (μ.restrict t) where
  toFun f := (memLp_indicator_coeFn hs f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ <| ae_restrict_of_ae ?_
    exact ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 (Lp.coeFn_add f g)).trans
      (.of_eq (indicator_add' s _ _))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ <| ae_restrict_of_ae ?_
    exact ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 (Lp.coeFn_smul c f)).trans
      (.of_eq (indicator_const_smul s c _))

/-- The value of `extendByZeroLpₗ`, as the class of the indicator of a representative. -/
private theorem extendByZeroLpₗ_apply (hs : NullMeasurableSet s μ) (f : Lp F p (μ.restrict s)) :
    extendByZeroLpₗ 𝕜 (t := t) hs f = (memLp_indicator_coeFn hs f).toLp _ :=
  rfl

variable (μ) in
/-- **Extension by zero as a linear isometry** `Lᵖ(s) → Lᵖ(t)` for a null-measurable `s ⊆ t`: a
function on `s` is regarded as a function on the larger set `t` by declaring it zero on `t \ s`.

It is an isometry, not merely a bounded map, because the enlarged region contributes nothing to
the `Lᵖ` norm; in particular the extension is injective, so `Lᵖ(s)` really does sit inside
`Lᵖ(t)`. -/
def extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t) :
    Lp F p (μ.restrict s) →ₗᵢ[𝕜] Lp F p (μ.restrict t) where
  toLinearMap := extendByZeroLpₗ 𝕜 hs
  norm_map' f := by
    rw [extendByZeroLpₗ_apply, Lp.norm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict (hs.mono Measure.restrict_le_self),
      Measure.restrict_restrict_of_subset hst, ← Lp.norm_def]

/-- **The extension by zero is the indicator of the original representative.** -/
theorem coeFn_extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t)
    (f : Lp F p (μ.restrict s)) :
    (extendByZeroLpₗᵢ 𝕜 μ hs hst f : α → F) =ᵐ[μ.restrict t] s.indicator (f : α → F) :=
  (memLp_indicator_coeFn hs f).coeFn_toLp

/-- **The extension by zero restricts back to the original function.** -/
theorem coeFn_extendByZeroLpₗᵢ_restrict [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t)
    (f : Lp F p (μ.restrict s)) :
    (extendByZeroLpₗᵢ 𝕜 μ hs hst f : α → F) =ᵐ[μ.restrict s] (f : α → F) :=
  ((coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f).filter_mono
    (ae_mono (Measure.restrict_mono hst le_rfl))).trans
    (indicator_ae_eq_restrict hs)

/-- **Recognising an extension by zero from a common representative.**  A function `h` supported
in `s` that represents `f` on `s` and `g` on `t` exhibits `g` as the zero-extension of `f`; this
is how a function already known to vanish off `s` is transported from `Lᵖ(s)` to `Lᵖ(t)`. -/
theorem extendByZeroLpₗᵢ_eq_of_ae_eq [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t)
    {h : α → F} (hsupp : Function.support h ⊆ s) {f : Lp F p (μ.restrict s)}
    {g : Lp F p (μ.restrict t)} (hf : ∀ᵐ x ∂μ.restrict s, f x = h x)
    (hg : ∀ᵐ x ∂μ.restrict t, g x = h x) : extendByZeroLpₗᵢ 𝕜 μ hs hst f = g :=
  Lp.ext <| ((coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f).trans <| ae_restrict_of_ae <|
    ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 hf).trans
      (.of_eq (indicator_eq_self.2 hsupp))).trans (Filter.EventuallyEq.symm hg)

/-- **Extension by zero commutes with pointwise postcomposition by a map fixing `0`.**  If `g'` is
the pointwise image of `f` under `L`, then the extension of `g'` is the pointwise image under `L`
of the extension of `f`: off `s` both sides are `L 0 = 0`. The source and target may have
different integrability exponents. -/
theorem coeFn_extendByZeroLpₗᵢ_comp {G : Type*} [NormedAddCommGroup G] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] {q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : NullMeasurableSet s μ) (hst : s ⊆ t) (L : F → G)
    (hL : L 0 = 0) {f : Lp F p (μ.restrict s)} {g' : Lp G q (μ.restrict s)}
    (hg' : ∀ᵐ x ∂μ.restrict s, g' x = L (f x)) :
    (extendByZeroLpₗᵢ 𝕜 μ hs hst g' : α → G) =ᵐ[μ.restrict t]
      fun x => L (extendByZeroLpₗᵢ 𝕜 μ hs hst f x) := by
  filter_upwards [coeFn_extendByZeroLpₗᵢ 𝕜 hs hst g', coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 hg')] with x h1 h2 h3
  rw [h1, h3, h2]
  exact congrFun (Set.indicator_comp_of_zero hL) x

/-- **Integrals against an extension by zero only see the original set.** For a pairing `L` with
`L x 0 = 0`, integrating `x ↦ L x (f₀ x)` over `t`, where `f₀` is the extension of `f` by zero, is
integrating `x ↦ L x (f x)` over `s`. The pairings met in weak formulations are `L x y = g x * y`
and `L x y = ⟪G x, y⟫`. -/
theorem setIntegral_extendByZeroLpₗᵢ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t) (L : α → F → E)
    (hL : ∀ x, L x 0 = 0)
    (f : Lp F p (μ.restrict s)) :
    ∫ x in t, L x (extendByZeroLpₗᵢ 𝕜 μ hs hst f x) ∂μ = ∫ x in s, L x (f x) ∂μ := by
  calc ∫ x in t, L x (extendByZeroLpₗᵢ 𝕜 μ hs hst f x) ∂μ
      = ∫ x in t, s.indicator (fun x => L x (f x)) x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f] with x hx
        rw [hx]
        by_cases hxs : x ∈ s
        · rw [indicator_of_mem hxs, indicator_of_mem hxs]
        · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, hL]
    _ = ∫ x in s, L x (f x) ∂μ := by
        rw [integral_indicator₀ (hs.mono Measure.restrict_le_self),
          Measure.restrict_restrict_of_subset hst]

end TauCeti

