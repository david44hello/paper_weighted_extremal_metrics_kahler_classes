/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.RCLike.Basic
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.RCLike.Rpow
import WeightedYTD.Library.TauCeti.Data.ENNReal.Inv

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Comparison of `Lᵖ` seminorms

On a finite measure space, Mathlib's exponent comparison
`eLpNorm_le_eLpNorm_mul_rpow_measure_univ` bounds the `L¹` seminorm by the `Lᵖ` seminorm (for
`1 ≤ p`) times a finite constant. This file packages that comparison as a convergence statement
both for the `L¹` seminorm and for the Bochner integral `∫ ‖f i‖ ∂μ`, the form in which `L¹`
convergence of a difference `f i = W i - a` is usually consumed.

It also contains the comparison of seminorms of exponents related by `1 / s = r / p` for pointwise
bounds `‖u‖ ≤ ‖f‖ ^ r`, with its consequence that the extremal function `|u| ^ (p - 2) u` of
`u ∈ Lᵖ` lies in the Hölder conjugate space, and Hölder's inequality
`MeasureTheory.MemLp.fun_prod` for a product of functions over a nonempty finset `s` with the
common exponent `p * s.card`.

On an arbitrary measure space, a common bound for the `Lᵖ` seminorm and the essential supremum
also bounds every intermediate `Lᵠ` seminorm (`MeasureTheory.eLpNorm_le_of_exponent_le`).
This comparison is useful for embeddings of real interpolation spaces. A function bounded almost
everywhere and vanishing off a set of finite measure lies in every `Lᵖ`
(`MeasureTheory.memLp_of_norm_le_of_measure_support_ne_top`), and so does the restriction of a
function to a set of finite measure on which it is bounded
(`MeasureTheory.memLp_indicator_of_forall_norm_le`).

## Main declarations

* `TauCeti.eLpNorm_le_eLpNorm_rpow`: if `‖u‖ ≤ ‖f‖ ^ r`, then `‖u‖_s ≤ ‖f‖_p ^ r` when
  `1 / s = r / p`.
* `TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one`: its form for Hölder conjugate exponents.
* `TauCeti.eLpNorm_le_rpow_inv_mul_eLpNorm_of_eLpNorm_norm_rpow_le`: a bound between seminorms of
  `‖f‖ ^ r` and `‖g‖ ^ r` is a bound between seminorms of `f` and `g` at `r` times the exponents.
* `MeasureTheory.exists_eLpNorm_le_mul_eLpNorm_of_le`: on a finite measure space,
  `‖f‖_p ≤ c ‖f‖_q` for `p ≤ q`, with `c` independent of `f`.
* `MeasureTheory.exists_eLpNorm_le_of_ae_norm_le`: on a set of finite measure, one constant
  bounds the `Lᵖ` seminorms of all functions with a common almost-everywhere norm bound.
* `TauCeti.memLp_fun_prod_of_memLp_mul_card`: a product over a nonempty finset `s` of functions
  in `L^(p * s.card)` lies in `Lᵖ`.
* `TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm`: convergence to zero in `Lᵖ`
  for `1 ≤ p` implies convergence to zero in `L¹`.
* `TauCeti.MeasureTheory.tendsto_setLIntegral_enorm_of_tendsto_setLIntegral_ofReal_norm_sq`: on
  sets of bounded measure, convergence to zero of `L²` norms implies that of `L¹` norms.
* `TauCeti.MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_one`: convergence to zero in `L¹`
  implies convergence to zero in `Lᵖ` for `p ≤ 1`.
* `TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm`: if `eLpNorm (f i) p μ → 0`
  for some `1 ≤ p`, then `∫ ‖f i‖ ∂μ → 0`.
* `TauCeti.MeasureTheory.not_tendsto_eLpNorm_sub_of_separated`: a sequence whose terms stay a
  definite `L¹` distance apart has no subsequence converging in `Lᵖ` for any `1 ≤ p`.
* `MeasureTheory.eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top`: the restriction of `f` to a
  set `s` satisfies `‖1_s f‖_p ≤ μ(s) ^ (1 / p) ‖f‖_{L^∞(s)}`.
* `MeasureTheory.eLpNorm_restrict_le_mul_measure_rpow_of_subset`: Hölder's inequality on a
  subset `V` of `T`, `‖f‖_{L^q(V)} ≤ ‖f‖_{Lᵖ(V)} μ(T) ^ (1 / q - 1 / p)` for `q ≤ p`.
* `MeasureTheory.MemLp.ofReal_rpow_sub_two_smul` and
  `MeasureTheory.MemLp.eLpNorm_ofReal_rpow_sub_two_smul_le`: for Hölder conjugates `p < ∞` and
  `q`, the extremal function `|u| ^ (p - 2) u` of `u ∈ Lᵖ` lies in `L^q`, with seminorm at most
  `‖u‖_p ^ (p - 1)`.
* `MeasureTheory.MemLp.norm_sq` and `MeasureTheory.eLpNorm_norm_sq`: the square of the norm of a
  function in `L^q` lies in `L^{q/2}`, with seminorm the square of its `L^q` seminorm.
-/

public section

open Filter _root_.MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

section Rpow

variable {α E F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- If `‖u‖ ≤ ‖f‖ ^ r` almost everywhere with `r ≥ 0`, then `‖u‖_s ≤ ‖f‖_p ^ r` for the exponent
`1 / s = r / p`. For `r = 0` this reads `‖u‖_∞ ≤ 1`. -/
theorem eLpNorm_le_eLpNorm_rpow {f : α → E} {u : α → F} {p s : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (hu : AEStronglyMeasurable u μ)
    (hs : s⁻¹ = ENNReal.ofReal r * p⁻¹) (hle : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖f x‖ ^ r) :
    eLpNorm u s μ ≤ eLpNorm f p μ ^ r := by
  rcases hr.eq_or_lt with rfl | hr
  · have hs : s = ∞ := by simpa using hs
    subst hs
    rw [ENNReal.rpow_zero, eLpNorm_exponent_top hu]
    simpa using eLpNormEssSup_le_of_ae_bound (C := 1) (by simpa using hle)
  · by_cases hf : AEStronglyMeasurable f μ
    · calc eLpNorm u s μ ≤ eLpNorm (fun x => ‖f x‖ ^ r) s μ := eLpNorm_mono_ae_real hu hle
        _ = eLpNorm f (s * ENNReal.ofReal r) μ ^ r := eLpNorm_norm_rpow f hf hr
        _ = eLpNorm f p μ ^ r := by
          congr 2
          have h0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
          rw [← inv_inv s, hs, ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
            inv_inv, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top,
            one_mul]
    · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_rpow_of_pos hr]
      exact le_top

/-- If `‖g‖ ≤ ‖f‖ ^ (q - 1)` almost everywhere, then `‖g‖_{q'} ≤ ‖f‖_q ^ (q - 1)` for Hölder
conjugate exponents `q < ∞` and `q'`. -/
theorem eLpNorm_le_eLpNorm_rpow_toReal_sub_one {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : q ≠ ∞) {f : α → E} {g : α → F} (hg : AEStronglyMeasurable g μ)
    (hle : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖ ^ (q.toReal - 1)) :
    eLpNorm g q' μ ≤ eLpNorm f q μ ^ (q.toReal - 1) := by
  have hr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hqq.one_le
  refine eLpNorm_le_eLpNorm_rpow (by linarith) hg ?_ hle
  rw [← ENNReal.HolderConjugate.sub_one_mul_inv q q' hq, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_toReal hq, ENNReal.ofReal_one]

end Rpow

end TauCeti

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  {μ : Measure α} {f : α → E} {p q : ℝ≥0∞}

/-- The restriction of `f` to a set `s` satisfies `‖1_s f‖_p ≤ μ(s) ^ (1 / p) ‖f‖_{L^∞(s)}`, on
any measure space, as long as `1_s f` is almost everywhere strongly measurable. The essential
supremum is taken over `s` only, for the measure `μ.restrict s`. -/
theorem eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α}
    (hf : AEStronglyMeasurable (s.indicator f) μ) (p : ℝ≥0∞) :
    eLpNorm (s.indicator f) p μ ≤ μ s ^ (1 / p.toReal) * eLpNorm f ∞ (μ.restrict s) := by
  set M := eLpNorm f ∞ (μ.restrict s)
  -- Compare `‖1_s f‖ₑ` with the constant `M` on a measurable hull of `s`.
  calc eLpNorm (s.indicator f) p μ
      ≤ eLpNorm ((toMeasurable μ s).indicator fun _ ↦ M) p μ := by
        refine eLpNorm_mono_eNorm_ae hf ?_
        filter_upwards [ae_imp_of_ae_restrict (ae_le_eLpNormEssSup (f := f) (μ := μ.restrict s))]
          with x hx
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (subset_toMeasurable μ s hxs),
            eNorm_eq_self]
          exact (hx hxs).trans eLpNormEssSup_le_eLpNorm_top
        · simp [hxs]
    _ ≤ ‖M‖ₑ * μ (toMeasurable μ s) ^ (1 / p.toReal) :=
        eLpNorm_indicator_const_le _ p (measurableSet_toMeasurable μ s).nullMeasurableSet
    _ = μ s ^ (1 / p.toReal) * M := by
        rw [measure_toMeasurable, eNorm_eq_self, mul_comm]

/-- The restriction of `f` to a measurable set `s` of finite measure on which `‖f‖ ≤ c` lies in
every `Lᵖ`. -/
theorem memLp_indicator_of_forall_norm_le {f : α → E} (hf : AEStronglyMeasurable f μ)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {c : ℝ} (hc : ∀ x ∈ s, ‖f x‖ ≤ c)
    (p : ℝ≥0∞) : MemLp (s.indicator f) p μ := by
  refine (memLp_top_of_bound_eNorm (hf.indicator hs) c.toNNReal (ae_of_all _ fun x ↦ ?_))
    |>.mono_exponent_of_measure_support_ne_top (fun x hx ↦ by simp [hx]) hμs le_top
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hc x hx)
  · simp [hx]

section Extremal

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- **The extremal function of an `Lᵖ` function.** For Hölder conjugates `p < ∞` and `q` and
`u ∈ Lᵖ(μ)`, the function `|u| ^ (p - 2) u` has `L^q` seminorm at most `‖u‖_p ^ (p - 1)`. -/
theorem MemLp.eLpNorm_ofReal_rpow_sub_two_smul_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [p.HolderConjugate q] (hp : p ≠ ∞) {u : α → G} (hu : MemLp u p μ) :
    eLpNorm (fun x ↦ ((‖u x‖ ^ (p.toReal - 2) : ℝ) : 𝕜) • u x) q μ ≤
      eLpNorm u p μ ^ (p.toReal - 1) :=
  TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hp
    ((RCLike.continuous_ofReal.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable).smul
      hu.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ TauCeti.norm_ofReal_rpow_sub_two_smul_le p.toReal (u x))

variable (𝕜) in
/-- For Hölder conjugates `p < ∞` and `q` and `u ∈ Lᵖ(μ)`, the extremal function
`|u| ^ (p - 2) u` lies in `L^q(μ)`. -/
theorem MemLp.ofReal_rpow_sub_two_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [hpq : p.HolderConjugate q] (hp : p ≠ ∞) {u : α → G} (hu : MemLp u p μ) :
    MemLp (fun x ↦ ((‖u x‖ ^ (p.toReal - 2) : ℝ) : 𝕜) • u x) q μ := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hpq.one_le
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero q p)).2
    ((hu.eLpNorm_ofReal_rpow_sub_two_smul_le 𝕜 hp).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hu.eLpNorm_ne_top))

end Extremal

end MeasureTheory
