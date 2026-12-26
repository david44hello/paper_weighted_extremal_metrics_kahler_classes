/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.W1p.Restriction of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.MeasureTheory.Integral.Average
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.Support

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Restriction of first-order Sobolev functions

A weakly differentiable function on an open set remains weakly differentiable on every smaller
open set.  This file packages that operation as the contractive continuous linear map
`TauCeti.W1p.restrictL`.  Its value and weak gradient are represented by the same functions on
the smaller domain, and restriction is functorial.

Restriction is the basic localization operation for Sobolev spaces.  In particular, it lets
interior regularity arguments pass from a weak solution on `Ω` to smaller open sets.

## Main declarations

* `TauCeti.W1p.restrictL`: the contractive restriction map from `W^{1,p}(Ω)` to
  `W^{1,p}(U)` for `U ⊆ Ω`.
* `TauCeti.W1p.value_restrictL` and `TauCeti.W1p.gradient_restrictL`: restriction commutes with
  the value and weak-gradient projections; their `_ae` variants (`W1p.value_restrictL_ae`,
  `W1p.value_restrictL_ae_of_subset`, `W1p.setIntegral_comp_value_restrictL`) identify
  representatives and set integrals of compositions on subsets of `U`.
* `TauCeti.W1p.value_restrictL_add_const_ae`: the value of a restriction shifted by a constant.
* `TauCeti.W1p.value_restrictL_ae_eq_zero_of_notMem`: a function vanishing off a set still vanishes
  off it after restriction.
* `TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae` and
  `TauCeti.W1p.gradient_restrictL_ofTestFunctionₗ_ae`: a restricted test function has its original
  value and gradient almost everywhere on the smaller open set, and
  `TauCeti.W1p.restrictL_ofTestFunctionₗ_eq_of_eqOn`: it is the jet of any test function on the
  smaller set that agrees with it there.
* `TauCeti.W1p.norm_restrictL_eq_of_value_ae_eq_zero_of_isClosed`: restriction preserves the norm
  of a function vanishing off a closed set `K` with `Ω ∩ K ⊆ U`.
* `TauCeti.W1p.restrictL_self` and `TauCeti.W1p.restrictL_restrictL`: restriction is functorial.
* `TauCeti.W1p.norm_value_restrictL_le` and `TauCeti.W1p.norm_gradient_restrictL_le`: restriction
  does not increase the `Lᵖ` norms of the value and of the weak gradient.
* `TauCeti.W1p.norm_value_restrictL_ofTestFunctionₗ` and
  `TauCeti.W1p.norm_gradient_restrictL_ofTestFunctionₗ`: the `Lᵖ` norms of a restricted test
  function and of its gradient are those of the test function and of its derivative on the smaller
  open set.
* `TauCeti.W1p.setIntegral_norm_gradient_rpow_eq_norm_gradient_restrictL_rpow` and
  `TauCeti.W1p.setIntegral_norm_value_rpow_eq_norm_value_restrictL_rpow`: powers of restricted `Lᵖ`
  norms as integrals over the smaller open set, for finite `p`.
* `TauCeti.W1p.setIntegral_norm_gradient_sub_sq_eq`: the `L²` distance on the smaller set between
  the weak gradients of a function and of a function defined only there.
* `TauCeti.W1p.continuous_setAverage_value`: the mean of the value component over a fixed
  subset depends continuously on the Sobolev function.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
* The restricted norm identities generalize the square identities adapted from Otis Chodosh's
  formalization in
  [`ForTauCeti/Analysis/PDE/Caccioppoli/Norm.lean`](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/fe6fa284d9cc53f70c80ba9c9be619cb13ab1b89/ForTauCeti/Analysis/PDE/Caccioppoli/Norm.lean).
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {S : Set E}

/-! ### Restriction of ambient jets -/

omit [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
/-- Restriction of an `Lᵖ` value-gradient jet to a smaller open set. -/
def Sobolev1JetLp.restrictL (hU : U ≤ Omega) :
    Sobolev1JetLp mu Omega p →L[ℝ] Sobolev1JetLp mu U p :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
/-- Restricting an ambient jet keeps the same representative on the smaller open set. -/
theorem Sobolev1JetLp.coeFn_restrictL (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.restrictL hU J =ᵐ[mu.restrict U] J := by
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) J

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
/-- Restriction of ambient jets does not increase the `Lᵖ` norm. -/
theorem Sobolev1JetLp.norm_restrictL_le (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    ‖Sobolev1JetLp.restrictL hU J‖ ≤ ‖J‖ := by
  have hop : ‖Sobolev1JetLp.restrictL (mu := mu) (p := p) hU‖ ≤ 1 := by
    simpa only [Sobolev1JetLp.restrictL, ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := Sobolev1Jet E) (p := p)
        (μ := mu.restrict U) (ν := mu.restrict Omega) (c := 1) (by simp)
        (by simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))
  simpa only [one_mul] using
    (Sobolev1JetLp.restrictL (mu := mu) (p := p) hU).le_of_opNorm_le hop J

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
/-- The value component of a restricted ambient jet is the restriction of its value component. -/
@[simp]
theorem Sobolev1JetLp.value_restrictL (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.value (Sobolev1JetLp.restrictL hU J) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))
        (Sobolev1JetLp.value J) := by
  apply Lp.ext
  have hmeasure : mu.restrict U ≤ (1 : ENNReal) • mu.restrict Omega := by
    simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)
  have hvalue := (Sobolev1JetLp.value_apply_ae J).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  filter_upwards [Sobolev1JetLp.value_apply_ae (Sobolev1JetLp.restrictL hU J),
    Sobolev1JetLp.coeFn_restrictL hU J,
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeasure (Sobolev1JetLp.value J), hvalue]
    with x hleft hrestrict hright hvalue
  rw [hleft, hrestrict, hright, hvalue]

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
/-- The gradient component of a restricted ambient jet is the restriction of its gradient
component. -/
@[simp]
theorem Sobolev1JetLp.gradient_restrictL (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.gradient (Sobolev1JetLp.restrictL hU J) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))
        (Sobolev1JetLp.gradient J) := by
  apply Lp.ext
  have hmeasure : mu.restrict U ≤ (1 : ENNReal) • mu.restrict Omega := by
    simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)
  have hgradient := (Sobolev1JetLp.gradient_apply_ae J).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (Sobolev1JetLp.restrictL hU J),
    Sobolev1JetLp.coeFn_restrictL hU J,
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeasure (Sobolev1JetLp.gradient J), hgradient]
    with x hleft hrestrict hright hgradient
  rw [hleft, hrestrict, hright, hgradient]

/-! ### Restriction of Sobolev functions -/

/-- The restricted jet still satisfies the weak-derivative identity. -/
private theorem Sobolev1JetLp.restrictL_mem_w1pSubmodule (hU : U ≤ Omega)
    (u : W1p mu Omega p) :
    Sobolev1JetLp.restrictL hU (u : Sobolev1JetLp mu Omega p) ∈ w1pSubmodule mu U p := by
  rw [mem_w1pSubmodule_iff_hasWeakFDerivOn]
  let J := Sobolev1JetLp.restrictL hU (u : Sobolev1JetLp mu Omega p)
  have hJ := Sobolev1JetLp.coeFn_restrictL (mu := mu) (p := p) hU
    (u : Sobolev1JetLp mu Omega p)
  have hu_value := (W1p.value_apply_ae u).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  have hvalue : Sobolev1JetLp.value J =ᵐ[mu.restrict U] W1p.value u := by
    filter_upwards [Sobolev1JetLp.value_apply_ae J, hu_value, hJ] with x hJv huv hJu
    rw [hJv, huv, hJu]
  have hu_gradient := (W1p.gradient_apply_ae u).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  have hgradient : Sobolev1JetLp.gradient J =ᵐ[mu.restrict U] W1p.gradient u := by
    filter_upwards [Sobolev1JetLp.gradient_apply_ae J, hu_gradient, hJ]
      with x hJg hug hJu
    rw [hJg, hug, hJu]
  refine ((W1p.hasWeakFDerivOn u).mono hU).congr_ae hvalue.symm |>.congr_ae_deriv ?_
  filter_upwards [hgradient] with x hx
  rw [Sobolev1JetLp.candidateWeakFDeriv_def, hx]

/-- **Restriction of first-order Sobolev functions.**  If `U ⊆ Ω`, this is the continuous
linear map `W^{1,p}(Ω) → W^{1,p}(U)` obtained by restricting both the value and weak gradient.
It has operator norm at most one. -/
def W1p.restrictL (hU : U ≤ Omega) : W1p mu Omega p →L[ℝ] W1p mu U p :=
  ContinuousLinearMap.codRestrict
    ((Sobolev1JetLp.restrictL hU).comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL)
    (w1pSubmodule mu U p).toSubmodule
    (Sobolev1JetLp.restrictL_mem_w1pSubmodule hU)

/-- The ambient jet of a restricted Sobolev function is the restriction of its ambient jet. -/
@[simp]
theorem W1p.coe_restrictL (hU : U ≤ Omega) (u : W1p mu Omega p) :
    ((W1p.restrictL hU u : W1p mu U p) : Sobolev1JetLp mu U p) =
      Sobolev1JetLp.restrictL hU (u : Sobolev1JetLp mu Omega p) :=
  (rfl)

/-- The value component of a restricted Sobolev function is the restriction of its value
component. -/
@[simp]
theorem W1p.value_restrictL (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.value (W1p.restrictL hU u) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.value u) := by
  rw [W1p.value_coe, W1p.coe_restrictL, Sobolev1JetLp.value_restrictL, W1p.value_coe]

/-- The gradient component of a restricted Sobolev function is the restriction of its gradient
component. -/
@[simp]
theorem W1p.gradient_restrictL (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.gradient (W1p.restrictL hU u) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.gradient u) := by
  rw [W1p.gradient_coe, W1p.coe_restrictL, Sobolev1JetLp.gradient_restrictL,
    W1p.gradient_coe]

/-- Restriction keeps the same value representative on the smaller open set. -/
theorem W1p.value_restrictL_ae (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.value (W1p.restrictL hU u) =ᵐ[mu.restrict U] W1p.value u := by
  rw [W1p.value_restrictL]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.value u)

/-- A Sobolev function on `Omega` whose value agrees almost everywhere on the smaller open set `U`
with the value of `u` restricts to `u` on `U`. -/
theorem W1p.restrictL_eq_of_value_ae_eq (hU : U ≤ Omega) {u : W1p mu U p} {w : W1p mu Omega p}
    (hvalw : W1p.value w =ᵐ[mu.restrict U] W1p.value u) : W1p.restrictL hU w = u :=
  W1p.ext_value (Lp.ext ((W1p.value_restrictL_ae hU w).trans hvalw))

/-- Restriction keeps the same weak-gradient representative on the smaller open set. -/
theorem W1p.gradient_restrictL_ae (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.gradient (W1p.restrictL hU u) =ᵐ[mu.restrict U] W1p.gradient u := by
  rw [W1p.gradient_restrictL]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.gradient u)

/-- Restricting a test function from `Omega` to `U` preserves its gradient almost everywhere on
`U`. -/
theorem W1p.gradient_restrictL_ofTestFunctionₗ_ae (hU : U ≤ Omega) (φ : 𝓓(Omega, ℝ)) :
    W1p.gradient (W1p.restrictL hU (W1p.ofTestFunctionₗ mu Omega p φ)) =ᵐ[mu.restrict U]
      _root_.gradient (φ : E → ℝ) := by
  refine (W1p.gradient_restrictL_ae hU _).trans
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) ?_)
  rw [W1p.gradient_ofTestFunctionₗ]
  exact gradientTestFunctionLp_apply_ae p φ

/-- Restriction does not increase the Sobolev norm. -/
theorem W1p.norm_restrictL_le (hU : U ≤ Omega) (u : W1p mu Omega p) :
    ‖W1p.restrictL hU u‖ ≤ ‖u‖ :=
  Sobolev1JetLp.norm_restrictL_le hU (u : Sobolev1JetLp mu Omega p)

/-- Restricting a Sobolev function to its original domain does nothing. -/
@[simp]
theorem W1p.restrictL_self (u : W1p mu Omega p) : W1p.restrictL le_rfl u = u := by
  apply W1p.ext_value
  apply Lp.ext
  exact W1p.value_restrictL_ae le_rfl u

/-- Restriction is functorial: restricting from `Ω` to `U` and then to `V` agrees with direct
restriction from `Ω` to `V`. -/
@[simp]
theorem W1p.restrictL_restrictL (hU : U ≤ Omega) (hV : V ≤ U) (u : W1p mu Omega p) :
    W1p.restrictL hV (W1p.restrictL hU u) = W1p.restrictL (hV.trans hU) u := by
  apply W1p.ext_value
  apply Lp.ext
  have hsecond : W1p.value (W1p.restrictL hU u) =ᵐ[mu.restrict V] W1p.value u :=
    (W1p.value_restrictL_ae hU u).filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hV)))
  exact ((W1p.value_restrictL_ae hV (W1p.restrictL hU u)).trans hsecond).trans
    (W1p.value_restrictL_ae (hV.trans hU) u).symm

/-! ### Subset averages -/

end TauCeti
