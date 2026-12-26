/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.Extension of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Zero
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Restriction
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.CompactSupport
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Extension
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.CompactSupport

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Zero extension of arbitrary-order Sobolev functions with zero boundary values

Extension by zero from an open set `Ω` to a larger open set `Ω'` is a linear isometry
`W^{k,p}_0(Ω) → W^{k,p}_0(Ω')` for every natural order and `1 ≤ p ≤ ∞`. Its value and
highest weak derivative are the zero extensions of the corresponding `Lᵖ` fields.
Restriction back to `Ω` recovers the original Sobolev function, and extensions compose.
No boundary regularity or boundedness is required.

This transport lets whole-space approximation and derivative estimates apply to
zero-boundary functions on a domain. The zero-boundary condition is essential: a general
domain Sobolev function can acquire singular distributional derivatives across the boundary.

The extension is characterized by continuity and its action on the dense family of test
functions: a test function on `Ω` becomes the same function on `Ω'`.

Without the zero-boundary condition, a function still extends by zero when it vanishes near the
part of `∂Ω` that the extension crosses: if `u ∈ W^{k,p}(Ω)` vanishes almost everywhere off a
closed set `K` with `V ∩ K ⊆ Ω`, then its extension by zero lies in `W^{k,p}(V)`
(`TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed`), which still vanishes off `K`
(`TauCeti.Wkp.value_ae_eq_zero_of_value_ae_eq_indicator`) and whose highest weak derivative is the
extension by zero of that of `u` (`TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed`).
Here `Ω` need not lie in `V`, and `K`
may meet `∂Ω` outside `V`. This is how a function on a domain, cut off near a boundary point,
becomes a function on the model half-space of a boundary chart. When `Ω ∩ U = V ∩ U` for an open
`U ⊇ K` and the first-order part of `u ∈ W^{2,p}(Ω)` has zero boundary values, the first-order part
of the extension has zero boundary values on `V` too
(`TauCeti.Wkp.exists_value_ae_eq_indicator_of_inter_eq_of_isCompact`).

## References

L. C. Evans, *Partial Differential Equations*, §5.5; H. Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Lemma 9.5.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega Omega' Omega'' : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

private theorem extend_testFunction_iteratedGradient (hsub : Omega ≤ Omega') (k : ℕ)
    (phi : 𝓓(Omega, ℝ)) :
    extendByZeroLpₗᵢ ℝ mu Omega.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (iteratedGradientTestFunctionLp (mu := mu) p k phi) =
      iteratedGradientTestFunctionLp (mu := mu) (Omega := Omega') p k
        (TestFunction.monoCLM ℝ phi) := by
  have hs : tsupport (iteratedGradientTestFunction phi k) ⊆ tsupport (phi : E → ℝ) := by
    rw [iteratedGradientTestFunction_def]
    exact tsupport_iteratedGradientChain_subset (phi : E → ℝ) k
  refine extendByZeroLpₗᵢ_eq_of_ae_eq ℝ Omega.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)
    ((subset_tsupport _).trans (hs.trans phi.tsupport_subset))
    (iteratedGradientTestFunctionLp_apply_ae p k phi) ?_
  have heq : ((TestFunction.monoCLM ℝ phi : 𝓓(Omega', ℝ)) : E → ℝ) = phi := by
    simp [TestFunction.monoCLM_apply, hsub]
  simpa only [iteratedGradientTestFunction_def, heq] using
    iteratedGradientTestFunctionLp_apply_ae (mu := mu) p k
      (TestFunction.monoCLM ℝ phi : 𝓓(Omega', ℝ))

/-- Extension by zero from `Ω` to a larger open set `Ω'` preserves the `W^{k,p}` norm of a test
function. -/
theorem Wkp.norm_ofTestFunctionₗ_monoCLM (hsub : Omega ≤ Omega') (k : ℕ)
    (phi : 𝓓(Omega, ℝ)) :
    ‖Wkp.ofTestFunctionₗ (mu := mu) (Omega := Omega') (p := p) k
        (TestFunction.monoCLM ℝ phi)‖ =
      ‖Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi‖ := by
  induction k using Nat.twoStepInduction with
  | zero =>
      rw [← Wkp.value_zero (Wkp.ofTestFunctionₗ (mu := mu) (Omega := Omega')
        (p := p) 0 (TestFunction.monoCLM ℝ phi)),
        ← Wkp.value_zero (Wkp.ofTestFunctionₗ (mu := mu) (p := p) 0 phi),
        Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
      rw [← toReal_eNorm, ← toReal_eNorm,
        enorm_testFunctionLp_eq_eLpNorm, enorm_testFunctionLp_eq_eLpNorm,
        TestFunction.monoCLM_apply]
      simp [hsub]
  | one =>
      -- Reuse the first-order zero-extension isometry for value-gradient jets.
      have h := (Sobolev1JetLp.extendByZeroₗᵢ (mu := mu) (p := p) hsub).norm_map
        (W1p.ofTestFunctionₗ mu Omega p phi : Sobolev1JetLp mu Omega p)
      rw [Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ] at h
      -- The order-one norm is the inherited norm of the first-order value-gradient jet.
      rw [Wkp.ofTestFunctionₗ_one, Wkp.ofTestFunctionₗ_one]
      convert h using 1 <;> rfl
  | more k _ ih =>
      have hd := (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub)).norm_map
          (iteratedGradientTestFunctionLp (mu := mu) p (k + 1) phi)
      rw [extend_testFunction_iteratedGradient hsub] at hd
      have hs : ‖Wkp.ofTestFunctionₗ (mu := mu) (Omega := Omega') (p := p) (k + 2)
          (TestFunction.monoCLM ℝ phi)‖ ^ 2 =
          ‖Wkp.ofTestFunctionₗ (mu := mu) (p := p) (k + 2) phi‖ ^ 2 := by
        rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ,
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ]
        rw [Wkp.lowerOrder_ofTestFunctionₗ (k + 1),
          Wkp.lowerOrder_ofTestFunctionₗ (k + 1) phi,
          Wkp.iteratedGradient_ofTestFunctionₗ (k + 1),
          Wkp.iteratedGradient_ofTestFunctionₗ (k + 1) phi]
        rw [ih, hd]
      nlinarith [norm_nonneg (Wkp.ofTestFunctionₗ (mu := mu) (Omega := Omega')
        (p := p) (k + 2) (TestFunction.monoCLM ℝ phi)),
        norm_nonneg (Wkp.ofTestFunctionₗ (mu := mu) (p := p) (k + 2) phi)]

/-- Extension by zero to a larger open set, as a linear isometry of zero-boundary
Sobolev spaces. This preserves the full norm at every order, including at `p = ∞`. -/
def Wkp0.extendByZeroₗᵢ (hsub : Omega ≤ Omega') (k : ℕ) :
    Wkp0 mu Omega p k →ₗᵢ[ℝ] Wkp0 mu Omega' p k :=
  -- Extend the dense test-function inclusion using Mathlib's `LinearMap.extendOfIsometry`.
  ((Wkp0.ofTestFunctionₗ (mu := mu) (Omega := Omega') (p := p) k).comp
    (TestFunction.monoCLM ℝ).toLinearMap).extendOfIsometry
    (Wkp0.denseRange_ofTestFunctionₗ k) (fun phi => by
      simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← Submodule.norm_coe,
        Wkp0.coe_ofTestFunctionₗ] using
          Wkp.norm_ofTestFunctionₗ_monoCLM (mu := mu) (p := p) hsub k phi)

/-- A test function extends to the same test function on the larger domain. -/
@[simp]
theorem Wkp0.extendByZeroₗᵢ_ofTestFunctionₗ (hsub : Omega ≤ Omega') (k : ℕ)
    (phi : 𝓓(Omega, ℝ)) :
    Wkp0.extendByZeroₗᵢ hsub k (Wkp0.ofTestFunctionₗ (mu := mu) (p := p) k phi) =
      Wkp0.ofTestFunctionₗ (mu := mu) (Omega := Omega') (p := p) k
        (TestFunction.monoCLM ℝ phi) := by
  rw [Wkp0.extendByZeroₗᵢ, LinearMap.extendOfIsometry_eq]
  rfl

/-- The value of the extension is the zero extension of the original value. -/
@[simp]
theorem Wkp0.value_extendByZeroₗᵢ (hsub : Omega ≤ Omega') (k : ℕ)
    (u : Wkp0 mu Omega p k) :
    Wkp.value k (Wkp0.extendByZeroₗᵢ hsub k u : Wkp mu Omega' p k) =
      extendByZeroLpₗᵢ ℝ mu Omega.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (Wkp.value k (u : Wkp mu Omega p k)) := by
  refine (Wkp0.denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p) k).induction_on
    u (isClosed_eq ?_ ?_) ?_
  · simpa only [Function.comp_def, Wkp.valueL_apply] using
      (Wkp.valueL (mu := mu) (Omega := Omega') (p := p) k).continuous.comp
      (continuous_subtypeVal.comp (Wkp0.extendByZeroₗᵢ hsub k).continuous)
  · simpa only [Function.comp_def, Wkp.valueL_apply] using
      (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub)).continuous.comp
          ((Wkp.valueL (mu := mu) (Omega := Omega) (p := p) k).continuous.comp
            continuous_subtypeVal)
  · intro phi
    have h := congrArg Sobolev1JetLp.value
      (Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ (mu := mu) (p := p) hsub phi)
    simpa only [Wkp0.extendByZeroₗᵢ_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ,
      Wkp.value_ofTestFunctionₗ, Sobolev1JetLp.value_extendByZeroₗᵢ,
      ← W1p.value_coe, W1p.value_ofTestFunctionₗ] using h.symm

/-! ### Extension by zero across an artificial boundary -/

end TauCeti
