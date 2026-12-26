/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Leibniz of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import WeightedYTD.Library.TauCeti.Analysis.Calculus.BumpFunction.Convolution
import WeightedYTD.Library.TauCeti.Analysis.Calculus.LineDeriv.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.LineDeriv.Measurable
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Rademacher
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.Basic
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Local
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The product rule for weak derivatives

A weak derivative is additive and commutes with scalars
(`TauCeti.HasWeakLineDerivOn.add`, `TauCeti.HasWeakLineDerivOn.const_smul`), but localization
needs one more algebraic rule: multiplication by a *variable* smooth factor.  This file proves it.
For a smooth `ψ : E → ℝ` and a weakly differentiable `u`,

`∂_v (ψ u) = ψ ∂_v u + (∂_v ψ) u`

on `Ω`, in the weak sense of `TauCeti.HasWeakLineDerivOn`.

The proof is the one-line distributional computation.  Testing `ψ u` against `∂_v φ` is the same
as testing `u` against `ψ ∂_v φ = ∂_v (ψ φ) − (∂_v ψ) φ`, and `ψ φ` is again a test function on
`Ω`, because multiplying by a smooth function neither enlarges a support nor destroys smoothness.
So the defining identity for `u` applies to it, and the leftover term `(∂_v ψ) φ` is the second
summand of the Leibniz formula.  No smoothness of `u` is used, and no boundary hypothesis on `Ω`:
`ψ φ` is compactly supported *inside* `Ω`, so no boundary term appears.

Smoothness of `ψ` is what makes `ψ φ` a member of Mathlib's `TestFunction` type, whose smoothness
order is `∞`, and it is what cutoffs built from `ContDiffBump` supply. Only smoothness on `Ω` is
used (`TauCeti.HasWeakLineDerivOn.contDiffOn_smul`), since `ψ φ` only sees `ψ` on `tsupport φ`; a
coefficient field of an elliptic operator, smooth in the domain but not beyond it, is a factor of
this kind. For an additive Haar measure, a factor that is only `C¹` on `Ω` also suffices
(`TauCeti.HasWeakLineDerivOn.contDiffOn_smul_of_ne_zero`), as a consequence of the Lipschitz rule
below. Expanding in a basis gives the rule `D(T u) = T Du + (DT) u` for a `C¹` field `T` of linear
maps between finite-dimensional spaces (`TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero`).

## Lipschitz factors

The rule also holds for a factor `ψ` that is only Lipschitz on `Ω`, with `∂_v ψ` its directional
derivative, which exists almost everywhere by Rademacher's theorem
(`TauCeti.HasWeakLineDerivOn.lipschitzOnWith_smul`). This is the form needed for coefficient
fields that are merely Lipschitz, such as those produced by flattening a `C²` boundary. The proof
mollifies a Lipschitz extension of `ψ` by normalized bumps `ρₙ` of radius `1 / (n + 1)` and
applies the smooth rule to `ψₙ = ρₙ ⋆ ψ`. The factors `ψₙ` converge to `ψ` uniformly, while
`∂_v ψₙ = ρₙ ⋆ ∂_v ψ` stays bounded by the Lipschitz constant and converges to `∂_v ψ` almost
everywhere by the Lebesgue differentiation theorem. The identity tested against a fixed `φ` then
passes to the limit: uniform convergence handles the `ψₙ` terms
(`ContDiffBump.tendsto_integral_normed_convolution_smul`) and dominated convergence the
`∂_v ψₙ` term (`LipschitzWith.tendsto_integral_fderiv_normed_convolution_apply_smul`). For a
factor that is also bounded, an `Lᵖ` weak derivative of `u` gives one of `ψ u`, with the `Lᵖ`
bound `‖∂_v (ψ u)‖ ≤ M ‖∂_v u‖ + K ‖v‖ ‖u‖` for `|ψ| ≤ M`
(`TauCeti.HasWeakLineDerivOn.exists_norm_le_lipschitzOnWith_smul`).

## Why this is the localization tool

Typically `ψ` is a cutoff.  Multiplying by one is how a global statement about `W^{k,p}(Ω)` is
reduced to a local one: it is the first step of the Meyers–Serrin `H = W` density theorem and of
the extension operator, and it is what turns an interior estimate into an estimate on a compactly
contained subdomain.  The second
summand `(∂_v ψ) u` is exactly the error such an argument has to absorb, so having it with an
explicit, non-asymptotic formula is the point.

## Main declarations

* `TauCeti.HasWeakLineDerivOn.contDiffOn_smul`: the Leibniz rule in a direction `v`, for a factor
  smooth on `Ω`.
* `TauCeti.HasWeakLineDerivOn.contDiff_smul`: its case of a factor smooth on all of `E`.
* `TauCeti.HasWeakFDerivOn.contDiffOn_smul`, `TauCeti.HasWeakFDerivOn.contDiff_smul`: its
  Fréchet form, with the rank-one correction `(fderiv ℝ ψ x).smulRight (u x)`.
* `TauCeti.HasWeakLineDerivOn.smul_contDiff` and `TauCeti.HasWeakFDerivOn.smul_contDiff`: the
  rule with the roles exchanged, for a weakly differentiable scalar `a` and a smooth
  vector-valued `g`: `D(a g) = a Dg + Da ⊗ g`.
* `TauCeti.HasWeakLineDerivOn.lipschitzWith_smul` and
  `TauCeti.HasWeakLineDerivOn.lipschitzOnWith_smul`: the rule in a direction `v` for a Lipschitz
  factor, with its almost-everywhere directional derivative.
* `TauCeti.HasWeakLineDerivOn.locallyLipschitzOn_smul`: the same for a factor that is only
  locally Lipschitz on `Ω`, such as the continuous representative of a `W^{1,∞}` function.
* `TauCeti.HasWeakLineDerivOn.contDiffOn_smul_of_ne_zero`,
  `TauCeti.HasWeakFDerivOn.contDiffOn_smul_of_ne_zero`: the rule in both forms for a factor that
  is `C^n` on `Ω` with `n ≠ 0` (at least `C¹`), for an additive Haar measure.
* `TauCeti.HasWeakLineDerivOn.contDiffOn_clm_apply_of_ne_zero`,
  `TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero`: the same rule in both forms for a
  `C¹` factor with values in linear maps between finite-dimensional spaces,
  `∂_v (Φ u) = Φ ∂_v u + (∂_v Φ) u`.
* `TauCeti.HasWeakLineDerivOn.exists_norm_le_lipschitzOnWith_smul`: a bounded Lipschitz factor
  keeps an `Lᵖ` weak derivative in `Lᵖ`, with an explicit bound.
* `TauCeti.eLpNorm_smul_add_fderiv_smulRight_le`: for `1 ≤ p`, the `Lᵖ` bound
  `‖ψ Du + Dψ ⊗ u‖_{Lᵖ} ≤ A ‖Du‖_{Lᵖ} + B ‖u‖_{Lᵖ}` when `|ψ| ≤ A` and `‖Dψ‖ ≤ B` almost
  everywhere.
* `TauCeti.eLpNorm_fderiv_le_of_eqOn_smul`: the same bound for the derivative of a function equal
  to `ψ u` on an open set, for a cutoff `ψ` vanishing off a subset `K`, with the derivative of `u`
  measured on `K` only.
* `TauCeti.HasWeakFDerivOn.contDiffOn_smul_gradient`,
  `TauCeti.HasWeakFDerivOn.contDiff_smul_gradient`: the form consumed by `TauCeti.W1p`, where a
  weak derivative of a scalar function is recorded by its Riesz representative and the rule reads
  `∇(ψ u) = ψ ∇u + u ∇ψ`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.3, Theorem 1(iv).
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §4.2.2 (products of Sobolev functions with Lipschitz functions).
-/

public section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Opens E} {v : E} {μ : Measure E} {u u' : E → F} {ψ : E → ℝ}

/-- **The Leibniz rule for weak directional derivatives, local form.** If `u'` is a weak derivative
of `u` in the direction `v` on `Ω` and `ψ` is smooth on `Ω`, then `ψ u` is weakly differentiable in
the direction `v` on `Ω`, with derivative `ψ u' + (∂_v ψ) u`.

Nothing is assumed about `ψ` off `Ω`, and nothing about `Ω` beyond openness: the test function
`ψ φ` used in the proof is still compactly supported inside `Ω`, so the boundary term of the
classical integration by parts is absent here just as it is in the definition. -/
theorem HasWeakLineDerivOn.contDiffOn_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + fderiv ℝ ψ x v • u x) v := by
  have hdψ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ ψ x v) Ω :=
    (hψ.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
  have hu : LocallyIntegrableOn (fun x => ψ x • u x) Ω μ :=
    h.locallyIntegrableOn.continuousOn_smul_of_isOpen Ω.isOpen hψ.continuousOn
  have hu' : LocallyIntegrableOn (fun x => ψ x • u' x + fderiv ℝ ψ x v • u x) Ω μ :=
    (h.locallyIntegrableOn_deriv.continuousOn_smul_of_isOpen Ω.isOpen hψ.continuousOn).add
      (h.locallyIntegrableOn.continuousOn_smul_of_isOpen Ω.isOpen hdψ.continuousOn)
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨h.completeSpace, hu, hu', fun φ => ?_⟩
  -- `ψ φ` and `(∂_v ψ) φ` are test functions on `Ω`.
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hψ φ
  obtain ⟨Ψ, hΨ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hdψ φ
  have hint1 : Integrable (fun x => lineDeriv ℝ (Φ : E → ℝ) x v • u x) μ :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn Φ v
  have hint2 : Integrable (fun x => (Ψ : E → ℝ) x • u x) μ :=
    Ψ.integrable_smul h.locallyIntegrableOn
  have hint3 : Integrable (fun x => (Φ : E → ℝ) x • u' x) μ :=
    Φ.integrable_smul h.locallyIntegrableOn_deriv
  -- The classical product rule for the smooth factors.
  have hlineΦ : ∀ x, lineDeriv ℝ (Φ : E → ℝ) x v
      = ψ x * lineDeriv ℝ (φ : E → ℝ) x v + (Ψ : E → ℝ) x := fun x => by
    rw [hΦ, hΨ, TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (hψ.differentiableOn (by simp)) φ le_top x v]
    simp only [smul_eq_mul]
  have hsplit : ∫ x, (φ : E → ℝ) x • (ψ x • u' x + fderiv ℝ ψ x v • u x) ∂μ
      = ∫ x, (Φ : E → ℝ) x • u' x ∂μ + ∫ x, (Ψ : E → ℝ) x • u x ∂μ := by
    rw [← integral_add hint3 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hΦ, hΨ, smul_add, smul_smul, smul_eq_mul, mul_comm]
  calc ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (ψ x • u x) ∂μ
      = ∫ x, (lineDeriv ℝ (Φ : E → ℝ) x v • u x - (Ψ : E → ℝ) x • u x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hlineΦ x, add_smul, add_sub_cancel_right, smul_smul, mul_comm]
    _ = ∫ x, lineDeriv ℝ (Φ : E → ℝ) x v • u x ∂μ - ∫ x, (Ψ : E → ℝ) x • u x ∂μ :=
        integral_sub hint1 hint2
    _ = -∫ x, (Φ : E → ℝ) x • u' x ∂μ - ∫ x, (Ψ : E → ℝ) x • u x ∂μ := by
        rw [h.integral_lineDeriv_smul_eq_neg_integral_smul Φ]
    _ = -∫ x, (φ : E → ℝ) x • (ψ x • u' x + fderiv ℝ ψ x v • u x) ∂μ := by
        rw [hsplit]; abel

/-- **The Leibniz rule for weak directional derivatives.** If `u'` is a weak derivative of `u` in
the direction `v` on `Ω` and `ψ` is smooth, then `ψ u` is weakly differentiable in the direction
`v` on `Ω`, with derivative `ψ u' + (∂_v ψ) u`. -/
theorem HasWeakLineDerivOn.contDiff_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : ContDiff ℝ ∞ ψ) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + fderiv ℝ ψ x v • u x) v :=
  h.contDiffOn_smul hψ.contDiffOn

/-- **The Leibniz rule for weak Fréchet derivatives, local form**: `D(ψ u) = ψ Du + u ⊗ Dψ` on
`Ω` for `ψ` smooth on `Ω`, the correction being the rank-one map `v ↦ (Dψ v) u`. -/
theorem HasWeakFDerivOn.contDiffOn_smul {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • U x + (fderiv ℝ ψ x).smulRight (u x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := (h.hasWeakLineDerivOn v).contDiffOn_smul hψ
  convert hv using 2 with x
  simp

end General

section Lipschitz

open Filter Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {v : E} {μ : Measure E} [μ.IsAddHaarMeasure] {u u' : E → F} {ψ : E → ℝ}
  {K : ℝ≥0}

/-- The Leibniz identity against a test function, for the mollification of the Lipschitz factor
by a bump `ρ`, which is smooth. -/
private theorem integral_lineDeriv_smul_normed_convolution_eq
    (h : HasWeakLineDerivOn μ Ω u u' v) (hψ : LipschitzWith K ψ) (ρ : ContDiffBump (0 : E))
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x • (lineDeriv ℝ (φ : E → ℝ) x v • u x) ∂μ =
      -(∫ x, (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x • ((φ : E → ℝ) x • u' x) ∂μ +
        ∫ x, fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v • ((φ : E → ℝ) x • u x) ∂μ) := by
  have hsmooth : ContDiff ℝ ∞ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) :=
    ρ.contDiff_normed_convolution hψ.continuous.locallyIntegrable
  have hw₃ : Integrable (fun x => (φ : E → ℝ) x • u x) μ :=
    φ.integrable_smul h.locallyIntegrableOn
  have hw₂c : Integrable (fun x => (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x •
      ((φ : E → ℝ) x • u' x)) μ :=
    integrable_continuousOn_smul_of_forall_notMem_eq_zero φ.hasCompactSupport.isCompact
      (φ.integrable_smul h.locallyIntegrableOn_deriv)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hsmooth.continuous.continuousOn
  have h₃ : Integrable (fun x => fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v •
      ((φ : E → ℝ) x • u x)) μ :=
    hw₃.bdd_smul (K * ‖v‖) ((hsmooth.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun x => hψ.norm_fderiv_normed_convolution_apply_le ρ x v)
  have hn := (h.contDiff_smul hsmooth).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [← integral_add hw₂c h₃]
  convert hn using 2
  · ext x; simp only [smul_comm ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x)]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_add, smul_comm ((φ : E → ℝ) x)]

/-- The Leibniz identity against a test function, by passing to the limit along mollifications of
the Lipschitz factor. -/
private theorem integral_lineDeriv_smul_lipschitzWith_smul_eq
    (h : HasWeakLineDerivOn μ Ω u u' v) (hψ : LipschitzWith K ψ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • ψ x • u x ∂μ =
      -∫ x, (φ : E → ℝ) x • (ψ x • u' x + lineDeriv ℝ ψ x v • u x) ∂μ := by
  -- Mollify `ψ` by normalized bumps of radius `1 / (n + 1)`.
  set ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have h'ρ : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn :=
    Eventually.of_forall fun n => (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le
  -- The three integrands of the Leibniz identity, before multiplication by the factor.
  set w₁ : E → F := fun x => lineDeriv ℝ (φ : E → ℝ) x v • u x
  set w₂ : E → F := fun x => (φ : E → ℝ) x • u' x
  set w₃ : E → F := fun x => (φ : E → ℝ) x • u x
  have hw₁ : Integrable w₁ μ := integrable_lineDeriv_smul_of_locallyIntegrableOn
    h.locallyIntegrableOn φ v
  have hw₂ : Integrable w₂ μ := φ.integrable_smul h.locallyIntegrableOn_deriv
  have hw₃ : Integrable w₃ μ := φ.integrable_smul h.locallyIntegrableOn
  -- `w₂` vanishes off the support of `φ`, so it stays integrable against continuous factors.
  have hw₂c : ∀ f : E → ℝ, Continuous f → Integrable (fun x => f x • w₂ x) μ := fun f hf =>
    integrable_continuousOn_smul_of_forall_notMem_eq_zero φ.hasCompactSupport.isCompact hw₂
      (fun x hx => by simp [w₂, image_eq_zero_of_notMem_tsupport hx]) hf.continuousOn
  -- Pass to the limit on both sides: uniform convergence for `ψₙ`, dominated convergence for
  -- `∂_v ψₙ`.
  have hlimit := tendsto_nhds_unique
    (ContDiffBump.tendsto_integral_normed_convolution_smul hψ.uniformContinuous hρ hw₁)
    (((ContDiffBump.tendsto_integral_normed_convolution_smul hψ.uniformContinuous hρ hw₂).add
      (hψ.tendsto_integral_fderiv_normed_convolution_apply_smul hρ h'ρ v hw₃)).neg.congr
        fun n => (integral_lineDeriv_smul_normed_convolution_eq h hψ (ρ n) φ).symm)
  rw [← integral_add (hw₂c ψ hψ.continuous) (hψ.integrable_lineDeriv_smul hw₃)]
    at hlimit
  convert hlimit using 2
  · ext x; simp only [w₁, smul_comm (ψ x)]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [w₂, w₃, smul_add, smul_comm ((φ : E → ℝ) x)]

/-- **The Leibniz rule for weak directional derivatives with a Lipschitz factor.** If `u'` is a
weak derivative of `u` in the direction `v` on `Ω` and `ψ` is Lipschitz, then `ψ u` is weakly
differentiable in the direction `v` on `Ω`, with derivative `ψ u' + (∂_v ψ) u`, where
`∂_v ψ = lineDeriv ℝ ψ · v` exists almost everywhere by Rademacher's theorem. -/
theorem HasWeakLineDerivOn.lipschitzWith_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : LipschitzWith K ψ) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + lineDeriv ℝ ψ x v • u x) v := by
  have hΩ : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  have hu1 : LocallyIntegrableOn (fun x => ψ x • u x) Ω μ :=
    h.locallyIntegrableOn.continuousOn_smul hΩ hψ.continuous.continuousOn
  have hu2 : LocallyIntegrableOn (fun x => lineDeriv ℝ ψ x v • u x) Ω μ := by
    rw [locallyIntegrableOn_iff hΩ]
    intro k hk hkc
    exact hψ.integrable_lineDeriv_smul
      (h.locallyIntegrableOn.integrableOn_compact_subset hk hkc)
  rw [hasWeakLineDerivOn_iff_testFunction]
  exact ⟨h.completeSpace, hu1,
    (h.locallyIntegrableOn_deriv.continuousOn_smul hΩ hψ.continuous.continuousOn).add hu2,
    integral_lineDeriv_smul_lipschitzWith_smul_eq h hψ⟩

/-- **The Leibniz rule for weak directional derivatives with a factor Lipschitz on the domain.**
If `u'` is a weak derivative of `u` in the direction `v` on `Ω` and `ψ` is Lipschitz on `Ω`, then
`ψ u` is weakly differentiable in the direction `v` on `Ω`, with derivative `ψ u' + (∂_v ψ) u`.
Nothing is assumed about `ψ` off `Ω`. -/
theorem HasWeakLineDerivOn.lipschitzOnWith_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : LipschitzOnWith K ψ Ω) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + lineDeriv ℝ ψ x v • u x) v := by
  -- Replace `ψ` by a Lipschitz extension, which agrees with it near every point of `Ω`.
  obtain ⟨g, hg, hgψ⟩ := hψ.extend_real
  have hnear : ∀ x ∈ (Ω : Set E), g =ᶠ[𝓝 x] ψ := fun x hx =>
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy => (hgψ hy).symm
  refine ((h.lipschitzWith_smul hg).congr_ae ?_).congr_ae_deriv ?_
  · exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
      simp only [← hgψ hx]
  · exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
      simp only [← hgψ hx, (hnear x hx).lineDeriv_eq]

/-- **The Leibniz rule for weak directional derivatives with a locally Lipschitz factor.** If `u'`
is a weak derivative of `u` in the direction `v` on `Ω` and `ψ` is locally Lipschitz on `Ω`, then
`ψ u` is weakly differentiable in the direction `v` on `Ω`, with derivative `ψ u' + (∂_v ψ) u`.
Neither `ψ` nor its directional derivative need be bounded on `Ω`. -/
theorem HasWeakLineDerivOn.locallyLipschitzOn_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : LocallyLipschitzOn (Ω : Set E) ψ) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + lineDeriv ℝ ψ x v • u x) v := by
  -- On each relatively compact open `V` with closure in `Ω` the factor is Lipschitz, so the
  -- Lipschitz rule applies there.
  refine hasWeakLineDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => ?_
  obtain ⟨K, hK⟩ := (hψ.mono hVΩ).exists_lipschitzOnWith_of_compact hVc
  exact (h.mono (subset_closure.trans hVΩ)).lipschitzOnWith_smul (hK.mono subset_closure)

end Lipschitz

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [FiniteDimensional ℝ E] {Ω : Opens E} {μ : Measure E}
  {a ψ : E → ℝ} {g : E → E}

open scoped Gradient

/-- **The Leibniz rule in gradient form, local form**: `∇(ψ a) = ψ ∇a + a ∇ψ` on `Ω` for `ψ`
smooth on `Ω`. -/
theorem HasWeakFDerivOn.contDiffOn_smul_gradient
    (h : HasWeakFDerivOn μ Ω a fun x => innerSL ℝ (g x)) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • a x)
      (fun x => innerSL ℝ (ψ x • g x + a x • ∇ ψ x)) := by
  have hv := h.contDiffOn_smul hψ
  convert hv using 2 with x
  ext w
  simp [inner_gradient_left (𝕜 := ℝ) (f := ψ) (x := x), mul_comm]

/-- **The Leibniz rule in gradient form**: `∇(ψ a) = ψ ∇a + a ∇ψ`.

This is the shape `TauCeti.W1p` stores a weak derivative in — a scalar function together with the
Riesz representative of its weak Fréchet derivative — so it is the form a multiplication operator
on the Sobolev space consumes. -/
theorem HasWeakFDerivOn.contDiff_smul_gradient
    (h : HasWeakFDerivOn μ Ω a fun x => innerSL ℝ (g x)) (hψ : ContDiff ℝ ∞ ψ) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • a x)
      (fun x => innerSL ℝ (ψ x • g x + a x • ∇ ψ x)) :=
  h.contDiffOn_smul_gradient hψ.contDiffOn

end InnerProduct

end TauCeti
