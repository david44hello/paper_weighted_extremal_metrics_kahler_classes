/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
public import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import WeightedYTD.Library.TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Holder
import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Regularity
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The divergence of a matrix field applied to a gradient

For a matrix field `a` and a scalar function `ψ`, `TauCeti.PDE.divMatrixGradient a ψ` is the
divergence `div(a ∇ψ) = ∑ᵢ ∂ᵢ ⟨eᵢ, a ∇ψ⟩` of the conormal gradient field in the standard
orthonormal basis. It is both the classical divergence-form elliptic operator and the zeroth-order
coefficient produced when commuting `-div(a ∇ ·)` past a cutoff `ψ`.

When the entries of `a` and the derivative of `g` are differentiable at `x`, the product rule gives

`div(a ∇g)(x) = ∑ᵢⱼ aⁱʲ(x) ∂ᵢ∂ⱼg(x) + ∑ᵢⱼ ∂ᵢaⁱʲ(x) ∂ⱼg(x)`.

So a nondivergence operator `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ` with `C¹` coefficients is the divergence-form
operator `div(a ∇ ·)` minus the first-order term with drift `(∑ᵢ ∂ᵢaⁱʲ)ⱼ`.

This file also records the basic properties of `divMatrixGradient`: support and local constancy
vanishing, Lipschitz conormal components for Lipschitz `a`, `Cᵏ` regularity from `Cᵏ⁺¹`
coefficients or conormal components, the constant-matrix Hessian contraction, integration by parts
against smooth compactly supported test functions for `C¹` conormal components, quantitative
pointwise bounds, and measurability.

## Main declarations

* `TauCeti.PDE.divMatrixGradient`: the divergence of the conormal gradient.
* `TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul`:
  the product rule for `div(a ∇g)`.
* `TauCeti.PDE.exists_lipschitzWith_matrixBilinearForm_gradient`: for a Lipschitz field `a` and
  smooth compactly supported `ψ`, each conormal component `⟨η, a ∇ψ⟩` is Lipschitz.
* `TauCeti.PDE.contDiff_divMatrixGradient`: `div(a ∇ψ)` is `Cᵏ` when `a` is `Cᵏ⁺¹` and `ψ` is
  `Cᵏ⁺²`, with the version `TauCeti.PDE.contDiffOn_divMatrixGradient` on an open set, and
  `TauCeti.PDE.contDiffOn_divMatrixGradient_of_conormal` when only the conormal components are
  known to be `Cᵏ⁺¹`.
* `TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply`: the classical Hessian contraction
  for a constant matrix.
* `TauCeti.PDE.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient`:
  integration by parts for continuously differentiable conormal components.
* `TauCeti.PDE.norm_divMatrixGradient_le`: quantitative pointwise bound for `div(a ∇ψ)`.
-/

public section

noncomputable section

open InnerProductSpace _root_.MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Distributions Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

/-- The divergence `div(a ∇ψ) = ∑ᵢ ∂ᵢ ⟨eᵢ, a ∇ψ⟩` of the conormal field of `ψ`, computed in the
standard basis. It is the zeroth-order coefficient that commuting the operator `-div(a ∇ ·)` past
a cutoff `ψ` produces. For a Lipschitz field `a` and a smooth compactly supported `ψ`, the
directional derivatives exist almost everywhere and are bounded. -/
def divMatrixGradient (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, lineDeriv ℝ (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y)) x
    (EuclideanSpace.basisFun ι ℝ i)

/-- The defining formula for `divMatrixGradient`: the sum of the directional derivatives of the
conormal components in the standard basis. -/
theorem divMatrixGradient_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    divMatrixGradient a ψ x =
      ∑ i, lineDeriv ℝ (fun y => matrixBilinearForm (a y) (EuclideanSpace.basisFun ι ℝ i)
        (∇ ψ y)) x (EuclideanSpace.basisFun ι ℝ i) := by
  rw [divMatrixGradient]

section Properties

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {K : ℝ≥0}

/-- `div(a ∇ψ)` vanishes off the support of `ψ`. -/
@[simp] theorem divMatrixGradient_eq_zero_of_notMem_tsupport {ψ : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∉ tsupport ψ) :
    divMatrixGradient a ψ x = 0 := by
  rw [divMatrixGradient_def]
  exact Finset.sum_eq_zero fun _ _ =>
    lineDeriv_of_notMem_tsupport (fun h => hx (tsupport_matrixBilinearForm_gradient_subset ψ _ h))
      _

/-- `div(a ∇ψ)` vanishes wherever `ψ` is locally constant. -/
theorem divMatrixGradient_eq_zero_of_eventuallyEq_const {ψ : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} {c : ℝ} (hψ : ψ =ᶠ[𝓝 x] fun _ => c) :
    divMatrixGradient a ψ x = 0 := by
  rw [divMatrixGradient_def]
  have hgrad : ∀ᶠ y in 𝓝 x, ∇ ψ y = 0 := hψ.eventually_nhds.mono
    fun y (hy : ψ =ᶠ[𝓝 y] fun _ => c) => hy.gradient_eq.trans (gradient_fun_const y c)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [EventuallyEq.lineDeriv_eq (f := fun _ => (0 : ℝ)) (hgrad.mono fun y hy => by simp [hy])]
  simp [lineDeriv]

/-- For a Lipschitz field `a` and a smooth compactly supported `ψ`, every conormal
component `y ↦ ⟨η, a(y) ∇ψ(y)⟩` is Lipschitz. -/
theorem exists_lipschitzWith_matrixBilinearForm_gradient
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (η : EuclideanSpace ℝ ι) :
    ∃ L : ℝ≥0, LipschitzWith L fun y => matrixBilinearForm (a y) η (∇ ψ y) := by
  obtain ⟨Lg, hLg, hN⟩ :=
    (hψ.gradient_right (m := 1) (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport
      hψc.gradient le_rfl
  -- The conormal component is the Lipschitz functional `⟨η, a ·⟩` evaluated at `∇ ψ`; the
  -- functional is bounded on the compact support of `∇ ψ`, off which `∇ ψ` vanishes.
  have hf := (ContinuousLinearMap.lipschitzWith_apply η).comp hK
  obtain ⟨B, hB⟩ := hψc.gradient.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ).flip
  have hmain := ev.holderWith_comp₂_of_eq_zero (s := tsupport (∇ ψ)) (Mf := B.toNNReal)
    (Mg := Lg) ((holderWith_one.2 hf).holderOnWith _) hLg
    (fun x hx => (hB x hx).trans (Real.le_coe_toNNReal B)) (fun x _ => hN x)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  exact ⟨_, holderWith_one.1 hmain⟩

/-- `div(a ∇ψ)` is bounded, for a Lipschitz field `a` and a smooth compactly supported `ψ`. -/
theorem exists_norm_divMatrixGradient_le
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, ∀ x, ‖divMatrixGradient a ψ x‖ ≤ C := by
  choose L hL using fun i => exists_lipschitzWith_matrixBilinearForm_gradient hK hψ hψc
    (EuclideanSpace.basisFun ι ℝ i)
  refine ⟨∑ i, (L i : ℝ) * ‖EuclideanSpace.basisFun ι ℝ i‖, fun x => ?_⟩
  rw [divMatrixGradient_def]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_lineDeriv_le_of_lipschitz ℝ (hL i))

/-- `div(a ∇ψ)` is measurable, for a continuous field `a` and a smooth `ψ`. -/
theorem measurable_divMatrixGradient (ha : Continuous fun x => matrixBilinearForm (a x))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Measurable (divMatrixGradient a ψ) := by
  rw [funext (divMatrixGradient_def a ψ)]
  exact Finset.measurable_sum _ fun _ _ => measurable_lineDeriv
    ((ha.clm_apply continuous_const).clm_apply (ContDiff.continuous_gradient hψ (by simp)))

end Properties

end TauCeti.PDE
