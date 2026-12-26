/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.TestFunction.Translation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Support
import WeightedYTD.Library.TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Constructions.UnitInterval

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Translation of test functions

This file translates a test function on an open set `V` in the opposite direction to a vector
`h`, producing a test function on any open set `Ω` that contains `V + h`. The codomain may be
any real normed space. This is the common test-function operation used to prove translation
invariance of weak derivatives and distributional variation.

## Main declarations

* `TauCeti.translateTestFunction`: translate a test function while changing its domain.
* `TauCeti.translateTestFunction_apply`: evaluation of a translated test function.
* `TauCeti.fderiv_translateTestFunction`: Fréchet derivatives commute with translation.
* `TauCeti.lineDeriv_translateTestFunction`: directional derivatives commute with translation.
* `TauCeti.gradient_translateTestFunction`, `TauCeti.fderiv_gradient_translateTestFunction`: the
  gradient and its derivative, the Hessian, commute with translation.
* `TauCeti.exists_testFunction_eq_intervalIntegral`: segment averages of a test function are test
  functions.
* `TauCeti.reflectTranslateTestFunction`: the reflected translate `t ↦ ρ (y - t)` of a smooth
  compactly supported function, as a test function on `Omega`.
* `TauCeti.fderiv_reflectTranslateTestFunction`, `TauCeti.lineDeriv_reflectTranslateTestFunction`:
  derivatives of the reflected translate.
-/

public section

noncomputable section

namespace TauCeti

open Function _root_.MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Omega V : Opens E} {h : E}

/-- Translate a test function in the opposite direction, regarding it as a test function on an
open set containing the translated support. -/
def translateTestFunction (hVO : MapsTo (· + h) V Omega) (phi : 𝓓(V, F)) :
    𝓓(Omega, F) :=
  ⟨fun y => phi (y - h),
    phi.contDiff.comp (contDiff_id.sub contDiff_const),
    by
      simpa [sub_eq_add_neg, Function.comp_def, Homeomorph.addRight] using
        phi.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-h)),
    by
      intro y hy
      rw [tsupport_comp_sub_right] at hy
      simpa using hVO (phi.tsupport_subset hy)⟩

/-- Translating a test function evaluates it at the oppositely translated point. -/
@[simp]
theorem translateTestFunction_apply (hVO : MapsTo (· + h) V Omega)
    (phi : 𝓓(V, F)) (y : E) : translateTestFunction hVO phi y = phi (y - h) :=
  (rfl)

/-- The directional derivative of a translated test function is the translated directional
derivative. -/
@[simp]
theorem lineDeriv_translateTestFunction (hVO : MapsTo (· + h) V Omega)
    (phi : 𝓓(V, F)) (y w : E) :
    lineDeriv ℝ (translateTestFunction hVO phi : E → F) y w =
      lineDeriv ℝ (phi : E → F) (y - h) w := by
  simp only [lineDeriv, translateTestFunction_apply, sub_eq_add_neg]
  congr 1
  funext t
  congr 1
  abel

/-- The reflected translate `t ↦ ρ (y - t)` of a smooth compactly supported function `ρ`, as a
test function on `Omega`; this needs `y - t ∈ Omega` for every `t` in the support of `ρ`. Its
pairing with a function `u` is the convolution `(ρ ⋆ u) y`. -/
def reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega) :
    𝓓(Omega, F) :=
  ⟨ρ ∘ Homeomorph.subLeft y, hρ.comp (contDiff_const.sub contDiff_id),
    hρc.comp_homeomorph _, fun t ht ↦ by
      simpa using hy _ (tsupport_comp_subset_preimage ρ (Homeomorph.subLeft y).continuous ht)⟩

/-- The reflected translate of `ρ` about `y` takes the value `ρ (y - t)` at `t`. -/
@[simp]
theorem reflectTranslateTestFunction_apply (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega)
    (t : E) : reflectTranslateTestFunction ρ y hρ hρc hy t = ρ (y - t) :=
  (rfl)

/-- The reflected translate of `ρ` about `y` is the function `t ↦ ρ (y - t)`. -/
theorem coe_reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega) :
    ⇑(reflectTranslateTestFunction ρ y hρ hρc hy) = fun t ↦ ρ (y - t) :=
  (rfl)

/-- The Fréchet derivative of the reflected translate `t ↦ ρ (y - t)` is
`t ↦ -fderiv ℝ ρ (y - t)`. -/
@[simp]
theorem fderiv_reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega)
    (t : E) :
    fderiv ℝ (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) t = -fderiv ℝ ρ (y - t) := by
  rw [coe_reflectTranslateTestFunction]
  simpa [Function.comp_def] using ((hρ.differentiable (by simp) (y - t)).hasFDerivAt.comp t
    ((hasFDerivAt_id t).const_sub y)).fderiv

/-- The directional derivative of the reflected translate `t ↦ ρ (y - t)` in the direction `v`
is `-fderiv ℝ ρ (y - t) v`. -/
@[simp]
theorem lineDeriv_reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega)
    (t v : E) :
    lineDeriv ℝ (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) t v =
      -fderiv ℝ ρ (y - t) v := by
  rw [((reflectTranslateTestFunction ρ y hρ hρc hy).contDiff.differentiable (by simp)
    t).lineDeriv_eq_fderiv, fderiv_reflectTranslateTestFunction, neg_apply]

end TauCeti

