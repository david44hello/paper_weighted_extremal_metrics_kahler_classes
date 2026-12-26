/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.Average.InnerProduct of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.OfNorm
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Best constants for square mean oscillation in inner product spaces

In a real inner product space, the square mean oscillation of a function `f` on a set `s` of
finite measure about any constant `c` splits orthogonally about the average `f_s`:
`∫_s ‖f - c‖² = ∫_s ‖f - f_s‖² + μ s ‖f_s - c‖²`. Thus the average minimizes the integrated squared
error with no loss. Consequently, on nested sets `s ⊆ t`, the square mean oscillation of `f`
inherits any decay from `t` to `s` of the square mean oscillation of a comparison function `H`, up
to the distance `∫_t ‖f - H‖²`; this is the comparison step of Campanato's method.

Restricted to constants in a subspace `K` admitting an orthogonal projection (in particular, a
real line `ℝ ∙ ν`), the projection of `f_s` onto `K` is the best constant in `K`. For a function
with values in the Euclidean product `ℝ × E`, the same splitting in the first coordinate shows that
among the constants `(c, 0)` the best one is the first coordinate of the average.

## Main results

* `TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add` and
  `TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq`: in an inner product
  space the square mean oscillation about a constant splits orthogonally, so the average is the
  best constant, with no loss.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_add_of_subset`: the decay of the square mean
  oscillation from `t` to `s ⊆ t` passes from a comparison function `H` to `f`.
* `TauCeti.setIntegral_norm_sub_starProjection_setAverage_sq_le`: for `f` almost everywhere
  strongly measurable on a set `s` of finite measure and a subspace `K` over `ℝ` or `ℂ` that admits
  an orthogonal projection, the projection of the average onto `K` is the best constant in `K`.
* `TauCeti.setIntegral_norm_sub_starProjection_setAverage_sq_le_of_subset`,
  `TauCeti.setIntegral_norm_sub_inner_setAverage_div_smul_sq_le_of_subset`: for `s ⊆ t` with
  `μ t < ∞` and `f` square integrable on `t`, among the constants in `K`, or the real multiples of
  `ν`, the integrated squared error on `s` of the projection of the average of `f` over `s` is at
  most the integrated squared error on `t` of any of them.
* `TauCeti.setIntegral_norm_sub_toLp_fst_setAverage_sq_le`: for a function with values in the
  Euclidean product `ℝ × E`, the best constant of the form `(c, 0)`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal InnerProductSpace

section InnerProduct

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {s : Set X} {f : X → F}

/-- In a real inner product space, the square mean oscillation of `f` on a set `s` of finite
measure about a constant `c` splits orthogonally:
`∫_s ‖f - c‖² = ∫_s ‖f - f_s‖² + μ s ‖f_s - c‖²`. -/
theorem setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add (hs : μ s ≠ ⊤)
    (hf : IntegrableOn f s μ) {c : F} (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - c‖ ^ 2 ∂μ =
      ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ + μ.real s * ‖(⨍ y in s, f y ∂μ) - c‖ ^ 2 := by
  set m := ⨍ y in s, f y ∂μ
  have hfm : Integrable (fun x ↦ f x - m) (μ.restrict s) := hf.sub (integrableOn_const hs)
  -- The cross term vanishes, since `∫_s (f - m) = 0`.
  have hcross : ∫ x in s, ⟪f x - m, m - c⟫_ℝ ∂μ = 0 := by
    simp_rw [real_inner_comm (m - c)]
    rw [integral_inner hfm, integral_sub hf (integrableOn_const hs), setIntegral_const,
      measure_smul_setAverage f hs, sub_self, inner_zero_right]
  have hint : Integrable (fun x ↦ ⟪f x - m, m - c⟫_ℝ) (μ.restrict s) := hfm.inner_const _
  -- Pointwise, `‖f - m‖² = ‖f - c‖² - 2 ⟪f - m, m - c⟫ - ‖m - c‖²`.
  have hpt : ∀ x, ‖f x - m‖ ^ 2 = ‖f x - c‖ ^ 2 - 2 * ⟪f x - m, m - c⟫_ℝ - ‖m - c‖ ^ 2 :=
    fun x ↦ by
      have := norm_add_sq_real (f x - m) (m - c)
      rw [sub_add_sub_cancel] at this
      linarith
  have h2 : Integrable (fun x ↦ ‖f x - c‖ ^ 2 - 2 * ⟪f x - m, m - c⟫_ℝ) (μ.restrict s) :=
    hfc.sub (hint.const_mul 2)
  simp_rw [hpt]
  rw [integral_sub h2 (integrableOn_const hs), integral_sub hfc (hint.const_mul 2),
    integral_const_mul, hcross, setIntegral_const, smul_eq_mul]
  ring

end InnerProduct

end TauCeti
