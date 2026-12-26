/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Normed.Module.Ray

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Additional lemmas for interval integrals

This file records general-purpose lemmas about interval integrals `∫ x in a..b, f x ∂μ` that do
not belong to any particular application.

## Main results

* `TauCeti.intervalIntegral.norm_integral_smul_eq_norm_integral_abs_smul`: replacing a real weight
  of constant weak sign almost everywhere by its absolute value preserves the norm of an interval
  integral, without integrability or completeness assumptions.
* `TauCeti.intervalIntegral.sum_integral_adjacent_intervals_fin` and
  `TauCeti.intervalIntegral.sum_integral_adjacent_intervals_Ico_int`: additivity of interval
  integrals over `Fin`-indexed and `ℤ`-indexed (`Finset.Ico a n`) partitions.
* `TauCeti.intervalIntegral.monotoneOn_primitive_of_nonneg`: the primitive `t ↦ ∫ x in a..t, f x`
  of a function that is nonnegative and interval integrable on `[a, b]` is nondecreasing on
  `[a, b]`; `TauCeti.intervalIntegral.strictMonoOn_primitive_of_pos`: it is strictly increasing
  when the function is positive on `(a, b)`.
* `TauCeti.intervalIntegral.eq_of_integral_eq_sub`: if the increments of `F` are the interval
  integrals of a function vanishing outside `[-r, r]` with total integral zero, then `F` is
  constant outside `[-r, r]`.
* `TauCeti.intervalIntegral.integral_re_mul_im_sub_im_mul_re_eq`: a polarization identity
  expressing `∫ (x v - y u)` for `f = x + i y` and `g = u + i v` through the integrals of
  `‖g‖²`, `‖f‖²` and `‖g - i k f‖²`.
* `TauCeti.intervalIntegral.norm_sub_sub_integral_le`: the defect `a₂ - a₁ - ∫ g` from an integral
  equation changes by at most the changes of the endpoint values plus `δ |t₂ - t₁|` when the
  integrand changes by at most `δ`.
* `TauCeti.intervalIntegral.abs_integral_le_of_abs_le_const`: a real function bounded by `C` in
  absolute value on `uIoc a b` has integral over `a..b` bounded by `C * |b - a|` in absolute value.
* `TauCeti.intervalIntegral.integral_mul_le_mul_of_le_of_integral_le`: if `0 ≤ β` and `y ≤ Y` on
  `[a, b]`, with `0 ≤ Y` and `∫ₐᵇ β ≤ B`, then `∫ₐᵇ β y ≤ Y B`.
* `TauCeti.intervalIntegral.norm_sub_smul_sub_integral_le`: bounding
  `‖(v - u) • c - ∫ t in u..v, g t‖` by `C * |v - u|` when `‖c - g t‖ ≤ C` on `uIoc u v`.
* `TauCeti.intervalIntegral.sum_integral_lineMap_div`: splitting an interval integral over `a..b`
  as the sum of integrals over the `N + 1` uniform affine subintervals.
* `TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le`: quantitative error bound for
  uniform `(N + 1)`-subinterval left-endpoint Riemann sums in terms of subinterval oscillation.
* `TauCeti.intervalIntegral.tendsto_integral_nhds_zero_of_ae_norm_le`: if `‖F i x‖ ≤ B i` almost
  everywhere on `Ι a b` eventually along `l` and `B i → 0`, then `∫ x in a..b, F i x ∂μ → 0`.
* `TauCeti.intervalIntegral.eq_zero_of_tendsto_average_const`: a constant whose time averages
  `T⁻¹ ∫₀ᵀ c dt` tend to `0` vanishes.
* `TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le`: for `a ≤ b` and a measure vanishing
  on singletons, the integral over `a..b` is the integral over `Ioo a b`.
* `TauCeti.intervalIntegral.integral_eq_zero_of_forall_lt`: for `b ≤ a` and a measure vanishing
  on singletons, the integral over `a..b` of a function vanishing on `(-∞, a)` is zero.
* `TauCeti.intervalIntegral_sub_intervalAverage`: subtracting its average over `a..b` from a
  function leaves a function of integral zero over `a..b`.
* `TauCeti.setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral`: for `F` interval integrable and
  nonnegative on `(a, b)`, `∫⁻ t in Ioo a b, ofReal (F t) = ofReal (∫ t in a..b, F t)`.
* `TauCeti.tendsto_intervalIntegral_atTop_atBot`: the accumulated integral of a locally
  integrable function bounded below almost everywhere by a positive constant tends to `+∞` at
  `+∞` and to `-∞` at `-∞`.
* `TauCeti.intervalIntegral.integral_mul_comp_mul_neg`: for an even `f : ℂ → ℂ`, the integral
  `∫ t in a..b, z f(tz)` is odd in `z`; `TauCeti.intervalIntegral.integral_mul_comp_mul_conj`:
  for `f` commuting with conjugation, it commutes with conjugation in `z`.
* `MeasureTheory.IntegrableOn.intervalIntegrable_of_mem_Icc`: a function integrable on `(a, b)`
  for a measure without mass at points is interval integrable between any two points of `[a, b]`.
* `MeasureTheory.MemLp.intervalIntegrable_of_Icc`: an `Lᵖ` function with `1 ≤ p` on a finite
  measure closed interval is interval integrable between its endpoints.
* `MeasureTheory.IntegrableOn.intervalIntegrable_clm_comp`: for an operator field `P` integrable
  on `[a, b]` and an operator field `N` continuous on `[a, b]`, the composition `u ↦ P u ∘L N u`
  is interval integrable between any two points of `[a, b]`.
* `TauCeti.intervalIntegral.norm_integral_le_setIntegral_norm` and
  `TauCeti.intervalIntegral.norm_integral_le_abs_of_ae_norm_le`: for such a function
  and measure, the integral between two points of `[a, b]` is bounded by the `L¹(a, b)` norm, and
  by the integral of a function dominating `‖f‖` almost everywhere on `(a, b)`.
* `TauCeti.intervalIntegral.abs_integral_norm_le`: for `M` integrable on `[a, b]`, the integral
  of `‖M‖` between two points of `[a, b]` is at most its integral over `[a, b]`.
* `TauCeti.intervalIntegral.abs_integral_norm_le_abs_integral_of_norm_le`: if `‖M‖ ≤ m` almost
  everywhere between `c` and `d`, then `|∫ r in c..d, ‖M r‖| ≤ |∫ r in c..d, m r|`.
* `MeasureTheory.IntegrableOn.setIntegral_Ioo_eq_sub`: for `f` integrable on `(a, b)`, the
  integral over a subinterval `(s, t)` is a difference of primitives based at any `c ∈ [a, b]`.
* `MeasureTheory.Integrable.norm_intervalIntegral_le_integral_norm`: an interval integral of an
  integrable function is bounded in norm by the integral of its norm over the whole space.
* `MeasureTheory.setIntegral_Ioc_comp_add_left`: translating a set integral over `(a, b]` to one
  over `(d + a, d + b]`.
* `MeasureTheory.IntegrableOn.comp_add_right_Icc`: a function integrable on `[a, b]` has its
  translate `u ↦ f (u + c)` integrable on `[a - c, b - c]`.
* `intervalIntegral.integral_of_not_completeSpace`: in an incomplete codomain every interval
  integral is `0`.
* `ContinuousLinearEquiv.intervalIntegral_comp_comm`: a continuous linear equivalence commutes
  with interval integrals, with no integrability assumption.
* `PiLp.ofLp_intervalIntegral`: `WithLp.ofLp` commutes with interval integrals of `PiLp`-valued
  functions, with no integrability assumption.
* `MeasureTheory.LocallyIntegrableOn.intervalIntegrable_comp_max`: if `f` is locally integrable
  on `[c, ∞)`, then its constant extension `x ↦ f (max x c)` is interval integrable on every
  interval.
* `MeasureTheory.LocallyIntegrableOn.intervalIntegrable`: if `f` is locally integrable on a set
  `s` containing `[[x, y]]`, then `f` is interval integrable between `x` and `y`.
* `LipschitzOnWith.integral_norm_sub_sq_le`: if `N` is `K`-Lipschitz on a set containing the
  values of `y` and `z` on `[a, b]`, then `∫ₐᵇ ‖N (y s) - N (z s)‖² ≤ K² ∫ₐᵇ ‖y s - z s‖²`.
* `TauCeti.intervalIntegral.tendstoUniformlyOn_riemannSum` and
  `TauCeti.intervalIntegral.tendsto_riemannSum`: for a Banach-space-valued function jointly
  continuous on `uIcc a b ×ˢ K` (with `K` compact), or continuous on `uIcc a b`, uniform
  left-endpoint Riemann sums converge uniformly on `K`, respectively pointwise, to
  `∫ t in a..b, f t`.
-/

public section

open _root_.MeasureTheory Set
open scoped ComplexConjugate

/-- A continuous linear equivalence commutes with interval integrals of arbitrary functions;
compare `ContinuousLinearMap.intervalIntegral_comp_comm`, which needs integrability. -/
theorem ContinuousLinearEquiv.intervalIntegral_comp_comm {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] {μ : Measure ℝ} {a b : ℝ}
    (L : E ≃L[𝕜] F) (f : ℝ → E) :
    ∫ x in a..b, L (f x) ∂μ = L (∫ x in a..b, f x ∂μ) := by
  simp_rw [intervalIntegral, L.integral_comp_comm, map_sub]


