/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Measure.Haar.NormedSpace of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.LocallyConvex.Polar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Holder
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Additive Haar measures on real normed spaces

In a finite-dimensional real normed space, the real measure of a positive-radius ball is its radius
raised to the dimension times the real measure of the unit ball, independently of its centre;
equivalently, `n / r` times the measure of the ball of radius `r` is `n rⁿ⁻¹` times the measure of
the unit ball, where `n` is the dimension, and this is the derivative in `r` of the measure of the
ball. It agrees with the measure of the closed ball, which
therefore differs from the open ball by a null set. A set inside a closed ball with the measure of a
ball of the same radius likewise agrees with it up to a null set. In a nontrivial space, concentric
balls are ordered by measure as by radius, so the points `x` whose centered ball of radius `‖x‖` has
measure below `m` form a set of measure `m`. The ratio of the measures of two closed balls is
controlled by the ratio of their radii raised to the dimension, also for the restriction of the
measure to a set of positive density in the balls, the closed and open shells between concentric
balls have measure the difference of the powers of the radii, and the part of a ball outside a
translate of itself is controlled by the distance between the centres. The measure of an affine
image `y + r • S` relative to a ball of radius `r` is that of `S` relative to the unit ball, and a
homothety of ratio `r ≠ 0` pushes the measure forward to its multiple by `|r|⁻ⁿ`, and an
invertible affine map `x ↦ c + A x` pushes it to its multiple by `|det A|⁻¹`.

A function bounded by `K s ^ μ` on the closed ball of radius `s r` about the origin and vanishing
off it has `∫ ‖f‖ ≤ K rⁿ |B(0, 1)| s ^ (μ + n)`, since that ball has measure `(s r)ⁿ |B(0, 1)|`.
A bounded set closed under passing to vectors of smaller norm lies between the open and closed
balls about `0` whose radius is the supremum of its norms, so it is almost everywhere that open
ball.

For a continuous linear equivalence `L` and a scale `t`, the rescaled coordinate
`t⁻¹ • L (y - x)` turns integrals of functions of it into integrals over the target scaled by
`c |t|ⁿ`, when `L` carries the measure to `c` times a Haar measure of the target. In positive
dimension `n`, rescaling a set of positive finite measure by the inverse `n`-th root of its measure
gives a set of measure one.

## Main results

* `MeasureTheory.Measure.addHaar_real_ball_of_pos`: the real measure of a positive-radius ball.
* `MeasureTheory.Measure.addHaar_real_ball`: the real measure of a nonnegative-radius ball in a
  nontrivial space.
* `MeasureTheory.Measure.addHaar_real_ball_div_addHaar_real_ball`: the ratio of the real measures
  of two balls is the ratio of their radii raised to the dimension.
* `MeasureTheory.Measure.addHaar_ball_two_mul`: doubling the radius of a ball multiplies its
  measure by `2ⁿ` in dimension `n`.
* `MeasureTheory.Measure.setAverage_ball_le_div_pow_mul_setAverage_ball`,
  `MeasureTheory.Measure.rpow_setAverage_ball_le_div_pow_rpow_mul`: the average of a function,
  integrable and almost everywhere nonnegative on `B(y, s)`, over a ball `B(x, r) ⊆ B(y, s)` of
  radius `r ≥ 0` is at most `(s / r)ⁿ` times its average over `B(y, s)`, and the same holds for
  nonnegative powers of both sides.
* `MeasureTheory.Measure.setAverage_ball_div_le_pow_mul_setAverage_ball`: the average of a
  nonnegative function over `B(x, R / k)`, `k ≥ 1`, is at most `kⁿ` times its average over
  `B(x, R)`.
* `MeasureTheory.Measure.addHaar_real_ball_rpow`: `μ (ball x r) ^ e = r ^ (n e) μ (ball 0 1) ^ e` in
  dimension `n`, and `MeasureTheory.Measure.addHaar_real_ball_rpow_of_finrank_mul_eq`, the same
  with the exponent `s = n e` of `r` given.
* `MeasureTheory.Measure.addHaar_real_ball_div_rpow_le` and
  `MeasureTheory.Measure.addHaar_ball_div_rpow_le`: `μ (ball y (R / κ)) ^ e ≤ κⁿ μ (ball x R) ^ e`
  for `κ ≥ 1` and `e ≥ -1` in dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_half_rpow_le`:
  `μ (ball x (R / 2)) ^ e ≤ 2ⁿ μ (ball x R) ^ e` for `e ≥ -1` in dimension `n`.
* `MeasureTheory.Measure.addHaar_ball_rpow_le_of_half_le`: its extended form
  `μ (ball x ρ) ^ e ≤ 2ⁿ μ (ball x R) ^ e` for `R / 2 ≤ ρ` and `-1 ≤ e ≤ 0`.
* `MeasureTheory.Measure.toReal_eLpNorm_const_ball`: the `L^q` norm of a constant `c` on a ball
  of radius `r > 0` is `‖c‖ (rⁿ μ (ball 0 1))^{1/q}` in dimension `n`.
* `MeasureTheory.Measure.eLpNorm_ball_eq_ofReal_rpow_mul_setAverage_rpow`: the `Lᵖ` norm, `p > 0`,
  of a nonnegative function on a ball `B(z, r)` is `r^(n/p) μ (ball 0 1)^(1/p)` times its `Lᵖ`
  mean `(⨍_{B(z, r)} f^p)^(1/p)` in dimension `n`.
* `MeasureTheory.Measure.finrank_div_mul_addHaar_real_ball`:
  `(n / r) μ (ball x r) = n rⁿ⁻¹ μ (ball 0 1)` in dimension `n`.
* `MeasureTheory.Measure.hasDerivAt_measureReal_ball`: `ρ ↦ μ (ball x ρ)` has derivative
  `n rⁿ⁻¹ μ (ball 0 1)` at every `r > 0`.
* `MeasureTheory.Measure.addHaar_real_ball_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) (diam (ball x r))ⁿ⁺¹ / μ (ball x r) ≤ 2ⁿ⁺¹ r` in dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_rpow_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) ^ (1 - 1/n) (diam (ball x r))ⁿ / μ (ball x r) ≤ 2ⁿ μ (ball 0 1) ^ (-1/n)` in
  dimension `n`.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball`: closed and open balls agree up to a null
  set in a nontrivial space.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero`: the same agreement at nonzero
  radius, including trivial spaces.
* `MeasureTheory.Measure.addHaar_setOf_le_norm_sub_le_ae_eq_setOf_lt_norm_sub_lt`:
  closed and open annuli agree up to a Haar-null set.
* `MeasureTheory.Measure.addHaar_inter_closedBall_eq_addHaar_inter_ball`,
  `MeasureTheory.Measure.addHaar_inter_closedBall_eq_addHaar_inter_ball_of_ne_zero`: the part of a
  set in a closed ball has the measure of its part in the open ball.
* `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball`,
  `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero`: restricting to a closed
  ball or to the open ball of the same radius gives the same measure.
* `MeasureTheory.Measure.restrict_restrict_closedBall_eq_restrict_ball_inter`: for the
  restriction to a set `Ω`, restricting further to a closed ball is restricting to the
  intersection of `Ω` with the open ball.
* `MeasureTheory.Measure.mul_measureReal_ball_le_measureReal_ball_inter_iff`: a lower density
  bound for a set holds in an open ball exactly when it holds in the closed ball of the same
  radius.
* `MeasureTheory.Measure.ae_eq_closedBall_iff_measure_eq`: a set inside a closed ball agrees with
  it up to a null set exactly when it has the measure of a closed ball of the same radius.
* `MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff`: concentric balls are ordered by
  measure as by radius.
* `MeasureTheory.Measure.exists_nonneg_addHaar_ball_eq`: every finite nonnegative value is the
  measure of a centered ball in a nontrivial space.
* `MeasureTheory.Measure.setOf_addHaar_ball_norm_lt_addHaar_ball`: the points whose centered
  norm-radius ball has measure below that of the radius-`r` ball form exactly the radius-`r` ball.
* `MeasureTheory.Measure.addHaar_setOf_addHaar_ball_norm_lt`: in a nontrivial space, the set where
  the centered ball has measure below `m` has measure `m`.
* `MeasureTheory.Measure.addHaar_real_closedBall_div_le`: a closed ball of radius `R ≤ c r` has
  at most `cⁿ` times the measure of a closed ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_restrict_closedBall_div_le`,
  `MeasureTheory.Measure.ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall`: for the restriction
  of the measure to a set `s` with density at least `c > 0` in a closed ball, the ratio of the
  measures of nearby balls is at most `2ⁿ / c`, and the measure of a ball of radius `r` is at
  least `c rⁿ` times that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_closedBall_mul_eq_pow_mul_addHaar_real_ball`: the closed ball
  of radius `c r` has `cⁿ` times the measure of the open ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_closedBall_sdiff_ball`: the shell between the open ball of
  radius `r > 0` and the concentric closed ball of radius `s ≥ r` has measure `(sⁿ - rⁿ)` times
  that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_ball_sdiff_closedBall`: the open annulus between the closed
  ball of radius `r ≥ 0` and the concentric open ball of radius `s ≥ r` has measure `(sⁿ - rⁿ)`
  times that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_ball_sdiff_ball_le`: the part of a ball outside a ball of the
  same radius `s` whose centre is at distance `d` is no larger than a spherical shell of radii `s`
  and `s + d`.
* `MeasureTheory.Measure.addHaar_image_add_smul_div_addHaar_closedBall`: the measure of
  `y + r • S` relative to a closed ball of radius `r > 0` is the measure of `S` relative to the
  unit ball.
* `MeasureTheory.Measure.map_addHaar_homothety`: a homothety of nonzero ratio `r` pushes an
  additive Haar measure to its multiple by `|r ^ n|⁻¹`.
* `MeasureTheory.Measure.map_affine_addHaar_eq_smul`: an invertible affine map `x ↦ c + A x` pushes
  an additive Haar measure to its multiple by `|det A|⁻¹`.
* `MeasureTheory.lintegral_comp_linearMap`: for an invertible real linear map `f : E →ₗ[ℝ] E`,
  `∫⁻ x, g (f x) ∂μ = ENNReal.ofReal |(LinearMap.det f)⁻¹| * ∫⁻ x, g x ∂μ`.
* `MeasureTheory.Measure.eLpNorm_ball_le_mul_rpow`: Hölder's inequality on a ball, with the volume
  of a ball of radius `R > 0` written through that of the unit ball (for `R ≤ 0` the ball is
  empty).
* `MeasureTheory.Measure.rpow_neg_mul_toReal_eLpNorm_ball_le`: the same in scale-invariant form,
  `R^(-n/p₀) ‖f‖_{L^{p₀}(B(x₀, R))} ≤ |B(0, 1)|^(1/p₀ - 1/p) R^(-n/p) ‖f‖_{L^p(B(x₀, R))}`.
* `MeasureTheory.Measure.rpow_sub_mul_toReal_eLpNorm_ball_le_of_ae_norm_le`: a function bounded by
  `B` almost everywhere on `B(x₀, R)` has `R^(s - n/p) ‖f‖_{L^p(B(x₀, R))} ≤ |B(0, 1)|^(1/p) R^s B`
  for every exponent `s`; for `s = 0` this is the scale-invariant `L^p` norm.
* `MeasureTheory.MemLp.setIntegral_ball_norm_sq_le_eLpNorm_sq_mul_rpow`: Hölder's inequality
  bounding the integral of `‖g‖²` over a ball `B(x, r) ⊆ t` by
  `‖g‖²_{L^q(t)} |B(0, 1)|^{1 - 2/q} r^{n (1 - 2/q)}` in dimension `n`, `2 ≤ q`.
* `ContinuousAffineMap.measurePreserving_iff_abs_det_eq_one`: a continuous affine self-map
  preserves an additive Haar measure exactly when its linear part has `|det| = 1`.
* `ContinuousLinearEquiv.measurePreserving_map_symm`: a continuous linear equivalence `e` carries
  `μ.map e.symm` to `μ`.
* `ContinuousLinearEquiv.quasiMeasurePreserving_restrict`: a continuous linear automorphism mapping
  `s` into `t` is quasi measure preserving between the restrictions of an additive Haar measure to
  `s` and to `t`.
* `LinearIsometryEquiv.measurePreserving_addHaar`, `LinearIsometryEquiv.map_addHaar`: a linear
  isometry self-equivalence of a finite-dimensional real normed space preserves every additive Haar
  measure.
* `AffineIsometryEquiv.measurePreserving_addHaar`: so does an affine isometry self-equivalence.
* `AffineIsometryEquiv.addHaar_image`: an affine isometry self-equivalence preserves the additive
  Haar measure of the image of every set.
* `AffineIsometryEquiv.addHaar_image_add_closedBall_zero`,
  `AffineIsometryEquiv.addHaar_real_image_add_closedBall_zero`: it preserves the measure of every
  outer parallel set `s + closedBall 0 r`.
* `MeasureTheory.Measure.ae_prodMk_preimage_image_eq_zero_of_addHaar_eq_zero`,
  `MeasureTheory.Measure.addHaar_eq_zero_iff_ae_prodMk_preimage_image_eq_zero`: for a continuous
  linear equivalence `e` onto a product, almost every slice of the image under `e` of a null set
  is null, and a null-measurable set is null exactly when almost every slice of its image is.
* `MeasureTheory.Measure.finiteDimensional_of_isCompact_measure_ne_zero`: a compact set of
  nonzero measure for a left-invariant measure finite on compact sets forces a normed space over a
  complete nontrivially normed field to be finite-dimensional.
* `TauCeti.integral_norm_le_mul_rpow_add_of_eq_zero_off_closedBall`: a function bounded by
  `K s ^ μ` on the closed ball of radius `s r` about the origin and vanishing off it has
  `∫ ‖f‖ ≤ K rⁿ |B(0, 1)| s ^ (μ + n)` in dimension `n`.
* `TauCeti.mem_superlevel_of_norm_le`: the superlevel sets of a radially decreasing weight are
  closed under passing to vectors of smaller norm.
* `TauCeti.bddAbove_norm_image_of_measure_ne_top`: a set of finite measure closed under passing to
  vectors of smaller norm is bounded.
* `TauCeti.exists_ae_eq_ball_zero`: a bounded set closed under passing to vectors of smaller norm
  is almost everywhere an open ball about `0`.
* `TauCeti.integral_comp_rescale_eq`: integrals of functions of the rescaled coordinate are the
  target integrals scaled by `c |t|ⁿ`, when the equivalence carries the measure to `c` times a
  Haar measure of the target, and `TauCeti.integral_comp_apply_sub_eq`, its unscaled case `t = 1`.
* `TauCeti.addHaar_inv_measureReal_rpow_smul_eq_one`: rescaling a set `s` of positive finite
  measure by `(μ.real s ^ (n : ℝ)⁻¹)⁻¹` gives measure one in positive dimension `n`.
-/

public section

open _root_.MeasureTheory _root_.MeasureTheory.Measure Metric Module TauCeti

namespace MeasureTheory.Measure

/-- Closed and open balls agree up to a null set in a nontrivial finite-dimensional space. -/
theorem addHaar_closedBall_ae_eq_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) :
    closedBall x r =ᵐ[mu] ball x r :=
  (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (mu.addHaar_closedBall_eq_addHaar_ball x r).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm

/-- In a nontrivial finite-dimensional space, restricting an additive Haar measure to a closed
ball or to the open ball of the same radius gives the same measure. -/
theorem _root_.MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) :
    mu.restrict (closedBall x r) = mu.restrict (ball x r) :=
  Measure.restrict_congr_set (mu.addHaar_closedBall_ae_eq_ball x r)

end MeasureTheory.Measure

end
