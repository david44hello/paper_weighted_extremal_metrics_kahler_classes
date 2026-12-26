/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.SpecialFunctions.Pow.NNReal of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Real powers in `ℝ≥0∞`

If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`: the factor `X ^ (r - 1)` cancels,
since it is neither `0` nor `∞` unless `X = 0`, in which case the conclusion is trivial. This is
the last step of every norming argument for `Lᵖ` norms, where `X` is a norm and `X ^ r` is its
pairing with the extremal function. In the same way, `m ≤ K * m ^ p` for a finite `m` and an
exponent `p < 1` gives `m ^ (1 - p) ≤ K`, which turns an estimate `μ(A) ≤ K μ(A) ^ (1/n)` into the
isoperimetric form `μ(A) ^ (1 - 1/n) ≤ K`. Two variants of this cancellation, with an extra
factor `x` or an outer power `s`, turn the inequalities of Maz'ya's truncation method into
Sobolev–Poincaré inequalities.

Dually, for conjugate exponents `p` and `q` and `0 < A < ∞`, the bounds `C H < A ^ (1 / q)` and
`A ≤ L H` give `C A ^ (1 / p) < L`, since `A ^ (1 / q) A ^ (1 / p) = A`. This is the last step of a
duality argument, which turns a lower bound on a pairing into a lower bound on the norm of a dual
operator.

For `1 ≤ r`, the tangent-line inequality `v ^ r ≤ u ^ r + r v ^ (r - 1) (v - u)` holds for all
`u, v` in `ℝ≥0∞`, with truncated subtraction; summed along partial sums it bounds the `r`-th power
of a sum, truncated at any height `M`, by its increments weighted with the slope at each partial
sum (`ENNReal.min_sum_rpow_le`).

The product `x ^ y * x ^ z` is at most `x ^ (y + z)` for all real exponents `y` and `z`, with no
hypothesis on `x`; this combines the powers of a function at two exponents when one of them may be
negative.

For `0 ≤ α ≤ 1`, `C = C₀ N / R ^ α / 2`, `M = D N` and `ρ = R / 2`, the number
`max (2 C) (2 M / ρ ^ α)` is at most `max C₀ (4 D) * R ^ (-α) * N`; this bounds a maximum of
rescaled constants in a power-law scaling argument.

For an exponent `p ∈ [0, 1]` the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`, with no
finiteness or positivity hypothesis on `x`. This is the case `s = t` of geometric interpolations
`t ^ p s ^ (1 - p)`, such as the distortion coefficient `τ_{K,N}^{(t)}(θ)` with `p = 1 / N`.
At `x = 0` the product `0 ^ α * 0 ^ (1 - α)` vanishes for every real `α`, since one exponent is
positive. A real power distributes over a product `c * r` whose factor `r` is neither `0` nor `∞`,
and `(p ^ α * q ^ (1 - α)) ^ α⁻¹ * q ^ (1 - α⁻¹) = p` for such `q` and `α ≠ 0`; these handle
the integrand `p ^ α q ^ (1 - α)` of Hellinger integrals. So does the inequality
`α p ≤ p ^ α q ^ (1 - α) + (α - 1) q` for `α ≥ 1`, the weighted inequality of
arithmetic and geometric means for the weights `1 / α` and `1 - 1 / α`; for `α > 1` and finite
`p` and `q` it is an equality exactly when `p = q`, by the strict tangent-line inequality for
real powers.
Rescaling the factors of a weighted geometric mean `a ^ p * b ^ q` by finite `F⁻¹` and `G⁻¹`
rescales it by `(F ^ p * G ^ q)⁻¹`; this normalizes suprema to one in Prékopa–Leindler.
For distinct `x` and `y` such a weighted geometric mean `x ^ (1 - p) * y ^ p` still dominates
`min x y`, which compares the hypotheses of the Prékopa–Leindler inequality and of its version
for the minimum.

A nonpositive real power is antitone on `ℝ≥0∞`. Because `0 ^ z = ∞` for `z < 0`, no positivity
hypothesis is needed, unlike its `ℝ≥0` counterpart `NNReal.rpow_le_rpow_of_nonpos`; this is what
makes `ℝ≥0∞`-valued bounds on weakly singular integrands such as `|x - c| ^ (-1/2)` hold
everywhere, the pole included. A power `x ^ z` with `z ≤ 1` of a base `x ≥ 1` is at most `x`;
this bounds dimensional constants `(κ ^ d) ^ (1 / p)` of `Lᵖ` estimates by `κ ^ d`. In the same
spirit as the antitonicity above, the inverse square root of a real `x` is at most
`‖x‖ₑ ^ (-1/2)`, with equality for `x > 0`. Two bounds on kernels `1 / √d` with `d` a product
of three linear factors follow: at infinity the kernel decays like `y ^ (-3/2)`, and near three
distinct poles the product of the factors `‖z - eᵢ‖ₑ ^ (-1/2)` is controlled by their sum,
since at most one of them can be large.

Writing `a ^ p = a ^ (p - q) * a ^ q` for `a ≠ 0, ∞`, a bound `a ^ (p - q) ≤ b ^ (p - q)` turns into
`a ^ p ≤ b ^ (p - q) * a ^ q`. Applied to `a = ‖f x‖ₑ` and integrated, this compares `Lᵖ` and
`L^q` norms of a function whose values are bounded above or below by `b`.

A real power `y ↦ y ^ d` on `ℝ≥0∞` is upper semicontinuous from the right uniformly on intervals:
for `ε ≠ 0`, every `y ∈ [x, z]` satisfies `y ^ d ≤ x ^ d + ε` once `z` is close enough to `x`.
For `d ≥ 0` this is monotonicity and continuity; for `d < 0` the power is antitone. Enlarging a
set slightly thus changes its `d`-dimensional diameter sum by little, as in Hausdorff measure
approximations by open covers. In the exponent, the roots `c ^ (1 / p)` of a finite nonzero `c`
tend to `1` as `p → ∞`, which turns a lower or upper bound weighted by a power of a measure into
the corresponding bound in the limit of the `Lᵖ` seminorms. This is a case of the continuity of
`y ↦ a ^ y` in the real exponent for a finite nonzero base `a`; it also gives `c ^ ε → 1` as
`ε → 0`, so that a constant factor does not change an exponential rate in large deviations.
Dually, `ε⁻¹ ^ d → ∞` as `ε → 0⁺` for `d > 0`, so a finite constant factor in a power-law bound
`c * ε⁻¹ ^ d` is absorbed by any larger exponent `d'`, as in box-counting estimates.
A nonnegative real power, being monotone and continuous on `ℝ≥0∞`, commutes with lower limits
along any nontrivial filter. A product of powers `a ^ r * b ^ s` with `0 < r` and `0 ≤ s` tends to
`0` when `a → 0` and `b` is eventually bounded by a finite constant. Its geometric-mean case
`r + s = 1` is the last step of density arguments in interpolation, where one endpoint error
vanishes and the other stays bounded.

A real power of `ENNReal.ofReal (a * r)` with `0 ≤ a` splits as `ofReal a ^ d * ofReal r ^ d`
for every exponent `d`, since neither factor is `∞`. This rescales the gauge `(2 r) ^ d` of
densities and Hausdorff measures.
For nonnegative bases and exponents, `ofReal a ^ p * ofReal b ^ q` is the image under
`ENNReal.ofReal` of the real product `a ^ p * b ^ q`; this transfers weighted geometric means
of nonnegative real functions to `ℝ≥0∞`. For a positive base `r`, `ofReal (r ^ (a + b))` splits
as `ofReal (r ^ a) * ofReal (r ^ b)` for all real exponents; this rescales radii in power-law
weights such as `r ^ (-λ)`. In particular `ofReal x = ofReal (x ^ a) * ofReal (x ^ (1 - a))`
for `x > 0`, which splits a Lebesgue weight `x` between two factors of a Schur kernel.
For `0 ≤ x` and an arbitrary real exponent `p`,
`ENNReal.ofReal (x ^ p) ≤ ENNReal.ofReal x ^ p`, extending `ENNReal.ofReal_rpow_of_pos` across
`x = 0` where negative powers send `0` to `∞` in `ℝ≥0∞`.

For a finite `x`, or a negative exponent `q`, the extended product `x * x ^ q` is the image under
`ENNReal.ofReal` of the real product `x.toReal * x.toReal ^ q`; both sides vanish at `x = 0` and,
for `q < 0`, at `x = ∞`.

Marcinkiewicz interpolation at the height `t / 2` produces the constant
`p * 2⁻¹ ^ (1 - p) / (p - 1)` times twice the weak-type constant; this simplifies to
`2 * p * 2 ^ (p - 1) / (p - 1)` times that constant.

For a base in `ℝ≥0` greater than one, power comparisons also express rational bounds and
closed intervals for a reciprocal radius parameter `α / r`. For two distinct real exponents
`x₀ ≠ x₁`, the two-parameter family `K * a ^ x` with `0 < a` takes any two prescribed nonzero
values at `x₀` and `x₁`; this fits rank-one operators to two endpoint constants.

For a nonzero real `y` and every real exponent `s`, the extended norm of `|y| ^ s` is
`‖y‖ₑ ^ s`. This complements Mathlib's `Real.eNorm_rpow_of_nonneg`, which needs a nonnegative
exponent; for a negative exponent `y ≠ 0` is needed, since `|0| ^ s = 0` in `ℝ` while
`‖0‖ₑ ^ s = ∞` in `ℝ≥0∞`.

Two elementary bounds feed interpolation and absorption arguments for `Lᵖ` estimates. For
`r ≥ 1`, `x ^ (1 - 1 / r) * y ≤ x + y ^ r`, since whichever of `x` and `y ^ r` is larger dominates
the product; this is a form of Young's inequality with constant one. A pointwise bound
`‖a‖ ≤ ‖b‖ + ‖c‖` between norms gives `‖a‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖b‖ₑ ^ q + ‖c‖ₑ ^ q)` for `q ≥ 1`,
which integrates to a triangle inequality for `∫ ‖·‖ᵖ`.

For `0 < r` and `0 ≤ p`, the `p`-th power of each term of a family in `ℝ≥0∞` is at most the
`p`-th power `(∑' i, a i ^ r) ^ (p / r)` of the `ℓʳ` norm of the family.

On the dyadic block `2^k ≤ y ≤ 2^{k+1}` in `ℝ≥0∞`, the power `y^t` lies within a factor `2^{|t|}`
of `2^{tk}`, for every real `t`; this compares a weight `(n + 1)^t` with its dyadic condensation.
The real counterparts on dyadic intervals `[2^{-(k+1)}, 2^{-k}]` are in `Pow/Scaling.lean`.

On a seminormed group, `x ↦ c * ‖x‖₊ ^ a` tends to `0` at `0` for every positive exponent `a`.

For `γ > 0`, a monotone `a : ℝ → ℝ≥0∞` that is nonzero somewhere and a finite cutoff
`ENNReal.ofReal b` with `b : ℝ`, the sublevel set `{r > 0 | r ^ γ a(r) ≤ b}` is bounded above,
since `r ^ γ a(r)` tends to `∞`.

For nonnegative reals and a nonnegative exponent, `ENNReal.ofReal` preserves the power of a
finite average (`ENNReal.ofReal_sum_range_div_rpow`).

## Main declarations

* `ENNReal.pow_rpow_comm`: natural and real powers commute in `ℝ≥0∞`.
* `ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow`: `x ^ ρ ≤ c * y ^ ρ` gives `x ≤ c ^ ρ⁻¹ * y` for
  `ρ > 0`.
* `ENNReal.rpow_one_div_le_rpow_one_div_mul_of_le_mul_rpow`: `a ≤ C * b ^ δ` gives
  `a ^ (1 / δ) ≤ C ^ (1 / δ) * b` for `δ > 0`.
* `ENNReal.le_of_rpow_le_mul_rpow_sub_one`: `X ^ r ≤ C * X ^ (r - 1)` gives `X ≤ C` for a finite
  `X`.
* `ENNReal.mul_rpow_lt_of_lt_rpow_of_le_mul`: `C H < A ^ (1 / q)` and `A ≤ L H` give
  `C A ^ (1 / p) < L` for conjugate `p, q` and `0 < A < ∞`.
* `ENNReal.rpow_le_rpow_sub_one_mul`: `a ^ r ≤ b ^ (r - 1) * a` for `a ≤ b` and `1 ≤ r`.
* `ENNReal.rpow_eq_iSup_min_natCast_rpow`: `x ^ r = ⨆ n : ℕ, min x n ^ r` for `0 < r`, the
  truncation of a power at finite heights.
* `ENNReal.rpow_one_sub_le_of_le_mul_rpow`: `m ≤ K * m ^ p` gives `m ^ (1 - p) ≤ K` for a finite
  `m` and `p < 1`.
* `ENNReal.rpow_mul_le_rpow_of_mul_le_mul_rpow`: `x a ≤ c a ^ θ` gives
  `x ^ (1 - θ)⁻¹ a ≤ c ^ (1 - θ)⁻¹` for a finite `a` and `θ < 1`.
* `ENNReal.le_rpow_of_le_mul_rpow_one_sub_inv`: `m ≤ K m ^ (1 - 1/a)` gives `m ≤ K ^ a` for a
  finite `m` and `0 < a`.
* `ENNReal.rpow_le_of_le_rpow_mul_rpow`: `X ≤ (Z X ^ a) ^ s` gives `X ^ b ≤ Z` for a finite `X`
  when `s⁻¹ = b + a` and `b, s > 0`.
* `ENNReal.rpow_mul_rpow_one_sub`: `x ^ p * x ^ (1 - p) = x` for `p ∈ [0, 1]`.
* `ENNReal.mul_rpow_one_sub_mul_mul_rpow`:
  `(a * c) ^ (1 - θ) * (b * c) ^ θ = a ^ (1 - θ) * b ^ θ * c` for `θ ∈ [0, 1]`.
* `ENNReal.zero_rpow_mul_zero_rpow_one_sub`: `0 ^ α * 0 ^ (1 - α) = 0` for every real `α`.
* `ENNReal.mul_rpow_of_ne_zero_of_ne_top`: `(c * r) ^ z = c ^ z * r ^ z` for `r ≠ 0, ∞`.
* `ENNReal.rpow_mul_rpow_one_sub_rpow_inv_mul_rpow`:
  `(p ^ α * q ^ (1 - α)) ^ α⁻¹ * q ^ (1 - α⁻¹) = p` for `α ≠ 0` and `q ≠ 0, ∞`.
* `ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add`:
  `α p ≤ p ^ α q ^ (1 - α) + (α - 1) q` for `α ≥ 1`.
* `ENNReal.ofReal_mul_eq_rpow_mul_rpow_one_sub_add_iff`: its equality case, `p = q`, for `α > 1`
  and finite `p` and `q`.
* `ENNReal.le_rpow_add`: `x ^ y * x ^ z ≤ x ^ (y + z)` for all real `y` and `z`.
* `ENNReal.inv_mul_rpow_mul_inv_mul_rpow`:
  `(F⁻¹ * a) ^ p * (G⁻¹ * b) ^ q = (F ^ p * G ^ q)⁻¹ * (a ^ p * b ^ q)` for finite `F`, `G`.
* `ENNReal.sq_rpow_one_half`: `(x ^ 2) ^ (1 / 2) = x`, with no hypothesis on `x`.
* `ENNReal.coe_mul_rpow_inv_two`: `(c x) ^ (1 / 2) = √c x ^ (1 / 2)` for `c : ℝ≥0`.
* `ENNReal.ofReal_sum_range_div_rpow`: the `p`-th power of an average of nonnegative reals,
  computed in `ℝ≥0∞`.
* `ENNReal.ofReal_mul_rpow`: `ofReal (a * r) ^ d = ofReal a ^ d * ofReal r ^ d` for `0 ≤ a`.
* `ENNReal.ofReal_rpow_mul_ofReal_rpow`: `ofReal a ^ p * ofReal b ^ q = ofReal (a ^ p * b ^ q)`
  for nonnegative `a`, `b`, `p`, `q`.
* `ENNReal.ofReal_rpow_add`: `ofReal (r ^ (a + b)) = ofReal (r ^ a) * ofReal (r ^ b)` for `0 < r`.
* `ENNReal.ofReal_rpow_sub_one`: `ofReal (x ^ (a - 1)) = ofReal (x ^ a) * (ofReal x)⁻¹` for `0 < x`.
* `ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow`:
  `ofReal x = ofReal (x ^ a) * ofReal (x ^ (1 - a))` for `0 < x`.
* `ENNReal.div_ofReal_rpow_of_pos`: `(a / ofReal x) ^ p = a ^ p * ofReal (x ^ (-p))` for `0 < x`
  and any real `p`.
* `ENNReal.ofReal_rpow_le`: `ofReal (x ^ p) ≤ ofReal x ^ p` for `0 ≤ x` and any real `p`.
* `ENNReal.min_le_rpow_one_sub_mul_rpow`: `min x y ≤ x ^ (1 - p) * y ^ p` for `p ∈ [0, 1]`.
* `ENNReal.rpow_le_rpow_of_nonpos`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`.
* `ENNReal.rpow_le_self_of_one_le`: `x ^ z ≤ x` for `1 ≤ x` and `z ≤ 1`.
* `ENNReal.rpow_inv_sub_inv_ne_top`: `a ^ (1/q - 1/p)` is finite for finite `a` and `0 < q ≤ p`.
* `ENNReal.rpow_le_rpow_sub_mul_rpow`: `a ^ (p - q) ≤ b ^ (p - q)` gives
  `a ^ p ≤ b ^ (p - q) * a ^ q` for `a ≠ ∞` and `0 < p`.
* `ENNReal.eventually_forall_mem_Icc_rpow_le_add`: `y ^ d ≤ x ^ d + ε` for `y ∈ [x, z]` and `z`
  near `x`.
* `ENNReal.exists_pos_forall_mem_Icc_rpow_le_add`: for `x < r`, a radius `η > 0` with
  `x + η ≤ r` and `y ^ d ≤ x ^ d + ε` for `y ∈ [x, x + η]`.
* `ENNReal.continuous_const_rpow`: `y ↦ a ^ y` is continuous for `a ∉ {0, ∞}`.
* `ENNReal.tendsto_rpow_one_div_atTop`: `c ^ (1 / p) → 1` as `p → ∞` for `c ∉ {0, ∞}`.
* `ENNReal.tendsto_const_mul_rpow_one_div_atTop`: `M * c ^ (1 / p) → M` as `p → ∞` for
  `c ∉ {0, ∞}` and any `M : ℝ≥0∞`.
* `ENNReal.liminf_rpow`: `(liminf u) ^ q = liminf (u ^ q)` for `0 ≤ q` along a nontrivial filter.
* `ENNReal.tendsto_rpow_mul_rpow_of_tendsto_zero`: `a ^ r * b ^ s → 0` when `a → 0`, `b` is
  eventually at most a finite `c`, `0 < r` and `0 ≤ s`.
* `ENNReal.tendsto_inv_rpow_nhdsGT_zero`: `ε⁻¹ ^ d → ∞` as `ε → 0⁺` in `ℝ≥0`, for `d > 0`.
* `ENNReal.eventually_mul_inv_rpow_le`: `c * ε⁻¹ ^ d ≤ ε⁻¹ ^ d'` for small `ε > 0`, for finite `c`
  and `d < d'`.
* `ENNReal.ofReal_inv_sqrt_le_enorm_rpow`: `ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹)` for every real `x`.
* `ENNReal.ofReal_inv_sqrt_le_of_pow_three_le`: `y³ ≤ 2 |d|` gives `1 / √d ≤ √2 y^(-3/2)`.
* `ENNReal.exists_enorm_sub_rpow_neg_half_mul_le`: for three distinct points `eᵢ`, the product of
  the `‖z - eᵢ‖ₑ ^ (-1/2)` is at most a constant times their sum.
* `ENNReal.le_two_rpow_mul_inv_rpow_mul`: a bound `(s / 2) ^ q * a ≤ B` gives
  `a ≤ 2 ^ q * (s ^ q)⁻¹ * B` for `s ≠ 0, ∞`.
* `ENNReal.ofReal_toReal_mul_rpow`: `ofReal (x.toReal * x.toReal ^ q) = x * x ^ q` for `q < 0` or
  finite `x`.
* `ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul`: the Marcinkiewicz constant at height `t / 2`,
  `ofReal (p * 2⁻¹ ^ (1 - p) / (p - 1)) * (2 * A) = ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * A`.
* `ENNReal.rpow_one_sub_inv_mul_le_add_rpow`: `x ^ (1 - 1 / r) * y ≤ x + y ^ r` for `r ≥ 1`.
* `ENNReal.enorm_rpow_le_two_rpow_mul_add_of_norm_le_add`: `‖a‖ ≤ ‖b‖ + ‖c‖` gives
  `‖a‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖b‖ₑ ^ q + ‖c‖ₑ ^ q)` for `q ≥ 1`.
* `ENNReal.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow`:
  `(x + y) ^ q ≤ 2 ^ (max q 1 - 1) * (x ^ q + y ^ q)` for every `q ≥ 0`.
* `ENNReal.rpow_le_rpow_tsum_rpow_div`: `a j ^ p ≤ (∑' i, a i ^ r) ^ (p / r)` for `0 < r` and
  `0 ≤ p`.
* `ENNReal.rpow_le_two_rpow_abs_mul_two_rpow_mul`,
  `ENNReal.two_rpow_mul_le_two_rpow_abs_mul_rpow`: on the dyadic block `2^k ≤ y ≤ 2^{k+1}`,
  `y^t` and `2^{tk}` are each at most `2^{|t|}` times the other, for every real `t`.
* `NNReal.rpow_neg_mem_Icc_iff`: an interval of negative powers is equivalent to an interval
  for the reciprocal parameter `α / r`.
* `Real.eNorm_abs_rpow_of_ne_zero`: `‖|y| ^ s‖ₑ = ‖y‖ₑ ^ s` for `y ≠ 0` and any real `s`.
* `TauCeti.tendsto_const_mul_nnnorm_rpow_nhds_zero`: `c * ‖x‖₊ ^ a → 0` as `x → 0` for `0 < a`.
* `TauCeti.bddAbove_setOf_ofReal_rpow_mul_le`: `{r > 0 | r ^ γ a(r) ≤ b}` is bounded above for
  `γ > 0`, a monotone `a` that is nonzero somewhere and a finite cutoff `ENNReal.ofReal b`
  with `b : ℝ`.
-/

public section

open scoped ENNReal NNReal Topology

namespace ENNReal

/-- If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`. -/
theorem le_of_rpow_le_mul_rpow_sub_one {X C : ℝ≥0∞} {r : ℝ} (hX : X ≠ ∞)
    (h : X ^ r ≤ C * X ^ (r - 1)) : X ≤ C := by
  rcases eq_or_ne X 0 with hX0 | hX0
  · simp [hX0]
  have hXr : X ^ r = X ^ (r - 1) * X := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [rpow_add _ _ hX0 hX, rpow_one]
  have hpow0 : X ^ (r - 1) ≠ 0 := by simp [rpow_eq_zero_iff, hX0, hX]
  rw [hXr, mul_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right hpow0 (rpow_ne_top_of_ne_zero hX0 hX)).1 h

/-- The product `x ^ y * x ^ z` is at most `x ^ (y + z)`, for every `x` and all real `y` and `z`;
this is the `ℝ≥0∞` form of `Real.le_rpow_add`. Away from `0` and `∞` it is an equality. At `0` and
at `∞` either the right side is `∞`, or one of the two factors on the left vanishes, or both
exponents vanish. -/
theorem le_rpow_add (x : ℝ≥0∞) (y z : ℝ) : x ^ y * x ^ z ≤ x ^ (y + z) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases lt_or_ge (y + z) 0 with hyz | hyz
    · simp [zero_rpow_of_neg hyz]
    rcases lt_or_ge 0 y with hy | hy
    · simp [zero_rpow_of_pos hy]
    rcases lt_or_ge 0 z with hz | hz
    · simp [zero_rpow_of_pos hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  rcases eq_or_ne x ∞ with rfl | hxtop
  · rcases lt_or_ge 0 (y + z) with hyz | hyz
    · simp [top_rpow_of_pos hyz]
    rcases lt_or_ge y 0 with hy | hy
    · simp [top_rpow_of_neg hy]
    rcases lt_or_ge z 0 with hz | hz
    · simp [top_rpow_of_neg hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  exact (rpow_add _ _ hx0 hxtop).ge

/-- A bound on `(s / 2) ^ q * a` bounds `a`. -/
theorem le_two_rpow_mul_inv_rpow_mul {q : ℝ} {s a B : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ∞)
    (h : (s / 2) ^ q * a ≤ B) : a ≤ 2 ^ q * (s ^ q)⁻¹ * B := by
  have hs2 : s / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hs, ofNat_ne_top⟩
  have hs2' : s / 2 ≠ ∞ := div_ne_top hs' two_ne_zero
  rw [mul_le_iff_le_inv (rpow_pos (pos_iff_ne_zero.2 hs2) hs2').ne'
    (rpow_ne_top_of_ne_zero hs2 hs2')] at h
  convert h using 2
  rw [div_eq_mul_inv, mul_rpow_of_ne_zero hs (by simp), inv_rpow]
  rw [ENNReal.mul_inv
    (Or.inr (inv_ne_top.2 (rpow_pos two_pos ofNat_ne_top).ne'))
    (Or.inl (rpow_ne_top_of_ne_zero hs hs')), inv_inv, mul_comm]

end ENNReal


