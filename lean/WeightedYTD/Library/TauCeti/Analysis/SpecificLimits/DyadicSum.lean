/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.SpecificLimits.DyadicSum of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.Real
import WeightedYTD.Library.TauCeti.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Sums over dyadic scales

For a base `b > 1` and an exponent `δ > 0`, the sum of `min (b ^ j u) ((b ^ j u) ^ (-δ))` over
any finite set of integers `j` is at most `(1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹`, for every real `u`.
For `u > 0`, the terms with `b ^ j u ≤ 1` are at most `b ^ j u`, a geometric series of ratio
`b⁻¹` whose largest term is at most `1`, and the terms with `b ^ j u > 1` are `(b ^ j u) ^ (-δ)`,
a geometric series of ratio `b ^ (-δ)` whose largest term is below `1`. For `u ≤ 0` every term is
nonpositive.

With `b = 2` this is how per-scale estimates of the shape "at most `2 ^ j ‖h‖` for small scales and
at most `(2 ^ j ‖h‖) ^ (-δ)` for large ones" are summed into a bound uniform in `h`, as in the
verification of Hörmander's condition for the kernel of a Fourier multiplier cut into
Littlewood–Paley pieces.

Similarly, for `0 < α < 1`, a nonnegative sequence with `2^{jα} gⱼ ≤ a` and `2^{jα} gⱼ ≤ b 2^j d`
sums to at most `C (a + b) d^α`: the second bound is the better one while `2^j d ≤ 1`, and the
first beyond. Applied to the increments `gⱼ = |fⱼ(x) - fⱼ(y)|` at distance `d = |x - y|` of
pieces with `‖fⱼ‖_∞ ≲ 2^{-jα}` and Lipschitz constants `≲ 2^{j(1-α)}`, this shows that `∑ⱼ fⱼ` is
`α`-Hölder.

For `0 < s < t` the same bound sums `(2^j)^s (1 + 2^j r)^(-t)` over `j ∈ ℕ` to at most
`C r^(-s)`, uniformly in `r > 0`: with `u = 2^j r`, the term is `r^(-s)` times
`u^s (1 + u)^(-t) ≤ min (u^s) ((u^s)^(-(t - s)/s))`. These are the sums of the dyadic pieces of a
kernel with the size `(2^j)^s` at scale `2^{-j}` and rapid decay beyond it, evaluated at
distance `r`: they give the bound `C r^(-s)` of the whole kernel. For `r` bounded below by `ρ > 0`
and `t > s` a natural number, the terms are moreover at most `ρ^(-t) (2^(s - t))^j`, a geometric
sequence.

When a series `∑ⱼ fⱼ` has terms bounded both by `D (2^j)^(s + 1) d` and by
`C (2^j)^s (1 + 2^j r)^(-N)`, each term is at most the interpolation `A^δ B^(1 - δ)` of the two
bounds `A` and `B`, for `0 ≤ δ ≤ 1`. The interpolated bounds are of the previous shape with
exponents `s + δ` and `N (1 - δ)`, so the series sums to at most
`E D^δ C^(1 - δ) d^δ r^(-(s + δ))` when `0 < s + δ < N (1 - δ)`. This is how increments of a
kernel at distance `d`, cut into dyadic pieces, are bounded by `d^δ`.

If `2^{s tₖ} aₖ ≤ M` and `‖gₖ‖ ≤ C 2^{(s - 1) tₖ} aₖ` with exponents `tₖ ≥ k`, the terms
`gₖ` are at most `C M 2^{-k}`, so in a complete group `∑ₖ gₖ` converges with norm at most
`2 C M`. This is how the blocks of a Besov element of regularity `s` are summed after the
Bessel potential `J^{s-1}`, which gains a factor `2^{-tₖ}` over the weights `2^{s tₖ}`.

For `Q ≥ 1`, at most `2Q + 1` dyadic scales `2^k` are comparable to a given `2^j` up to the factor
`Q`, that is, satisfy `2^j ≤ Q 2^k` and `2^k ≤ Q 2^j`, and for these `2^{σ (j - k)} ≤ Q ^ |σ|`.
These count and weigh the Littlewood–Paley pieces met by a translated piece.

For `u > 0` and an integer `k`, the weights `2^{u(j-k)}` of the integers `j < k` sum to at most
`1 / (2^u - 1)`: they form a geometric series of ratio `2^{-u}` starting at `2^{-u}`. This sums
lower-frequency contributions with a gain over the Littlewood–Paley decomposition.

For `ε > 0`, the two-sided series `∑_{m ∈ ℤ} 2^{-ε |m|}` in `ℝ≥0∞` is finite, being the
bilateral geometric series of ratio `2^{-ε}`. For `σ ≥ 1` the shifted sums
`∑_{j ∈ ℤ} 2^{-ε |x - σ j|}` are at most `2^ε ∑_{m ∈ ℤ} 2^{-ε |m|}`, uniformly in `x`, since the
points `σ j` are `1`-separated. These sum per-scale bounds over the dyadic time shells
`|s - t| ≈ 2^j` in the endpoint Strichartz estimate.

For a term `y ∈ ℝ≥0∞` with the dyadic weight `2^{lσ}`, shifting the index of the weight by each
`d` in a finite set `S` and summing multiplies the weighted term by `∑_{d ∈ S} 2^{dσ}`. This
collects the estimates of a block by its neighbouring blocks in the Littlewood–Paley
decomposition.
Underlying this, for `b > 0` the weight `(b^{j+k})^s` of a shifted index is the product
`(b^j)^s (b^k)^s` in `ℝ≥0∞`.
A series in `ℝ≥0∞` over `ℕ` is its first term plus the sum of its dyadic blocks
`2^k ≤ n < 2^{k+1}`.

Finally, for a base `b > 1`, a function `R` antitone on `(0, ∞)` is bounded by step functions
built from its values at the left endpoints of the scales `b ^ n s`: on `(0, s]` by the values
`R (b⁻¹ ^ (n + 1) s)` on `(b⁻¹ ^ (n + 1) s, b⁻¹ ^ n s]`, and on `[s, ∞)` by the values `R (b ^ n s)`
on `[b ^ n s, b ^ (n + 1) s)`. Taking `Lᵖ` norms of these step functions bounds that of `R` by
dyadic series.

## Main declarations

* `TauCeti.sum_min_zpow_mul_rpow_neg_le`: the uniform bound over any finite set of scales.
* `TauCeti.exists_tsum_rpow_mul_one_add_rpow_neg_le`: for `0 < s < t`,
  `∑ⱼ (2^j)^s (1 + 2^j r)^(-t) ≤ C r^(-s)` for every `r > 0`.
* `TauCeti.exists_tsum_le_mul_rpow_of_rpow_mul_le`: for `0 < α < 1`, a nonnegative sequence with
  `2^{jα} gⱼ ≤ a` and `2^{jα} gⱼ ≤ b 2^j d` sums to at most `C (a + b) d^α`.
* `TauCeti.rpow_mul_one_add_rpow_neg_le`: `(2^j)^s (1 + 2^j r)^(-N) ≤ ρ^(-N) (2^(s - N))^j` for
  `r ≥ ρ > 0`.
* `TauCeti.exists_norm_le_of_hasSum_of_le_of_le`: a series whose terms are bounded by
  `D (2^j)^(s + 1) d` and by `C (2^j)^s (1 + 2^j r)^(-N)` sums to at most
  `E D^δ C^(1 - δ) d^δ r^(-(s + δ))`.
* `TauCeti.exists_hasSum_and_norm_le_of_two_rpow_mul_le`: if `2^{s tₖ} aₖ ≤ M` and
  `‖gₖ‖ ≤ C 2^{(s - 1) tₖ} aₖ` with `tₖ ≥ k`, then `∑ₖ gₖ` converges with norm at most `2 C M`.
* `TauCeti.card_filter_two_pow_le_mul_two_pow_le`: for `Q ≥ 1`, at most `2Q + 1` indices `k` have
  `2^j ≤ Q 2^k` and `2^k ≤ Q 2^j`, and for these `2^{σ (j - k)} ≤ Q ^ |σ|`
  (`TauCeti.two_rpow_mul_sub_le_rpow_abs`).
* `TauCeti.sum_ite_two_rpow_le`: `∑_{j ∈ F, j < k} 2^{u(j-k)} ≤ 1 / (2^u - 1)` for `u > 0`.
* `TauCeti.summable_two_rpow_neg_mul_abs`: `m ↦ 2^{-r|m|}` is summable over `ℤ` for `r > 0`.
* `TauCeti.tsum_two_rpow_neg_mul_abs_ne_top`, `TauCeti.tsum_two_rpow_neg_mul_abs_sub_le`: the
  two-sided series `∑_{m ∈ ℤ} 2^{-ε |m|}` is finite and bounds its shifts by `σ`-separated points.
* `TauCeti.tsum_two_rpow_neg_mul_abs_natCast_sub_le`: the weights `2^{-c |k - j|}` of the natural
  numbers `j` sum to at most `∑_{m ∈ ℤ} 2^{-c |m|}`, for every `k`.
* `TauCeti.ofReal_zpow_add_rpow`: the weight `(b^{j+k})^s` is the product of `(b^j)^s` and
  `(b^k)^s`.
* `TauCeti.sum_ofReal_two_zpow_add_rpow_mul`: shifting the dyadic weight `2^{lσ}` of a term by
  each element of a finite set `S` and summing multiplies it by `∑_{d ∈ S} 2^{dσ}`.
* `TauCeti.tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero`: a dyadically weighted series whose terms
  vanish outside a window `j - L < k < j + L` is at most `(∑_{-L < d < L} 2^{dσ}) 2^{jσ}` times a
  bound on its terms.
* `TauCeti.sum_range_sub_le_tsum`: a sum over the truncation `-N ≤ k < N` of `ℤ` is at most the
  sum over all of `ℤ`.
* `TauCeti.tsum_eq_add_tsum_sum_Ico_two_pow`: a series over `ℕ` is its first term plus the sum
  of its dyadic blocks `[2^k, 2^{k+1})`.
* `TauCeti.two_rpow_mul_norm_sum_Ico_le`: the weighted window-sum estimate
  `2^{ks} ‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ max C 0 2^{|s| L} ∑_{k - L ≤ j < k + L} 2^{js} ‖xⱼ‖` when
  `‖gⱼ‖ ≤ C ‖xⱼ‖`.
* `TauCeti.norm_sum_Ico_le_of_norm_le_mul_rpow`: the window-sum estimate
  `‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ 2L 2^{|s| L} 2^{ks} C` over `ℤ` when `‖gⱼ‖ ≤ C 2^{js}`.
* `TauCeti.two_rpow_mul_norm_tsum_le`: the weighted tail-sum estimate
  `2^{ks} ‖∑ⱼ gⱼ‖ ≤ K 2^{|s| N} ∑_{k - N ≤ j < k + N} aⱼ + K ∑_{d ≥ 0} (2^{-s})^d a_{d + k}` when
  `gⱼ = 0` for `j + N ≤ k`, `‖gⱼ‖ ≤ K xⱼ`, and `2^{js} xⱼ ≤ aⱼ`.
* `AntitoneOn.le_tsum_indicator_Ioc`, `AntitoneOn.le_tsum_indicator_Ico`: a function antitone on
  `(0, ∞)` is bounded on `(0, s]` and on `[s, ∞)` by its values at the left endpoints of the
  intervals between consecutive scales `b ^ n s`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., proof of Theorem 6.2.7.
-/

public section

namespace TauCeti

open Finset

/-- For `b > 1` and `δ > 0`, summing `min (b ^ j u) ((b ^ j u) ^ (-δ))` over any finite set of
integers `j` gives at most `(1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹`, independently of `u`. For `b = 2` the
first summand is `2`. -/
theorem sum_min_zpow_mul_rpow_neg_le {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ) (u : ℝ) (s : Finset ℤ) :
    ∑ j ∈ s, min (b ^ j * u) ((b ^ j * u) ^ (-δ)) ≤ (1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  set q : ℝ := b ^ (-δ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  -- For `u ≤ 0` every term is nonpositive.
  obtain hu | hu := le_or_gt u 0
  · exact (sum_nonpos fun j _ ↦ (min_le_left _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu)).trans
      (add_nonneg (inv_nonneg.2 (sub_nonneg.2 hb1.le)) (inv_nonneg.2 (sub_nonneg.2 hq1.le)))
  obtain ⟨m, hlo, hhi⟩ := exists_mem_Ico_zpow hu hb
  -- The comparison function on `ℤ`: `b ^ (i + 1)` for `i < 0` and `q ^ i` for `i ≥ 0`.
  set f : ℤ → ℝ := fun i ↦ if i < 0 then b ^ (i + 1) else q ^ i
  have hf : HasSum f ((1 - q)⁻¹ + (1 - b⁻¹)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · convert hasSum_geometric_of_lt_one hq0 hq1 using 2 with n
      simp [f]
    · convert hasSum_geometric_of_lt_one (inv_nonneg.2 hb0.le) hb1 using 2 with n
      have hn : (-((n : ℤ) + 1)) < 0 := by omega
      simp only [f, hn, ite_true]
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]
  -- Since `b ^ m ≤ u < b ^ (m + 1)`, the term of index `j` is at most `f (j + m)`.
  have hterm (j : ℤ) : min (b ^ j * u) ((b ^ j * u) ^ (-δ)) ≤ f (j + m) := by
    by_cases hj : j + m < 0
    · simp only [f, hj, ite_true]
      refine (min_le_left _ _).trans ?_
      rw [add_assoc, zpow_add₀ hb0.ne']
      gcongr
    · simp only [f, hj, ite_false]
      refine (min_le_right _ _).trans ?_
      rw [Real.rpow_zpow_comm hb0.le, zpow_add₀ hb0.ne']
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  calc ∑ j ∈ s, min (b ^ j * u) ((b ^ j * u) ^ (-δ)) ≤ ∑ j ∈ s, f (j + m) :=
        sum_le_sum fun j _ ↦ hterm j
    _ = ∑ i ∈ s.map (addRightEmbedding m), f i := by simp
    _ ≤ (1 - q)⁻¹ + (1 - b⁻¹)⁻¹ := sum_le_hasSum _ (fun i _ ↦ by positivity) hf
    _ = (1 - b⁻¹)⁻¹ + (1 - q)⁻¹ := add_comm _ _

open scoped ENNReal NNReal

end TauCeti

