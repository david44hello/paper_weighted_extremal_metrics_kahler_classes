/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Ball

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Littlewood–Paley cutoffs

Let `φ : E → ℝ` be a smooth bump function on a real normed space, equal to `1` on
`closedBall 0 φ.rIn` and supported in `ball 0 φ.rOut`. Its dyadic differences

`ψⱼ ξ = φ (2^{-j} ξ) - φ (2^{1-j} ξ)`, `j ∈ ℤ`,

form a smooth **Littlewood–Paley partition of unity** of `E \ {0}`: each `ψⱼ` is supported in the
annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`, the partial sums telescope,
`∑_{a < j ≤ b} ψⱼ ξ = φ (2^{-b} ξ) - φ (2^{-a} ξ)`, and `∑ⱼ ψⱼ ξ = 1` for every `ξ ≠ 0`, with
only finitely many nonzero terms. In finite dimension, the `k`-th derivative of `ψⱼ` is
`O(2^{-jk})` uniformly in `j`.

For the inhomogeneous partition `ψ₀ = φ, ψ₁, ψ₂, …` summing to `1` on all of `E`, see
`TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous`; for the enlarged cutoffs
`Ψⱼ = ∑_{j + 1 - L ≤ k < j + L} ψₖ`, see
`TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged`.

## Main declarations

* `TauCeti.mul_eq_zero_of_dyadic_support`: if `f` vanishes where `2 ^ a * R ≤ ρ ξ`, `g` vanishes
  where `ρ ξ ≤ 2 ^ (b - 1) * r`, and `R ≤ 2 ^ n * r` with `0 ≤ r`, then `f` and `g` have disjoint
  supports once `a + n + 1 ≤ b`.
* `ContDiffBump.exists_rOut_lt_two_pow_mul_rIn`: `φ.rOut < 2^N φ.rIn` for some `N`.
* `ContDiffBump.littlewoodPaley`: the dyadic cutoff `ψⱼ`.
* `ContDiffBump.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply`: `ψⱼ` is the rescaling
  `ψ₀ (2^{-j} ·)`, and so the cutoff `(2π‖ξ‖)^s ψⱼ ξ` weighted by a Riesz symbol is `(2^j)^s` times
  the rescaling of `(2π‖ξ‖)^s ψ₀ ξ`
  (`ContDiffBump.rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero`). These weighted
  cutoffs multiply by adding the orders
  (`ContDiffBump.rpow_mul_littlewoodPaley_mul_rpow_mul_littlewoodPaley`).
* `ContDiffBump.littlewoodPaley_apply_zero`: `ψⱼ 0 = 0`.
* `ContDiffBump.sum_littlewoodPaley_Ioc`: the telescoping partial sums.
* `ContDiffBump.littlewoodPaley_eq_zero_of_notMem_Ioc`: if `2^a φ.rOut ≤ ‖ξ‖ ≤ 2^b φ.rIn`, only
  the cutoffs `ψⱼ` with `a < j ≤ b` can be nonzero at `ξ`, and
  `ContDiffBump.exists_finset_eventually_littlewoodPaley_eq_zero`: near every `ξ₀ ≠ 0` only
  finitely many cutoffs are nonzero, and
  `ContDiffBump.exists_finset_littlewoodPaley_eq_zero`: at every point only finitely many cutoffs
  are nonzero.
* `ContDiffBump.hasSum_littlewoodPaley`: `∑ⱼ ψⱼ ξ = 1` for `ξ ≠ 0`.
* `ContDiffBump.exists_apply_zpow_inv_smul_mul_littlewoodPaley_eq_zero`: the low-pass symbol
  `φ (2^{-j} ·)` misses the cutoffs `ψ'ₖ` with `k ≥ j + L`.
* `ContDiffBump.littlewoodPaley_mul_eq_zero_of_le_two_mul`: if `φ.rOut ≤ 2 φ'.rIn`, then
  `ψⱼ ψ'ₖ = 0` for `j + 2 ≤ k`; for `φ' = φ`, only neighbouring cutoffs meet
  (`ContDiffBump.littlewoodPaley_mul_eq_zero_of_two_le_abs`). More generally,
  `φ.rOut ≤ 2 ^ n φ'.rIn` gives width `n + 1`
  (`ContDiffBump.littlewoodPaley_mul_eq_zero_of_le_two_pow_mul`).
* `ContDiffBump.exists_littlewoodPaley_mul_eq_zero`: finite overlap of the cutoffs, also between
  the cutoffs of two bump functions, so that `ContDiffBump.exists_sum_sq_littlewoodPaley_le`:
  `∑ⱼ ψⱼ ξ ²` is bounded uniformly in `ξ` and in the set of indices, and
  `ContDiffBump.sum_littlewoodPaley_mul_littlewoodPaley`: the cutoffs near `ψⱼ` sum to `1` on its
  support.
* `ContDiffBump.sumSqLittlewoodPaley`: the sum `Ψ = ∑ⱼ ψⱼ²` of the squares of the cutoffs
  (`ContDiffBump.hasSum_sq_littlewoodPaley`), positive
  (`ContDiffBump.sumSqLittlewoodPaley_pos`) and smooth
  (`ContDiffBump.contDiffAt_sumSqLittlewoodPaley`) away from the origin, and invariant under the
  dilations by powers of `2` (`ContDiffBump.sumSqLittlewoodPaley_two_zpow_inv_smul`), which shift
  the cutoffs (`ContDiffBump.littlewoodPaley_two_zpow_inv_smul`,
  `ContDiffBump.littlewoodPaley_two_zpow_smul`).
* `ContDiffBump.exists_littlewoodPaley_pos`: on a nontrivial space each cutoff `ψⱼ` takes a
  positive value.
* `ContDiffBump.hasTemperateGrowth_littlewoodPaley`: each cutoff is a Fourier multiplier.
* `ContDiffBump.exists_norm_iteratedFDeriv_littlewoodPaley_le`: `‖D^k ψⱼ‖ ≤ B 2^{-jk}`.
* `ContDiffBump.integral_comp_littlewoodPaley` and `ContDiffBump.integral_littlewoodPaley`: against
  an additive Haar measure, `∫ g ∘ ψₖ = 2^{kn} ∫ g ∘ ψ₀`, and
  `ContDiffBump.integral_littlewoodPaley_zero_pos`, `ContDiffBump.integral_littlewoodPaley_pos`:
  `0 < ∫ ψₖ` for every `k` on a nonzero space, because `∫ ψ₀ = (1 - 2^{-n}) ∫ φ`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.2 (proof of Theorem 6.2.7).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV,
  Section 3.
-/

public section

open Metric Set TauCeti
open scoped ContDiff Topology

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaling by `2^{-j}` shrinks a vector at least as much as rescaling by `2^{1-j}`. -/
private lemma norm_two_zpow_inv_smul_le_sub_one (j : ℤ) (ξ : E) :
    ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ≤ ‖((2 : ℝ) ^ (j - 1))⁻¹ • ξ‖ := by
  rw [norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _),
    norm_inv_smul_of_nonneg (zpow_nonneg zero_le_two _)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (zpow_pos two_pos _)
    (zpow_le_zpow_right₀ one_le_two (by omega))

section HasContDiffBump

variable [HasContDiffBump E] (φ : ContDiffBump (0 : E))

/-- The **Littlewood–Paley cutoff** at scale `2^j` built from the bump function `φ`:
`ψⱼ ξ = φ (2^{-j} ξ) - φ (2^{1-j} ξ)`. It is supported in the annulus
`2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`, and these cutoffs sum to `1` on `E \ {0}`. -/
noncomputable def littlewoodPaley (j : ℤ) (ξ : E) : ℝ :=
  φ (((2 : ℝ) ^ j)⁻¹ • ξ) - φ (((2 : ℝ) ^ (j - 1))⁻¹ • ξ)

/-- Unfolding `ContDiffBump.littlewoodPaley`. -/
@[simp]
theorem littlewoodPaley_apply (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j ξ = φ (((2 : ℝ) ^ j)⁻¹ • ξ) - φ (((2 : ℝ) ^ (j - 1))⁻¹ • ξ) :=
  (rfl)

/-- Each Littlewood–Paley cutoff is smooth. -/
theorem contDiff_littlewoodPaley {n : ℕ∞} (j : ℤ) : ContDiff ℝ n (φ.littlewoodPaley j) :=
  (φ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ j)⁻¹)).sub
    (φ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ (j - 1))⁻¹))

/-- The cutoff `ψⱼ` vanishes on the closed ball of radius `2^{j-1} φ.rIn`, where both terms
are `1`. -/
theorem littlewoodPaley_eq_zero_of_norm_le {j : ℤ} {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ (j - 1) * φ.rIn) : φ.littlewoodPaley j ξ = 0 := by
  have h1 : ‖((2 : ℝ) ^ (j - 1))⁻¹ • ξ‖ ≤ φ.rIn := (norm_inv_smul_le_iff (zpow_pos two_pos _)).2 hξ
  have h2 := (norm_two_zpow_inv_smul_le_sub_one j ξ).trans h1
  rw [littlewoodPaley_apply, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1),
    φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2), sub_self]

/-- The cutoff `ψⱼ` vanishes outside the open ball of radius `2^j φ.rOut`, where both terms
are `0`. -/
theorem littlewoodPaley_eq_zero_of_le_norm {j : ℤ} {ξ : E}
    (hξ : 2 ^ j * φ.rOut ≤ ‖ξ‖) : φ.littlewoodPaley j ξ = 0 := by
  have h1 : φ.rOut ≤ ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := (le_norm_inv_smul_iff (zpow_pos two_pos _)).2 hξ
  have h2 := h1.trans (norm_two_zpow_inv_smul_le_sub_one j ξ)
  rw [littlewoodPaley_apply, φ.zero_of_le_dist (by rwa [dist_zero_right]),
    φ.zero_of_le_dist (by rwa [dist_zero_right]), sub_self]

/-- The cutoff `ψⱼ` is supported in the closed annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`. -/
theorem tsupport_littlewoodPaley_subset (j : ℤ) :
    tsupport (φ.littlewoodPaley j) ⊆
      {ξ | 2 ^ (j - 1) * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ j * φ.rOut} := by
  refine closure_minimal (fun ξ hξ ↦ ⟨?_, ?_⟩) ?_
  · by_contra h
    exact hξ (φ.littlewoodPaley_eq_zero_of_norm_le (not_le.1 h).le)
  · by_contra h
    exact hξ (φ.littlewoodPaley_eq_zero_of_le_norm (not_le.1 h).le)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

/-- The partial sums of the Littlewood–Paley cutoffs telescope:
`∑_{a < j ≤ b} ψⱼ ξ = φ (2^{-b} ξ) - φ (2^{-a} ξ)`. -/
theorem sum_littlewoodPaley_Ioc {a b : ℤ} (hab : a ≤ b) (ξ : E) :
    ∑ j ∈ Finset.Ioc a b, φ.littlewoodPaley j ξ =
      φ (((2 : ℝ) ^ b)⁻¹ • ξ) - φ (((2 : ℝ) ^ a)⁻¹ • ξ) := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [← Order.succ_eq_add_one, ← Finset.insert_Ioc_right_eq_Ioc_succ hab,
      Finset.sum_insert (by simp), ih, Order.succ_eq_add_one, littlewoodPaley_apply,
      add_sub_cancel_right]
    ring

/-- **Only finitely many cutoffs meet a dyadic annulus.** If `2^a φ.rOut ≤ ‖ξ‖ ≤ 2^b φ.rIn`, then
`ψⱼ ξ = 0` for every `j ∉ (a, b]`. -/
theorem littlewoodPaley_eq_zero_of_notMem_Ioc {a b j : ℤ} {ξ : E} (ha : 2 ^ a * φ.rOut ≤ ‖ξ‖)
    (hb : ‖ξ‖ ≤ 2 ^ b * φ.rIn) (hj : j ∉ Finset.Ioc a b) : φ.littlewoodPaley j ξ = 0 := by
  rcases le_or_gt j a with hja | hja
  · refine φ.littlewoodPaley_eq_zero_of_le_norm (le_trans ?_ ha)
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hja) φ.rOut_pos.le
  · have hjb : b < j := by
      by_contra h
      exact hj (Finset.mem_Ioc.2 ⟨hja, not_lt.1 h⟩)
    refine φ.littlewoodPaley_eq_zero_of_norm_le (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le

/-- **Local finiteness of the cutoffs away from the origin.** Near every `ξ₀ ≠ 0`, the cutoffs `ψⱼ`
with `j` outside a fixed finite set vanish identically. -/
theorem exists_finset_eventually_littlewoodPaley_eq_zero {ξ₀ : E} (hξ₀ : ξ₀ ≠ 0) :
    ∃ s : Finset ℤ, ∀ᶠ ξ in 𝓝 ξ₀, ∀ j ∉ s, φ.littlewoodPaley j ξ = 0 := by
  have hξ0 : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rIn_pos) one_lt_two
  have hb' : ‖ξ₀‖ < 2 ^ (b + 2) * φ.rIn := ((div_le_iff₀ φ.rIn_pos).1 hb).trans_lt
    (mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ one_lt_two (by omega)) φ.rIn_pos)
  refine ⟨Finset.Ioc a (b + 2), ?_⟩
  filter_upwards [(continuous_norm.tendsto ξ₀).eventually_mem
    (Ioo_mem_nhds ((lt_div_iff₀ φ.rOut_pos).1 ha) hb')] with ξ hξ j hj
  exact φ.littlewoodPaley_eq_zero_of_notMem_Ioc hξ.1.le hξ.2.le hj

/-- For `ξ ≠ 0`, only the cutoffs `ψⱼ` with `a < j ≤ b` can be nonzero at `ξ`, for suitable
`a ≤ b`, and on that range they sum to `1`. -/
private lemma exists_Ioc_littlewoodPaley {ξ : E} (hξ : ξ ≠ 0) :
    ∃ a b : ℤ, a ≤ b ∧ (∀ j ∉ Finset.Ioc a b, φ.littlewoodPaley j ξ = 0) ∧
      φ (((2 : ℝ) ^ b)⁻¹ • ξ) = 1 ∧ φ (((2 : ℝ) ^ a)⁻¹ • ξ) = 0 := by
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ := exists_mem_Ioc_zpow (div_pos hξ0 φ.rIn_pos) one_lt_two
  have ha' : 2 ^ a * φ.rOut ≤ ‖ξ‖ := (lt_div_iff₀ φ.rOut_pos).1 ha |>.le
  have hb' : ‖ξ‖ ≤ 2 ^ (b + 1) * φ.rIn := (div_le_iff₀ φ.rIn_pos).1 hb
  have hab : a ≤ b + 1 := by
    have h : (2 : ℝ) ^ a * φ.rOut < 2 ^ (b + 1) * φ.rOut := ha'.trans_lt (hb'.trans_lt
      (mul_lt_mul_of_pos_left φ.rIn_lt_rOut (zpow_pos two_pos _)))
    exact ((zpow_lt_zpow_iff_right₀ one_lt_two).1 (lt_of_mul_lt_mul_right h φ.rOut_pos.le)).le
  refine ⟨a, b + 1, hab, fun j hj ↦ φ.littlewoodPaley_eq_zero_of_notMem_Ioc ha' hb' hj, ?_, ?_⟩
  · exact φ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 ((norm_inv_smul_le_iff (zpow_pos two_pos _)).2 hb'))
  · exact φ.zero_of_le_dist (by
      rw [dist_zero_right]; exact (le_norm_inv_smul_iff (zpow_pos two_pos _)).2 ha')

/-- **The Littlewood–Paley partition of unity.** For `ξ ≠ 0`, `∑ⱼ ψⱼ ξ = 1`, the sum having
only finitely many nonzero terms. -/
theorem hasSum_littlewoodPaley {ξ : E} (hξ : ξ ≠ 0) :
    HasSum (fun j ↦ φ.littlewoodPaley j ξ) 1 := by
  obtain ⟨a, b, hab, hzero, hb, ha⟩ := φ.exists_Ioc_littlewoodPaley hξ
  have : HasSum (fun j ↦ φ.littlewoodPaley j ξ) _ := hasSum_sum_of_ne_finset_zero hzero
  rwa [φ.sum_littlewoodPaley_Ioc hab, hb, ha, sub_zero] at this

/-! ### The sum of the squares of the cutoffs -/

end HasContDiffBump

section FiniteDimensional

variable [FiniteDimensional ℝ E] (φ : ContDiffBump (0 : E))

/-- Each Littlewood–Paley cutoff `ψⱼ` is compactly supported. -/
theorem hasCompactSupport_littlewoodPaley (j : ℤ) : HasCompactSupport (φ.littlewoodPaley j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 ^ j * φ.rOut)) fun ξ hξ ↦
    φ.littlewoodPaley_eq_zero_of_le_norm
      (not_le.1 (by simpa [mem_closedBall_zero_iff] using hξ)).le

/-- **Derivative bounds for the Littlewood–Paley cutoffs.** The `k`-th derivative of `ψⱼ` is
bounded by `B / 2^{jk}`, with `B` independent of `j`. -/
theorem exists_norm_iteratedFDeriv_littlewoodPaley_le (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ (j : ℤ) (ξ : E),
      ‖iteratedFDeriv ℝ k (φ.littlewoodPaley j) ξ‖ ≤ B / (2 ^ j) ^ k := by
  obtain ⟨M, hM⟩ := (φ.contDiff.continuous_iteratedFDeriv (m := k) (mod_cast le_top)
    |>.norm).bounded_above_of_compact_support
    (φ.hasCompactSupport.iteratedFDeriv k).norm
  simp only [norm_norm] at hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- Each term `φ (c • ξ)` has `k`-th derivative of norm at most `|c|^k M`.
  have hterm : ∀ (c : ℝ) (ξ : E),
      ‖iteratedFDeriv ℝ k (fun y ↦ φ (c • y)) ξ‖ ≤ |c| ^ k * M := fun c ξ ↦ by
    rw [iteratedFDeriv_comp_const_smul c φ.contDiff, norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  refine ⟨(1 + 2 ^ k) * M, by positivity, fun j ξ ↦ ?_⟩
  have hsub : ‖iteratedFDeriv ℝ k (φ.littlewoodPaley j) ξ‖ ≤
      ‖iteratedFDeriv ℝ k (fun y ↦ φ (((2 : ℝ) ^ j)⁻¹ • y)) ξ‖ +
        ‖iteratedFDeriv ℝ k (fun y ↦ φ (((2 : ℝ) ^ (j - 1))⁻¹ • y)) ξ‖ := by
    unfold littlewoodPaley
    rw [fun_iteratedFDeriv_sub_apply (f := fun y ↦ φ (((2 : ℝ) ^ j)⁻¹ • y))
        (g := fun y ↦ φ (((2 : ℝ) ^ (j - 1))⁻¹ • y))
        ((φ.contDiff.comp (contDiff_const_smul _)).contDiffAt)
        ((φ.contDiff.comp (contDiff_const_smul _)).contDiffAt)]
    exact norm_sub_le _ _
  refine hsub.trans ((add_le_add (hterm _ ξ) (hterm _ ξ)).trans_eq ?_)
  rw [zpow_sub_one₀ two_ne_zero]
  simp only [abs_inv, abs_mul, abs_zpow, abs_two, inv_pow, mul_pow]
  field_simp

end FiniteDimensional

end ContDiffBump
