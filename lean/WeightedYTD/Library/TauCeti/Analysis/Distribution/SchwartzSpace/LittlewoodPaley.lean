/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Littlewood–Paley pieces of a Mihlin symbol

Let `φ : E → ℝ` be a smooth bump function on a finite-dimensional real normed space, and let
`ψⱼ ξ = φ (2^{-j} ξ) - φ (2^{1-j} ξ)` be the dyadic Littlewood–Paley cutoffs built from it
(`ContDiffBump.littlewoodPaley`), which form a smooth partition of unity of `E \ {0}` with each
`ψⱼ` supported in the annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`.

Cutting a symbol `m` that is smooth away from the origin by this partition gives the Schwartz
functions `ψⱼ • m`, which sum to `m` pointwise on `E \ {0}`. If `m` satisfies Mihlin's condition
of order `N` with constant `A`,

`‖D^k m ξ‖ ≤ A ‖ξ‖^{-k}` for `k ≤ N` and `ξ ≠ 0`,

then each piece is supported in `closedBall 0 (2^j φ.rOut)` and its derivatives satisfy the
scale-invariant bounds `‖D^k (ψⱼ • m) ξ‖ ≤ C A 2^{-jk}` for `k ≤ N`, with `C` depending only on
`φ` and `N`, uniformly over the normed real codomain of `m`. These bounds only need `m` to be of
class `C^N` away from the origin, in which case the pieces are `C^N` functions with compact
support rather than Schwartz functions. On the annulus carrying `ψⱼ`, the
Leibniz rule pairs the factor `2^{-ji}` from `i` derivatives of `ψⱼ` with the factor
`‖ξ‖^{-(k-i)} ≈ 2^{-j(k-i)}` from the remaining derivatives of `m`.

This is the decomposition at the start of the proof of the Mihlin–Hörmander multiplier theorem:
each piece is band-limited at scale `2^j` with derivative bounds independent of `j`, which is the
input to the kernel estimates that establish Hörmander's condition for the kernel of the
multiplier.

The inhomogeneous partition `ψ₀ = φ`, `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` (`j ≥ 1`) of all of `E`
(`ContDiffBump.inhomogeneousLittlewoodPaley`) instead reconstructs every Schwartz function: the
partial sums of the Fourier multipliers `𝓕⁻ (ψⱼ • 𝓕 f)` are the low-pass truncations
`𝓕⁻ (φ (2^{-N} ·) • 𝓕 f)`, and these converge to `f` in the Schwartz topology.

## Main declarations

* `ContDiffBump.littlewoodPaleyPiece`: the Schwartz function `ψⱼ • m`.
* `ContDiffBump.hasSum_littlewoodPaleyPiece`: the pieces sum to `m` away from the origin.
* `ContDiffBump.littlewoodPaleySchwartz`: the homogeneous cutoff `ψⱼ`, as a complex Schwartz
  function.
* `ContDiffBump.inhomogeneousLittlewoodPaleySchwartz`: the piece `ψⱼ` of the inhomogeneous
  partition, as a complex Schwartz function.
* `ContDiffBump.contDiff_littlewoodPaley_smul`: the piece `ψⱼ • m` of a symbol of class `Cⁿ` away
  from the origin is of class `Cⁿ` on the whole space.
* `ContDiffBump.exists_norm_iteratedFDeriv_littlewoodPaley_smul_le`: the scale-invariant
  derivative bounds for the pieces of a symbol of class `C^N` satisfying Mihlin's condition of
  order `N`.
* `SchwartzMap.exists_eqOn_annulus_of_contDiffOn`: a symbol smooth away from the origin agrees
  with a Schwartz function on every annulus `1 ≤ ‖ξ‖ ≤ θ`.
* `SchwartzMap.fourierMultiplierCLM_inhomogeneousLittlewoodPaley_apply_eq_integral`: each
  inhomogeneous Littlewood–Paley piece is convolution with the Schwartz kernel `𝓕⁻ ψⱼ`.
* `SchwartzMap.sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_range`: the partial sums of
  the inhomogeneous Littlewood–Paley multipliers are the low-pass truncations.
* `SchwartzMap.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley`: Littlewood–Paley
  reconstruction of a Schwartz function from the inhomogeneous partition.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.2 (proof of Theorem 6.2.7).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV,
  Section 3.
-/

public section

open Metric Set
open scoped ContDiff SchwartzMap

namespace ContDiffBump

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section FiniteDimensional

variable [FiniteDimensional ℝ E] (φ : ContDiffBump (0 : E)) {m : E → F}

/-- The product `ψⱼ • m` of a Littlewood–Paley cutoff with a function of class `Cⁿ` away from the
origin is of class `Cⁿ` on the whole space: near the origin it vanishes identically. -/
theorem contDiff_littlewoodPaley_smul {n : ℕ∞} (hm : ContDiffOn ℝ n m {0}ᶜ) (j : ℤ) :
    ContDiff ℝ n (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) := by
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    have hr : (0 : ℝ) < 2 ^ (j - 1) * φ.rIn := mul_pos (zpow_pos two_pos _) φ.rIn_pos
    filter_upwards [ball_mem_nhds (0 : E) hr] with y hy
    rw [φ.littlewoodPaley_eq_zero_of_norm_le (mem_ball_zero_iff.1 hy).le, zero_smul]
  · exact (φ.contDiff_littlewoodPaley j).contDiffAt.smul
      (hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))

/-- On the support of `ψⱼ`, where `‖ξ‖ ≥ 2^{j-1} φ.rIn`, a Mihlin bound `A / ‖ξ‖^l` for the
`l`-th derivative of `m` becomes `A (2 / φ.rIn)^l / 2^{jl}`. -/
private lemma norm_iteratedFDeriv_le_of_mem_tsupport_littlewoodPaley {A : ℝ} (hA : 0 ≤ A)
    {l : ℕ} (hmA : ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ l m ξ‖ ≤ A / ‖ξ‖ ^ l) {j : ℤ} {ξ : E}
    (hξ : ξ ∈ tsupport (φ.littlewoodPaley j)) :
    ‖iteratedFDeriv ℝ l m ξ‖ ≤ A * (2 / φ.rIn) ^ l / (2 ^ j) ^ l := by
  have hann := φ.tsupport_littlewoodPaley_subset j hξ
  have hρ : 0 < 2 ^ (j - 1) * φ.rIn := mul_pos (zpow_pos two_pos _) φ.rIn_pos
  refine (hmA ξ (norm_pos_iff.1 (hρ.trans_le hann.1))).trans ?_
  have heq : A * (2 / φ.rIn) ^ l / (2 ^ j) ^ l = A / (2 ^ (j - 1) * φ.rIn) ^ l := by
    rw [zpow_sub_one₀ two_ne_zero]
    simp only [div_pow, mul_pow, inv_pow]
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_left hA (pow_pos hρ _) (pow_le_pow_left₀ hρ.le hann.1 _)

/-- The derivative bound for a single order `k`, with an explicit constant built from bounds `B i`
on the derivatives of the cutoffs. -/
private lemma norm_iteratedFDeriv_littlewoodPaley_smul_le {k : ℕ}
    (hm : ContDiffOn ℝ k m {0}ᶜ)
    {B : ℕ → ℝ} (hB0 : ∀ i, 0 ≤ B i) (hB : ∀ i (j : ℤ) (ξ : E),
      ‖iteratedFDeriv ℝ i (φ.littlewoodPaley j) ξ‖ ≤ B i / (2 ^ j) ^ i)
    {A : ℝ} (hA : 0 ≤ A) (hmA : ∀ l ≤ k, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ l m ξ‖ ≤ A / ‖ξ‖ ^ l)
    (j : ℤ) (ξ : E) :
    ‖iteratedFDeriv ℝ k (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) ξ‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (2 / φ.rIn) ^ (k - i)) * A /
        (2 ^ j) ^ k := by
  have hC : 0 ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (2 / φ.rIn) ^ (k - i)) *
      A / (2 ^ j) ^ k := by
    have := φ.rIn_pos
    refine div_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) hA) (by positivity)
    have := hB0 i
    positivity
  by_cases hξ : ξ ∈ tsupport (φ.littlewoodPaley j)
  swap
  · -- Off the support of the cutoff the piece vanishes near `ξ`.
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hξ ((tsupport_iteratedFDeriv_subset k).trans
      (tsupport_smul_subset_left _ _) h)), norm_zero]
    exact hC
  have hξ0 : 0 < ‖ξ‖ :=
    (mul_pos (zpow_pos two_pos _) φ.rIn_pos).trans_le (φ.tsupport_littlewoodPaley_subset j hξ).1
  have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hξU : ξ ∈ ({0}ᶜ : Set E) := norm_pos_iff.1 hξ0
  -- The Leibniz rule on the open set `E \ {0}`, where `m` is of class `Cᵏ`.
  have hleib := norm_iteratedFDerivWithin_smul_le
    (φ.contDiff_littlewoodPaley j (n := k)).contDiffOn hm hU.uniqueDiffOn hξU le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hU hξU] at hleib
  refine hleib.trans ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hmξ := φ.norm_iteratedFDeriv_le_of_mem_tsupport_littlewoodPaley hA
    (hmA (k - i) (Nat.sub_le _ _)) hξ
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ.littlewoodPaley j) ξ‖ *
        ‖iteratedFDeriv ℝ (k - i) m ξ‖
      ≤ (k.choose i : ℝ) * (B i / (2 ^ j) ^ i) *
          (A * (2 / φ.rIn) ^ (k - i) / (2 ^ j) ^ (k - i)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hB i j ξ) (Nat.cast_nonneg _)) hmξ
          (norm_nonneg _) ?_
        have := hB0 i
        positivity
    _ = (k.choose i : ℝ) * B i * (2 / φ.rIn) ^ (k - i) * A / (2 ^ j) ^ k := by
        rw [← Nat.add_sub_cancel' hik, pow_add]
        simp only [Nat.add_sub_cancel_left]
        field_simp

/-- **Littlewood–Paley pieces of a Mihlin symbol.** Let `m` be of class `C^N` on `E \ {0}` and
satisfy Mihlin's condition of order `N` with constant `A ≥ 0`: `‖D^k m ξ‖ ≤ A / ‖ξ‖^k` for `k ≤ N`
and `ξ ≠ 0`. Then every Littlewood–Paley piece `ψⱼ • m`, which is supported in
`closedBall 0 (2^j φ.rOut)`, satisfies `‖D^k (ψⱼ • m) ξ‖ ≤ C A / 2^{jk}` for `k ≤ N`, where `C`
depends only on `φ` and `N`, uniformly over the normed real codomain of `m`. For a symbol smooth
away from the origin, the piece is the Schwartz function `φ.littlewoodPaleyPiece hm j`
(`ContDiffBump.coe_littlewoodPaleyPiece`). -/
theorem exists_norm_iteratedFDeriv_littlewoodPaley_smul_le (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {m : E → F}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ}, 0 ≤ A →
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
        ∀ (j : ℤ), ∀ k ≤ N, ∀ ξ,
          ‖iteratedFDeriv ℝ k (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) ξ‖ ≤ C * A / (2 ^ j) ^ k := by
  choose B hB0 hB using φ.exists_norm_iteratedFDeriv_littlewoodPaley_le
  set c : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (2 / φ.rIn) ^ (k - i)
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ by
    have := φ.rIn_pos
    exact Finset.sum_nonneg fun i _ ↦ by have := hB0 i; positivity
  refine ⟨∑ k ∈ Finset.range (N + 1), c k, Finset.sum_nonneg fun k _ ↦ hc0 k,
    fun {F} _ _ {m} hm {A} hA hmA j k hk ξ ↦ ?_⟩
  refine (φ.norm_iteratedFDeriv_littlewoodPaley_smul_le (hm.of_le (mod_cast hk)) hB0 hB hA
    (fun l hl ↦ hmA l (hl.trans hk)) j ξ).trans ?_
  gcongr
  exact Finset.single_le_sum (fun k _ ↦ hc0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

end FiniteDimensional

end ContDiffBump

