/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.Multiplication of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Classical
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Zero
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Bounded smooth multiplication in zero-boundary Sobolev spaces

Multiplication by a smooth scalar function whose derivatives through order `k` are bounded
by `M` preserves `W^{k,p}_0(Ω)`, with operator norm at most `2^(k+1) M`. This holds for
`1 ≤ p ≤ ∞` on any open domain, without boundary regularity. The estimate includes every
recorded weak derivative in the iterated graph norm.

The underlying estimate, `TauCeti.Wkp.norm_ofTestFunctionₗ_le_of_eqOn_mul`, needs only that the
multiplied function be a `Cᵏ` representative `f` of some `u ∈ W^{k,p}(Ω)`: a test function equal
to `ψ f` on `Ω` has norm at most `2^(k+1) M ‖u‖`. It controls the error when a smooth
approximation is multiplied by a fixed cutoff. Extending the resulting map on test functions to
their closure gives the zero-boundary operator. This file does not assert multiplication on all
of `W^{k,p}(Ω)`.

## References

L. C. Evans, *Partial Differential Equations*, §5.2.3 and §5.3.2.

Adapted from Tau Ceti contribution
[#12418](https://github.com/TauCetiProject/TauCeti/pull/12418),
*Bound smooth multiplication in higher-order zero-boundary Sobolev spaces*.
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

private theorem derivative_mul_le (k i : ℕ) (hi : i ≤ k)
    {psi : E → ℝ} (hpsi : ContDiff ℝ (⊤ : ℕ∞) psi) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ j ≤ k, ∀ x ∈ Omega, ‖iteratedFDeriv ℝ j psi x‖ ≤ M)
    (u : Wkp mu Omega p k) {f : E → ℝ} (hf : ContDiffOn ℝ k f Omega)
    (hu : (Wkp.value k u : E → ℝ) =ᵐ[mu.restrict Omega] f)
    (Phi : 𝓓(Omega, ℝ)) (hPhi : EqOn Phi (fun x => psi x * f x) Omega) :
    lpNorm (iteratedFDeriv ℝ i Phi) p (mu.restrict Omega) ≤ 2 ^ i * M * ‖u‖ := by
  have hmem := Wkp.memLp_iteratedFDeriv_of_contDiffOn k u hf hu
  let a (j : ℕ) : ℝ := (i.choose j : ℝ) * M
  let b (j : ℕ) : E → ℝ := fun x => a j * ‖iteratedFDeriv ℝ (i - j) f x‖
  have hbmem (j : ℕ) : MemLp (b j) p (mu.restrict Omega) :=
    (hmem (i - j) ((Nat.sub_le _ _).trans hi)).norm.const_mul (a j)
  -- Integrate Mathlib's pointwise binomial estimate using the finite-sum triangle inequality.
  -- On the open set `Ω`, the derivatives of `Phi` are those of `psi * f`.
  have hprod : eLpNorm (iteratedFDeriv ℝ i Phi) p (mu.restrict Omega) ≤
      eLpNorm (∑ j ∈ Finset.range (i + 1), b j) p (mu.restrict Omega) := by
    apply eLpNorm_mono_ae
      ((Phi.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    have hU : (Omega : Set E) ∈ nhds x := Omega.isOpen.mem_nhds hx
    rw [((hPhi.eventuallyEq_of_mem hU).iteratedFDeriv ℝ i).eq_of_nhds,
      ← iteratedFDerivWithin_of_isOpen i Omega.isOpen hx]
    refine (norm_iteratedFDerivWithin_mul_le ((hpsi.of_le (by simp)).contDiffOn) hf
      Omega.isOpen.uniqueDiffOn hx (n := i) (by exact_mod_cast hi)).trans ?_
    simp only [Finset.sum_apply, Real.norm_eq_abs]
    refine (Finset.sum_le_sum fun j hj => ?_).trans (le_abs_self _)
    rw [iteratedFDerivWithin_of_isOpen j Omega.isOpen hx,
      iteratedFDerivWithin_of_isOpen (i - j) Omega.isOpen hx]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (hbound j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) x hx)
        (Nat.cast_nonneg _)) (norm_nonneg _)
  have hsum := memLp_finsetSum' (Finset.range (i + 1)) (fun j _ => hbmem j)
  have hreal := ENNReal.toReal_mono hsum.eLpNorm_ne_top hprod
  calc
    lpNorm (iteratedFDeriv ℝ i Phi) p (mu.restrict Omega)
        ≤ lpNorm (∑ j ∈ Finset.range (i + 1), b j) p (mu.restrict Omega) := by
      simpa only [toReal_eLpNorm] using hreal
    _ ≤ ∑ j ∈ Finset.range (i + 1), lpNorm (b j) p (mu.restrict Omega) :=
      lpNorm_sum_le (fun j _ => hbmem j) Fact.out
    _ = ∑ j ∈ Finset.range (i + 1),
        a j * lpNorm (iteratedFDeriv ℝ (i - j) f) p (mu.restrict Omega) := by
      apply Finset.sum_congr rfl
      intro j _
      have hbj : b j = a j • (fun x => ‖iteratedFDeriv ℝ (i - j) f x‖) := by
        funext x
        simp [b, smul_eq_mul]
      rw [hbj, lpNorm_const_smul,
        lpNorm_norm (hmem (i - j) ((Nat.sub_le _ _).trans hi)).aestronglyMeasurable,
        Real.nnNorm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hM)]
      rfl
    _ ≤ ∑ j ∈ Finset.range (i + 1), a j * ‖u‖ := by
      gcongr with j _
      exact Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k u hf hu (i - j)
        ((Nat.sub_le _ _).trans hi)
    _ = 2 ^ i * M * ‖u‖ := by
      simp only [a, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring

private theorem norm_ofTestFunction_one_le_of_eqOn_mul {psi : E → ℝ}
    (hpsi : ContDiff ℝ (⊤ : ℕ∞) psi) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i ≤ 1, ∀ x ∈ Omega, ‖iteratedFDeriv ℝ i psi x‖ ≤ M)
    (u : Wkp mu Omega p 1) {f : E → ℝ}
    (hu : (Wkp.value 1 u : E → ℝ) =ᵐ[mu.restrict Omega] f)
    (Phi : 𝓓(Omega, ℝ)) (hPhi : EqOn Phi (fun x => psi x * f x) Omega) :
    ‖Wkp.ofTestFunctionₗ (mu := mu) (p := p) 1 Phi‖ ≤ 2 ^ (1 + 1) * M * ‖u‖ := by
  have hval : ∀ x ∈ Omega, |psi x| ≤ M := fun x hx => by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbound 0 (by omega) x hx
  have hgrad : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M := fun x hx => by
    simpa only [norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one] using
      hbound 1 le_rfl x hx
  -- The recursively indexed order-one space and its norm are those of `W1p`.
  let v : W1p mu Omega p := u
  have hv : (W1p.value v : E → ℝ) =ᵐ[mu.restrict Omega] f := by
    simpa only [Wkp.value_one] using hu
  -- At order one the test function `Phi` is the Leibniz product `psi u` of `W1p`.
  have he : W1p.ofTestFunctionₗ mu Omega p Phi = W1p.contDiffSMul psi hpsi hM hval hgrad v := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [W1p.value_ofTestFunctionₗ]
    filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hval hgrad v,
      testFunctionLp_apply_ae (mu := mu) p Phi, hv,
      ae_restrict_mem Omega.isOpen.measurableSet] with x hx hPx hvx hxO
    rw [hPx, hx, hvx, hPhi hxO, smul_eq_mul]
  have h := W1p.norm_contDiffSMul_le hpsi hM hval hgrad v
  rw [← he] at h
  have h' : ‖W1p.ofTestFunctionₗ mu Omega p Phi‖ ≤ 2 ^ (1 + 1) * M * ‖v‖ :=
    h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 2 ^ (1 + 1)) hM)
      (norm_nonneg _))
  simp only [Wkp.ofTestFunctionₗ_one]
  convert h' using 1 <;> rfl

/-- Let `u ∈ W^{k,p}(Ω)` have a representative `f` which is `Cᵏ` on `Ω`. If a test function
`Phi` agrees on `Ω` with the product of `f` and a smooth scalar function whose derivatives through
order `k` are bounded by `M`, then the full `W^{k,p}` norm of `Phi` is at most `2^(k+1) M ‖u‖`. -/
theorem Wkp.norm_ofTestFunctionₗ_le_of_eqOn_mul (k : ℕ) {psi : E → ℝ}
    (hpsi : ContDiff ℝ (⊤ : ℕ∞) psi) {M : ℝ}
    (hbound : ∀ i ≤ k, ∀ x ∈ Omega, ‖iteratedFDeriv ℝ i psi x‖ ≤ M)
    (u : Wkp mu Omega p k) {f : E → ℝ} (hf : ContDiffOn ℝ k f Omega)
    (hu : (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f)
    (Phi : 𝓓(Omega, ℝ)) (hPhi : EqOn Phi (fun x => psi x * f x) Omega) :
    ‖ofTestFunctionₗ (mu := mu) (p := p) k Phi‖ ≤ 2 ^ (k + 1) * M * ‖u‖ := by
  -- On an empty domain every Sobolev space is trivial, so both sides vanish.
  rcases (Omega : Set E).eq_empty_or_nonempty with hO | ⟨x₀, hx₀⟩
  · have := Wkp.subsingleton_of_eq_empty (mu := mu) (p := p) k hO
    rw [Subsingleton.elim u 0, Subsingleton.elim (ofTestFunctionₗ (mu := mu) (p := p) k Phi) 0]
    simp
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (Nat.zero_le k) x₀ hx₀)
  have hPhi_ae (j : ℕ) : (value j (ofTestFunctionₗ (mu := mu) (p := p) j Phi) : E → ℝ)
      =ᵐ[mu.restrict Omega] Phi := by
    rw [value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae p Phi
  -- Orders zero and one use their existing norms; later orders split into the preceding
  -- graph stage and the highest derivative, each controlled by the norm of `u`.
  induction k using Nat.twoStepInduction with
  | zero =>
      have h := derivative_mul_le (mu := mu) (p := p) 0 0 le_rfl hpsi hM hbound u hf hu Phi hPhi
      have he : ‖ofTestFunctionₗ (mu := mu) (p := p) 0 Phi‖ =
          lpNorm (iteratedFDeriv ℝ 0 (Phi : E → ℝ)) p (mu.restrict Omega) := by
        rw [← value_zero (ofTestFunctionₗ (mu := mu) (p := p) 0 Phi)]
        exact norm_value_eq_lpNorm_iteratedFDeriv_zero 0 _ (hPhi_ae 0)
      rw [he]
      simp only [pow_zero, one_mul] at h
      simp only [zero_add, pow_one]
      nlinarith [norm_nonneg u]
  | one => exact norm_ofTestFunction_one_le_of_eqOn_mul hpsi hM hbound u hu Phi hPhi
  | more k _ ih =>
      have hlow := ih (fun i hi => hbound i (by omega)) (lowerOrder (k + 1) u)
        (hf.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))
        (by simpa only [value_succ] using hu)
      have hhigh : ‖iteratedGradient (k + 1)
          (ofTestFunctionₗ (mu := mu) (p := p) (k + 2) Phi)‖ ≤ 2 ^ (k + 2) * M * ‖u‖ := by
        rw [norm_iteratedGradient_eq_lpNorm_of_contDiffOn (k + 1) _
          (Phi.contDiff.of_le (by simp)).contDiffOn (hPhi_ae (k + 2))]
        exact derivative_mul_le (k + 2) (k + 2) le_rfl hpsi hM hbound u hf hu Phi hPhi
      have hnorm := norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k
        (ofTestFunctionₗ (mu := mu) (p := p) (k + 2) Phi)
      rw [lowerOrder_ofTestFunctionₗ] at hnorm
      have hlow' := hlow.trans (mul_le_mul_of_nonneg_left (norm_lowerOrder_le (k + 1) u)
        (by positivity))
      rw [pow_succ (2 : ℝ) (k + 2)]
      nlinarith [norm_nonneg (ofTestFunctionₗ (mu := mu) (p := p) (k + 2) Phi),
        norm_nonneg (ofTestFunctionₗ (mu := mu) (p := p) (k + 1) Phi),
        norm_nonneg (iteratedGradient (k + 1)
          (ofTestFunctionₗ (mu := mu) (p := p) (k + 2) Phi)),
        mul_nonneg (by positivity : 0 ≤ 2 ^ (k + 2) * M) (norm_nonneg u)]

end TauCeti
