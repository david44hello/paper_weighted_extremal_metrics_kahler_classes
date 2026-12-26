/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.TorusLift
public import WeightedYTD.Proofs.WeightedSlope
public import WeightedYTD.Proofs.Assembly
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Chart
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import WeightedYTD.Proofs.RicciDifference

/-!
# Reduction to a reduced central fibre

Proposition 3.1: the class `f^* 𝒜 - ε F` on the semistable reduction is Kähler for small
`ε > 0`, its ray is close to the ray of `𝒜` after the change of time, and its slope converges.
-/

/-! ### Parts proved for this file -/

noncomputable section

open Module TauCeti Filter Topology Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Diag

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A real `2`-form on a complex vector space that is invariant under `I`. -/
private structure IsInvForm (B : V → V → ℝ) : Prop where
  add : ∀ u u' v, B (u + u') v = B u v + B u' v
  smul : ∀ (a : ℝ) u v, B ((a : ℂ) • u) v = a * B u v
  swap : ∀ u v, B v u = -B u v
  inv : ∀ u v, B (Complex.I • u) (Complex.I • v) = B u v

namespace IsInvForm

variable {B : V → V → ℝ}

/-- The Hermitian form of an invariant `2`-form. -/
private def herm (B : V → V → ℝ) (u v : V) : ℂ := (B u (Complex.I • v) : ℂ) + Complex.I * (B u v : ℂ)

private theorem neg_left (h : IsInvForm B) (u v : V) : B (-u) v = -B u v := by
  have := h.smul (-1) u v
  simpa using this

private theorem I_left (h : IsInvForm B) (u v : V) : B (Complex.I • u) v = -B u (Complex.I • v) := by
  rw [← h.inv, smul_smul, Complex.I_mul_I, neg_one_smul, h.neg_left]

private theorem herm_add (h : IsInvForm B) (u u' v : V) : herm B (u + u') v = herm B u v + herm B u' v := by
  simp only [herm, h.add, Complex.ofReal_add]; ring

private theorem herm_smul (h : IsInvForm B) (c : ℂ) (u v : V) :
    herm B (c • u) v = (starRingEnd ℂ) c * herm B u v := by
  have hc : c • u = (c.re : ℂ) • u + (c.im : ℂ) • (Complex.I • u) := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  have h1 : ∀ v, B (c • u) v = c.re * B u v - c.im * B u (Complex.I • v) := fun v => by
    rw [hc, h.add, h.smul, h.smul, h.I_left]; ring
  have h2 : B u (Complex.I • Complex.I • v) = -B u v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, h.swap (-v) u, h.neg_left, neg_neg, h.swap u v]
  apply Complex.ext
  · simp [herm, h1, h2]
  · simp [herm, h1, h2]; ring

private theorem herm_conj (h : IsInvForm B) (u v : V) : (starRingEnd ℂ) (herm B v u) = herm B u v := by
  have h1 : B v (Complex.I • u) = B u (Complex.I • v) := by
    rw [h.swap, h.I_left, neg_neg]
  simp [herm, h1, h.swap u v]

private theorem herm_add_right (h : IsInvForm B) (u v v' : V) :
    herm B u (v + v') = herm B u v + herm B u v' := by
  rw [← h.herm_conj, h.herm_add, map_add, h.herm_conj, h.herm_conj]

private theorem herm_smul_right (h : IsInvForm B) (c : ℂ) (u v : V) :
    herm B u (c • v) = c * herm B u v := by
  rw [← h.herm_conj, h.herm_smul, map_mul, h.herm_conj, Complex.conj_conj]

private theorem herm_self (h : IsInvForm B) (u : V) : herm B u u = (B u (Complex.I • u) : ℂ) := by
  have h0 : B u u = 0 := by linarith [h.swap u u]
  simp [herm, h0]

/-- The inner product of a positive invariant form. -/
private def core (h : IsInvForm B) (hpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) :
    InnerProductSpace.Core ℂ V where
  inner u v := herm B u v
  conj_inner_symm u v := h.herm_conj u v
  re_inner_nonneg u := by
    rw [h.herm_self]
    by_cases hu : u = 0
    · subst hu
      have := h.smul 0 (0 : V) (Complex.I • (0 : V))
      simp at this
      simp [this]
    · simpa using (hpos u hu).le
  add_left u v w := h.herm_add u v w
  smul_left u v c := h.herm_smul c u v
  definite u hu := by
    by_contra hne
    have := hpos u hne
    rw [h.herm_self] at hu
    have h2 : B u (Complex.I • u) = 0 := by exact_mod_cast hu
    linarith

/-- Simultaneous diagonalization. -/
private theorem exists_diag [FiniteDimensional ℂ V] {n : ℕ} (hn : finrank ℂ V = n) (h : IsInvForm B)
    (hpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) {R : V → V → ℝ} (hR : IsInvForm R) :
    ∃ (e : Basis (Fin n) ℂ V) (μ : Fin n → ℝ),
      (∀ i j, B (e i) (e j) = 0) ∧ (∀ i j, B (e i) (Complex.I • e j) = if i = j then 1 else 0) ∧
      (∀ i j, R (e i) (e j) = 0) ∧ (∀ i j, R (e i) (Complex.I • e j) = if i = j then μ i else 0) := by
  letI c := h.core hpos
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have hin : ∀ u v : V, inner ℂ u v = herm B u v := fun u v => rfl
  let b := stdOrthonormalBasis ℂ V
  let A : V →ₗ[ℂ] V :=
    { toFun := fun u => ∑ i, herm R (b i) u • b i
      map_add' := fun u v => by simp only [hR.herm_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [hR.herm_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hsum : ∀ (u : V) (s : Finset (Fin (finrank ℂ V))) (f : Fin (finrank ℂ V) → V),
      herm R u (∑ i ∈ s, f i) = ∑ i ∈ s, herm R u (f i) := fun u s f => by
    have h0 : herm R u 0 = 0 := by simpa using hR.herm_smul_right 0 u 0
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hR.herm_add_right, ih]
  have hA : ∀ u v, inner ℂ (A u) v = herm R u v := fun u v => by
    change inner ℂ (∑ i, herm R (b i) u • b i) v = _
    rw [sum_inner]
    conv_rhs => rw [← b.sum_repr v]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, hR.herm_conj, hR.herm_smul_right, b.repr_apply_apply, mul_comm]
  have hS : A.IsSymmetric := fun u v => by
    rw [hA, ← inner_conj_symm, hA, hR.herm_conj]
  let e := hS.eigenvectorBasis hn
  have hB : ∀ i j, herm B (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    rw [← hin]; exact orthonormal_iff_ite.1 e.orthonormal i j
  have hRe : ∀ i j, herm R (e i) (e j) = if i = j then (hS.eigenvalues hn i : ℂ) else 0 :=
    fun i j => by
      rw [← hA, hS.apply_eigenvectorBasis hn i, inner_smul_left, hin, hB]
      split_ifs <;> simp
  have key : ∀ {C : V → V → ℝ} {u v : V} {t : ℝ}, herm C u v = (t : ℂ) →
      C u (Complex.I • v) = t ∧ C u v = 0 := fun {C u v t} hh => by
    have h1 := congrArg Complex.re hh
    have h2 := congrArg Complex.im hh
    simp [herm] at h1 h2
    exact ⟨h1, h2⟩
  have hB' : ∀ i j, herm B (e i) (e j) = ((if i = j then 1 else 0 : ℝ) : ℂ) := fun i j => by
    rw [hB]; split_ifs <;> simp
  have hR' : ∀ i j, herm R (e i) (e j) = ((if i = j then hS.eigenvalues hn i else 0 : ℝ) : ℂ) :=
    fun i j => by rw [hRe]; split_ifs <;> simp
  refine ⟨e.toBasis, hS.eigenvalues hn, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa using (key (hB' i j)).2
  · simpa using (key (hB' i j)).1
  · simpa using (key (hR' i j)).2
  · simpa using (key (hR' i j)).1

end IsInvForm

end Diag

section Poly

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

omit [FiniteDimensional ℂ F] in
/-- The powers of a two-parameter affine family of forms are polynomials in the parameters. -/
private theorem exists_wedgePow_coeff (β θ κ : SmoothTwoForm 𝓘(ℝ, F) N) (m : ℕ) :
    ∃ C : ℕ → ℕ → SmoothForm 𝓘(ℝ, F) N ℝ (2 * m), ∀ s t : ℝ, (β + s • θ + t • κ).wedgePow m =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (s ^ j * t ^ k) • C j k := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => β.wedgePow 0, fun s t => ?_⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, one_smul]
    exact SmoothForm.wedgePow_zero_eq _ _
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    let W : SmoothForm 𝓘(ℝ, F) N ℝ (2 * m) → SmoothTwoForm 𝓘(ℝ, F) N →
        SmoothForm 𝓘(ℝ, F) N ℝ (2 * (m + 1)) := fun φ ψ => SmoothForm.wedge φ ψ
    let c : ℕ → ℕ → SmoothForm 𝓘(ℝ, F) N ℝ (2 * m) := fun j k => if j ≤ m ∧ k ≤ m then C j k else 0
    refine ⟨fun j k => W (c j k) β + (if j = 0 then 0 else W (c (j - 1) k) θ) +
      (if k = 0 then 0 else W (c j (k - 1)) κ), fun s t => ?_⟩
    have hW0 : ∀ ψ, W 0 ψ = 0 := fun ψ => by simp [W]
    have hc : ∀ j k, m < j ∨ m < k → c j k = 0 := fun j k h => by
      simp only [c]; rw [if_neg]; omega
    have hsum : (β + s • θ + t • κ).wedgePow m =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (s ^ j * t ^ k) • c j k := by
      rw [hC]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hj hk
      simp only [c]; rw [if_pos ⟨by omega, by omega⟩]
    have hWsum : ∀ ψ, W ((β + s • θ + t • κ).wedgePow m) ψ =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (s ^ j * t ^ k) • W (c j k) ψ := by
      intro ψ
      rw [hsum]
      simp only [W, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    have hstep : (β + s • θ + t • κ).wedgePow (m + 1) = W ((β + s • θ + t • κ).wedgePow m) β +
        s • W ((β + s • θ + t • κ).wedgePow m) θ + t • W ((β + s • θ + t • κ).wedgePow m) κ := by
      rw [SmoothForm.wedgePow_succ, map_add, map_add, map_smul, map_smul]
    rw [hstep]
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [hWsum, Finset.sum_range_succ _ (m + 1)]
        rw [Finset.sum_eq_zero (s := Finset.range (m + 1 + 1)) (f := fun k => (s ^ (m + 1) * t ^ k) •
          W (c (m + 1) k) β) fun k _ => by rw [hc _ _ (Or.inl (by omega)), hW0, smul_zero], add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ _ (m + 1), hc _ (m + 1) (Or.inr (by omega)), hW0, smul_zero, add_zero]
      · rw [hWsum, Finset.sum_range_succ' _ (m + 1)]
        simp only [if_true, smul_zero, Finset.sum_const_zero, add_zero, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ _ (m + 1)]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [hc _ (m + 1) (Or.inr (by omega)), hW0, smul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, pow_succ]; congr 1; ring
    · rw [hWsum, Finset.sum_range_succ _ (m + 1)]
      rw [Finset.sum_eq_zero (s := Finset.range (m + 1 + 1)) (f := fun k => (s ^ (m + 1) * t ^ k) •
        (if k = 0 then 0 else W (c (m + 1) (k - 1)) κ)) fun k _ => by
          rw [hc _ _ (Or.inl (by omega)), hW0, ite_self, smul_zero], add_zero]
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [if_true, smul_zero, add_zero, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, pow_succ]; congr 1; ring

private theorem hasDerivAt_poly (c : ℕ → ℝ) (m : ℕ) :
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k * c k)
      (if 1 ≤ m then c 1 else 0) 0 := by
  have h : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k * c k)
      (∑ k ∈ Finset.range (m + 1), ((k : ℝ) * (0 : ℝ) ^ (k - 1)) * c k) 0 :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k (0 : ℝ)).mul_const (c k)
  convert h using 1
  split_ifs with hm
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · simp
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · obtain rfl : m = 0 := by omega
    simp

/-- The mixed integral is a polynomial in the first class, and its value is the integral of the
derivative of the top power. -/
private theorem exists_intMixed_coeff [CompactSpace N] (hF : 0 < finrank ℂ F)
    (β θ κ : SmoothTwoForm 𝓘(ℝ, F) N) :
    ∃ C : ℕ → SmoothForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F),
      (∀ s : ℝ, intMixed (β + s • θ) κ = (finrank ℂ F : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (finrank ℂ F + 1), s ^ j *
          integralTopForm (complexManifoldOrientation F N) (C j).val) ∧
      ∀ x v, HasDerivAt (fun t : ℝ => ((β + t • κ).val x).wedgePow (finrank ℂ F) v)
        ((C 0).val x v) 0 := by
  obtain ⟨C, hC⟩ := exists_wedgePow_coeff β θ κ (finrank ℂ F)
  refine ⟨fun j => C j 1, fun s => ?_, fun x v => ?_⟩
  · have h1 : ∀ t : ℝ, (intPow (β + s • θ + t • κ) fun _ => 1) =
        ∑ k ∈ Finset.range (finrank ℂ F + 1), t ^ k * ∑ j ∈ Finset.range (finrank ℂ F + 1),
          s ^ j * integralTopForm (complexManifoldOrientation F N) (C j k).val := fun t => by
      simp only [intPow, one_smul]
      change integralTopForm _ ((β + s • θ + t • κ).wedgePow (finrank ℂ F)).val = _
      rw [hC, ← SmoothForm.integralTopFormₗ_apply]
      simp only [map_sum, map_smul, SmoothForm.integralTopFormₗ_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold intMixed
    congr 1
    simp only [h1]
    rw [(hasDerivAt_poly _ _).deriv, if_pos (Nat.succ_le_of_lt hF)]
  · have h1 : ∀ t : ℝ, ((β + t • κ).val x).wedgePow (finrank ℂ F) v =
        ∑ k ∈ Finset.range (finrank ℂ F + 1), t ^ k * (C 0 k).val x v := fun t => by
      have h2 := hC 0 t
      rw [zero_smul, add_zero] at h2
      rw [← SmoothForm.wedgePow_apply, h2]
      let L : SmoothForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) →ₗ[ℝ] ℝ :=
        { toFun := fun φ => φ.val x v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      change L _ = ∑ k ∈ Finset.range (finrank ℂ F + 1), t ^ k * L (C 0 k)
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; simp at h
    simp only [h1]
    have := hasDerivAt_poly (fun k => (C 0 k).val x v) (finrank ℂ F)
    rwa [if_pos (Nat.succ_le_of_lt hF)] at this

end Poly

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

private theorem isInvForm_eval₂ {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F N)) (x : N) :
    IsInvForm (V := F) fun u v => β.eval₂ x u v where
  add u u' v := SmoothBundleForm.eval₂_add_left β x u u' v
  smul a u v := by
    have h : ((a : ℂ) • u : F) = a • u := Complex.coe_smul a u
    rw [h]
    exact SmoothBundleForm.eval₂_smul_left β x a u v
  swap u v := SmoothBundleForm.eval₂_swap β x v u
  inv u v := by
    have h := SmoothTwoForm.invariant_iff.mp hβ x u v
    simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h

/-- Simultaneous diagonalization of a Kähler form and an invariant form at a point. -/
private theorem exists_frame {β κ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    (hκ : κ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F N)) (x : N) :
    ∃ (e : Basis (Fin (finrank ℂ F)) ℂ F) (μ : Fin (finrank ℂ F) → ℝ),
      (∀ i j, β.eval₂ x (e i) (e j) = 0) ∧
      (∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0) ∧
      (∀ i, κ.eval₂ x (e i) (Complex.I • e i : F) = μ i) ∧
      ∀ t : ℝ, ((β + t • κ).val x).wedgePow (finrank ℂ F) =
        (∏ i, (1 + t * μ i)) • (β.val x).wedgePow (finrank ℂ F) := by
  obtain ⟨e, μ, h1, h2, h3, h4⟩ := (isInvForm_eval₂ hβ.invariant x).exists_diag rfl
    (fun v hv => by
      have h := SmoothTwoForm.tames_iff.mp hβ.tames x v hv
      simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h)
    (isInvForm_eval₂ hκ x)
  refine ⟨e, μ, h1, h2, fun i => by simpa using h4 i i, fun t => ?_⟩
  let b : Basis (Fin (2 * finrank ℂ F)) ℝ F :=
    e.complexToReal.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (finrank ℂ F) 2)))
  let A : ℝ → F [⋀^Fin 2]→L[ℝ] ℝ := fun s => (β + s • κ).val x
  have hA : ∀ (s : ℝ) (u v : F), A s ![u, v] = β.eval₂ x u v + s * κ.eval₂ x u v := fun s u v => by
    refine (SmoothBundleForm.eval₂_apply (β + s • κ) x u v).symm.trans ?_
    refine (SmoothBundleForm.eval₂_add β (s • κ) x u v).trans ?_
    exact congrArg _ (SmoothForm.eval₂_smul s κ x u v)
  have hb0 : ∀ i, e.complexToReal (i, 0) = e i := fun i => by simp
  have hb1 : ∀ i, e.complexToReal (i, 1) = Complex.I • e i := fun i => by simp
  have hb : ∀ s : ℝ, (A s).wedgePow (finrank ℂ F) b =
      (finrank ℂ F).factorial * ∏ i, (1 + s * μ i) := fun s => by
    have h := ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod
      (E := F) (A s) (fun p => e.complexToReal p) (fun i => 1 + s * μ i)
      (fun i j => by rw [hb0, hb0, hA, h1, h3, mul_zero, add_zero])
      (fun i j => by rw [hb0, hb1, hA, h2, h4]; split_ifs <;> simp)
    rw [← h]
    congr 1
    funext r
    simp only [b, Basis.reindex_apply]
    rfl
  have hA0 : A 0 = β.val x := by
    change (β + (0 : ℝ) • κ).val x = _
    rw [zero_smul, add_zero]
  have h0 := hb 0
  simp only [zero_mul, add_zero, Finset.prod_const_one, mul_one] at h0
  have key : (A t).wedgePow (finrank ℂ F) = (∏ i, (1 + t * μ i)) • (A 0).wedgePow (finrank ℂ F) := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ContinuousAlternatingMap.apply_eq_det_mul ((A t).wedgePow (finrank ℂ F)) b,
      _root_.smul_apply, ContinuousAlternatingMap.apply_eq_det_mul ((A 0).wedgePow (finrank ℂ F)) b,
      hb, h0, smul_eq_mul]
    ring
  rw [hA0] at key
  exact key

/-- The scalar curvature is twice the trace of the Ricci form. -/
private theorem scal_eq_sum [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N)
    {n : ℕ} (e : Basis (Fin n) ℂ F) (h1 : ∀ i j, β.eval₂ x (e i) (e j) = 0)
    (h2 : ∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0) :
    scal β x = 2 * ∑ i, hβ.ricciForm.eval₂ x (e i) (Complex.I • e i : F) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  let g := hβ.toContMDiffRiemannianMetric
  let J : F → F := fun v => Complex.I • v
  have hJ : ∀ v : F, SmoothAlmostComplexStructure.ofComplexManifold F N x v = J v := fun v =>
    SmoothAlmostComplexStructure.ofComplexManifold_apply x v
  have hB := isInvForm_eval₂ hβ.invariant x
  letI : Bundle.RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, F) y) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hin : ∀ u v : F, inner ℝ (show TangentSpace 𝓘(ℝ, F) x from u)
      (show TangentSpace 𝓘(ℝ, F) x from v) = β.eval₂ x u (J v) := fun u v => by
    have h := hβ.toContMDiffRiemannianMetric_inner x u v
    rw [hJ v] at h
    exact h
  have hJJ : ∀ u v : F, β.eval₂ x (J u) (J v) = β.eval₂ x u v := hB.inv
  have hJ2 : ∀ u : F, J (J u) = -u := fun u => by
    simp only [J]; rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hb0 : ∀ i, e.complexToReal (i, 0) = e i := fun i => by simp
  have hb1 : ∀ i, e.complexToReal (i, 1) = J (e i) := fun i => by simp [J]
  let v : Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, F) x) := e.complexToReal
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, k⟩ ⟨j, l⟩
    have h3 : ∀ i j, β.eval₂ x (e i) (-e j) = 0 := fun i j => by
      have h := SmoothBundleForm.eval₂_neg_right β x (e i) (e j)
      rw [h1, neg_zero] at h
      exact h
    refine (hin _ _).trans ?_
    fin_cases k <;> fin_cases l
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb0 i) (hb0 j)).trans ?_
      refine (h2 i j).trans ?_
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb0 i) (hb1 j)).trans ?_
      simp only [hJ2, h3]
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb1 i) (hb0 j)).trans ?_
      simp only [hJJ, h1]
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb1 i) (hb1 j)).trans ?_
      simp only [hJJ]
      refine (h2 i j).trans ?_
      simp
  let b := v.toOrthonormalBasis hv
  have hbv : ∀ p, b p = e.complexToReal p := fun p => by
    simp only [b, Basis.coe_toOrthonormalBasis]
    rfl
  have hR : ∀ u v : F, hβ.ricciForm.eval₂ x u v = hβ.ricciTensor x (J u) v := fun u v => by
    rw [← hJ]; exact hβ.ricciForm_eval₂ x u v
  have hRJ : ∀ u v : F, hβ.ricciTensor x (J u) (J v) = hβ.ricciTensor x u v := fun u v => by
    rw [← hJ, ← hJ]; exact hβ.ricciTensor_apply_apply x u v
  have hs : scal β x = ∑ p, hβ.ricciTensor x (b p) (b p) := by
    rw [scal, dite_eq_left hβ, Bundle.ContMDiffRiemannianMetric.scalarCurvature_def,
      CovariantDerivative.scalarCurvature_eq_sum _ x b]
    exact Finset.sum_congr rfl fun p _ => (hβ.ricciTensor_eq_leviCivitaConnection x _ _).symm
  rw [hs, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 : hβ.ricciForm.eval₂ x (e i) (J (e i)) = hβ.ricciTensor x (J (e i)) (J (e i)) := hR _ _
  rw [Fin.sum_univ_two, hbv, hbv, hb0, hb1, h5]
  have h6 := hRJ (e i) (e i)
  linarith

private theorem intDiv_scal' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
    [CompactSpace N] (hF : 0 < finrank ℂ F) {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) :
    intDiv β (scal β) = 2 * ((finrank ℂ F - 1).factorial : ℝ)⁻¹ * intMixed β hβ.ricciForm := by
  obtain ⟨C, hC1, hC2⟩ := exists_intMixed_coeff hF β 0 hβ.ricciForm
  have h1 : intMixed β hβ.ricciForm = (finrank ℂ F : ℝ)⁻¹ *
      integralTopForm (complexManifoldOrientation F N) (C 0).val := by
    have h := hC1 0
    rw [zero_smul, add_zero] at h
    rw [h, Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul]
    · intro j _ hj; rw [zero_pow hj, zero_mul]
    · intro hn; simp at hn
  have h2 : (C 0).val = fun x => ((1 / 2 : ℝ) * scal β x) • (β.wedgePow (finrank ℂ F)).val x := by
    funext x
    obtain ⟨e, μ, he1, he2, he3, he4⟩ := exists_frame hβ hβ.invariant_ricciForm x
    have hs : (1 / 2 : ℝ) * scal β x = ∑ i, μ i := by
      rw [scal_eq_sum hβ x e he1 he2, Finset.sum_congr rfl fun i _ => he3 i]; ring
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h3 : HasDerivAt (fun t : ℝ => (∏ i, (1 + t * μ i)) * (β.val x).wedgePow (finrank ℂ F) v)
        ((∑ i, μ i) * (β.val x).wedgePow (finrank ℂ F) v) 0 := by
      refine HasDerivAt.mul_const ?_ _
      have h4 := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i (t : ℝ) => 1 + t * μ i)
        (f' := μ) (x := 0) fun i _ => by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (μ i)).const_add 1
      simpa using h4
    have h5 : (fun t : ℝ => ((β + t • hβ.ricciForm).val x).wedgePow (finrank ℂ F) v) =
        fun t => (∏ i, (1 + t * μ i)) * (β.val x).wedgePow (finrank ℂ F) v := by
      funext t; rw [he4 t]; rfl
    have h6 := hC2 x v
    rw [h5] at h6
    rw [hs, SmoothForm.wedgePow_apply]
    exact h6.unique h3
  have h3 : integralTopForm (complexManifoldOrientation F N) (C 0).val = 1 / 2 * intPow β (scal β) := by
    rw [h2]
    exact integralTopForm_mul_smul _ (1 / 2 : ℝ) (scal β) _
  have h4 : ((finrank ℂ F).factorial : ℝ) = finrank ℂ F * (finrank ℂ F - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred hF.ne').symm
  have h5 : (finrank ℂ F : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  have h6 : ((finrank ℂ F - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [intDiv, h1, h3, h4]
  field_simp

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

private theorem intMixed_smul (β κ : SmoothTwoForm 𝓘(ℝ, F) N) (c : ℝ) :
    intMixed β (c • κ) = c * intMixed β κ := by
  unfold intMixed
  have h : (fun t : ℝ => intPow (β + t • c • κ) fun _ => 1) =
      fun t : ℝ => (fun t : ℝ => intPow (β + t • κ) fun _ => 1) (c * t) := by
    funext t; rw [smul_smul, mul_comm t c]
  rw [h, deriv_comp_mul_left c (fun t : ℝ => intPow (β + t • κ) fun _ => 1) 0, mul_zero, smul_eq_mul]
  ring

/-- The mixed integral is continuous along an affine path of classes. -/
private theorem continuous_intMixed [CompactSpace N] (hF : 0 < finrank ℂ F) (β θ κ : SmoothTwoForm 𝓘(ℝ, F) N) :
    Continuous fun s : ℝ => intMixed (β + s • θ) κ := by
  obtain ⟨C, hC, -⟩ := exists_intMixed_coeff hF β θ κ
  simp only [hC]
  fun_prop

/-- The volume is continuous along an affine path of classes. -/
private theorem continuous_intPow_one [CompactSpace N] (β θ : SmoothTwoForm 𝓘(ℝ, F) N) :
    Continuous fun s : ℝ => intPow (β + s • θ) fun _ => 1 := by
  obtain ⟨C, hC⟩ := exists_wedgePow_coeff β θ 0 (finrank ℂ F)
  have h1 : ∀ s : ℝ, (intPow (β + s • θ) fun _ => 1) =
      SmoothForm.integralTopFormₗ (complexManifoldOrientation F N)
        (∑ j ∈ Finset.range (finrank ℂ F + 1), ∑ k ∈ Finset.range (finrank ℂ F + 1),
          (s ^ j * 0 ^ k) • C j k) := fun s => by
    have h := hC s 0
    rw [zero_smul, add_zero] at h
    rw [← h, SmoothForm.integralTopFormₗ_apply]
    simp only [intPow, one_smul]
  simp only [h1, map_sum, map_smul, smul_eq_mul]
  fun_prop

private theorem intMixed_add_realIDelDelBar [CompactSpace N] [T2Space N] (hF : 0 < finrank ℂ F)
    {β κ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsClosed) (hκ : κ.IsClosed) (u : SmoothFun F N) :
    intMixed β (κ + realIDelDelBar F u) = intMixed β κ := by
  unfold intMixed
  congr 2
  funext t
  have hc : (β + t • κ).IsClosed := hβ.add (hκ.smul t)
  have h := hc.integralTopForm_perturbedForm_wedgePow_eq hF (complexManifoldOrientation F N) (t • u)
  rw [SmoothTwoForm.perturbedForm_def, map_smul] at h
  simp only [intPow, one_smul, smul_add, ← add_assoc]
  exact h

end

/-! ### The operator `dd^c`: pullback, coordinates, parameters

The proofs of the pullback formula, of the coordinate formula and of the integral formula follow
`KahlerWirtinger`, `KolodziejPotential` and `BandoMabuchi.FlowPotential` of
`PaperLib.Geometry.ComplexGeometricAnalysis` (Apache 2.0, The PaperLib contributors). -/

section Ddc

open MeasureTheory Set SmoothAlmostComplexStructure

variable {E E' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

/-- Pullback along a holomorphic map commutes with `realHalfDC`. -/
private theorem mpullback_realHalfDC {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f (by simpa using hf.restrictScalars ℝ) (realHalfDC E' φ) =
      realHalfDC E (φ.comp ⟨f, by simpa using hf.restrictScalars ℝ⟩) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
  have hcomp_v : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := funext fun i ↦ by fin_cases i; rfl
  rw [hcomp_v, realHalfDC_apply,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (v 0)]
  have hchain : mvfderiv 𝓘(ℝ, E) (φ.comp ⟨f, hfR⟩) x
      (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0)) =
      mvfderiv 𝓘(ℝ, E') φ (f x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x
          (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0))) := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (φ ∘ f) x _ = mfderiv 𝓘(ℝ, E') 𝓘(ℝ) φ (f x) _
    rw [mfderiv_comp x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
  rw [hchain]

/-- Pullback along a holomorphic map commutes with `realIDelDelBar`. -/
private theorem mpullback_realIDelDelBar {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f (by simpa using hf.restrictScalars ℝ) (realIDelDelBar E' φ) =
      realIDelDelBar E (φ.comp ⟨f, by simpa using hf.restrictScalars ℝ⟩) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1,
    mpullback_realHalfDC hf φ, realIDelDelBar_def]

/-- In any holomorphic preferred chart at `x₀`, the coordinate expression of `realHalfDC E φ` on
the chart target is `z ↦ (v ↦ -(1/2) * D(φ ∘ e⁻¹)(z)(I • v))`. -/
private theorem realHalfDC_inChartAt_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    RoughForm.inChartAt (realHalfDC E φ).val x₀ z ![v] =
      -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z (Complex.I • v) := by
  rw [RoughForm.inChartAt_apply]
  have hv : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![v] i)) =
      ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v] := by
    ext i; fin_cases i; rfl
  rw [hv, realHalfDC_apply]
  congr 1
  set w : E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold E M ((extChartAt 𝓘(ℝ, E) x₀).symm z) w =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
        (Complex.I • v) := by
    have h1 : SmoothAlmostComplexStructure.ofComplexManifold E M
        ((extChartAt 𝓘(ℝ, E) x₀).symm z) w = Complex.I • w :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ w
    have hsmul := mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz Complex.I v
    exact h1.trans hsmul.symm
  rw [hJ]
  have hsymm_open : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt hsymm_open
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z) :=
    φ.contMDiff.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp z hφ_mdiff hsymm_mdiff
  have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z := by
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rw [hmf]
  have hcomp_v := congrArg
    (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, ℝ)
        (φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) ↦ L (Complex.I • v)) hcomp
  rw [mfderiv_eq_fderiv] at hcomp_v
  exact hcomp_v.symm

/-- The function in the preferred chart at `x`. -/
private def flat (φ : M → ℝ) (x : M) : E → ℝ := φ ∘ (extChartAt 𝓘(ℝ, E) x).symm

/-- The form `i∂∂bar φ` at `x` in terms of second derivatives in the preferred chart at `x`. -/
private theorem realIDelDelBar_eval_flat (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) (v w : E) :
    (realIDelDelBar E φ).eval₂ x₀ v w =
      2⁻¹ * (fderiv ℝ (fderiv ℝ (flat φ x₀)) (extChartAt 𝓘(ℝ, E) x₀ x₀) w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ (flat φ x₀)) (extChartAt 𝓘(ℝ, E) x₀ x₀) v (Complex.I • w)) := by
  have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
    have htop : (∞ : WithTop ℕ∞) + 1 = ∞ := by simp
    rw [htop]
    infer_instance
  set z : E := extChartAt 𝓘(ℝ, E) x₀ x₀ with hzdef
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := mem_extChartAt_target x₀
  have hstart : (realIDelDelBar E φ).eval₂ x₀ v w =
      RoughForm.inChartAt (realIDelDelBar E φ).val x₀ z ![v, w] := by
    rw [hzdef, RoughForm.inChartAt_extChartAt_self]
    exact SmoothBundleForm.eval₂_apply _ x₀ v w
  rw [hstart]
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
    rwa [hopen.interior_eq]
  have hΘ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt (realHalfDC E φ).val x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa only [hopen.interior_eq] using
      (realHalfDC E φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hΘ_diff : DifferentiableAt ℝ (RoughForm.inChartAt (realHalfDC E φ).val x₀) z :=
    (hΘ_sm z hz).contDiffAt (hopen.mem_nhds hz) |>.differentiableAt (by simp)
  rw [coe_realIDelDelBar,
    ((realHalfDC E φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hz_int,
    extDeriv_apply_pair_of_differentiableAt hΘ_diff v w]
  have hφ_sm : ContDiffOn ℝ ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hφ_c2 : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z :=
    ((hφ_sm z hz).contDiffAt (hopen.mem_nhds hz)).of_le (by simp)
  have heval (u : E) :
      (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).val x₀ y (fun _ ↦ u)) =ᶠ[𝓝 z]
        fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y (Complex.I • u) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hfun : (fun _ : Fin 1 ↦ u) = ![u] := by ext i; fin_cases i; rfl
    rw [hfun, realHalfDC_inChartAt_apply φ x₀ hy u]
  have hder (u a : E) :
      fderiv ℝ (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).val x₀ y (fun _ ↦ u)) z a =
        -(2⁻¹ : ℝ) *
          fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z a (Complex.I • u) := by
    rw [(heval u).fderiv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z :=
      (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1 : HasFDerivAt
        (fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y (Complex.I • u))
        (-(2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)).comp
          (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z))) z :=
      ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)).hasFDerivAt.comp z
        hd.hasFDerivAt).const_mul
        (-(2⁻¹ : ℝ))
    rw [hd1.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hder w v, hder v w]
  change _ = 2⁻¹ * (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z w (Complex.I • v) -
    fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z v (Complex.I • w))
  ring

/-- Smoothness of `x ↦ ∫ r in 0..s, g (r, x)` on a manifold when `g : ℝ × M → ℝ` is smooth. -/
private theorem contMDiff_intervalIntegral_manifold
    {g : ℝ × M → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ g) (s : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ ∫ r in (0 : ℝ)..s, g (r, x)) := by
  intro x₀
  let e := extChartAt 𝓘(ℝ, E) x₀
  have hx₀ : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hopen : IsOpen e.target := isOpen_extChartAt_target x₀
  have hchart : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ g (p.2, e.symm p.1))
      (e.target ×ˢ Set.uIcc 0 s) := by
    have hfst : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (fun p : E × ℝ ↦ p.1) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.fst ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : E × ℝ ↦ p.2) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : E × ℝ ↦ (p.2, e.symm p.1)) (e.target ×ˢ Set.univ) :=
      hsnd.prodMk ((contMDiffOn_extChartAt_symm x₀).comp hfst (fun p hp ↦ hp.1))
    exact (contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn h1)).mono
      (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hint_cd : ContDiffOn ℝ ∞ (fun y : E ↦ ∫ r in (0 : ℝ)..s, g (r, e.symm y)) e.target :=
    ContDiffOn.parametric_intervalIntegral (f := fun y r ↦ g (r, e.symm y)) hopen hchart
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x ↦ ∫ r in (0 : ℝ)..s, g (r, e.symm (e x))) x₀ :=
    (hint_cd.contDiffAt (hopen.mem_nhds (mem_extChartAt_target x₀))).contMDiffAt.comp x₀
      (contMDiffAt_extChartAt (x := x₀))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀] with x hx
  simp only [e.left_inv hx]

/-- The form `i∂∂bar` commutes with the integral over a parameter. -/
private theorem realIDelDelBar_intervalIntegral [FiniteDimensional ℂ E]
    {g : ℝ × M → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ g)
    (s : ℝ) {Φ : SmoothFun E M} (hΦ : ∀ y, Φ y = ∫ r in (0 : ℝ)..s, g (r, y))
    {φ : ℝ → SmoothFun E M} (hφ : ∀ r y, φ r y = g (r, y)) (x : M) (a b : E) :
    (realIDelDelBar E Φ).eval₂ x a b = ∫ r in (0 : ℝ)..s, (realIDelDelBar E (φ r)).eval₂ x a b ∧
      IntervalIntegrable (fun r => (realIDelDelBar E (φ r)).eval₂ x a b) volume 0 s := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let e := extChartAt 𝓘(ℝ, E) x
  have hx_src : x ∈ e.source := mem_extChartAt_source x
  have hy₀ : e x ∈ e.target := mem_extChartAt_target x
  have hopen : IsOpen e.target := isOpen_extChartAt_target x
  have hopen2 : IsOpen (e.target ×ˢ Set.univ : Set (E × ℝ)) := hopen.prod isOpen_univ
  let G : E → ℝ → ℝ := fun y r ↦ g (r, e.symm y)
  have hG_cd2 : ContDiffOn ℝ ∞ G.uncurry (e.target ×ˢ Set.univ) := by
    have hfst : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (fun p : E × ℝ ↦ p.1) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.fst ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : E × ℝ ↦ p.2) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : E × ℝ ↦ (p.2, e.symm p.1)) (e.target ×ˢ Set.univ) :=
      hsnd.prodMk ((contMDiffOn_extChartAt_symm x).comp hfst (fun p hp ↦ hp.1))
    exact contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn h1)
  have hG_cd : ContDiffOn ℝ ∞ G.uncurry (e.target ×ˢ Set.uIcc 0 s) :=
    hG_cd2.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
  let F : E → ℝ := fun y ↦ ∫ r in (0 : ℝ)..s, G y r
  have hF_fd (y : E) (hy : y ∈ e.target) :
      fderiv ℝ F y = ∫ r in (0 : ℝ)..s, fderiv ℝ (fun z ↦ G z r) y :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hopen.mem_nhds hy)
      (hG_cd.of_le (by simp))).fderiv
  let DG : E → ℝ → (E →L[ℝ] ℝ) := fun y r ↦ fderiv ℝ (fun z ↦ G z r) y
  let ev_in : (E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hlin : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) =
      ContinuousLinearMap.inl ℝ E ℝ := by
    ext v <;> simp
  have hDG_eq_all (y : E) (hy : y ∈ e.target) (r : ℝ) :
      DG y r = ev_in (fderiv ℝ G.uncurry (y, r)) := by
    have hda : DifferentiableAt ℝ G.uncurry (y, r) :=
      (hG_cd2.contDiffAt (hopen2.mem_nhds ⟨hy, trivial⟩)).differentiableAt (by simp)
    have hcomp := hda.hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const r y))
    rw [hlin] at hcomp
    exact hcomp.fderiv
  have hG1 : ContDiffOn ℝ ∞ (fderiv ℝ G.uncurry) (e.target ×ˢ Set.univ) :=
    hG_cd2.fderiv_of_isOpen hopen2 (by simp)
  have hDG_cd : ContDiffOn ℝ 1 DG.uncurry (e.target ×ˢ Set.uIcc 0 s) := by
    have hprod_cd : ContDiffOn ℝ ∞ (fderiv ℝ G.uncurry) (e.target ×ˢ Set.uIcc 0 s) :=
      hG1.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
    exact (ev_in.contDiff.comp_contDiffOn (hprod_cd.of_le (by simp))).congr fun p hp ↦
      hDG_eq_all p.1 hp.1 p.2
  have hDF_fd : fderiv ℝ (fderiv ℝ F) (e x) =
      ∫ r in (0 : ℝ)..s, fderiv ℝ (fun y ↦ DG y r) (e x) := by
    have h1 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (hopen.mem_nhds hy₀) hDG_cd).fderiv
    have heq : fderiv ℝ F =ᶠ[𝓝 (e x)] fun y ↦ ∫ r in (0 : ℝ)..s, DG y r := by
      filter_upwards [hopen.mem_nhds hy₀] with y hy
      exact hF_fd y hy
    rw [heq.fderiv_eq, h1]
  have hint1 : IntervalIntegrable (fun r ↦ DG (e x) r) volume 0 s :=
    (hDG_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨hy₀, hr⟩)).intervalIntegrable (μ := volume)
  have hint2 : IntervalIntegrable (fun r ↦ fderiv ℝ (fun y ↦ DG y r) (e x)) volume 0 s := by
    have hG2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G.uncurry)) (e.target ×ˢ Set.univ) :=
      hG1.fderiv_of_isOpen hopen2 (by simp)
    have hcd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G.uncurry)) (e.target ×ˢ Set.uIcc 0 s) :=
      hG2.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
    let ev : (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) (E →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).comp
        (ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ →L[ℝ] ℝ) (E →L[ℝ] ℝ) ev_in)
    have hcont0 : ContinuousOn (fun r ↦ ev (fderiv ℝ (fderiv ℝ G.uncurry) (e x, r)))
        (Set.uIcc 0 s) :=
      ev.continuous.comp_continuousOn (hcd2.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun r hr ↦ ⟨hy₀, hr⟩))
    refine (hcont0.congr fun r _ ↦ ?_).intervalIntegrable (μ := volume)
    have hDG_eq : (fun y ↦ DG y r) =ᶠ[𝓝 (e x)] fun y ↦ ev_in (fderiv ℝ G.uncurry (y, r)) := by
      filter_upwards [hopen.mem_nhds hy₀] with y hy
      exact hDG_eq_all y hy r
    rw [hDG_eq.fderiv_eq]
    have hda2 : DifferentiableAt ℝ (fderiv ℝ G.uncurry) (e x, r) :=
      (hG1.contDiffAt (hopen2.mem_nhds ⟨hy₀, trivial⟩)).differentiableAt (by simp)
    have hpart := (ev_in.hasFDerivAt.comp (e x, r) hda2.hasFDerivAt).comp (e x)
      ((hasFDerivAt_id (𝕜 := ℝ) (e x)).prodMk (hasFDerivAt_const r (e x)))
    rw [hlin] at hpart
    exact hpart.fderiv
  let ev2 : E → E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := fun v w =>
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (2⁻¹ : ℝ) • (ev2 b (Complex.I • a) - ev2 a (Complex.I • b))
  have hr : ∀ r, (realIDelDelBar E (φ r)).eval₂ x a b = L (fderiv ℝ (fun y ↦ DG y r) (e x)) :=
    fun r => by
      have h1 : flat (φ r) x = fun y => G y r := funext fun y => hφ r _
      rw [realIDelDelBar_eval_flat, h1]; rfl
  have hint : IntervalIntegrable (fun r => L (fderiv ℝ (fun y ↦ DG y r) (e x))) volume 0 s :=
    ⟨L.integrable_comp hint2.1, L.integrable_comp hint2.2⟩
  simp only [hr]
  refine ⟨?_, hint⟩
  have h1 : flat Φ x = F := funext fun y => hΦ _
  rw [realIDelDelBar_eval_flat, h1]
  change L (fderiv ℝ (fderiv ℝ F) (e x)) = _
  rw [hDF_fd, ← L.intervalIntegral_comp_comm hint2]

/-- A function that is smooth near a point agrees near the point with a smooth function. -/
private theorem exists_smoothFun_eventuallyEq [FiniteDimensional ℂ E] [T2Space M] {u : M → ℝ} {y : M}
    (hu : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u p) :
    ∃ G : SmoothFun E M, G =ᶠ[𝓝 y] u := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) y).mem_iff.1 hu
  refine ⟨⟨fun p => f p * u p, contMDiff_of_tsupport fun p hp => ?_⟩, ?_⟩
  · have h1 : p ∈ tsupport f := tsupport_mul_subset_left hp
    exact (f.contMDiff.contMDiffAt).mul (hf h1)
  · filter_upwards [f.eventuallyEq_one] with p hp
    change f p * u p = u p
    rw [hp]; simp

private theorem realIDelDelBar_congr {u w : SmoothFun E M} {y : M} (h : u =ᶠ[𝓝 y] w) (a b : E) :
    (realIDelDelBar E u).eval₂ y a b = (realIDelDelBar E w).eval₂ y a b := by
  have h1 : flat u y =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) y y)] flat w y := by
    have h2 : Tendsto (extChartAt 𝓘(ℝ, E) y).symm (𝓝 (extChartAt 𝓘(ℝ, E) y y)) (𝓝 y) := by
      have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) y).tendsto
      rwa [extChartAt_to_inv] at h3
    exact h2.eventually h
  rw [realIDelDelBar_eval_flat, realIDelDelBar_eval_flat, h1.fderiv.fderiv_eq]

private theorem ddc_congr {u w : SmoothFun E M} {y : M} (h : u =ᶠ[𝓝 y] w) (a b : E) :
    (ddc u).eval₂ y a b = (ddc w).eval₂ y a b := by
  rw [ddc, ddc]
  exact (SmoothForm.eval₂_smul _ _ y a b).trans ((congrArg _ (realIDelDelBar_congr h a b)).trans
    (SmoothForm.eval₂_smul _ _ y a b).symm)

private theorem ddc_eval (u : SmoothFun E M) (y : M) (a b : E) :
    (ddc u).eval₂ y a b = (Real.pi)⁻¹ * (realIDelDelBar E u).eval₂ y a b :=
  SmoothForm.eval₂_smul _ _ y a b

end Ddc

/-! ### One-parameter actions and the local equations

The proofs follow those for the torus in `Proofs.TorusLift`. -/

section Action

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] 

/-- Linearly independent functionals take arbitrary values. -/
private theorem exists_apply_eq {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite κ]
    {l : κ → V →L[ℂ] ℂ} (h : LinearIndependent ℂ l) (c : κ → ℂ) : ∃ v, ∀ k, l k v = c k := by
  classical
  have := Fintype.ofFinite κ
  let Φ : V →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun k => (l k : V →ₗ[ℂ] ℂ)
  suffices hs : LinearMap.range Φ = ⊤ by
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hs c
    exact ⟨v, fun k => congrFun hv k⟩
  by_contra hne
  obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hg
  have h0 : ∑ k, g (fun j => if k = j then 1 else 0) • l k = 0 := by
    ext v
    have h1 : g (Φ v) = 0 := hle ⟨v, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    simpa [Φ, mul_comm] using h1
  have h2 := Fintype.linearIndependent_iff.1 h _ h0
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ g x]
  simp [h2]

/-- A holomorphic function that vanishes on a hyperplane is divisible by the linear equation. -/
private theorem exists_division {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {P : V → ℂ} {l : V →L[ℂ] ℂ} {x₀ v₁ : V} (hv : l v₁ = 1) (hx : l x₀ = 0)
    (hP : AnalyticAt ℂ P x₀) (h0 : ∀ᶠ x in 𝓝 x₀, l x = 0 → P x = 0) :
    ∃ g : V → ℂ, AnalyticAt ℂ g x₀ ∧ ∀ᶠ x in 𝓝 x₀, P x = g x * l x := by
  classical
  let e : V ≃L[ℂ] (Fin (finrank ℂ V) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let c : V →L[ℂ] (Option (Fin (finrank ℂ V)) → ℂ) := ContinuousLinearMap.pi fun o =>
    o.elim l fun j => (ContinuousLinearMap.proj j).comp (e : V →L[ℂ] (Fin (finrank ℂ V) → ℂ))
  let a : (Option (Fin (finrank ℂ V)) → ℂ) →L[ℂ] V :=
    (e.symm : (Fin (finrank ℂ V) → ℂ) →L[ℂ] V).comp
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (some j))
  let b : (Option (Fin (finrank ℂ V)) → ℂ) →L[ℂ] V :=
    a - (l.comp a).smulRight v₁ + (ContinuousLinearMap.proj none).smulRight v₁
  have hac : ∀ x, a (c x) = x := fun x => by
    have h : (fun j => c x (some j)) = e x := by funext j; simp [c]
    change e.symm (fun j => c x (some j)) = x
    rw [h, e.symm_apply_apply]
  have hcn : ∀ x, c x none = l x := fun x => by simp [c]
  have hbc : ∀ x, b (c x) = x := fun x => by simp [b, hac, hcn]
  have hb0 : ∀ m, m none = 0 → l (b m) = 0 := fun m hm => by simp [b, hm, hv]
  have hF : AnalyticAt ℂ (P ∘ b) (c x₀) :=
    AnalyticAt.comp (by rw [hbc]; exact hP) (b.analyticAt _)
  have hzero : (fun m => (P ∘ b) (Function.update m none (c x₀ none))) =ᶠ[𝓝 (c x₀)] 0 := by
    have h1 : ContinuousAt (fun m => b (Function.update m none (c x₀ none))) (c x₀) :=
      b.continuous.continuousAt.comp (continuousAt_id.update none continuousAt_const)
    have h2 : Tendsto (fun m => b (Function.update m none (c x₀ none))) (𝓝 (c x₀)) (𝓝 x₀) := by
      have h3 := h1.tendsto
      rwa [Function.update_eq_self, hbc] at h3
    filter_upwards [h2.eventually h0] with m hm
    exact hm (hb0 _ (by simp [hcn, hx]))
  obtain ⟨g, hg, hfg⟩ := hF.exists_eventuallyEq_coord_sub_smul none hzero
  refine ⟨g ∘ c, hg.comp (c.analyticAt _), ?_⟩
  filter_upwards [c.continuous.continuousAt.eventually hfg] with x hx1
  simpa [hbc, hcn, hx, mul_comm] using hx1

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The point with the coordinates `v` in the chart centred at `y`. -/
private def pt (y : 𝒴.Y) (v : E × ℂ) : 𝒴.Y := (𝒴.chart y).symm (𝒴.chart y y + v)

private theorem pt_zero (y : 𝒴.Y) : 𝒴.pt y 0 = y := by
  simp [pt, (𝒴.chart y).left_inv (𝒴.chart_mem y).2]

private theorem eventually_target (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.chart y y + v ∈ (𝒴.chart y).target := by
  have h : ContinuousAt (fun v : E × ℂ => 𝒴.chart y y + v) 0 := by fun_prop
  refine h.eventually_mem ?_
  simpa using (𝒴.chart y).open_target.mem_nhds ((𝒴.chart y).map_source (𝒴.chart_mem y).2)

private theorem eventually_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.pt y v ∈ (𝒴.chart y).source ∧
      𝒴.chart y (𝒴.pt y v) - 𝒴.chart y y = v ∧
        ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.pt y) v := by
  filter_upwards [𝒴.eventually_target y] with v hv
  refine ⟨(𝒴.chart y).map_target hv, by simp [pt, (𝒴.chart y).right_inv hv], ?_⟩
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun v : E × ℂ => 𝒴.chart y y + v) v :=
    (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp v h1 h2

private theorem pt_continuousAt (y : 𝒴.Y) : ContinuousAt (𝒴.pt y) 0 :=
  (𝒴.eventually_pt y).self_of_nhds.2.2.continuousAt

private theorem pt_tendsto (y : 𝒴.Y) : Tendsto (𝒴.pt y) (𝓝 0) (𝓝 y) := by
  simpa [ContinuousAt, pt_zero] using 𝒴.pt_continuousAt y

private theorem line_tendsto (w : E × ℂ) : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℂ => t • w) 0 := by fun_prop
  simpa [ContinuousAt] using h

private theorem pt_chart (y : 𝒴.Y) {q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    𝒴.pt y (𝒴.chart y q - 𝒴.chart y y) = q := by
  simp [pt, (𝒴.chart y).left_inv hq]

private theorem localEqn_self {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) : 𝒴.localEqn y i y = 0 := by
  simp [localEqn, hy]

private theorem localEqn_contMDiffAt (y : 𝒴.Y) (i : 𝒴.ι) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn y i) p := by
  by_cases hy : y ∈ 𝒴.comp i
  · have h : 𝒴.localEqn y i = (fun v => 𝒴.eqn y i (v - 𝒴.chart y y)) ∘ 𝒴.chart y := by
      funext q; simp [localEqn, hy]
    rw [h]
    have h2 : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ fun v => 𝒴.eqn y i (v - 𝒴.chart y y) :=
      ((𝒴.eqn y i).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    exact h2.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem y).1 hp)
  · have h : 𝒴.localEqn y i = fun _ => 1 := by funext q; simp [localEqn, hy]
    rw [h]
    exact contMDiffAt_const

private theorem localEqn_eq_zero_iff {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i := by
  rw [𝒴.mem_comp_iff y hy i p hp]
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem central_iff {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) :
    𝒴.Central p ↔ ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = 0 := by
  obtain ⟨h1, h2⟩ := 𝒴.fibre_eq y hy p hp
  have h3 : ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = coordZero (𝒴.base p) := by
    rw [h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]
  rw [h3, Central]
  generalize 𝒴.base p = b at h1
  induction b using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => simp [coordZero]

private theorem exists_dir {y : 𝒴.Y} (hy : 𝒴.Central y) (c : 𝒴.ι → ℂ) :
    ∃ w, ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = c k := by
  obtain ⟨w, hw⟩ := exists_apply_eq (𝒴.independent y hy) fun k => c k
  exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩

private theorem eventually_localEqn_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := by
  filter_upwards [𝒴.eventually_pt y] with v hv i hi
  simp [localEqn, hi, hv.2.1]

end SncModel

/-- A holomorphic action of `ℂ` on a model that preserves the complement of the central fibre. -/
private structure LineAct (𝒴 : SncModel E M) where
  /-- The action. -/
  act : ℂ → 𝒴.Y → 𝒴.Y
  holo : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞ fun p : ℂ × 𝒴.Y => act p.1 p.2
  zero : ∀ y, act 0 y = y
  add : ∀ s t y, act (s + t) y = act s (act t y)
  noncentral : ∀ t y, ¬𝒴.Central y → ¬𝒴.Central (act t y)

namespace LineAct

variable {𝒴 : SncModel E M} (A : LineAct 𝒴)

private theorem continuous : Continuous fun p : ℂ × 𝒴.Y => A.act p.1 p.2 := A.holo.continuous

private theorem continuous_right (z : ℂ) : Continuous (A.act z) :=
  A.continuous.comp (Continuous.prodMk_right z)

private theorem act_neg (t : ℂ) (y : 𝒴.Y) : A.act (-t) (A.act t y) = y := by
  rw [← A.add, neg_add_cancel, A.zero]

private theorem central {y : 𝒴.Y} (hy : 𝒴.Central y) (t : ℂ) : 𝒴.Central (A.act t y) := by
  by_contra h
  have h1 := A.noncentral (-t) _ h
  rw [A.act_neg] at h1
  exact h1 hy

private theorem line_differentiableAt (y : 𝒴.Y) (i : 𝒴.ι) (z : ℂ) (q : 𝒴.Y) {s : ℂ}
    (hs : A.act (s • z) q ∈ (𝒴.chart y).source) :
    DifferentiableAt ℂ (fun s : ℂ => 𝒴.localEqn y i (A.act (s • z) q)) s := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞ (fun s : ℂ => (s • z, q)) s :=
    ((contDiff_id.smul contDiff_const).contMDiff.contMDiffAt).prodMk contMDiffAt_const
  have h2 := (𝒴.localEqn_contMDiffAt y i hs).comp s
    (ContMDiffAt.comp s (A.holo.contMDiffAt (x := (s • z, q))) h1)
  exact h2.contDiffAt.differentiableAt (by simp)

open SncModel in
/-- A point of a component stays in the component for small times. -/
private theorem eventually_mem_comp (z : ℂ) {i : 𝒴.ι} {y : 𝒴.Y} (hy : y ∈ 𝒴.comp i) :
    ∀ᶠ s : ℂ in 𝓝 0, A.act (s • z) y ∈ 𝒴.comp i := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hcont : Tendsto (fun p : ℂ × (E × ℂ) => A.act (p.1 • z) (𝒴.pt y p.2)) (𝓝 (0, 0)) (𝓝 y) := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => (p.1 • z, 𝒴.pt y p.2)) (𝓝 (0, 0)) (𝓝 (0, y)) := by
      have h2 : ContinuousAt (fun t : ℂ => t • z) 0 := by fun_prop
      have h3 : Tendsto (fun t : ℂ => t • z) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using h2
      exact (h3.comp (continuous_fst.tendsto _)).prodMk_nhds
        ((𝒴.pt_tendsto y).comp (continuous_snd.tendsto _))
    have h4 := (A.continuous.tendsto (0, y)).comp h1
    rw [A.zero] at h4
    exact h4
  have hsrc : ∀ᶠ p : ℂ × (E × ℂ) in 𝓝 (0, 0),
      A.act (p.1 • z) (𝒴.pt y p.2) ∈ (𝒴.chart y).source ∧ 𝒴.pt y p.2 ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y p.2) = 𝒴.eqn y i p.2 := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => p.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hcont.eventually ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2),
      h1.eventually (𝒴.eventually_pt y), h1.eventually (𝒴.eventually_localEqn_pt y)] with p h2 h3 h4
    exact ⟨h2, h3.1, h4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsrc
  have hball' : ∀ s ∈ Metric.ball (0 : ℂ) δ, ∀ v ∈ Metric.ball (0 : E × ℂ) δ,
      A.act (s • z) (𝒴.pt y v) ∈ (𝒴.chart y).source ∧ 𝒴.pt y v ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := fun s hs v hv =>
    hball (s, v) (by rw [← ball_prod_same]; exact ⟨hs, hv⟩)
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun k => if k = i then 0 else 1
  have key : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ s ∈ Metric.ball (0 : ℂ) δ,
      𝒴.localEqn y i (A.act (s • z) (𝒴.pt y (t • w))) = 0 := by
    have h1 := ((line_tendsto w).eventually (Metric.ball_mem_nhds 0 hδ)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    obtain ⟨-, hq, heq⟩ := hball' 0 (Metric.mem_ball_self hδ) _ ht
    set q := 𝒴.pt y (t • w) with hqdef
    have hqi : q ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_eq_zero_iff hc i hq, heq i hy, map_smul, hw i hy]
      simp
    have hqc : 𝒴.Central q := 𝒴.comp_subset i q hqi
    have hs1 : ∀ s ∈ Metric.ball (0 : ℂ) δ, A.act (s • z) q ∈ (𝒴.chart y).source :=
      fun s hs => (hball' s hs _ ht).1
    have hne : ∀ᶠ s : ℂ in 𝓝 0, ∀ k, k ≠ i → 𝒴.localEqn y k (A.act (s • z) q) ≠ 0 := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k = i
      · exact Eventually.of_forall fun s h => absurd hk h
      have h2 := (A.line_differentiableAt y k z q (hs1 0 (Metric.mem_ball_self hδ))).continuousAt
      have h3 : 𝒴.localEqn y k (A.act ((0 : ℂ) • z) q) ≠ 0 := by
        rw [zero_smul, A.zero]
        by_cases hyk : y ∈ 𝒴.comp k
        · rw [heq k hyk, map_smul, hw k hyk]
          simpa [hk] using ht0'
        · simp [SncModel.localEqn, hyk]
      exact (h2.eventually_ne h3).mono fun s hs _ => hs
    have hzero : (fun s : ℂ => 𝒴.localEqn y i (A.act (s • z) q)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hne, Metric.ball_mem_nhds 0 hδ] with s h2 hs
      have h3 := (𝒴.central_iff hc (hs1 s hs)).1 (A.central hqc _)
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h3
      have h4 : 𝒴.localEqn y k (A.act (s • z) q) = 0 := by
        by_contra h5
        exact pow_ne_zero _ h5 hk
      by_cases hki : k = i
      · subst hki; exact h4
      · exact absurd h4 (h2 k hki)
    have han : AnalyticOnNhd ℂ (fun s : ℂ => 𝒴.localEqn y i (A.act (s • z) q))
        (Metric.ball 0 δ) :=
      DifferentiableOn.analyticOnNhd (fun s hs =>
        (A.line_differentiableAt y i z q (hs1 s hs)).differentiableWithinAt) Metric.isOpen_ball
    intro s hs
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ) hzero hs
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  have hs0 : A.act (s • z) y ∈ (𝒴.chart y).source := by
    simpa [pt_zero] using (hball' s hs 0 (Metric.mem_ball_self hδ)).1
  rw [← 𝒴.localEqn_eq_zero_iff hc i hs0]
  have hlim : Tendsto (fun t : ℂ => 𝒴.localEqn y i (A.act (s • z) (𝒴.pt y (t • w)))) (𝓝[≠] 0)
      (𝓝 (𝒴.localEqn y i (A.act (s • z) y))) :=
    ((𝒴.localEqn_contMDiffAt y i hs0).continuousAt.tendsto.comp
      (((A.continuous_right (s • z)).tendsto y).comp
        ((𝒴.pt_tendsto y).comp (line_tendsto w)))).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (key.mono fun t ht => (ht s hs).symm))

/-- The action preserves each component of the central fibre. -/
private theorem mem_comp (z : ℂ) {i : 𝒴.ι} {y : 𝒴.Y} (hy : y ∈ 𝒴.comp i) :
    A.act z y ∈ 𝒴.comp i := by
  have hT : IsClopen {s : ℂ | A.act (s • z) y ∈ 𝒴.comp i} := by
    have hline : Continuous fun s : ℂ => A.act (s • z) y :=
      A.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      have hc := A.central (𝒴.comp_subset i y hy) (s • z)
      have h1 : ∀ᶠ s' in 𝓝 s, A.act (s' • z) y ∈ (𝒴.chart (A.act (s • z) y)).source :=
        hline.continuousAt.eventually_mem
          ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
      filter_upwards [h1] with s' hs' hmem
      exact hs ((𝒴.mem_comp_iff _ hc i _ hs').1 hmem).1
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      have h2 : Tendsto (fun s' : ℂ => s' - s) (𝓝 s) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (f := fun s' : ℂ => s' - s) s
      filter_upwards [h2.eventually (A.eventually_mem_comp z hs)] with s' hs'
      rwa [← A.add, ← add_smul, sub_add_cancel] at hs'
  have h1 : (1 : ℂ) ∈ {s : ℂ | A.act (s • z) y ∈ 𝒴.comp i} := by
    rw [hT.eq_univ ⟨0, by simpa [A.zero] using hy⟩]
    trivial
  simpa using h1

open SncModel in
/-- The action multiplies the local equation of a component by a holomorphic function. -/
private theorem exists_factor (z : ℂ) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) :
    ∃ u : ℂ × 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 (z, y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ u p) ∧
        ∀ᶠ p in 𝓝 (z, y),
          𝒴.localEqn (A.act z y) i (A.act p.1 p.2) = u p * 𝒴.localEqn y i p.2 := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hc1 := A.central hc z
  let P : ℂ × (E × ℂ) → ℂ := fun a =>
    𝒴.localEqn (A.act z y) i (A.act a.1 (𝒴.pt y a.2))
  let l : ℂ × (E × ℂ) →L[ℂ] ℂ := (𝒴.eqn y i).comp (ContinuousLinearMap.snd ℂ _ _)
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have hsnd : Tendsto (fun a : ℂ × (E × ℂ) => a.2) (𝓝 (z, 0)) (𝓝 0) :=
    continuous_snd.tendsto _
  have ht : Tendsto (fun a : ℂ × (E × ℂ) => (a.1, 𝒴.pt y a.2)) (𝓝 (z, 0)) (𝓝 (z, y)) :=
    (continuous_fst.tendsto (z, (0 : E × ℂ))).prodMk_nhds ((𝒴.pt_tendsto y).comp hsnd)
  have hsrc : ∀ᶠ p : ℂ × 𝒴.Y in 𝓝 (z, y),
      A.act p.1 p.2 ∈ (𝒴.chart (A.act z y)).source :=
    (A.continuous.tendsto (z, y)).eventually
      ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
  have hP : ∀ᶠ a in 𝓝 (z, (0 : E × ℂ)), DifferentiableAt ℂ P a := by
    filter_upwards [ht.eventually hsrc, hsnd.eventually (𝒴.eventually_pt y)] with a h1 h2
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ × (E × ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞
        (fun a : ℂ × (E × ℂ) => (a.1, 𝒴.pt y a.2)) a :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (ContMDiffAt.comp (g := 𝒴.pt y) (f := Prod.snd) a h2.2.2 contDiff_snd.contMDiff.contMDiffAt)
    have h4 := ContMDiffAt.comp a (A.holo.contMDiffAt (x := (a.1, 𝒴.pt y a.2))) h3
    exact (ContMDiffAt.comp a (𝒴.localEqn_contMDiffAt (A.act z y) i h1)
      h4).contDiffAt.differentiableAt (by simp)
  have hPa : AnalyticAt ℂ P (z, 0) := DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {a | DifferentiableAt ℂ P a}) (fun a ha => ha.differentiableWithinAt) hP
  have h0 : ∀ᶠ a in 𝓝 (z, (0 : E × ℂ)), l a = 0 → P a = 0 := by
    filter_upwards [ht.eventually hsrc, hsnd.eventually (𝒴.eventually_pt y),
      hsnd.eventually (𝒴.eventually_localEqn_pt y)] with a h1 h2 h3 h4
    have h5 : 𝒴.pt y a.2 ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_eq_zero_iff hc i h2.1, h3 i hy]
      exact h4
    exact (𝒴.localEqn_eq_zero_iff hc1 i h1).2 (A.mem_comp _ h5)
  obtain ⟨g, hg, hfac⟩ := exists_division (l := l) (v₁ := (0, w)) (by simp [l, hw i hy])
    (by simp [l]) hPa h0
  let κ : ℂ × 𝒴.Y → ℂ × (E × ℂ) := fun p =>
    (p.1, 𝒴.chart y p.2 - 𝒴.chart y y)
  have hκ : ∀ᶠ p : ℂ × 𝒴.Y in 𝓝 (z, y), p.2 ∈ (𝒴.chart y).source :=
    (continuous_snd.tendsto (z, y)).eventually
      ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2)
  have hκs : ∀ p : ℂ × 𝒴.Y, p.2 ∈ (𝒴.chart y).source →
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ × (E × ℂ)) ∞ κ p := by
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun q => 𝒴.chart y q - 𝒴.chart y y) p.2 :=
      ContMDiffAt.comp p.2 (I' := 𝓘(ℂ, E × ℂ)) (g := fun v : E × ℂ => v - 𝒴.chart y y)
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
        (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem y).1 hp)
    exact contMDiffAt_fst.prodMk_space (ContMDiffAt.comp p h1 contMDiffAt_snd)
  have hκt : Tendsto κ (𝓝 (z, y)) (𝓝 (z, 0)) := by
    have h1 := (hκs (z, y) (𝒴.chart_mem y).2).continuousAt.tendsto
    simpa [κ] using h1
  refine ⟨g ∘ κ, ?_, ?_⟩
  · filter_upwards [hκ, hκt.eventually hg.eventually_analyticAt] with p h1 h2
    exact ContMDiffAt.comp p h2.contDiffAt.contMDiffAt (hκs p h1)
  · filter_upwards [hκ, hκt.eventually hfac] with p h1 h2
    have h3 : P (κ p) = 𝒴.localEqn (A.act z y) i (A.act p.1 p.2) := by
      simp only [P, κ]
      rw [𝒴.pt_chart y h1]
    rw [← h3, h2]
    simp [l, κ, SncModel.localEqn, hy]

/-- The action multiplies the local equation of a component by a nonvanishing holomorphic function. -/
private theorem exists_unit_localEqn (z : ℂ) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) :
    ∃ u : ℂ × 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 (z, y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ u p) ∧ u (z, y) ≠ 0 ∧
        ∀ᶠ p in 𝓝 (z, y),
          𝒴.localEqn (A.act z y) i (A.act p.1 p.2) = u p * 𝒴.localEqn y i p.2 := by
  by_cases hyi : y ∈ 𝒴.comp i
  swap
  · have h1 : A.act z y ∉ 𝒴.comp i := fun h => hyi (by
      simpa [← A.add, A.zero] using A.mem_comp (-z) h)
    exact ⟨fun _ => 1, Eventually.of_forall fun p => contMDiffAt_const, one_ne_zero,
      Eventually.of_forall fun p => by simp [SncModel.localEqn, hyi, h1]⟩
  obtain ⟨u, hu, hfac⟩ := A.exists_factor z hyi
  obtain ⟨v, hv, hvfac⟩ := A.exists_factor (-z) (A.mem_comp z hyi)
  have hback : A.act (-z) (A.act z y) = y := by simp [← A.add, A.zero]
  rw [hback] at hvfac
  refine ⟨u, hu, ?_, hfac⟩
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hy fun _ => 1
  have hl : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 0) :=
    (SncModel.line_tendsto w).mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun t : ℂ => 𝒴.pt y (t • w)) (𝓝[≠] 0) (𝓝 y) := (𝒴.pt_tendsto y).comp hl
  have h1 : Tendsto (fun t : ℂ => (z, 𝒴.pt y (t • w))) (𝓝[≠] 0) (𝓝 (z, y)) :=
    tendsto_const_nhds.prodMk_nhds hq
  have h2 : Tendsto (fun t : ℂ => (-z, A.act z (𝒴.pt y (t • w)))) (𝓝[≠] 0)
      (𝓝 (-z, A.act z y)) :=
    tendsto_const_nhds.prodMk_nhds (((A.continuous_right z).tendsto y).comp hq)
  have h3 : Tendsto (fun t : ℂ => v (-z, A.act z (𝒴.pt y (t • w))) * u (z, 𝒴.pt y (t • w)))
      (𝓝[≠] 0) (𝓝 (v (-z, A.act z y) * u (z, y))) :=
    (hv.self_of_nhds.continuousAt.tendsto.comp h2).mul
      (hu.self_of_nhds.continuousAt.tendsto.comp h1)
  have h4 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      1 = v (-z, A.act z (𝒴.pt y (t • w))) * u (z, 𝒴.pt y (t • w)) := by
    filter_upwards [h1.eventually hfac, h2.eventually hvfac,
      hl.eventually (𝒴.eventually_localEqn_pt y), self_mem_nhdsWithin] with t a1 a2 a3 a4
    have a5 : 𝒴.localEqn y i (𝒴.pt y (t • w)) = t := by
      rw [a3 i hyi, map_smul, hw i hyi]
      simp
    rw [← A.add, neg_add_cancel, A.zero, a5, a1, a5] at a2
    have a6 : t ≠ 0 := a4
    refine mul_right_cancel₀ a6 ?_
    rw [one_mul, mul_assoc]
    exact a2
  have h5 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' h4)
  intro h6
  rw [h6, mul_zero] at h5
  exact zero_ne_one h5

end LineAct

end Action

/-! ### Potentials of vertical divisors along an action -/

/-- A function that has smooth extensions near every point extends smoothly from a dense set. -/
private theorem exists_contMDiff_extension {F H W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace W] [ChartedSpace H W]
    {S : Set W} (hS : Dense S) {f : W → ℝ}
    (h : ∀ x, ∃ f₀ : W → ℝ, (∀ᶠ p in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₀ p) ∧
      ∀ᶠ p in 𝓝 x, p ∈ S → f p = f₀ p) :
    ∃ G : W → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ G ∧ ∀ p ∈ S, G p = f p := by
  have key : ∀ x, ∃ f₀ : W → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₀ x ∧ extendFrom S f =ᶠ[𝓝 x] f₀ ∧
      (x ∈ S → f x = f₀ x) := fun x => by
    obtain ⟨f₀, h1, h2⟩ := h x
    refine ⟨f₀, h1.self_of_nhds, ?_, h2.self_of_nhds⟩
    filter_upwards [h1, eventually_eventually_nhds.2 h2] with p hp1 hp2
    refine extendFrom_eq (hS p) ((hp1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hp2] with q hq1 hq2
    exact (hq2 hq1).symm
  refine ⟨extendFrom S f, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨f₀, h1, h2, -⟩ := key x
    exact h1.congr_of_eventuallyEq h2
  · obtain ⟨f₀, -, h2, h3⟩ := key x
    rw [h2.self_of_nhds, h3 hx]

private theorem contDiffAt_log_norm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) z :=
  (contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)

section Potential

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SncModel

variable (𝒴 : SncModel E M)

private theorem logDiv_eq (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem localEqn_ne_zero {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) : 𝒴.localEqn y i p ≠ 0 := fun h =>
  hc (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hy i hp).1 h))

private theorem eventually_source (y : 𝒴.Y) : ∀ᶠ p in 𝓝 y, p ∈ (𝒴.chart y).source :=
  (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2

/-- The function `g` has the singularities `-∑ d_i log |z_i|` along the central fibre. -/
private structure HasSing (g : 𝒴.Y → ℝ) (d : 𝒴.ι → ℝ) : Prop where
  off : ∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G
  near : ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
    ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p

private theorem isOpen_noncentral : IsOpen {y | ¬𝒴.Central y} :=
  isOpen_compl_iff.2 ((isClosed_singleton (x := ((0 : ℂ) : OnePoint ℂ))).preimage 𝒴.base_continuous)

variable {𝒴}

private theorem HasSing.add {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (hg : 𝒴.HasSing g d) (h : SmoothFun (E × ℂ) 𝒴.Y) :
    𝒴.HasSing (fun p => g p + h p) d where
  off y hy := by
    obtain ⟨G, hG⟩ := hg.off y hy
    exact ⟨G + h, by filter_upwards [hG] with p hp; rw [hp]; rfl⟩
  near y hy := by
    obtain ⟨G, hG⟩ := hg.near y hy
    refine ⟨G + h, ?_⟩
    filter_upwards [hG] with p hp hc
    rw [hp hc]
    change _ = G p + h p - _
    ring

end SncModel

open SncModel

/-- The real curve `t ↦ act t p` in the total space. -/
private theorem LineAct.real_contMDiff {𝒴 : SncModel E M} (A : LineAct 𝒴) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, E × ℂ) ∞ fun p : ℝ × 𝒴.Y => A.act (p.1 : ℂ) p.2 := by
  have h1 := A.holo.restrictScalars ℝ
  rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
    modelWithCornersSelf_restrictScalars] at h1
  exact h1.comp ((Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The change of the potential along an action extends smoothly over the central fibre. -/
private theorem exists_cocycle {𝒴 : SncModel E M} (A : LineAct 𝒴) {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hg : 𝒴.HasSing g d) : ∃ H : ℝ × 𝒴.Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, ℝ) ∞ H ∧
        ∀ (t : ℝ) p, ¬𝒴.Central p → H (t, p) = g (A.act t p) - g p := by
  have hS : Dense {q : ℝ × 𝒴.Y | ¬𝒴.Central q.2} := by
    have h4 : {q : ℝ × 𝒴.Y | ¬𝒴.Central q.2} = Prod.snd ⁻¹' {y | ¬𝒴.Central y} := rfl
    rw [h4]
    exact 𝒴.dense_not_central.preimage isOpenMap_snd
  have hloc : ∀ x : ℝ × 𝒴.Y, ∃ f₀ : ℝ × 𝒴.Y → ℝ,
      (∀ᶠ p in 𝓝 x, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, ℝ) ∞ f₀ p) ∧
        ∀ᶠ p in 𝓝 x, p ∈ {q : ℝ × 𝒴.Y | ¬𝒴.Central q.2} →
          g (A.act (p.1 : ℂ) p.2) - g p.2 = f₀ p := by
    rintro ⟨t, y⟩
    have hact : Tendsto (fun q : ℝ × 𝒴.Y => A.act (q.1 : ℂ) q.2) (𝓝 (t, y)) (𝓝 (A.act t y)) :=
      A.real_contMDiff.continuous.tendsto (t, y)
    have hsnd : Tendsto (fun q : ℝ × 𝒴.Y => q.2) (𝓝 (t, y)) (𝓝 y) := continuous_snd.tendsto _
    have hGs : ∀ (G G' : SmoothFun (E × ℂ) 𝒴.Y),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × 𝒴.Y => G' (A.act (q.1 : ℂ) q.2) - G q.2 := fun G G' =>
      (G'.contMDiff.comp A.real_contMDiff).sub (G.contMDiff.comp contMDiff_snd)
    by_cases hy : 𝒴.Central y
    swap
    · obtain ⟨G, hG⟩ := hg.off y hy
      obtain ⟨G', hG'⟩ := hg.off _ (A.noncentral t y hy)
      refine ⟨_, Eventually.of_forall fun q => (hGs G G').contMDiffAt, ?_⟩
      filter_upwards [hact.eventually hG', hsnd.eventually hG] with q h1 h2 _
      rw [h1, h2]
    · have hy' : 𝒴.Central (A.act t y) := A.central hy t
      obtain ⟨G, hG⟩ := hg.near y hy
      obtain ⟨G', hG'⟩ := hg.near _ hy'
      choose u hu hu0 hfac using fun i => A.exists_unit_localEqn (t : ℂ) hy i
      have hcast : Tendsto (fun q : ℝ × 𝒴.Y => ((q.1 : ℂ), q.2)) (𝓝 (t, y)) (𝓝 ((t : ℂ), y)) :=
        ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).tendsto (t, y)
      have hne : ∀ᶠ q : ℝ × 𝒴.Y in 𝓝 (t, y), ∀ i, u i ((q.1 : ℂ), q.2) ≠ 0 :=
        eventually_all.2 fun i =>
          hcast.eventually ((hu i).self_of_nhds.continuousAt.eventually_ne (hu0 i))
      refine ⟨fun q => G' (A.act (q.1 : ℂ) q.2) - G q.2 -
        ∑ i, d i * Real.log ‖u i ((q.1 : ℂ), q.2)‖, ?_, ?_⟩
      · filter_upwards [eventually_all.2 fun i => hcast.eventually (hu i), hne] with q h1 h2
        refine (hGs G G').contMDiffAt.sub ?_
        refine contMDiffAt_finsetSum fun i _ => contMDiffAt_const.mul ?_
        have h3 := (h1 i).restrictScalars ℝ
        rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
          modelWithCornersSelf_restrictScalars] at h3
        have h4 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E × ℂ)) ∞
            fun q : ℝ × 𝒴.Y => ((q.1 : ℂ), q.2) :=
          (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
        exact (contDiffAt_log_norm (h2 i)).contMDiffAt.comp q (h3.comp q h4.contMDiffAt)
      · filter_upwards [hact.eventually hG', hsnd.eventually hG, hne, hsnd.eventually
          (𝒴.eventually_source y), eventually_all.2 fun i => hcast.eventually (hfac i)]
          with q h1 h2 h3 h4 h5 hc
        have hc' : ¬𝒴.Central q.2 := hc
        change g (A.act (q.1 : ℂ) q.2) - g q.2 = _
        rw [h1 (A.noncentral _ _ hc'), h2 hc', logDiv_eq, logDiv_eq]
        have h6 : ∀ i, d i * Real.log ‖𝒴.localEqn (A.act t y) i (A.act (q.1 : ℂ) q.2)‖ =
            d i * Real.log ‖u i ((q.1 : ℂ), q.2)‖ + d i * Real.log ‖𝒴.localEqn y i q.2‖ := fun i => by
          rw [h5 i, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h3 i))
            (norm_ne_zero_iff.2 (𝒴.localEqn_ne_zero hy i h4 hc')), mul_add]
        simp only [h6, Finset.sum_add_distrib]
        ring
  obtain ⟨H, h1, h2⟩ := exists_contMDiff_extension (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) hS hloc
  exact ⟨H, h1, fun t p hp => h2 (t, p) hp⟩

end Potential

/-! ### Averages of potentials over circles -/

section Holo

variable {E E' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E') ∞ N] in
private theorem contMDiff_real {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
  simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ

/-- The real differential of a map between complex manifolds, read on the model spaces. -/
private def rd (E E' : Type*) {M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    (f : M → N) (x : M) (v : E) : E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v

private theorem rd_I {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (x : M) (v : E) :
    rd E E' f x (Complex.I • v) = Complex.I • rd E E' f x v := by
  have h := (hf.mdifferentiableAt (x := x) (by simp)).mfderiv_ofComplexManifold_apply v
  have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x v
  have h2 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E') (M := N) (f x) (rd E E' f x v)
  unfold rd at h2 ⊢
  rw [← h1]
  exact h.trans h2

private theorem rd_comp {E'' N' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [TopologicalSpace N']
    [ChartedSpace E'' N'] {g : N → N'} {f : M → N} (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (x : M) (v : E) :
    rd E E'' (fun y => g (f y)) x v = rd E' E'' g (f x) (rd E E' f x v) := by
  have h := mfderiv_comp x (hg.mdifferentiableAt (x := f x) (by simp))
    (hf.mdifferentiableAt (x := x) (by simp))
  unfold rd
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') (g ∘ f) x v = _
  rw [h]; rfl

private theorem rd_id (x : M) (v : E) : rd E E (fun y : M => y) x v = v := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x v = v
  rw [mfderiv_id]; rfl

private theorem eval₂_mpullback_rd {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (φ : SmoothTwoForm 𝓘(ℝ, E') N) (x : M) (v w : E) :
    (SmoothForm.mpullback f hf φ).eval₂ x v w = φ.eval₂ (f x) (rd E E' f x v) (rd E E' f x w) :=
  SmoothForm.eval₂_mpullback f hf φ x v w

/-- The form `dd^c` is natural under holomorphic maps, at one point. -/
private theorem ddc_comp {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (φ : SmoothFun E' N)
    {ψ : SmoothFun E M} {x : M} (hψ : ψ =ᶠ[𝓝 x] fun y => φ (f y)) (v w : E) :
    (ddc ψ).eval₂ x v w = (ddc φ).eval₂ (f x) (rd E E' f x v) (rd E E' f x w) := by
  have h1 := mpullback_realIDelDelBar hf φ
  have h2 := realIDelDelBar_congr (u := ψ) (w := φ.comp ⟨f, contMDiff_real hf⟩) hψ v w
  rw [ddc_eval, ddc_eval, h2, ← h1]
  exact congrArg _ (eval₂_mpullback_rd (contMDiff_real hf) (realIDelDelBar E' φ) x v w)

private theorem ddc_add (u w : SmoothFun E M) : ddc (u + w) = ddc u + ddc w := by
  simp only [ddc, map_add, smul_add]

private theorem ddc_sub (u w : SmoothFun E M) : ddc (u - w) = ddc u - ddc w := by
  simp only [ddc, map_sub, smul_sub]

private theorem ddc_smul (c : ℝ) (u : SmoothFun E M) : ddc (c • u) = c • ddc u := by
  simp only [ddc, map_smul]; rw [smul_comm]

private theorem ev_add (φ ψ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (v w : E) :
    (φ + ψ).eval₂ x v w = φ.eval₂ x v w + ψ.eval₂ x v w := SmoothBundleForm.eval₂_add φ ψ x v w

private theorem ev_sub (φ ψ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (v w : E) :
    (φ - ψ).eval₂ x v w = φ.eval₂ x v w - ψ.eval₂ x v w := SmoothBundleForm.eval₂_sub φ ψ x v w

private theorem ev_smul (c : ℝ) (ψ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (v w : E) :
    (c • ψ).eval₂ x v w = c * ψ.eval₂ x v w := SmoothForm.eval₂_smul c ψ x v w

/-- Two forms that agree on a dense set are equal. -/
private theorem form_ext_dense [T2Space M] {S : Set M} (hS : Dense S) {φ ψ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : ∀ x ∈ S, ∀ v w : E, φ.eval₂ x v w = ψ.eval₂ x v w) : φ = ψ :=
  SmoothBundleForm.eq_of_forall_mem_dense hS fun x hx =>
    SmoothBundleForm.apply_eq_of_eval₂_eq fun v w => h x hx v w

end Holo

section Average

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {𝒴 : SncModel E M}

open SncModel

namespace LineAct

variable (A : LineAct 𝒴)

private theorem holo_right (t : ℂ) : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (A.act t) :=
  A.holo.comp (contMDiff_const.prodMk contMDiff_id)

/-- The differential of the action at time `t`. -/
private def dact (t : ℂ) (y : 𝒴.Y) (w : E × ℂ) : E × ℂ := rd (E × ℂ) (E × ℂ) (A.act t) y w

private theorem dact_neg (t : ℂ) (y : 𝒴.Y) (w : E × ℂ) : A.dact (-t) (A.act t y) (A.dact t y w) = w := by
  have h := rd_comp (contMDiff_real (A.holo_right (-t))) (contMDiff_real (A.holo_right t)) y w
  have h2 : (fun q => A.act (-t) (A.act t q)) = fun q => q := funext fun q => A.act_neg t q
  rw [h2, rd_id] at h
  exact h.symm

private theorem dact_ne_zero (t : ℂ) (y : 𝒴.Y) {w : E × ℂ} (hw : w ≠ 0) : A.dact t y w ≠ 0 := by
  intro h
  have h1 := A.dact_neg t y w
  rw [h] at h1
  apply hw
  rw [← h1]
  exact map_zero (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (A.act (-t)) (A.act t y))

private theorem dact_I (t : ℂ) (y : 𝒴.Y) (w : E × ℂ) :
    A.dact t y (Complex.I • w) = Complex.I • A.dact t y w := rd_I (A.holo_right t) y w

end LineAct

/-- The form `θ` is `dd^c g` away from the central fibre. -/
private def IsDdc (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g : 𝒴.Y → ℝ) : Prop :=
  ∀ y, ¬𝒴.Central y → ∀ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G →
    ∀ a b : E × ℂ, θ.eval₂ y a b = (ddc G).eval₂ y a b

private theorem IsDdc.add {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} (h : IsDdc θ g)
    (u : SmoothFun (E × ℂ) 𝒴.Y) : IsDdc (θ + ddc u) fun p => g p + u p := by
  intro y hy G hG a b
  have h1 : g =ᶠ[𝓝 y] (G - u : SmoothFun (E × ℂ) 𝒴.Y) := by
    filter_upwards [hG] with p hp
    change g p = G p - u p
    rw [← hp]; ring
  rw [ev_add, h y hy _ h1 a b, ddc_sub, ev_sub]
  ring

/-- The pullback of `θ` under the action differs from `θ` by `dd^c` of the change of the potential. -/
private theorem eval₂_dact (A : LineAct 𝒴) {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hg : 𝒴.HasSing g d) (hθ : IsDdc θ g) (t : ℂ) {u : SmoothFun (E × ℂ) 𝒴.Y}
    (hu : ∀ p, ¬𝒴.Central p → u p = g (A.act t p) - g p) (y : 𝒴.Y) (a b : E × ℂ) :
    θ.eval₂ (A.act t y) (A.dact t y a) (A.dact t y b) = (θ + ddc u).eval₂ y a b := by
  have h : SmoothForm.mpullback (A.act t) (contMDiff_real (A.holo_right t)) θ = θ + ddc u := by
    refine form_ext_dense 𝒴.dense_not_central fun x hx v w => ?_
    have hx' : ¬𝒴.Central x := hx
    obtain ⟨G, hG⟩ := hg.off x hx'
    obtain ⟨G', hG'⟩ := hg.off _ (A.noncentral t x hx')
    have h1 : (G + u : SmoothFun (E × ℂ) 𝒴.Y) =ᶠ[𝓝 x] fun p => G' (A.act t p) := by
      filter_upwards [hG, (A.continuous_right t).continuousAt.eventually hG',
        𝒴.isOpen_noncentral.mem_nhds hx'] with p h1 h2 h3
      change G p + u p = _
      rw [hu p h3, h2, h1]; ring
    rw [eval₂_mpullback_rd, hθ _ (A.noncentral t x hx') G' hG', ← ddc_comp (A.holo_right t) G' h1,
      ddc_add, ev_add, ev_add, hθ x hx' G hG]
  rw [← h, eval₂_mpullback_rd]
  rfl

/-- The average of a potential over a circle of the action. -/
private theorem exists_average (A : LineAct 𝒴) (hA : ∀ y, A.act 1 y = y)
    {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hg : 𝒴.HasSing g d) (hθ : IsDdc θ g) {K : 𝒴.Y → E × ℂ → Prop}
    (hK : ∀ (t : ℝ) y w, K y w → K (A.act t y) (A.dact t y w))
    (hneg : ∀ y w, w ≠ 0 → K y w → θ.eval₂ y w (Complex.I • w : E × ℂ) < 0) :
    ∃ h : SmoothFun (E × ℂ) 𝒴.Y,
      (∀ y w, w ≠ 0 → K y w → (θ + ddc h).eval₂ y w (Complex.I • w : E × ℂ) < 0) ∧
      (∀ (t : ℝ) p, ¬𝒴.Central p → g (A.act t p) + h (A.act t p) = g p + h p) ∧
      ∀ B : LineAct 𝒴, (∀ s t y, B.act s (A.act t y) = A.act t (B.act s y)) →
        (∀ (t : ℝ) p, ¬𝒴.Central p → g (B.act t p) = g p) →
          ∀ (t : ℝ) p, ¬𝒴.Central p → g (B.act t p) + h (B.act t p) = g p + h p := by
  obtain ⟨H, hH, hHg⟩ := exists_cocycle A hg
  let φ : ℝ → SmoothFun (E × ℂ) 𝒴.Y := fun t =>
    ⟨fun p => H (t, p), hH.comp (contMDiff_const.prodMk contMDiff_id)⟩
  let h : SmoothFun (E × ℂ) 𝒴.Y :=
    ⟨fun p => ∫ t in (0 : ℝ)..1, H (t, p), contMDiff_intervalIntegral_manifold hH 1⟩
  have hcont : ∀ p, Continuous fun t : ℝ => H (t, p) := fun p =>
    hH.continuous.comp (continuous_id.prodMk continuous_const)
  have havg : ∀ p, ¬𝒴.Central p → g p + h p = ∫ t in (0 : ℝ)..1, g (A.act (t : ℂ) p) := fun p hp => by
    have h1 : ∀ t : ℝ, g (A.act (t : ℂ) p) = H (t, p) + g p := fun t => by rw [hHg t p hp]; ring
    simp only [h1]
    rw [intervalIntegral.integral_add ((hcont p).intervalIntegrable 0 1) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    exact add_comm _ _
  refine ⟨h, fun y w hw hKw => ?_, fun t p hp => ?_, fun B hB hgB t p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := realIDelDelBar_intervalIntegral hH 1 (Φ := h) (fun _ => rfl) (φ := φ)
      (fun _ _ => rfl) y w (Complex.I • w)
    have h3 : ∀ t : ℝ, θ.eval₂ y w (Complex.I • w : E × ℂ) +
        (Real.pi)⁻¹ * (realIDelDelBar (E × ℂ) (φ t)).eval₂ y w (Complex.I • w : E × ℂ) < 0 := fun t => by
      have h4 := eval₂_dact A hg hθ (t : ℂ) (u := φ t) (fun p hp => hHg t p hp) y w (Complex.I • w)
      rw [ev_add, ddc_eval, A.dact_I] at h4
      rw [← h4]
      exact hneg _ _ (A.dact_ne_zero t y hw) (hK t y w hKw)
    have h5 : (θ + ddc h).eval₂ y w (Complex.I • w : E × ℂ) = ∫ t in (0 : ℝ)..1,
        (θ.eval₂ y w (Complex.I • w : E × ℂ) +
          (Real.pi)⁻¹ * (realIDelDelBar (E × ℂ) (φ t)).eval₂ y w (Complex.I • w : E × ℂ)) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (h2.const_mul _),
        intervalIntegral.integral_const_mul, ← h1, ev_add, ddc_eval]
      simp
    have h6 := intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_const.add (h2.const_mul (Real.pi)⁻¹)).neg) (fun t _ => neg_pos.2 (h3 t))
      (zero_lt_one' ℝ)
    rw [h5]
    simp only [Pi.neg_apply, Pi.add_apply, intervalIntegral.integral_neg] at h6
    linarith
  · rw [havg p hp, havg _ (A.noncentral _ _ hp)]
    have hper : Function.Periodic (fun s : ℝ => g (A.act (s : ℂ) p)) 1 := fun s => by
      simp only [Complex.ofReal_add, Complex.ofReal_one, A.add, hA]
    have h1 : ∀ s : ℝ, g (A.act (s : ℂ) (A.act (t : ℂ) p)) =
        (fun s : ℝ => g (A.act (s : ℂ) p)) (s + t) := fun s => by
      simp only [Complex.ofReal_add, A.add]
    simp only [h1]
    rw [intervalIntegral.integral_comp_add_right (fun s : ℝ => g (A.act (s : ℂ) p)) t]
    have h2 := hper.intervalIntegral_add_eq t 0
    rw [zero_add] at h2
    rw [zero_add, add_comm 1 t]
    exact h2
  · rw [havg p hp, havg _ (B.noncentral _ _ hp)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    change g (A.act (s : ℂ) (B.act (t : ℂ) p)) = g (A.act (s : ℂ) p)
    rw [← hB, hgB t _ (A.noncentral _ _ hp)]

/-- The average over finitely many commuting circles. -/
private theorem exists_average_finset {κ : Type*} (A : κ → LineAct 𝒴) (hA : ∀ i y, (A i).act 1 y = y)
    (hcomm : ∀ i j s t y, (A i).act s ((A j).act t y) = (A j).act t ((A i).act s y))
    {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hg : 𝒴.HasSing g d) (hθ : IsDdc θ g) {K : 𝒴.Y → E × ℂ → Prop}
    (hK : ∀ i (t : ℝ) y w, K y w → K ((A i).act t y) ((A i).dact t y w))
    (hneg : ∀ y w, w ≠ 0 → K y w → θ.eval₂ y w (Complex.I • w : E × ℂ) < 0) (s : Finset κ) :
    ∃ h : SmoothFun (E × ℂ) 𝒴.Y,
      (∀ y w, w ≠ 0 → K y w → (θ + ddc h).eval₂ y w (Complex.I • w : E × ℂ) < 0) ∧
      ∀ i ∈ s, ∀ (t : ℝ) p, ¬𝒴.Central p → g ((A i).act t p) + h ((A i).act t p) = g p + h p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun y w hw hKw => ?_, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    have h0 : ddc (0 : SmoothFun (E × ℂ) 𝒴.Y) = 0 := by simp only [ddc, map_zero, smul_zero]
    rw [h0, add_zero]
    exact hneg y w hw hKw
  | insert i s hi ih =>
    obtain ⟨h, h1, h2⟩ := ih
    obtain ⟨h', h1', h2', h3'⟩ := exists_average (A i) (hA i) (hg.add h) (hθ.add h) (hK i) h1
    have hsum : ∀ p, (h + h' : SmoothFun (E × ℂ) 𝒴.Y) p = h p + h' p := fun p => rfl
    refine ⟨h + h', fun y w hw hKw => ?_, fun j hj t p hp => ?_⟩
    · have h4 := h1' y w hw hKw
      rwa [add_assoc, ← ddc_add] at h4
    · rw [hsum, hsum, ← add_assoc, ← add_assoc]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h2' t p hp
      · exact h3' (A j) (fun s t y => hcomm j i s t y) (h2 j hj) t p hp

end Average

/-! ### The actions on the models -/

section Models

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

private theorem SncModel.not_central_point (𝒴 : SncModel E M) (x : M) (l : ℂ) :
    ¬𝒴.Central (𝒴.point x l) := by
  unfold SncModel.Central
  rw [𝒴.base_point]
  by_cases hl : l = 0
  · simp [hl]
  · rw [if_neg hl]
    intro h
    exact inv_ne_zero hl (OnePoint.coe_injective h)

private theorem SncModel.exists_point (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ∃ x l, y = 𝒴.point x l := ⟨_, _, (𝒴.point_eq y hy).symm⟩

namespace Model

variable (𝒴 : Model D)

private theorem lift_continuous (z : Fin r → ℂ) (s : ℂ) : Continuous (𝒴.lift z s) :=
  𝒴.lift_holomorphic.continuous.comp (Continuous.prodMk_right (z, s))

private theorem ext_point {X : Type*} [TopologicalSpace X] [T2Space X] {a b : 𝒴.Y → X} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ x l, a (𝒴.point x l) = b (𝒴.point x l)) (y : 𝒴.Y) : a y = b y := by
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central ha hb fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.exists_point hy
  exact h x l

private theorem lift_zero (y : 𝒴.Y) : 𝒴.lift 0 0 y = y :=
  𝒴.ext_point (𝒴.lift_continuous 0 0) continuous_id (fun x l => by
    simp [𝒴.lift_point, D.T.act_zero]) y

private theorem lift_add (z z' : Fin r → ℂ) (s s' : ℂ) (y : 𝒴.Y) :
    𝒴.lift (z + z') (s + s') y = 𝒴.lift z s (𝒴.lift z' s' y) :=
  𝒴.ext_point (𝒴.lift_continuous _ _) ((𝒴.lift_continuous z s).comp (𝒴.lift_continuous z' s'))
    (fun x l => by
      simp only [𝒴.lift_point, D.T.act_add, Function.comp_apply]
      rw [neg_add, Complex.exp_add, mul_assoc]) y

private theorem lift_noncentral (z : Fin r → ℂ) (s : ℂ) (y : 𝒴.Y) (hy : ¬𝒴.Central y) :
    ¬𝒴.Central (𝒴.lift z s y) := by
  obtain ⟨x, l, rfl⟩ := 𝒴.exists_point hy
  rw [𝒴.lift_point]
  exact 𝒴.not_central_point _ _

/-- The action of `ℂ` in the direction `(v, c)` of the complex torus times `ℂ`. -/
private def dirAct (v : Fin r → ℂ) (c : ℂ) : LineAct 𝒴.toSncModel where
  act t := 𝒴.lift (t • v) (t * c)
  holo := by
    have h1 : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, Fin r → ℂ).prod 𝓘(ℂ, ℂ)) ∞ fun t : ℂ => (t • v, t * c) :=
      (contDiff_id.smul contDiff_const).contMDiff.prodMk (contDiff_id.mul contDiff_const).contMDiff
    exact 𝒴.lift_holomorphic.comp ((h1.comp contMDiff_fst).prodMk contMDiff_snd)
  zero y := by rw [zero_smul, zero_mul, 𝒴.lift_zero]
  add s t y := by rw [add_smul, add_mul, 𝒴.lift_add]
  noncentral t y hy := 𝒴.lift_noncentral _ _ y hy

private theorem dirAct_act (v : Fin r → ℂ) (c t : ℂ) (y : 𝒴.Y) :
    (𝒴.dirAct v c).act t y = 𝒴.lift (t • v) (t * c) y := rfl

private theorem dirAct_comm (v v' : Fin r → ℂ) (c c' s t : ℂ) (y : 𝒴.Y) :
    (𝒴.dirAct v c).act s ((𝒴.dirAct v' c').act t y) =
      (𝒴.dirAct v' c').act t ((𝒴.dirAct v c).act s y) := by
  simp only [dirAct_act]
  rw [← 𝒴.lift_add, ← 𝒴.lift_add, add_comm (s • v), add_comm (s * c)]

/-- The generators of the compact torus times the circle. -/
private def circle : Option (Fin r) → LineAct 𝒴.toSncModel
  | none => 𝒴.dirAct 0 (2 * Real.pi * Complex.I)
  | some i => 𝒴.dirAct (Pi.single i 1) 0

private theorem circle_one (i : Option (Fin r)) (y : 𝒴.Y) : (𝒴.circle i).act 1 y = y := by
  cases i with
  | none =>
    change 𝒴.lift ((1 : ℂ) • 0) (1 * (2 * Real.pi * Complex.I)) y = y
    refine 𝒴.ext_point (𝒴.lift_continuous _ _) continuous_id (fun x l => ?_) y
    rw [𝒴.lift_point, smul_zero, D.T.act_zero, one_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    simp
  | some i =>
    change 𝒴.lift ((1 : ℂ) • Pi.single i 1) (1 * 0) y = y
    refine 𝒴.ext_point (𝒴.lift_continuous _ _) continuous_id (fun x l => ?_) y
    have h : ((1 : ℂ) • Pi.single i 1 : Fin r → ℂ) = fun j => ((Pi.single i 1 : Fin r → ℤ) j : ℂ) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [𝒴.lift_point, h, D.T.periodic]
    simp

private theorem circle_comm (i j : Option (Fin r)) (s t : ℂ) (y : 𝒴.Y) :
    (𝒴.circle i).act s ((𝒴.circle j).act t y) = (𝒴.circle j).act t ((𝒴.circle i).act s y) := by
  cases i <;> cases j <;> exact 𝒴.dirAct_comm _ _ _ _ _ _ _

/-- Invariance under the generators gives invariance under the compact torus times the circle. -/
private theorem invariant_lift {g : 𝒴.Y → ℝ} (h : ∀ (i : Option (Fin r)) (t : ℝ) p, ¬𝒴.Central p →
    g ((𝒴.circle i).act t p) = g p) (a : Fin r → ℝ) (b : ℝ) (p : 𝒴.Y) (hp : ¬𝒴.Central p) :
    g (𝒴.lift (fun i => a i) (Complex.I * b) p) = g p := by
  have h1 : ∀ p, ¬𝒴.Central p → g (𝒴.lift (∑ i, (a i : ℂ) • Pi.single i 1) 0 p) = g p := by
    have key : ∀ s : Finset (Fin r), ∀ p, ¬𝒴.Central p →
        g (𝒴.lift (∑ i ∈ s, (a i : ℂ) • Pi.single i 1) 0 p) = g p := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro p _; rw [Finset.sum_empty, 𝒴.lift_zero]
      | insert i s hi ih =>
        intro p hp
        have h2 := 𝒴.lift_add ((a i : ℂ) • Pi.single i 1) (∑ j ∈ s, (a j : ℂ) • Pi.single j 1) 0 0 p
        rw [add_zero] at h2
        rw [Finset.sum_insert hi, h2]
        have h3 := h (some i) (a i) _ (𝒴.lift_noncentral (∑ j ∈ s, (a j : ℂ) • Pi.single j 1) 0 p hp)
        have h4 : (𝒴.circle (some i)).act (a i : ℂ) = 𝒴.lift ((a i : ℂ) • Pi.single i 1) 0 := by
          funext q
          change 𝒴.lift ((a i : ℂ) • Pi.single i 1) ((a i : ℂ) * 0) q = _
          rw [mul_zero]
        rw [h4] at h3
        rw [h3, ih p hp]
    exact key Finset.univ
  have h2 : (∑ i, (a i : ℂ) • Pi.single i 1 : Fin r → ℂ) = fun i => (a i : ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h2] at h1
  have h3 := 𝒴.lift_add (fun i => (a i : ℂ)) 0 0 (Complex.I * b) p
  rw [add_zero, zero_add] at h3
  rw [h3, h1 _ (𝒴.lift_noncentral _ _ p hp)]
  have h4 := h none (b / (2 * Real.pi)) p hp
  have h5 : (𝒴.circle none).act ((b / (2 * Real.pi) : ℝ) : ℂ) = 𝒴.lift 0 (Complex.I * b) := by
    funext q
    change 𝒴.lift (((b / (2 * Real.pi) : ℝ) : ℂ) • 0) (((b / (2 * Real.pi) : ℝ) : ℂ) *
      (2 * Real.pi * Complex.I)) q = _
    have h6 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [smul_zero]
    congr 1
    push_cast
    field_simp
  rwa [h5] at h4

end Model

end Models

/-! ### Complex and real differentials -/

section Real

variable {E E' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

private theorem rd_eq_complex {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (x : M) (v : E) :
    rd E E' f x v = (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x v : E') := by
  exact MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ
    (hf.mdifferentiableAt (x := x) (by simp)) v

end Real

/-! ### The moment function of an invariant potential -/

/-- The computation behind the moment equation, in a chart. -/
private theorem flat_moment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℝ} {ξ : F → F}
    {x₀ : F} (hg : ContDiffAt ℝ ∞ g x₀) (hξ : ContDiffAt ℂ ∞ ξ x₀)
    (h0 : ∀ᶠ x in 𝓝 x₀, fderiv ℝ g x (ξ x) = 0) (w : F) :
    fderiv ℝ (fun x => fderiv ℝ g x (Complex.I • ξ x)) x₀ w =
      fderiv ℝ (fderiv ℝ g) x₀ w (Complex.I • ξ x₀) -
        fderiv ℝ (fderiv ℝ g) x₀ (ξ x₀) (Complex.I • w) := by
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) x₀ :=
    (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hξc : HasFDerivAt ξ (fderiv ℂ ξ x₀) x₀ := (hξ.differentiableAt (by simp)).hasFDerivAt
  have hξr : HasFDerivAt ξ ((fderiv ℂ ξ x₀).restrictScalars ℝ) x₀ := hξc.restrictScalars ℝ
  have h1 := hg2.hasFDerivAt.clm_apply hξr
  have h2 := hg2.hasFDerivAt.clm_apply ((hξc.const_smul Complex.I).restrictScalars ℝ)
  have h3 : HasFDerivAt (fun x => fderiv ℝ g x (ξ x)) (0 : F →L[ℝ] ℝ) x₀ :=
    (hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq h0
  have h4 := congrArg (fun L : F →L[ℝ] ℝ => L (Complex.I • w)) (h1.unique h3)
  have h5 := congrArg (fun L : F →L[ℝ] ℝ => L w) h2.fderiv
  have hsym : fderiv ℝ (fderiv ℝ g) x₀ (Complex.I • w) (ξ x₀) =
      fderiv ℝ (fderiv ℝ g) x₀ (ξ x₀) (Complex.I • w) :=
    (hg.of_le (m := 2) (by simp)).isSymmSndFDerivAt (by simp) _ _
  have h6 : fderiv ℝ g x₀ (fderiv ℂ ξ x₀ (Complex.I • w)) +
      fderiv ℝ (fderiv ℝ g) x₀ (Complex.I • w) (ξ x₀) = 0 := h4
  have h7 : fderiv ℝ (fun x => fderiv ℝ g x (Complex.I • ξ x)) x₀ w =
      fderiv ℝ g x₀ (Complex.I • fderiv ℂ ξ x₀ w) +
        fderiv ℝ (fderiv ℝ g) x₀ w (Complex.I • ξ x₀) := h5
  rw [map_smul, hsym] at h6
  rw [h7]
  linarith

section Moment

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {𝒴 : SncModel E M}

open SncModel

namespace LineAct

variable (A : LineAct 𝒴)

/-- The generating field of the action. -/
private def vel (y : 𝒴.Y) : E × ℂ :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) (fun t : ℝ => A.act (t : ℂ) y) 0 (1 : ℝ)

private theorem curve_contMDiff (y : 𝒴.Y) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) ∞ fun t : ℝ => A.act (t : ℂ) y :=
  A.real_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The generating field is smooth. -/
private theorem vel_contMDiff : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ).tangent ∞
    fun y : 𝒴.Y => (⟨y, A.vel y⟩ : TangentBundle 𝓘(ℝ, E × ℂ) 𝒴.Y) := by
  let Ψ : ℝ × 𝒴.Y → 𝒴.Y := fun p => A.act (p.1 : ℂ) p.2
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, E × ℂ) ∞ Ψ := A.real_contMDiff
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)).tangent 𝓘(ℝ, E × ℂ).tangent ∞
      (tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, E × ℂ) Ψ) :=
    hΨ.contMDiff_tangentMap (by simp)
  let σ : 𝒴.Y → TangentBundle 𝓘(ℝ, ℝ) ℝ × TangentBundle 𝓘(ℝ, E × ℂ) 𝒴.Y := fun y =>
    (⟨0, (1 : ℝ)⟩, ⟨y, 0⟩)
  have h2 : ContMDiff 𝓘(ℝ, E × ℂ) (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, E × ℂ).tangent) ∞ σ :=
    contMDiff_const.prodMk (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E × ℂ) : 𝒴.Y → Type _))
  have h3 := h1.comp (contMDiff_equivTangentBundleProd_symm.comp h2)
  refine h3.congr fun y => ?_
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) (fun t : ℝ => A.act (t : ℂ) y) 0 =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, E × ℂ) Ψ (0, y)).comp
        (ContinuousLinearMap.inl ℝ ℝ (E × ℂ)) := by
    have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) (fun t : ℝ => (t, y)) 0
        (ContinuousLinearMap.inl ℝ ℝ (E × ℂ)) := (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const y _)
    exact ((hΨ.mdifferentiableAt (x := (0, y)) (by simp)).hasMFDerivAt.comp (0 : ℝ) h5).mfderiv
  have h6 : A.vel y = (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, E × ℂ) Ψ (0, y)
      ((1 : ℝ), (0 : E × ℂ)) : E × ℂ) := by
    unfold vel; rw [h4]; rfl
  have h7 : A.act ((0 : ℝ) : ℂ) y = y := by rw [Complex.ofReal_zero, A.zero]
  have h8 : ∀ (q : 𝒴.Y) (v : E × ℂ), q = y →
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E × ℂ) 𝒴.Y) = ⟨y, v⟩ := by rintro q v rfl; rfl
  rw [h6]
  exact (h8 _ _ h7).symm

end LineAct

end Moment

section Moment

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {𝒴 : SncModel E M}

open SncModel

/-- The derivative of a curve in a manifold, read in the preferred chart at its starting point. -/
private theorem hasDerivAt_chart_curve {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace F Y] {c : ℝ → Y}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0) {y : Y} (h0 : c 0 = y) :
    HasDerivAt (fun t => extChartAt 𝓘(ℝ, F) y (c t))
      (show F from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0 (1 : ℝ)) 0 := by
  subst h0
  have h := hc.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
    hasFDerivWithinAt_univ, id_eq] at h
  exact h.hasDerivAt

/-- The time direction at time zero is a smooth section over the total space. -/
private theorem timeSection_contMDiff : ContMDiff 𝓘(ℝ, E × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)).tangent ∞
    fun y : 𝒴.Y => (⟨((0 : ℝ), y), ((1 : ℝ), (0 : E × ℂ))⟩ :
      TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) (ℝ × 𝒴.Y)) := by
  let σ : 𝒴.Y → TangentBundle 𝓘(ℝ, ℝ) ℝ × TangentBundle 𝓘(ℝ, E × ℂ) 𝒴.Y := fun y =>
    (⟨0, (1 : ℝ)⟩, ⟨y, 0⟩)
  have h2 : ContMDiff 𝓘(ℝ, E × ℂ) (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, E × ℂ).tangent) ∞ σ :=
    contMDiff_const.prodMk (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E × ℂ) : 𝒴.Y → Type _))
  exact contMDiff_equivTangentBundleProd_symm.comp h2

/-- The derivative in the parameter at time zero is a smooth function. -/
private theorem deriv_time_contMDiff {H : ℝ × 𝒴.Y → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, ℝ) ∞ H) :
    ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ fun y : 𝒴.Y => deriv (fun t : ℝ => H (t, y)) 0 := by
  have h1 := (hH.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp (timeSection_contMDiff (𝒴 := 𝒴))
  refine h1.congr fun y => ?_
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) (fun t : ℝ => (t, y)) 0
      (ContinuousLinearMap.inl ℝ ℝ (E × ℂ)) := (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const y _)
  have h6 := (hH.mdifferentiableAt (x := ((0 : ℝ), y)) (by simp)).hasMFDerivAt.comp (0 : ℝ) h5
  let L : ℝ →L[ℝ] ℝ := (show (ℝ × (E × ℂ)) →L[ℝ] ℝ from
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × ℂ)) 𝓘(ℝ, ℝ) H (0, y)).comp (ContinuousLinearMap.inl ℝ ℝ (E × ℂ))
  have h7 : HasFDerivAt (fun t : ℝ => H (t, y)) L 0 := hasMFDerivAt_iff_hasFDerivAt.1 h6
  exact h7.hasDerivAt.deriv

/-- The action in the imaginary time. -/
private def LineAct.rot (A : LineAct 𝒴) : LineAct 𝒴 where
  act t := A.act (t * Complex.I)
  holo := A.holo.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd)
  zero y := by rw [zero_mul, A.zero]
  add s t y := by rw [add_mul, A.add]
  noncentral t y hy := A.noncentral _ y hy

/-- **The moment function.** For a potential that is invariant under the real times of an action, the
function `d^c g (field)` extends smoothly over the central fibre and is a moment function of the form. -/
private theorem exists_moment (A : LineAct 𝒴) {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ}
    {d : 𝒴.ι → ℝ} (hg : 𝒴.HasSing g d) (hθ : IsDdc θ g)
    (hinv : ∀ (t : ℝ) p, ¬𝒴.Central p → g (A.act t p) = g p) :
    ∃ q : SmoothFun (E × ℂ) 𝒴.Y,
      (∀ y, ¬𝒴.Central y → ∀ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G →
        q y = dcAt G y (A.vel y)) ∧
      ∀ y (w : E × ℂ), mvfderiv 𝓘(ℝ, E × ℂ) q y w = -θ.eval₂ y (A.vel y) w := by
  obtain ⟨H, hH, hHg⟩ := exists_cocycle A.rot hg
  let q : SmoothFun (E × ℂ) 𝒴.Y :=
    ⟨fun y => -(2 * Real.pi)⁻¹ * deriv (fun t : ℝ => H (t, y)) 0,
      contMDiff_const.mul (deriv_time_contMDiff hH)⟩
  have key : ∀ y₀, ¬𝒴.Central y₀ → ∀ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y₀] G →
      q y₀ = dcAt G y₀ (A.vel y₀) ∧
        ∀ w : E × ℂ, mvfderiv 𝓘(ℝ, E × ℂ) q y₀ w = -θ.eval₂ y₀ (A.vel y₀) w := by
    intro y₀ hy₀ G hG
    set e := extChartAt 𝓘(ℝ, E × ℂ) y₀ with he
    set x₀ : E × ℂ := e y₀ with hx₀
    have hsrc : e.source ∈ 𝓝 y₀ := extChartAt_source_mem_nhds y₀
    have htgt : e.target ∈ 𝓝 x₀ := extChartAt_target_mem_nhds y₀
    have hinv₀ : e.symm x₀ = y₀ := extChartAt_to_inv y₀
    have hsymm : Tendsto e.symm (𝓝 x₀) (𝓝 y₀) := by
      have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E × ℂ)) y₀).tendsto
      rwa [extChartAt_to_inv] at h3
    let ψ : ℂ × (E × ℂ) → E × ℂ := fun a => e (A.act a.1 (e.symm a.2))
    have hψ : ContDiffAt ℂ ∞ ψ (0, x₀) := by
      have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ e.symm x₀ :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E × ℂ)) y₀).contMDiffAt htgt
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ × (E × ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞
          (fun a : ℂ × (E × ℂ) => (a.1, e.symm a.2)) (0, x₀) :=
        contDiff_fst.contMDiff.contMDiffAt.prodMk
          (ContMDiffAt.comp (g := e.symm) (f := Prod.snd) (0, x₀) h1
            contDiff_snd.contMDiff.contMDiffAt)
      have h3 := A.holo.contMDiffAt.comp ((0 : ℂ), x₀) h2
      have h4 : A.act 0 (e.symm x₀) = y₀ := by rw [hinv₀, A.zero]
      have h5 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ e (A.act 0 (e.symm x₀)) := by
        rw [h4]; exact contMDiffAt_extChartAt (I := 𝓘(ℂ, E × ℂ))
      exact (h5.comp ((0 : ℂ), x₀) h3).contDiffAt
    let ξ : E × ℂ → E × ℂ := fun x => fderiv ℂ ψ (0, x) (1, 0)
    have hpair : ContDiff ℂ ∞ fun x : E × ℂ => ((0 : ℂ), x) := contDiff_const.prodMk contDiff_id
    have hξ : ContDiffAt ℂ ∞ ξ x₀ := by
      have h1 : ContDiffAt ℂ ∞ (fderiv ℂ ψ) (0, x₀) := hψ.fderiv_right (by simp)
      exact (h1.comp x₀ hpair.contDiffAt).clm_apply contDiffAt_const
    have hψd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ ψ (0, x) := by
      have h1 : ∀ᶠ a in 𝓝 ((0 : ℂ), x₀), DifferentiableAt ℂ ψ a :=
        ((hψ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun a ha =>
          ha.differentiableAt one_ne_zero
      exact hpair.continuous.continuousAt.eventually h1
    have hgc : ContDiffOn ℝ ∞ (flat G y₀) e.target :=
      contMDiffOn_iff_contDiffOn.1 (G.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀))
    have hgood : ∀ᶠ x in 𝓝 x₀, x ∈ e.target ∧ DifferentiableAt ℂ ψ (0, x) ∧
        DifferentiableAt ℝ (flat G y₀) x ∧ ¬𝒴.Central (e.symm x) ∧
          ∀ᶠ p in 𝓝 (e.symm x), p ∈ e.source ∧ g p = G p := by
      filter_upwards [htgt, eventually_eventually_nhds.2 htgt, hψd,
        hsymm.eventually (𝒴.isOpen_noncentral.mem_nhds hy₀),
        hsymm.eventually (eventually_eventually_nhds.2
          ((show ∀ᶠ p in 𝓝 y₀, p ∈ e.source from hsrc).and hG))] with x h1 h2 h3 h4 h5
      exact ⟨h1, h3, ((hgc x h1).contDiffAt h2).differentiableAt (by simp), h4, h5⟩
    have hline : ∀ x, x ∈ e.target ∧ DifferentiableAt ℂ ψ (0, x) ∧
        DifferentiableAt ℝ (flat G y₀) x ∧ ¬𝒴.Central (e.symm x) ∧
          (∀ᶠ p in 𝓝 (e.symm x), p ∈ e.source ∧ g p = G p) → ∀ ζ : ℂ,
        HasDerivAt (fun t : ℝ => g (A.act (t * ζ) (e.symm x)))
          (fderiv ℝ (flat G y₀) x (ζ • ξ x)) 0 := by
      rintro x ⟨h1, h2, h3, h4, h5⟩ ζ
      have hψ0 : ψ (0, x) = x := by
        change e (A.act 0 (e.symm x)) = x
        rw [A.zero, e.right_inv h1]
      have h6 : HasDerivAt (fun t : ℝ => (((t : ℂ) * ζ, x) : ℂ × (E × ℂ))) (ζ, 0) 0 := by
        have h7 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ζ
        exact h7.prodMk (hasDerivAt_const _ _)
      have h7 : HasDerivAt (fun t : ℝ => ψ ((t : ℂ) * ζ, x)) (ζ • ξ x) 0 := by
        have h8 : HasFDerivAt ψ ((fderiv ℂ ψ (0, x)).restrictScalars ℝ)
            (((0 : ℝ) : ℂ) * ζ, x) := by
          rw [Complex.ofReal_zero, zero_mul]; exact h2.hasFDerivAt.restrictScalars ℝ
        have h9 := h8.comp_hasDerivAt (0 : ℝ) h6
        have h10 : ((ζ, 0) : ℂ × (E × ℂ)) = ζ • ((1, 0) : ℂ × (E × ℂ)) := by simp
        rw [h10] at h9
        have h11 : ((fderiv ℂ ψ (0, x)).restrictScalars ℝ) (ζ • ((1, 0) : ℂ × (E × ℂ))) = ζ • ξ x :=
          map_smul (fderiv ℂ ψ (0, x)) ζ _
        rwa [h11] at h9
      have h8 : HasFDerivAt (flat G y₀) (fderiv ℝ (flat G y₀) x) (ψ (((0 : ℝ) : ℂ) * ζ, x)) := by
        rw [Complex.ofReal_zero, zero_mul, hψ0]; exact h3.hasFDerivAt
      refine (h8.comp_hasDerivAt (0 : ℝ) h7).congr_of_eventuallyEq ?_
      have h9 : Tendsto (fun t : ℝ => A.act ((t : ℂ) * ζ) (e.symm x)) (𝓝 0) (𝓝 (e.symm x)) := by
        have h10 : Continuous fun t : ℝ => A.act ((t : ℂ) * ζ) (e.symm x) :=
          A.continuous.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const)
        have h11 := h10.tendsto 0
        rwa [Complex.ofReal_zero, zero_mul, A.zero] at h11
      filter_upwards [h9.eventually h5] with t ht
      change g _ = G (e.symm (e (A.act ((t : ℂ) * ζ) (e.symm x))))
      rw [e.left_inv ht.1, ht.2]
    have hzero : ∀ᶠ x in 𝓝 x₀, fderiv ℝ (flat G y₀) x (ξ x) = 0 := by
      filter_upwards [hgood] with x hx
      have h1 := hline x hx 1
      rw [one_smul] at h1
      have h2 : (fun t : ℝ => g (A.act (t * 1) (e.symm x))) = fun _ => g (e.symm x) := by
        funext t; rw [mul_one, hinv t _ hx.2.2.2.1]
      rw [h2] at h1
      exact h1.unique (hasDerivAt_const _ _)
    have hq : ∀ᶠ x in 𝓝 x₀, q (e.symm x) =
        -(2 * Real.pi)⁻¹ * fderiv ℝ (flat G y₀) x (Complex.I • ξ x) := by
      filter_upwards [hgood] with x hx
      have h1 := (hline x hx Complex.I).sub_const (g (e.symm x))
      have h2 : (fun t : ℝ => H (t, e.symm x)) =
          fun t : ℝ => g (A.act (t * Complex.I) (e.symm x)) - g (e.symm x) :=
        funext fun t => hHg t _ hx.2.2.2.1
      change -(2 * Real.pi)⁻¹ * deriv (fun t : ℝ => H (t, e.symm x)) 0 = _
      rw [h2, h1.deriv]
    have hvel : A.vel y₀ = ξ x₀ := by
      have h1 := hasDerivAt_chart_curve
        ((A.curve_contMDiff y₀).mdifferentiableAt (x := (0 : ℝ)) (by simp)) (y := y₀)
        (by rw [Complex.ofReal_zero, A.zero])
      have h6 : HasDerivAt (fun t : ℝ => (((t : ℂ), x₀) : ℂ × (E × ℂ))) (1, 0) 0 :=
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).prodMk (hasDerivAt_const _ _)
      have h8 : HasFDerivAt ψ ((fderiv ℂ ψ (0, x₀)).restrictScalars ℝ) (((0 : ℝ) : ℂ), x₀) := by
        rw [Complex.ofReal_zero]
        exact (hψ.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
      have h9 := h8.comp_hasDerivAt (0 : ℝ) h6
      have h10 : (ψ ∘ fun t : ℝ => (((t : ℂ), x₀) : ℂ × (E × ℂ))) = fun t : ℝ => e (A.act (t : ℂ) y₀) := by
        funext t
        change e (A.act (t : ℂ) (e.symm x₀)) = _
        rw [hinv₀]
      rw [h10] at h9
      exact h1.unique h9
    have hgcx : ContDiffAt ℝ ∞ (flat G y₀) x₀ := (hgc x₀ (mem_of_mem_nhds htgt)).contDiffAt htgt
    refine ⟨?_, fun w => ?_⟩
    · have h1 := hq.self_of_nhds
      rw [hinv₀] at h1
      rw [h1, dcAt, hvel]
      congr 1
      exact (DFunLike.congr_fun (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := 𝓘(ℝ, E × ℂ))
        (f := G) (x := y₀)) (Complex.I • ξ x₀)).symm
    · have h1 : mvfderiv 𝓘(ℝ, E × ℂ) q y₀ w = fderiv ℝ (q ∘ e.symm) x₀ w :=
        DFunLike.congr_fun (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := 𝓘(ℝ, E × ℂ))
          (f := q) (x := y₀)) w
      have h2 : (q ∘ e.symm) =ᶠ[𝓝 x₀]
          fun x => -(2 * Real.pi)⁻¹ * fderiv ℝ (flat G y₀) x (Complex.I • ξ x) := hq
      have h3 : DifferentiableAt ℝ (fun x => fderiv ℝ (flat G y₀) x (Complex.I • ξ x)) x₀ :=
        ((hgcx.fderiv_right (m := 1) (by simp)).clm_apply
          ((hξ.const_smul Complex.I).restrict_scalars ℝ |>.of_le (by simp))).differentiableAt
            one_ne_zero
      rw [h1, h2.fderiv_eq, fderiv_const_mul h3]
      change -(2 * Real.pi)⁻¹ * fderiv ℝ (fun x => fderiv ℝ (flat G y₀) x (Complex.I • ξ x)) x₀ w = _
      rw [flat_moment hgcx hξ hzero w, hθ y₀ hy₀ G hG, ddc_eval, realIDelDelBar_eval_flat, hvel]
      field_simp
      rfl
  refine ⟨q, fun y hy G hG => (key y hy G hG).1, fun y w => ?_⟩
  obtain ⟨W, hW, hWy⟩ := FiberBundle.exists_contMDiff_section_eq (I := 𝓘(ℝ, E × ℂ))
    (F := E × ℂ) (V := (TangentSpace 𝓘(ℝ, E × ℂ) : 𝒴.Y → Type _)) ∞ (x := y) w
  have h1 : Continuous fun p => mvfderiv 𝓘(ℝ, E × ℂ) q p (W p) :=
    ((q.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hW).continuous
  have h2 : Continuous fun p => -θ.eval₂ p (A.vel p) (W p) :=
    (SmoothForm.contMDiff_apply θ A.vel_contMDiff hW).continuous.neg
  have h3 : ∀ p ∈ {p | ¬𝒴.Central p}, mvfderiv 𝓘(ℝ, E × ℂ) q p (W p) =
      -θ.eval₂ p (A.vel p) (W p) := fun p hp => by
    obtain ⟨G, hG⟩ := hg.off p hp
    exact (key p hp G hG).2 (W p)
  have h4 := congrFun (Continuous.ext_on 𝒴.dense_not_central h1 h2 h3) y
  simp only [hWy] at h4
  exact h4

end Moment

/-! ### Positivity of a small perturbation -/

section Positivity

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private theorem eventually_forall_compact {X Z : Type*} [TopologicalSpace Z] {l : Filter X} {K : Set Z}
    (hK : IsCompact K) {P : X → Z → Prop} (hP : ∀ y ∈ K, ∀ᶠ z : X × Z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  simp only [← eventually_iSup, ← hK.prod_nhdsSet_eq_biSup] at hP
  exact hP.curry.mono fun _ h => h.self_of_nhdsSet

/-- The values of a form are continuous if the tangent spaces near `y` are identified by the preferred
chart at `y`. -/
private theorem exists_local_frame₂ (y : Y) : ∃ T : Y → F ≃ₗ[ℝ] F,
    (∀ᶠ p in 𝓝 y, ∀ v, T p (Complex.I • v) = Complex.I • T p v) ∧
      ∀ φ : SmoothTwoForm 𝓘(ℝ, F) Y, ∀ v : F × F, ContinuousAt
        (fun a : Y × (F × F) => φ.eval₂ a.1 (T a.1 a.2.1) (T a.1 a.2.2)) (y, v) := by
  classical
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  let e := extChartAt 𝓘(ℝ, F) y
  have hsrc : ∀ᶠ p in 𝓝 y, p ∈ e.source := extChartAt_source_mem_nhds y
  let T : Y → F ≃ₗ[ℝ] F := fun p => if hp : p ∈ e.source then
    { toFun := tangentCoordChange 𝓘(ℝ, F) y p p
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := tangentCoordChange 𝓘(ℝ, F) p y p
      left_inv := fun v => by
        rw [tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩, tangentCoordChange_self hp]
      right_inv := fun v => by
        rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hp⟩, mem_extChartAt_source p⟩,
          tangentCoordChange_self (mem_extChartAt_source p)] }
    else LinearEquiv.refl ℝ F
  have hTp : ∀ p, p ∈ e.source → ∀ v, T p v = tangentCoordChange 𝓘(ℝ, F) y p p v := fun p hp v => by
    simp only [T]; rw [dif_pos hp]; rfl
  refine ⟨T, ?_, fun φ v => ?_⟩
  · filter_upwards [hsrc] with p hp v
    rw [hTp p hp, hTp p hp]
    have hinter : p ∈ (chartAt F y).source ∩ (chartAt F p).source :=
      ⟨by simpa [e] using hp, mem_chart_source F p⟩
    simpa only [modelWithCornersSelf_restrictScalars] using
      𝓘(ℂ, F).tangentCoordChange_smul ℝ hinter Complex.I v
  · have h1 : ContinuousAt (fun a : Y × (F × F) => RoughForm.inChartAt φ.val y (e a.1)) (y, v) := by
      have h2 : ContDiffOn ℝ ∞ (RoughForm.inChartAt φ.val y) e.target := by
        simpa only [(isOpen_extChartAt_target (I := 𝓘(ℝ, F)) y).interior_eq] using
          φ.isSmoothForm.contDiffOn_inChartAt_interior_target y
      have h3 : ContinuousAt (RoughForm.inChartAt φ.val y) (e y) :=
        h2.continuousOn.continuousAt (extChartAt_target_mem_nhds y)
      have h4 : ContinuousAt (fun a : Y × (F × F) => e a.1) (y, v) :=
        ContinuousAt.comp (g := e) (f := Prod.fst) (continuousAt_extChartAt y) continuousAt_fst
      exact ContinuousAt.comp (g := RoughForm.inChartAt φ.val y)
        (f := fun a : Y × (F × F) => e a.1) h3 h4
    have h2 : ContinuousAt (fun a : Y × (F × F) => ![a.2.1, a.2.2]) (y, v) := by
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact continuousAt_snd.fst
      · exact continuousAt_snd.snd
    refine (h1.eval h2).congr ?_
    filter_upwards [continuousAt_fst.eventually hsrc] with a ha
    rw [RoughForm.inChartAt_chart_apply _ y ha]
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_apply φ a.1 (T a.1 a.2.1) (T a.1 a.2.2)).symm
    congr 1
    funext i
    fin_cases i
    · exact (hTp a.1 ha a.2.1).symm
    · exact (hTp a.1 ha a.2.2).symm

/-- The value of a form on a complex line, with the tangent spaces near `y` identified by the
preferred chart at `y`. -/
private theorem exists_local_frame (y : Y) : ∃ T : Y → F ≃ₗ[ℝ] F,
    (∀ᶠ p in 𝓝 y, ∀ v, T p (Complex.I • v) = Complex.I • T p v) ∧
      ∀ φ : SmoothTwoForm 𝓘(ℝ, F) Y, ∀ v : F, ContinuousAt
        (fun a : Y × F => φ.eval₂ a.1 (T a.1 a.2) (T a.1 (Complex.I • a.2))) (y, v) := by
  obtain ⟨T, h1, h2⟩ := exists_local_frame₂ (F := F) y
  refine ⟨T, h1, fun φ v => ?_⟩
  have h3 : ContinuousAt (fun a : Y × F => (a.1, (a.2, Complex.I • a.2))) (y, v) :=
    continuousAt_fst.prodMk (continuousAt_snd.prodMk (continuousAt_snd.const_smul Complex.I))
  exact ContinuousAt.comp (g := fun a : Y × (F × F) => φ.eval₂ a.1 (T a.1 a.2.1) (T a.1 a.2.2))
    (f := fun a : Y × F => (a.1, (a.2, Complex.I • a.2))) (h2 φ (v, Complex.I • v)) h3

/-- A form that is invariant under `I` on a dense set is invariant under `I`. -/
private theorem invariant_of_dense {S : Set Y} (hS : Dense S) (φ : SmoothTwoForm 𝓘(ℝ, F) Y)
    (h : ∀ p ∈ S, ∀ v w : F, φ.eval₂ p (Complex.I • v : F) (Complex.I • w : F) = φ.eval₂ p v w) :
    φ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold F Y) := by
  refine SmoothTwoForm.invariant_iff.2 fun y (v : F) (w : F) => ?_
  have h0 : φ.eval₂ y (Complex.I • v : F) (Complex.I • w : F) = φ.eval₂ y v w := by
    obtain ⟨T, h1, h2⟩ := exists_local_frame₂ (F := F) y
    let v' : F := (T y).symm v
    let w' : F := (T y).symm w
    have hc : ∀ a b : F, Tendsto (fun p => φ.eval₂ p (T p a) (T p b)) (𝓝[S] y)
        (𝓝 (φ.eval₂ y (T y a) (T y b))) := fun a b => by
      have h3 : ContinuousAt (fun p : Y => (p, (a, b))) y := continuousAt_id.prodMk continuousAt_const
      exact (ContinuousAt.comp (g := fun a : Y × (F × F) => φ.eval₂ a.1 (T a.1 a.2.1) (T a.1 a.2.2))
        (f := fun p : Y => (p, (a, b))) (h2 φ (a, b)) h3).tendsto.mono_left nhdsWithin_le_nhds
    have : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hS y)
    have h4 := tendsto_nhds_unique (hc (Complex.I • v') (Complex.I • w')) ((hc v' w').congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with p hp hp1
      have h5 : T p (Complex.I • v') = Complex.I • T p v' := hp1 v'
      have h6 : T p (Complex.I • w') = Complex.I • T p w' := hp1 w'
      simp only [h5, h6]
      exact (h p hp _ _).symm))
    have h7 : T y v' = v := (T y).apply_symm_apply v
    have h8 : T y w' = w := (T y).apply_symm_apply w
    have h9 : T y (Complex.I • v') = Complex.I • v := by rw [h1.self_of_nhds, h7]
    have h10 : T y (Complex.I • w') = Complex.I • w := by rw [h1.self_of_nhds, h8]
    rw [h9, h10, h7, h8] at h4
    exact h4
  have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) (M := Y) y v
  have h2 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) (M := Y) y w
  exact (congrArg₂ (fun a b : F => φ.eval₂ y a b) h1 h2).trans h0

/-- If `A` is semipositive and `B` is positive where `A` vanishes, then `A + ε B` is positive for small
`ε > 0`. -/
private theorem exists_pos_perturbation [CompactSpace Y] (A B : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hA : ∀ y (w : F), 0 ≤ A.eval₂ y w (Complex.I • w : F))
    (hB : ∀ y (w : F), w ≠ 0 → A.eval₂ y w (Complex.I • w : F) = 0 →
      0 < B.eval₂ y w (Complex.I • w : F)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ y (w : F), w ≠ 0 →
      0 < A.eval₂ y w (Complex.I • w : F) + ε * B.eval₂ y w (Complex.I • w : F) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  -- near one point
  have hloc : ∀ y : Y, ∀ᶠ q : ℝ × Y in 𝓝[>] 0 ×ˢ 𝓝 y, ∀ w : F, w ≠ 0 →
      0 < A.eval₂ q.2 w (Complex.I • w : F) + q.1 * B.eval₂ q.2 w (Complex.I • w : F) := by
    intro y
    obtain ⟨T, hTI, hT⟩ := exists_local_frame (F := F) y
    let a : SmoothTwoForm 𝓘(ℝ, F) Y → Y × F → ℝ := fun φ x =>
      φ.eval₂ x.1 (T x.1 x.2) (T x.1 (Complex.I • x.2))
    have hsphere : ∀ v ∈ Metric.sphere (0 : F) 1, ∀ᶠ x : (ℝ × Y) × F in
        (𝓝[>] 0 ×ˢ 𝓝 y) ×ˢ 𝓝 v, 0 < a A (x.1.2, x.2) + x.1.1 * a B (x.1.2, x.2) := by
      intro v hv
      have hv0 : v ≠ 0 := by rintro rfl; simp at hv
      have hsnd : Tendsto (fun x : (ℝ × Y) × F => (x.1.2, x.2)) ((𝓝[>] 0 ×ˢ 𝓝 y) ×ˢ 𝓝 v)
          (𝓝 (y, v)) := by
        rw [nhds_prod_eq]
        exact (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
      have hfst : Tendsto (fun x : (ℝ × Y) × F => x.1.1) ((𝓝[>] 0 ×ˢ 𝓝 y) ×ˢ 𝓝 v) (𝓝[>] 0) :=
        tendsto_fst.comp tendsto_fst
      have hfst' := hfst.mono_right (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hposε : ∀ᶠ x : (ℝ × Y) × F in (𝓝[>] 0 ×ˢ 𝓝 y) ×ˢ 𝓝 v, 0 < x.1.1 :=
        hfst.eventually self_mem_nhdsWithin
      have hTIy := hTI.self_of_nhds
      have hAy : a A (y, v) = A.eval₂ y (T y v) (Complex.I • T y v : F) := by
        change A.eval₂ y (T y v) (T y (Complex.I • v)) = _
        rw [hTIy]
      have hBy : a B (y, v) = B.eval₂ y (T y v) (Complex.I • T y v : F) := by
        change B.eval₂ y (T y v) (T y (Complex.I • v)) = _
        rw [hTIy]
      have hTv : T y v ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hv0
      have hAn : ∀ᶠ x : (ℝ × Y) × F in (𝓝[>] 0 ×ˢ 𝓝 y) ×ˢ 𝓝 v, 0 ≤ a A (x.1.2, x.2) := by
        filter_upwards [(tendsto_snd.comp tendsto_fst : Tendsto (fun x : (ℝ × Y) × F => x.1.2)
          ((𝓝[>] 0 ×ˢ 𝓝 y) ×ˢ 𝓝 v) (𝓝 y)).eventually hTI] with x hx
        have hx' : T x.1.2 (Complex.I • x.2) = Complex.I • T x.1.2 x.2 := hx x.2
        change 0 ≤ A.eval₂ x.1.2 (T x.1.2 x.2) (T x.1.2 (Complex.I • x.2))
        rw [hx']
        exact hA _ _
      rcases (hA y (T y v)).eq_or_lt with h0 | h0
      · have h1 := hB y _ hTv h0.symm
        rw [← hBy] at h1
        filter_upwards [((hT B v).tendsto.comp hsnd).eventually (lt_mem_nhds h1), hAn, hposε]
          with x h2 h3 h4
        exact add_pos_of_nonneg_of_pos h3 (mul_pos h4 h2)
      · rw [← hAy] at h0
        have h1 : Tendsto (fun x : (ℝ × Y) × F => a A (x.1.2, x.2) + x.1.1 * a B (x.1.2, x.2))
            ((𝓝[>] 0 ×ˢ 𝓝 y) ×ˢ 𝓝 v) (𝓝 (a A (y, v) + 0 * a B (y, v))) :=
          ((hT A v).tendsto.comp hsnd).add (hfst'.mul ((hT B v).tendsto.comp hsnd))
        rw [zero_mul, add_zero] at h1
        exact h1.eventually (lt_mem_nhds h0)
    have hall : ∀ᶠ q : ℝ × Y in 𝓝[>] 0 ×ˢ 𝓝 y, ∀ v ∈ Metric.sphere (0 : F) 1,
        0 < a A (q.2, v) + q.1 * a B (q.2, v) :=
      eventually_forall_compact (isCompact_sphere (0 : F) 1)
        (P := fun (q : ℝ × Y) (v : F) => 0 < a A (q.2, v) + q.1 * a B (q.2, v)) hsphere
    filter_upwards [hall, (tendsto_snd : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 y)).eventually hTI]
      with q h1 h2 w hw
    let v : F := (T q.2).symm w
    have hv : v ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hw
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h3 := h1 (‖v‖⁻¹ • v) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have h4 : ∀ φ : SmoothTwoForm 𝓘(ℝ, F) Y, a φ (q.2, ‖v‖⁻¹ • v) =
        ‖v‖⁻¹ * (‖v‖⁻¹ * φ.eval₂ q.2 w (Complex.I • w : F)) := by
      intro φ
      have h5 : T q.2 (‖v‖⁻¹ • v) = ‖v‖⁻¹ • w := by
        rw [map_smul, (T q.2).apply_symm_apply]
      change φ.eval₂ q.2 (T q.2 (‖v‖⁻¹ • v)) (T q.2 (Complex.I • ‖v‖⁻¹ • v)) = _
      rw [h2, h5, smul_comm Complex.I]
      exact (SmoothBundleForm.eval₂_smul_left φ q.2 _ w _).trans
        (congrArg _ (SmoothBundleForm.eval₂_smul_right φ q.2 _ w _))
    rw [h4, h4] at h3
    have h5 : ‖v‖⁻¹ * (‖v‖⁻¹ * A.eval₂ q.2 w (Complex.I • w : F)) +
        q.1 * (‖v‖⁻¹ * (‖v‖⁻¹ * B.eval₂ q.2 w (Complex.I • w : F))) =
          (‖v‖⁻¹ * ‖v‖⁻¹) * (A.eval₂ q.2 w (Complex.I • w : F) +
            q.1 * B.eval₂ q.2 w (Complex.I • w : F)) := by ring
    rw [h5] at h3
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h3
  have hglob : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ (Set.univ : Set Y), ∀ w : F, w ≠ 0 →
      0 < A.eval₂ y w (Complex.I • w : F) + ε * B.eval₂ y w (Complex.I • w : F) :=
    eventually_forall_compact isCompact_univ (P := fun ε y => ∀ w : F, w ≠ 0 →
      0 < A.eval₂ y w (Complex.I • w : F) + ε * B.eval₂ y w (Complex.I • w : F)) fun y _ => hloc y
  obtain ⟨ε₀, h1, h2⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hglob
  exact ⟨ε₀, h1, fun ε h3 h4 y w hw => h2 ⟨h3, h4⟩ y (Set.mem_univ y) w hw⟩

end Positivity

/-! ### The growth of a potential near a reduced central fibre -/

section Growth

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {𝒴 : SncModel E M}

open SncModel

private theorem bddAbove_of_locally {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : Y → ℝ}
    (h : ∀ y, ∃ C, ∀ᶠ p in 𝓝 y, f p ≤ C) : ∃ C, 0 ≤ C ∧ ∀ p, f p ≤ C := by
  choose C hC using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {p | f p ≤ C y}) fun y _ => hC y
  refine ⟨∑ y ∈ t, |C y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p => ?_⟩
  obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
  have h1 : f p ≤ C y := hp
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) hy))

/-- A potential of a divisor with coefficients in `[0, c]` on a model with reduced central fibre is at
most `c s + C` in absolute value over `|τ| = e^{-s}`, `s ≥ 0`. -/
private theorem exists_growth (hred : 𝒴.IsReduced) {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hg : 𝒴.HasSing g d) : ∃ c C : ℝ, 0 ≤ c ∧ ∀ (s : ℝ), 0 ≤ s → ∀ x : M,
      |g (𝒴.point x (Real.exp s : ℂ))| ≤ c * s + C := by
  classical
  let c : ℝ := ∑ i, d i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hd i
  let τ : 𝒴.Y → ℂ := fun p => coordZero (𝒴.base p)
  let f : 𝒴.Y → ℝ := fun p => if 𝒴.Central p then 0 else |g p| - c * max 0 (-Real.log ‖τ p‖)
  obtain ⟨C, hC0, hC⟩ := bddAbove_of_locally (f := f) (by
    intro y
    by_cases hy : 𝒴.Central y
    · obtain ⟨G, hG⟩ := hg.near y hy
      refine ⟨|G y| + 1, ?_⟩
      have hsmall : ∀ᶠ p in 𝓝 y, ∀ i, y ∈ 𝒴.comp i → ‖𝒴.localEqn y i p‖ ≤ 1 := by
        refine eventually_all.2 fun i => ?_
        by_cases hi : y ∈ 𝒴.comp i
        · have h1 := (𝒴.localEqn_contMDiffAt y i (𝒴.chart_mem y).2).continuousAt.norm
          have h2 : ‖𝒴.localEqn y i y‖ < 1 := by rw [𝒴.localEqn_self hi]; simp
          filter_upwards [h1.eventually (gt_mem_nhds h2)] with p hp _
          exact hp.le
        · exact Eventually.of_forall fun p h => absurd h hi
      have hGc : ∀ᶠ p in 𝓝 y, |G p| ≤ |G y| + 1 :=
        (G.contMDiff.continuous.abs.continuousAt.eventually
          (gt_mem_nhds (lt_add_one |G y|))).mono fun p hp => hp.le
      filter_upwards [hG, hsmall, hGc, 𝒴.eventually_source y] with p h1 h2 h3 h4
      by_cases hp : 𝒴.Central p
      · simp only [f, if_pos hp]; positivity
      simp only [f, if_neg hp]
      have hle1 : ∀ i, ‖𝒴.localEqn y i p‖ ≤ 1 := fun i => by
        by_cases hi : y ∈ 𝒴.comp i
        · exact h2 i hi
        · simp [localEqn, hi]
      have hpos : ∀ i, 0 < ‖𝒴.localEqn y i p‖ := fun i =>
        norm_pos_iff.2 (𝒴.localEqn_ne_zero hy i h4 hp)
      have hlog : ∀ i, 0 ≤ -Real.log ‖𝒴.localEqn y i p‖ := fun i =>
        neg_nonneg.2 (Real.log_nonpos (hpos i).le (hle1 i))
      have hτ : -Real.log ‖τ p‖ = ∑ i, -Real.log ‖𝒴.localEqn y i p‖ := by
        have h5 : τ p = ∏ i, 𝒴.localEqn y i p := by
          change coordZero (𝒴.base p) = _
          rw [(𝒴.fibre_eq y hy p h4).2]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h, hred i]
        rw [h5, norm_prod, Real.log_prod fun i _ => (hpos i).ne', Finset.sum_neg_distrib]
      have hdiv : |𝒴.logDiv d y p| ≤ c * -Real.log ‖τ p‖ := by
        have h6 : 𝒴.logDiv d y p = -∑ i, d i * -Real.log ‖𝒴.localEqn y i p‖ := by
          rw [logDiv_eq, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h6, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (hlog i)), hτ,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hlog i)
        exact Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)
      have h7 : c * -Real.log ‖τ p‖ ≤ c * max 0 (-Real.log ‖τ p‖) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hc
      have h8 : |g p| ≤ |G p| + |𝒴.logDiv d y p| := by rw [h1 hp]; exact abs_sub _ _
      linarith
    · obtain ⟨G, hG⟩ := hg.off y hy
      refine ⟨|G y| + 1, ?_⟩
      have hGc : ∀ᶠ p in 𝓝 y, |G p| ≤ |G y| + 1 :=
        (G.contMDiff.continuous.abs.continuousAt.eventually
          (gt_mem_nhds (lt_add_one |G y|))).mono fun p hp => hp.le
      filter_upwards [hG, hGc] with p h1 h2
      by_cases hp : 𝒴.Central p
      · simp only [f, if_pos hp]; positivity
      simp only [f, if_neg hp]
      have h3 : 0 ≤ c * max 0 (-Real.log ‖τ p‖) := mul_nonneg hc (le_max_left _ _)
      rw [h1]; linarith)
  refine ⟨c, C, hc, fun s hs x => ?_⟩
  have hexp : (Real.exp s : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos s).ne'
  have h1 := hC (𝒴.point x (Real.exp s : ℂ))
  have h2 : τ (𝒴.point x (Real.exp s : ℂ)) = (Real.exp s : ℂ)⁻¹ := by
    change coordZero (𝒴.base _) = _
    rw [𝒴.base_point, if_neg hexp]
    rfl
  have h3 : -Real.log ‖τ (𝒴.point x (Real.exp s : ℂ))‖ = s := by
    rw [h2, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_inv,
      Real.log_exp, neg_neg]
  simp only [f, if_neg (𝒴.not_central_point x _), h3, max_eq_right hs] at h1
  linarith

end Growth

/-! ### Forms with a divisor potential -/

section DivisorForms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {𝒴 : SncModel E M}

private theorem isClosed_ddc {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] (u : SmoothFun F N) : (ddc u).IsClosed :=
  (isClosed_realIDelDelBar u).smul _

private theorem ddc_I {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] (u : SmoothFun F N) (y : N) (v w : F) :
    (ddc u).eval₂ y (Complex.I • v : F) (Complex.I • w : F) = (ddc u).eval₂ y v w := by
  have h := SmoothTwoForm.invariant_iff.1 (invariant_realIDelDelBar u) y v w
  have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) (M := N) y v
  have h2 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) (M := N) y w
  rw [ddc_eval, ddc_eval]
  exact congrArg _ ((congrArg₂ (fun a b : F => (realIDelDelBar F u).eval₂ y a b) h1 h2).symm.trans h)

/-- A form with a divisor potential is closed and invariant. -/
private theorem IsDdc.closed_invariant {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hg : 𝒴.HasSing g d) (hθ : IsDdc θ g) :
    θ.IsClosed ∧ θ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y) := by
  constructor
  · rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
    refine SmoothBundleForm.eq_of_forall_mem_dense 𝒴.dense_not_central fun y hy => ?_
    have hy' : ¬𝒴.Central y := hy
    obtain ⟨G, hG⟩ := hg.off y hy'
    have h1 : ∀ᶠ p in 𝓝 y, θ.val p = (ddc G).val p := by
      filter_upwards [eventually_eventually_nhds.2 hG, 𝒴.isOpen_noncentral.mem_nhds hy'] with p h2 h3
      exact SmoothBundleForm.apply_eq_of_eval₂_eq fun v w => hθ p h3 G h2 v w
    have h2 := mextDeriv_congr_of_eventuallyEq h1
    rw [mextDerivₗ_apply, h2, (SmoothForm.isClosed_def _).1 (isClosed_ddc G)]
    rfl
  · refine invariant_of_dense 𝒴.dense_not_central θ fun y hy v w => ?_
    obtain ⟨G, hG⟩ := hg.off y hy
    rw [hθ y hy G hG, hθ y hy G hG, ddc_I]

/-- The potential and the form of a vertical divisor. -/
private theorem exists_isDdc {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {d : 𝒴.ι → ℝ}
    (h : 𝒴.IsDivisorForm θ d) : ∃ g, 𝒴.HasSing g d ∧ IsDdc θ g := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨g, ⟨fun y hy => ?_, h2⟩, fun y hy G hG a b => ?_⟩
  · obtain ⟨G, hG, -⟩ := h1 y hy
    exact ⟨G, hG⟩
  · obtain ⟨G', hG', h3⟩ := h1 y hy
    rw [h3]
    exact ddc_congr (hG'.symm.trans hG) a b

end DivisorForms

/-! ### The operator `d^c` -/

section Dc

variable {E E' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

private theorem mv_comp {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (φ : SmoothFun E' N) (x : M)
    (v : E) : mvfderiv 𝓘(ℝ, E) (fun y => φ (f y)) x v = mvfderiv 𝓘(ℝ, E') φ (f x) (rd E E' f x v) := by
  have h := mvfderiv_comp (I := 𝓘(ℝ, E')) (I' := 𝓘(ℝ, E)) (x := x)
    (φ.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (x := x) (by simp))
  exact DFunLike.congr_fun h v

private theorem mv_sub_smul {u w ψ : M → ℝ} {x : M} (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x)
    (hw : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) w x) (c : ℝ)
    (hψ : ψ =ᶠ[𝓝 x] fun y => u y - c * w y) (v : E) :
    mvfderiv 𝓘(ℝ, E) ψ x v = mvfderiv 𝓘(ℝ, E) u x v - c * mvfderiv 𝓘(ℝ, E) w x v := by
  have hu' := hu.differentiableAt_comp_extChartAt_symm
  have hw' := hw.differentiableAt_comp_extChartAt_symm
  have hsymm : Tendsto (extChartAt 𝓘(ℝ, E) x).symm (𝓝 (extChartAt 𝓘(ℝ, E) x x)) (𝓝 x) := by
    have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x).tendsto
    rwa [extChartAt_to_inv] at h3
  have h1 : (ψ ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun z => (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) z - c * (w ∘ (extChartAt 𝓘(ℝ, E) x).symm) z :=
    hsymm.eventually hψ
  have key : ∀ φ : M → ℝ, mvfderiv 𝓘(ℝ, E) φ x v =
      fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) v := fun φ =>
    DFunLike.congr_fun (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := 𝓘(ℝ, E)) (f := φ) (x := x)) v
  rw [key, key, key, h1.fderiv_eq]
  have h2 := (hu'.hasFDerivAt.sub (hw'.hasFDerivAt.const_mul c)).fderiv
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v) h2)

/-- `d^c` of `u ∘ f - c w` for a holomorphic map `f`. -/
private theorem dcAt_comp_sub {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (u : SmoothFun E' N)
    (w ψ : SmoothFun E M) (c : ℝ) {x : M} (hψ : ψ =ᶠ[𝓝 x] fun y => u (f y) - c * w y) (v : E) :
    dcAt ψ x v = dcAt u (f x) (rd E E' f x v) - c * dcAt w x v := by
  have h1 := mv_sub_smul (ψ := ψ) ((u.contMDiff.comp (contMDiff_real hf)).mdifferentiableAt
    (x := x) (by simp)) (w.contMDiff.mdifferentiableAt (x := x) (by simp)) c hψ (Complex.I • v)
  have h2 := mv_comp (contMDiff_real hf) u x (Complex.I • v)
  rw [rd_I hf] at h2
  unfold dcAt
  refine (congrArg _ (h1.trans (congrArg (· - _) h2))).trans ?_
  ring

end Dc

/-! ### Pullback of the data of a test configuration to the reduction -/

section Pull

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

private theorem Model.lift_holo (𝒴 : Model D) (z : Fin r → ℂ) (s : ℂ) :
    ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.lift z s) := by
  have h : ContMDiff 𝓘(ℂ, E × ℂ) ((𝓘(ℂ, Fin r → ℂ).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, E × ℂ)) ∞
      fun y : 𝒴.Y => (((z, s) : (Fin r → ℂ) × ℂ), y) := contMDiff_const.prodMk contMDiff_id
  exact 𝒴.lift_holomorphic.comp h

private theorem Model.field_eq_vel (𝒴 : Model D) (i : Fin r) (y : 𝒴.Y) :
    𝒴.field i y = (𝒴.dirAct (Pi.single i 1) 0).vel y := by
  have h : (fun a : ℝ => 𝒴.lift (Pi.single i (a : ℂ)) 0 y) =
      fun a : ℝ => (𝒴.dirAct (Pi.single i 1) 0).act (a : ℂ) y := by
    funext a
    rw [Model.dirAct_act, mul_zero]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  exact congrArg (fun c : ℝ → 𝒴.Y => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) c 0 (1 : ℝ) : E × ℂ)) h

/-- A model with a holomorphic map to a test configuration over `τ = ζ^d`, monomial in the local
equations. -/
private structure PullData (𝒳 : Test D) (𝒵 : Model D) where
  /-- The degree. -/
  d : ℕ
  one_le_d : 1 ≤ d
  /-- The map. -/
  f : 𝒵.Y → 𝒳.Y
  holo : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ f
  f_point : ∀ x l, f (𝒵.point x l) = 𝒳.point x (l ^ d)
  /-- The orders. -/
  ord : 𝒳.ι → 𝒵.ι → ℕ
  f_monomial : ∀ z, 𝒵.Central z → ∀ i, ∃ u : 𝒵.Y → ℂ, IsHolomorphicNear (F := E × ℂ) u z ∧ u z ≠ 0 ∧
    ∀ᶠ p in 𝓝 z, 𝒳.localEqn (f z) i (f p) = u p * 𝒵.monomial (ord i) z p

namespace PullData

variable {𝒳 : Test D} {𝒵 : Model D} (Q : PullData 𝒳 𝒵)

private theorem real : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ Q.f := contMDiff_real Q.holo

/-- The differential of the map. -/
private def df (y : 𝒵.Y) (w : E × ℂ) : E × ℂ := rd (E × ℂ) (E × ℂ) Q.f y w

private theorem df_I (y : 𝒵.Y) (w : E × ℂ) : Q.df y (Complex.I • w) = Complex.I • Q.df y w :=
  rd_I Q.holo y w

private theorem lift_f (z : Fin r → ℂ) (s : ℂ) (y : 𝒵.Y) :
    Q.f (𝒵.lift z s y) = 𝒳.lift z (Q.d * s) (Q.f y) :=
  𝒵.ext_point (Q.holo.continuous.comp (𝒵.lift_continuous z s))
    ((𝒳.lift_continuous z (Q.d * s)).comp Q.holo.continuous) (fun x l => by
      simp only [Function.comp_apply]
      rw [𝒵.lift_point, Q.f_point, Q.f_point, 𝒳.lift_point, mul_pow, ← Complex.exp_nat_mul]
      congr 3
      ring) y

private theorem toM_f [T2Space M] : 𝒵.toM = fun y => 𝒳.toM (Q.f y) := by
  funext y
  refine 𝒵.ext_point 𝒵.toM_holomorphic.continuous
    (𝒳.toM_holomorphic.continuous.comp Q.holo.continuous) (fun x l => ?_) y
  rw [Function.comp_apply, Q.f_point, 𝒵.toM_point, 𝒳.toM_point]

private theorem noncentral_f {y : 𝒵.Y} (hy : ¬𝒵.Central y) : ¬𝒳.Central (Q.f y) := by
  obtain ⟨x, l, rfl⟩ := 𝒵.exists_point hy
  rw [Q.f_point]
  exact 𝒳.not_central_point _ _

private theorem central_f {y : 𝒵.Y} (hy : 𝒵.Central y) : 𝒳.Central (Q.f y) := by
  have hd : Q.d ≠ 0 := by have := Q.one_le_d; omega
  have hopen : IsOpen {y | 𝒵.base y ≠ OnePoint.infty} :=
    isOpen_compl_singleton.preimage 𝒵.base_continuous
  have hy0 : 𝒵.base y ≠ OnePoint.infty := by
    rw [show 𝒵.base y = ((0 : ℂ) : OnePoint ℂ) from hy]; simp
  have hoff : ∀ q : 𝒵.Y, 𝒵.base q ≠ OnePoint.infty → ¬𝒵.Central q →
      𝒳.base (Q.f q) = ((coordZero (𝒵.base q) ^ Q.d : ℂ) : OnePoint ℂ) := by
    intro q hq hqc
    obtain ⟨x, l, rfl⟩ := 𝒵.exists_point hqc
    have hl : l ≠ 0 := by
      rintro rfl
      simp [𝒵.base_point] at hq
    simp [Q.f_point, 𝒳.base_point, 𝒵.base_point, hl, coordZero]
  have hA : Tendsto (fun q => 𝒳.base (Q.f q)) (𝓝[{y | ¬𝒵.Central y}] y) (𝓝 (𝒳.base (Q.f y))) :=
    ((𝒳.base_continuous.comp Q.holo.continuous).tendsto y).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun q => ((coordZero (𝒵.base q) ^ Q.d : ℂ) : OnePoint ℂ))
      (𝓝[{y | ¬𝒵.Central y}] y) (𝓝 ((coordZero (𝒵.base y) ^ Q.d : ℂ) : OnePoint ℂ)) := by
    have h1 := (𝒵.base_holomorphic.contMDiffAt (hopen.mem_nhds hy0)).continuousAt
    exact ((OnePoint.continuous_coe.tendsto _).comp (h1.pow Q.d).tendsto).mono_left nhdsWithin_le_nhds
  have : (𝓝[{y | ¬𝒵.Central y}] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (𝒵.dense_not_central y)
  have h1 := tendsto_nhds_unique hA (hB.congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hy0)] with q h1 h2
    exact (hoff q h2 h1).symm))
  have h2 : coordZero (𝒵.base y) = 0 := by
    rw [show 𝒵.base y = ((0 : ℂ) : OnePoint ℂ) from hy]; rfl
  rw [h2, zero_pow hd] at h1
  exact h1

private theorem df_vel {A : LineAct 𝒵.toSncModel} {B : LineAct 𝒳.toSncModel}
    (h : ∀ (t : ℝ) y, Q.f (A.act t y) = B.act t (Q.f y)) (y : 𝒵.Y) :
    Q.df y (A.vel y) = B.vel (Q.f y) := by
  have h1 := mfderiv_comp (0 : ℝ) (Q.real.mdifferentiableAt (x := A.act ((0 : ℝ) : ℂ) y) (by simp))
    ((A.curve_contMDiff y).mdifferentiableAt (x := (0 : ℝ)) (by simp))
  have h2 : (Q.f ∘ fun t : ℝ => A.act (t : ℂ) y) = fun t : ℝ => B.act (t : ℂ) (Q.f y) :=
    funext fun t => h t y
  have h3 : B.vel (Q.f y) = rd (E × ℂ) (E × ℂ) Q.f (A.act ((0 : ℝ) : ℂ) y) (A.vel y) := by
    have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) (Q.f ∘ fun t : ℝ => A.act (t : ℂ) y) 0 (1 : ℝ) : E × ℂ) =
        rd (E × ℂ) (E × ℂ) Q.f (A.act ((0 : ℝ) : ℂ) y) (A.vel y) := by
      rw [h1]; rfl
    rw [← h4]
    exact congrArg (fun c : ℝ → 𝒳.Y => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) c 0 (1 : ℝ) : E × ℂ)) h2.symm
  rw [h3, Complex.ofReal_zero, A.zero]
  rfl

/-- The differential of the map sends the generating fields to the generating fields. -/
private theorem df_field (i : Fin r) (y : 𝒵.Y) : Q.df y (𝒵.field i y) = 𝒳.field i (Q.f y) := by
  rw [𝒵.field_eq_vel, 𝒳.field_eq_vel]
  refine Q.df_vel (fun t y => ?_) y
  rw [Model.dirAct_act, Model.dirAct_act, Q.lift_f, mul_zero, mul_zero]

private theorem eval₂_comp {F₁ F₂ F₃ N₁ N₂ N₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    [TopologicalSpace N₁] [ChartedSpace F₁ N₁] [IsManifold 𝓘(ℂ, F₁) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace F₂ N₂] [IsManifold 𝓘(ℂ, F₂) ∞ N₂]
    [TopologicalSpace N₃] [ChartedSpace F₃ N₃] [IsManifold 𝓘(ℂ, F₃) ∞ N₃]
    {f : N₁ → N₂} {g : N₂ → N₃} {k : N₁ → N₃} (hf : ContMDiff 𝓘(ℝ, F₁) 𝓘(ℝ, F₂) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, F₂) 𝓘(ℝ, F₃) ∞ g) (hk : ContMDiff 𝓘(ℝ, F₁) 𝓘(ℝ, F₃) ∞ k)
    (h : k = fun y => g (f y)) (φ : SmoothTwoForm 𝓘(ℝ, F₃) N₃) (y : N₁) (a b : F₁) :
    (SmoothForm.mpullback k hk φ).eval₂ y a b =
      (SmoothForm.mpullback g hg φ).eval₂ (f y) (rd F₁ F₂ f y a) (rd F₁ F₂ f y b) := by
  subst h
  rw [eval₂_mpullback_rd, eval₂_mpullback_rd, rd_comp hg hf, rd_comp hg hf]

/-- The pulled-back form. -/
private def P : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y := SmoothForm.mpullback Q.f Q.real 𝒳.Ω

private theorem P_eval (y : 𝒵.Y) (a b : E × ℂ) :
    Q.P.eval₂ y a b = 𝒳.Ω.eval₂ (Q.f y) (Q.df y a) (Q.df y b) := eval₂_mpullback_rd Q.real 𝒳.Ω y a b

private theorem Ω_pos (𝒳 : Test D) (y : 𝒳.Y) {w : E × ℂ} (hw : w ≠ 0) :
    0 < 𝒳.Ω.eval₂ y w (Complex.I • w : E × ℂ) := by
  have h := SmoothTwoForm.tames_iff.mp 𝒳.kahler.tames y w hw
  have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E × ℂ) (M := 𝒳.Y) y w
  exact h.trans_eq (congrArg (fun a : E × ℂ => 𝒳.Ω.eval₂ y w a) h1)

private theorem P_nonneg (y : 𝒵.Y) (w : E × ℂ) : 0 ≤ Q.P.eval₂ y w (Complex.I • w : E × ℂ) := by
  rw [Q.P_eval, Q.df_I]
  by_cases h : Q.df y w = 0
  · rw [h, smul_zero]
    exact (SmoothBundleForm.eval₂_self 𝒳.Ω (Q.f y) (0 : E × ℂ)).ge
  · exact (Ω_pos 𝒳 _ h).le

private theorem df_eq_zero_of_P (y : 𝒵.Y) (w : E × ℂ) (h : Q.P.eval₂ y w (Complex.I • w : E × ℂ) = 0) :
    Q.df y w = 0 := by
  by_contra hne
  rw [Q.P_eval, Q.df_I] at h
  exact (Ω_pos 𝒳 _ hne).ne' h

private theorem P_I (y : 𝒵.Y) (v w : E × ℂ) :
    Q.P.eval₂ y (Complex.I • v : E × ℂ) (Complex.I • w : E × ℂ) = Q.P.eval₂ y v w := by
  rw [Q.P_eval, Q.P_eval, Q.df_I, Q.df_I]
  exact (isInvForm_eval₂ 𝒳.kahler.invariant (Q.f y)).inv _ _

private theorem P_closed : Q.P.IsClosed := 𝒳.kahler.isClosed.mpullback _ _

/-- The pulled-back form is invariant. -/
private theorem P_lift (a : Fin r → ℝ) (b : ℝ) (y : 𝒵.Y) (p q : E × ℂ) :
    Q.P.eval₂ (𝒵.lift (fun i => a i) (Complex.I * b) y)
      (rd (E × ℂ) (E × ℂ) (𝒵.lift (fun i => a i) (Complex.I * b)) y p)
      (rd (E × ℂ) (E × ℂ) (𝒵.lift (fun i => a i) (Complex.I * b)) y q) = Q.P.eval₂ y p q := by
  have hL : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ (𝒵.lift (fun i => a i) (Complex.I * b)) :=
    contMDiff_real (𝒵.lift_holo _ _)
  have hL' : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ (𝒳.lift (fun i => a i) (Complex.I * (Q.d * b : ℝ))) :=
    contMDiff_real (𝒳.lift_holo _ _)
  have h1 : (fun y => Q.f (𝒵.lift (fun i => a i) (Complex.I * b) y)) =
      fun y => 𝒳.lift (fun i => a i) (Complex.I * (Q.d * b : ℝ)) (Q.f y) := by
    funext y
    rw [Q.lift_f]
    congr 1
    push_cast
    ring
  have h2 : ∀ v : E × ℂ, Q.df (𝒵.lift (fun i => a i) (Complex.I * b) y)
      (rd (E × ℂ) (E × ℂ) (𝒵.lift (fun i => a i) (Complex.I * b)) y v) =
        rd (E × ℂ) (E × ℂ) (𝒳.lift (fun i => a i) (Complex.I * (Q.d * b : ℝ))) (Q.f y) (Q.df y v) := by
    intro v
    have h3 := rd_comp Q.real hL y v
    rw [h1, rd_comp hL' Q.real y v] at h3
    exact h3.symm
  have h4 : Q.f (𝒵.lift (fun i => a i) (Complex.I * b) y) =
      𝒳.lift (fun i => a i) (Complex.I * (Q.d * b : ℝ)) (Q.f y) := congrFun h1 y
  rw [Q.P_eval, Q.P_eval, h2, h2, h4]
  exact 𝒳.invariant a (Q.d * b) (Q.f y) (Q.df y p) (Q.df y q)

end PullData

end Pull

/-! ### The perturbed test configurations -/

section Perturb

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

namespace PullData

variable {𝒳 : Test D} {𝒵 : Model D} (Q : PullData 𝒳 𝒵)

/-- An invariant potential of the divisor and its form, negative on the kernel of the map. -/
private structure Avg (e : 𝒵.ι → ℝ) (g : 𝒵.Y → ℝ) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y) : Prop where
  sing : 𝒵.HasSing g e
  ddc : IsDdc θ g
  inv : ∀ (i : Option (Fin r)) (t : ℝ) p, ¬𝒵.Central p → g ((𝒵.circle i).act t p) = g p
  neg : ∀ y w, w ≠ 0 → Q.df y w = 0 → θ.eval₂ y w (Complex.I • w : E × ℂ) < 0

private theorem df_dact {A : LineAct 𝒵.toSncModel} {B : LineAct 𝒳.toSncModel}
    (h : ∀ (t : ℂ) y, Q.f (A.act t y) = B.act t (Q.f y)) (t : ℂ) (y : 𝒵.Y) (w : E × ℂ) :
    Q.df (A.act t y) (A.dact t y w) = B.dact t (Q.f y) (Q.df y w) := by
  have h1 := rd_comp Q.real (contMDiff_real (A.holo_right t)) y w
  have h2 := rd_comp (contMDiff_real (B.holo_right t)) Q.real y w
  have h3 : (fun y => Q.f (A.act t y)) = fun y => B.act t (Q.f y) := funext fun y => h t y
  rw [h3] at h1
  exact h1.symm.trans h2

/-- The average of the given potential over the compact torus times the circle. -/
private theorem exists_avg {e : 𝒵.ι → ℝ} {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y} (hθ : 𝒵.IsDivisorForm θ e)
    (hneg : ∀ y w, w ≠ 0 → Q.df y w = 0 → θ.eval₂ y w (Complex.I • w : E × ℂ) < 0) :
    ∃ g θ', Q.Avg e g θ' := by
  obtain ⟨g, hg, hd⟩ := exists_isDdc hθ
  have hK : ∀ i (t : ℝ) y w, Q.df y w = 0 →
      Q.df ((𝒵.circle i).act t y) ((𝒵.circle i).dact t y w) = 0 := by
    intro i t y w hw
    have key : ∀ (v : Fin r → ℂ) (c : ℂ), Q.df ((𝒵.dirAct v c).act t y) ((𝒵.dirAct v c).dact t y w) = 0 := by
      intro v c
      have h1 := Q.df_dact (A := 𝒵.dirAct v c) (B := 𝒳.dirAct v (Q.d * c)) (fun t y => by
        rw [Model.dirAct_act, Model.dirAct_act, Q.lift_f]
        congr 1
        ring) t y w
      rw [h1, hw]
      exact map_zero (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ((𝒳.dirAct v (Q.d * c)).act t) (Q.f y))
    cases i with
    | none => exact key _ _
    | some i => exact key _ _
  obtain ⟨h, h1, h2⟩ := exists_average_finset 𝒵.circle 𝒵.circle_one 𝒵.circle_comm hg hd
    (K := fun y w => Q.df y w = 0) hK hneg Finset.univ
  exact ⟨fun p => g p + h p, θ + WeightedYTD.ddc h, hg.add h, hd.add h,
    fun i t p hp => h2 i (Finset.mem_univ i) t p hp, h1⟩

variable {Q} {e : 𝒵.ι → ℝ} {g : 𝒵.Y → ℝ} {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y}

private theorem Avg.lift (H : Q.Avg e g θ) (a : Fin r → ℝ) (b : ℝ) (y : 𝒵.Y) (p q : E × ℂ) :
    θ.eval₂ (𝒵.lift (fun i => a i) (Complex.I * b) y)
      (rd (E × ℂ) (E × ℂ) (𝒵.lift (fun i => a i) (Complex.I * b)) y p)
      (rd (E × ℂ) (E × ℂ) (𝒵.lift (fun i => a i) (Complex.I * b)) y q) = θ.eval₂ y p q := by
  have hact : (𝒵.dirAct (fun i => a i) (Complex.I * b)).act 1 =
      𝒵.lift (fun i => a i) (Complex.I * b) := by
    funext y
    rw [Model.dirAct_act, one_smul, one_mul]
  have h := eval₂_dact (𝒵.dirAct (fun i => a i) (Complex.I * b)) H.sing H.ddc 1 (u := 0)
    (fun p hp => by
      rw [hact, 𝒵.invariant_lift H.inv a b p hp, sub_self]; rfl) y p q
  have h0 : WeightedYTD.ddc (0 : SmoothFun (E × ℂ) 𝒵.Y) = 0 := by
    simp only [WeightedYTD.ddc, map_zero, smul_zero]
  unfold LineAct.dact at h
  rw [hact, h0, add_zero] at h
  exact h

/-- The perturbed form. -/
private def form (Q : PullData 𝒳 𝒵) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y) (ε : ℝ) :
    SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y := Q.P + (-ε) • θ

private theorem form_eval (Q : PullData 𝒳 𝒵) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y) (ε : ℝ) (y : 𝒵.Y)
    (a b : E × ℂ) : (Q.form θ ε).eval₂ y a b = Q.P.eval₂ y a b - ε * θ.eval₂ y a b := by
  rw [form, ev_add, ev_smul]; ring

private theorem Avg.kahler (H : Q.Avg e g θ) {ε : ℝ}
    (hpos : ∀ y (w : E × ℂ), w ≠ 0 → 0 < (Q.form θ ε).eval₂ y w (Complex.I • w : E × ℂ)) :
    (Q.form θ ε).IsKahlerForm (E × ℂ) := by
  obtain ⟨h1, h2⟩ := IsDdc.closed_invariant H.sing H.ddc
  refine SmoothTwoForm.isKahler_ofComplexManifold_iff.2 ⟨Q.P_closed.add (h1.smul _), ?_, ?_⟩
  · refine invariant_of_dense dense_univ _ fun y _ v w => ?_
    rw [Q.form_eval, Q.form_eval, Q.P_I]
    exact congrArg (fun t => _ - ε * t) ((isInvForm_eval₂ h2 y).inv v w)
  · refine SmoothTwoForm.tames_iff.2 fun y (w : E × ℂ) hw => ?_
    have h3 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E × ℂ) (M := 𝒵.Y) y w
    exact (hpos y w hw).trans_eq
      (congrArg (fun a : E × ℂ => (Q.form θ ε).eval₂ y w a) h3).symm

variable [T2Space M]

private theorem Avg.isPotential (H : Q.Avg e g θ) (ε : ℝ) :
    𝒵.IsPotential D.ω₀ (Q.form θ ε) (fun p => 𝒳.pot (Q.f p) - ε * g p)
      fun k => ∑ i, (Q.ord i k : ℝ) * 𝒳.div i - ε * e k where
  off_centre y hy := by
    obtain ⟨G₁, hG₁, h1⟩ := 𝒳.isPotential.off_centre (Q.f y) (Q.noncentral_f hy)
    obtain ⟨G₂, hG₂⟩ := H.sing.off y hy
    let G₁f : SmoothFun (E × ℂ) 𝒵.Y := G₁.comp ⟨Q.f, Q.real⟩
    refine ⟨G₁f - ε • G₂, ?_, fun a b => ?_⟩
    · filter_upwards [Q.holo.continuous.continuousAt.eventually hG₁, hG₂] with p h2 h3
      rw [h2, h3]; rfl
    · have h4 : (WeightedYTD.ddc G₁f).eval₂ y a b =
          (WeightedYTD.ddc G₁).eval₂ (Q.f y) (Q.df y a) (Q.df y b) :=
        ddc_comp Q.holo G₁ (Eventually.of_forall fun _ => rfl) a b
      have h5 := eval₂_comp Q.real 𝒳.toM_contMDiff_real 𝒵.toM_contMDiff_real Q.toM_f D.ω₀ y a b
      have h6 := h1 (Q.df y a) (Q.df y b)
      rw [ev_add] at h6
      rw [Q.form_eval, Q.P_eval, h6, H.ddc y hy G₂ hG₂, ddc_sub, ddc_smul, ev_add, ev_sub, ev_smul, h4,
        h5]
      unfold df
      ring
  near_centre y hy := by
    have hy' := Q.central_f hy
    obtain ⟨G₁, hG₁⟩ := 𝒳.isPotential.near_centre (Q.f y) hy'
    obtain ⟨G₂, hG₂⟩ := H.sing.near y hy
    choose u hu hu0 hfac using Q.f_monomial y hy
    have hne : ∀ᶠ p in 𝓝 y, ∀ i, u i p ≠ 0 := eventually_all.2 fun i =>
      (hu i).self_of_nhds.continuousAt.eventually_ne (hu0 i)
    let U : 𝒵.Y → ℝ := fun p => G₁ (Q.f p) - ∑ i, 𝒳.div i * Real.log ‖u i p‖ - ε * G₂ p
    have hU : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ U p := by
      filter_upwards [eventually_all.2 hu, hne] with p h1 h2
      refine (ContMDiffAt.sub (G₁.contMDiff.comp Q.real).contMDiffAt ?_).sub
        (contMDiffAt_const.mul G₂.contMDiff.contMDiffAt)
      refine contMDiffAt_finsetSum fun i _ => contMDiffAt_const.mul ?_
      have h3 : ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℂ) ∞ (u i) p := by
        have h4 := (h1 i).restrictScalars ℝ
        rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h4
      exact (contDiffAt_log_norm (h2 i)).contMDiffAt.comp p h3
    obtain ⟨G, hG⟩ := exists_smoothFun_eventuallyEq hU
    refine ⟨G, ?_⟩
    filter_upwards [hG, hG₂, hne, eventually_all.2 hfac, 𝒵.eventually_source y,
      Q.holo.continuous.continuousAt.eventually hG₁] with p h1 h2 h3 h4 h5 h6 hp
    have hz : ∀ k, 𝒵.localEqn y k p ≠ 0 := fun k => 𝒵.localEqn_ne_zero hy k h5 hp
    have h7 : ∀ i, Real.log ‖𝒳.localEqn (Q.f y) i (Q.f p)‖ = Real.log ‖u i p‖ +
        ∑ k, (Q.ord i k : ℝ) * Real.log ‖𝒵.localEqn y k p‖ := fun i => by
      have h8 : ∀ k ∈ Finset.univ, ‖𝒵.localEqn y k p‖ ^ Q.ord i k ≠ 0 := fun k _ =>
        pow_ne_zero _ (norm_ne_zero_iff.2 (hz k))
      rw [h4 i, SncModel.monomial, norm_mul, norm_prod]
      simp only [norm_pow]
      rw [Real.log_mul (norm_ne_zero_iff.2 (h3 i)) (Finset.prod_ne_zero_iff.2 h8), Real.log_prod h8]
      simp only [Real.log_pow]
    rw [h6 (Q.noncentral_f hp), h2 hp, h1, SncModel.logDiv_eq, SncModel.logDiv_eq,
      SncModel.logDiv_eq]
    have h9 : ∑ i, 𝒳.div i * Real.log ‖𝒳.localEqn (Q.f y) i (Q.f p)‖ =
        ∑ i, 𝒳.div i * Real.log ‖u i p‖ +
          ∑ k, (∑ i, (Q.ord i k : ℝ) * 𝒳.div i) * Real.log ‖𝒵.localEqn y k p‖ := by
      simp only [h7, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have h10 : ∑ k, (∑ i, (Q.ord i k : ℝ) * 𝒳.div i - ε * e k) * Real.log ‖𝒵.localEqn y k p‖ =
        ∑ k, (∑ i, (Q.ord i k : ℝ) * 𝒳.div i) * Real.log ‖𝒵.localEqn y k p‖ -
          ε * ∑ k, e k * Real.log ‖𝒵.localEqn y k p‖ := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h9, h10]
    simp only [U]
    ring

/-- The perturbed test configuration. -/
private theorem Avg.exists_test (H : Q.Avg e g θ) {ε : ℝ}
    (hpos : ∀ y (w : E × ℂ), w ≠ 0 → 0 < (Q.form θ ε).eval₂ y w (Complex.I • w : E × ℂ)) :
    ∃ 𝒯 : Test D, 𝒯.toSncModel = 𝒵.toSncModel ∧
      (∀ s x, 𝒯.ray s x = 𝒳.ray (Q.d * s) x - ε * g (𝒵.point x (Real.exp s : ℂ))) ∧
      intDiv 𝒯.Ω (scal 𝒯.Ω) = intDiv (Q.form θ ε) (scal (Q.form θ ε)) ∧
      (intDiv 𝒯.Ω fun _ => 1) = intDiv (Q.form θ ε) fun _ => 1 := by
  choose q hq1 hq2 using fun i : Fin r => exists_moment (𝒵.dirAct (Pi.single i 1) 0) H.sing H.ddc
    (H.inv (some i))
  let 𝒯 : Test D :=
    { toModel := 𝒵
      Ω := Q.form θ ε
      kahler := H.kahler hpos
      invariant := fun a b y (p : E × ℂ) (p' : E × ℂ) => by
        have h1 := Q.P_lift a b y p p'
        have h2 := H.lift a b y p p'
        have h3 := Q.form_eval θ ε (𝒵.lift (fun i => a i) (Complex.I * b) y)
          (rd (E × ℂ) (E × ℂ) (𝒵.lift (fun i => a i) (Complex.I * b)) y p)
          (rd (E × ℂ) (E × ℂ) (𝒵.lift (fun i => a i) (Complex.I * b)) y p')
        rw [h1, h2] at h3
        exact h3.trans (Q.form_eval θ ε y p p').symm
      pot := fun p => 𝒳.pot (Q.f p) - ε * g p
      div := fun k => ∑ i, (Q.ord i k : ℝ) * 𝒳.div i - ε * e k
      isPotential := H.isPotential ε
      mom := fun i => (𝒳.mom i).comp ⟨Q.f, Q.real⟩ - ε • q i
      moment := fun i y p => by
        have h1 := mv_sub_smul (ψ := ((𝒳.mom i).comp ⟨Q.f, Q.real⟩ - ε • q i : SmoothFun (E × ℂ) 𝒵.Y))
          (((𝒳.mom i).contMDiff.comp Q.real).mdifferentiableAt (x := y) (by simp))
          ((q i).contMDiff.mdifferentiableAt (x := y) (by simp)) ε (Eventually.of_forall fun _ => rfl) p
        have h2 := mv_comp Q.real (𝒳.mom i) y p
        have h3 := 𝒳.moment i (Q.f y) (Q.df y p)
        have h4 := hq2 i y p
        rw [← 𝒵.field_eq_vel] at h4
        rw [← Q.df_field] at h3
        refine h1.trans ?_
        rw [Q.form_eval, Q.P_eval, h4]
        refine (congrArg (· - _) (h2.trans h3)).trans ?_
        ring
      mom_normalized := fun i y hy G hG => by
        obtain ⟨G₁, hG₁, -⟩ := 𝒳.isPotential.off_centre (Q.f y) (Q.noncentral_f hy)
        obtain ⟨G₂, hG₂⟩ := H.sing.off y hy
        have h1 := 𝒳.mom_normalized i (Q.f y) (Q.noncentral_f hy) G₁ hG₁
        have h2 := hq1 i y hy G₂ hG₂
        have h3 : (G : 𝒵.Y → ℝ) =ᶠ[𝓝 y] fun p => G₁ (Q.f p) - ε * G₂ p := by
          filter_upwards [hG, Q.holo.continuous.continuousAt.eventually hG₁, hG₂] with p h4 h5 h6
          rw [← h4, h5, h6]
        have h4 := dcAt_comp_sub Q.holo G₁ G₂ G ε h3 (𝒵.field i y)
        have h5 : 𝒳.toM (Q.f y) = 𝒵.toM y := (congrFun Q.toM_f y).symm
        change 𝒳.mom i (Q.f y) - ε * q i y = _
        rw [h4, h1, h2, h5, ← Q.df_field, 𝒵.field_eq_vel]
        unfold df
        ring }
  refine ⟨𝒯, rfl, fun s x => ?_, rfl, rfl⟩
  change 𝒳.pot (Q.f (𝒵.point x (Real.exp s : ℂ))) - _ = _
  rw [Q.f_point]
  have h1 : (Real.exp s : ℂ) ^ Q.d = (Real.exp (Q.d * s) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  rw [h1]
  rfl

end PullData

end Perturb

end WeightedYTD

end

/-! ### End of the parts -/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-! ### Integrals against powers of forms -/

section Integrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The top power of a Kähler form is nonnegative on positively oriented bases. -/
private theorem wedgePow_top_nonneg {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N)
    (b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ (TangentSpace 𝓘(ℝ, F) x))
    (hb : b.orientation = (complexManifoldOrientation F N).orientationAt x) :
    0 ≤ (β.wedgePow (finrank ℂ F)).val x b := by
  have hnR : finrank ℝ F = 2 * finrank ℂ F := finrank_real_of_complex F
  have ho := hβ.tames.volumeOrientation_eq_complexManifoldOrientation (n := finrank ℂ F) rfl
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at ho
  rw [← ho] at hb
  have h := (hβ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
  rw [SmoothTwoForm.volumeForm_apply, _root_.smul_apply, smul_eq_mul] at h
  rw [SmoothForm.wedgePow_apply]
  exact ((mul_pos_iff_of_pos_left (by positivity)).mp h).le

private theorem intPow_mono' [CompactSpace N] (hF : 0 < finrank ℂ F) {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) {f g : N → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x ≤ g x) : intPow β f ≤ intPow β g := by
  have : NeZero (2 * finrank ℂ F) := ⟨by omega⟩
  exact integralTopForm_smul_mono_of_compactSpace _ (β.wedgePow (finrank ℂ F)).isSmoothForm
    (wedgePow_top_nonneg hβ) hf hg hfg

private theorem intPow_const_mul' (β : SmoothTwoForm 𝓘(ℝ, F) N) (c : ℝ) (f : N → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

private theorem intPow_one_val (β : SmoothTwoForm 𝓘(ℝ, F) N) :
    (intPow β fun _ => 1) =
      integralTopForm (complexManifoldOrientation F N) (β.wedgePow (finrank ℂ F)).val := by
  simp only [intPow, one_smul]

/-- The integral of the top power of a closed form does not change under `i∂∂bar` of a function. -/
private theorem intPow_add_realIDelDelBar [CompactSpace N] [T2Space N] (hF : 0 < finrank ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsClosed) (u : SmoothFun F N) :
    (intPow (β + realIDelDelBar F u) fun _ => 1) = intPow β fun _ => 1 := by
  rw [intPow_one_val, intPow_one_val, ← SmoothTwoForm.perturbedForm_def]
  exact hβ.integralTopForm_perturbedForm_wedgePow_eq hF _ u

end Integrals

/-- The total volume of a Kähler form in the class. -/
private theorem intPow_form_one' (u : SmoothFun E M) : (intPow (D.form u) fun _ => 1) = D.vol := by
  have h : D.form u = D.ω₀ + realIDelDelBar E ((Real.pi)⁻¹ • u) := by
    rw [form, addDdc, ddc, map_smul]
  rw [h, intPow_add_realIDelDelBar D.dim_pos D.kahler.isClosed]
  rfl

private theorem vol_pos' : 0 < D.vol := by
  have := D.connected
  have h := D.kahler.mongeAmpereVolume_pos (n := finrank ℂ E) rfl D.dim_pos
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at h
  simpa only [vol, intPow, one_smul] using h

/-- The distance `d_1` is at most the supremum of the difference of the potentials. -/
theorem KahlerTorus.d1_le_of_abs_le (u w : D.Pot) (C : ℝ) (h : ∀ x, |u.1 x - w.1 x| ≤ C) :
    D.d1 u w ≤ C := by
  let γ : D.SmoothPath u w :=
    { toFun := fun t => (1 - t) • u.1 + t • w.1
      smooth := by
        have hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u.1 p.2 :=
          u.1.contMDiff.comp contMDiff_snd
        have hw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => w.1 p.2 :=
          w.1.contMDiff.comp contMDiff_snd
        exact ((contMDiff_const.sub contMDiff_fst).mul hu).add (contMDiff_fst.mul hw)
      mem := fun t ht => by
        refine ⟨?_, fun a x => ?_⟩
        · have hc : D.form ((1 - t) • u.1 + t • w.1) = (1 - t) • D.form u.1 + t • D.form w.1 := by
            simp only [form, addDdc, ddc, map_add, map_smul]
            module
          rw [hc]
          exact SmoothTwoForm.IsKahler.convex_combination (sub_nonneg.mpr ht.2) ht.1
            (sub_add_cancel 1 t) u.kahler w.kahler
        · simp [u.invariant a x, w.invariant a x]
      source := by simp
      target := by simp }
  have hV : 0 < D.vol := vol_pos'
  have hd : ∀ (t : ℝ) (x : M), deriv (fun s => γ.toFun s x) t = w.1 x - u.1 x := fun t x => by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * u.1 x + s * w.1 x) (w.1 x - u.1 x) t := by
      have h2 := (((hasDerivAt_id' t).const_sub 1).mul_const (u.1 x)).fun_add
        ((hasDerivAt_id' t).mul_const (w.1 x))
      rwa [show -1 * u.1 x + 1 * w.1 x = w.1 x - u.1 x by ring] at h2
    exact h1.deriv
  have hlen : γ.length ≤ C := by
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D.vol⁻¹ * intPow (D.form (γ.toFun t))
        (fun x => |deriv (fun s => γ.toFun s x) t|)‖ ≤ C := fun t ht => by
      have hk := (γ.mem t ht).1
      have hfun : (fun x => |deriv (fun s => γ.toFun s x) t|) = fun x : M => |w.1 x - u.1 x| :=
        funext fun x => by rw [hd]
      have hcont : Continuous fun x : M => |w.1 x - u.1 x| :=
        (w.1.contMDiff.continuous.sub u.1.contMDiff.continuous).abs
      have h0 : 0 ≤ intPow (D.form (γ.toFun t)) fun x : M => |w.1 x - u.1 x| := by
        have h1 := intPow_mono' D.dim_pos hk (f := fun _ => 0 * 1) continuous_const hcont
          fun x => by simp
        rwa [intPow_const_mul', zero_mul] at h1
      have h1 : (intPow (D.form (γ.toFun t)) fun x : M => |w.1 x - u.1 x|) ≤ C * D.vol := by
        rw [← intPow_form_one' (γ.toFun t), ← intPow_const_mul']
        refine intPow_mono' D.dim_pos hk hcont continuous_const fun x => ?_
        rw [mul_one, abs_sub_comm]
        exact h x
      rw [hfun, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hV.le) h0), inv_mul_le_iff₀ hV,
        mul_comm]
      exact h1
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C) (f := fun t => D.vol⁻¹ * intPow (D.form (γ.toFun t))
        (fun x => |deriv (fun s => γ.toFun s x) t|)) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hle t ⟨ht.1.le, ht.2⟩
    rw [sub_zero, abs_one, mul_one] at h2
    exact (le_abs_self _).trans h2
  have hmem : D.IsPathLength u w γ.length := by
    simpa only [add_zero] using IsPathLength.step γ (.refl w)
  exact (csInf_le (D.bddBelow_isPathLength u w) hmem).trans hlen

/-- The integral of the scalar curvature is a mixed integral of the Ricci form. -/
theorem intDiv_scal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
    [CompactSpace N] (hF : 0 < finrank ℂ F) {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) :
    intDiv β (scal β) = 2 * ((finrank ℂ F - 1).factorial : ℝ)⁻¹ * intMixed β hβ.ricciForm :=
  intDiv_scal' hF hβ

/-- The mixed integral depends only on the class of the Ricci form. -/
theorem intMixed_ricciForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N] [CompactSpace N] (hF : 0 < finrank ℂ F)
    {β σ τ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsClosed) (hσ : σ.IsKahlerForm F)
    (hτ : τ.IsKahlerForm F) : intMixed β hσ.ricciForm = intMixed β hτ.ricciForm := by
  obtain ⟨u, hu⟩ := exists_ricciForm_eq hσ hτ
  rw [hu, intMixed_add_realIDelDelBar hF hβ hτ.isClosed_ricciForm]

/-! ### The family of test configurations on the reduction -/

section Family

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

private theorem PullData.exists_family {𝒳 : Test D} {𝒵 : Model D} (Q : PullData 𝒳 𝒵) (hred : 𝒵.IsReduced)
    {e : 𝒵.ι → ℝ} (he : ∀ k, 0 ≤ e k) {θ₀ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y}
    (hθ₀ : 𝒵.IsDivisorForm θ₀ e)
    (hneg : ∀ y w, w ≠ 0 → Q.df y w = 0 → θ₀.eval₂ y w (Complex.I • w : E × ℂ) < 0) :
    ∃ (ε₀ c C : ℝ) (𝒯 : ℝ → Test D), 0 < ε₀ ∧ 0 ≤ c ∧
      (∀ ε, 0 < ε → ε < ε₀ → (𝒯 ε).toSncModel = 𝒵.toSncModel ∧
        ∀ s, 0 ≤ s → ∀ x, |(𝒯 ε).ray s x - 𝒳.ray (Q.d * s) x| ≤ ε * (c * s + C)) ∧
      ∃ (Ω' : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y) (hΩ' : Ω'.IsKahlerForm (E × ℂ)),
        Tendsto (fun ε => intDiv (𝒯 ε).Ω (scal (𝒯 ε).Ω)) (𝓝[>] 0)
          (𝓝 (2 * ((finrank ℂ E).factorial : ℝ)⁻¹ * intMixed Q.P hΩ'.ricciForm)) ∧
        Tendsto (fun ε => intDiv (𝒯 ε).Ω fun _ => 1) (𝓝[>] 0) (𝓝 (intDiv Q.P fun _ => 1)) := by
  obtain ⟨g, θ, H⟩ := Q.exists_avg hθ₀ hneg
  have hF : 0 < finrank ℂ (E × ℂ) := by rw [Module.finrank_prod, Module.finrank_self]; omega
  have hF1 : finrank ℂ (E × ℂ) - 1 = finrank ℂ E := by
    rw [Module.finrank_prod, Module.finrank_self]; omega
  have hev : ∀ y (v w : E × ℂ), (-θ).eval₂ y v w = -θ.eval₂ y v w := fun y v w =>
    SmoothBundleForm.eval₂_neg θ y v w
  obtain ⟨ε₀, hε₀, hpos⟩ := exists_pos_perturbation Q.P (-θ) Q.P_nonneg (fun y w hw h0 => by
    rw [hev]
    exact neg_pos.2 (H.neg y w hw (Q.df_eq_zero_of_P y w h0)))
  have hpos' : ∀ ε, 0 < ε → ε < ε₀ → ∀ y (w : E × ℂ), w ≠ 0 →
      0 < (Q.form θ ε).eval₂ y w (Complex.I • w : E × ℂ) := fun ε h1 h2 y w hw => by
    have h3 := hpos ε h1 h2 y w hw
    rw [hev] at h3
    rw [Q.form_eval]
    linarith
  obtain ⟨c, C, hc, hgrow⟩ := exists_growth hred he H.sing
  have hex : ∀ ε, ∃ 𝒯 : Test D, 0 < ε → ε < ε₀ → 𝒯.toSncModel = 𝒵.toSncModel ∧
      (∀ s x, 𝒯.ray s x = 𝒳.ray (Q.d * s) x - ε * g (𝒵.point x (Real.exp s : ℂ))) ∧
      intDiv 𝒯.Ω (scal 𝒯.Ω) = intDiv (Q.form θ ε) (scal (Q.form θ ε)) ∧
      (intDiv 𝒯.Ω fun _ => 1) = intDiv (Q.form θ ε) fun _ => 1 := fun ε => by
    by_cases h : 0 < ε ∧ ε < ε₀
    · obtain ⟨𝒯, h1⟩ := H.exists_test (hpos' ε h.1 h.2)
      exact ⟨𝒯, fun _ _ => h1⟩
    · exact ⟨𝒳, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose 𝒯 h𝒯 using hex
  have hk : ∀ ε, 0 < ε → ε < ε₀ → (Q.form θ ε).IsKahlerForm (E × ℂ) := fun ε h1 h2 =>
    H.kahler (hpos' ε h1 h2)
  have hΩ' := hk (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < ε₀ := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hε
  have hneg0 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (continuous_neg (G := ℝ)).tendsto 0
    rw [neg_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hzero : Q.P + (0 : ℝ) • θ = Q.P := by rw [zero_smul, add_zero]
  refine ⟨ε₀, c, C, 𝒯, hε₀, hc, fun ε h1 h2 => ⟨(h𝒯 ε h1 h2).1, fun s hs x => ?_⟩,
    Q.form θ (ε₀ / 2), hΩ', ?_, ?_⟩
  · rw [(h𝒯 ε h1 h2).2.1 s x, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos h1]
    exact mul_le_mul_of_nonneg_left (hgrow s hs x) h1.le
  · have h1 := ((continuous_intMixed hF Q.P θ hΩ'.ricciForm).tendsto 0).comp hneg0
    rw [hzero] at h1
    refine (h1.const_mul (2 * ((finrank ℂ E).factorial : ℝ)⁻¹)).congr' ?_
    filter_upwards [hnear] with ε hε
    have hkε := hk ε hε.1 hε.2
    rw [(h𝒯 ε hε.1 hε.2).2.2.1, intDiv_scal' hF hkε, hF1,
      intMixed_ricciForm hF hkε.isClosed hkε hΩ']
    rfl
  · have h1 := ((continuous_intPow_one Q.P θ).tendsto 0).comp hneg0
    rw [hzero] at h1
    refine (h1.const_mul (((finrank ℂ (E × ℂ)).factorial : ℝ)⁻¹)).congr' ?_
    filter_upwards [hnear] with ε hε
    rw [(h𝒯 ε hε.1 hε.2).2.2.2]
    rfl

/-- `exists_tests` together with the limits of the two numbers in the slope formula. -/
private theorem SemistableModel.exists_tests_aux {𝒳 : Test D} (S : SemistableModel 𝒳) :
    ∃ (ε₀ c C : ℝ) (𝒵 : ℝ → Test D), 0 < ε₀ ∧ 0 ≤ c ∧
      (∀ ε, 0 < ε → ε < ε₀ → (𝒵 ε).toSncModel = S.Z ∧ (𝒵 ε).IsReduced ∧
        ∀ s, 0 ≤ s → ∀ x, |(𝒵 ε).ray s x - 𝒳.ray (S.d * s) x| ≤ ε * (c * s + C)) ∧
      ∃ (Ω' : SmoothTwoForm 𝓘(ℝ, E × ℂ) S.Z.Y) (hΩ' : Ω'.IsKahlerForm (E × ℂ)),
        Tendsto (fun ε => intDiv (𝒵 ε).Ω (scal (𝒵 ε).Ω)) (𝓝[>] 0)
          (𝓝 (2 * ((finrank ℂ E).factorial : ℝ)⁻¹ *
            intMixed (SmoothForm.mpullback S.f S.f_contMDiff_real 𝒳.Ω) hΩ'.ricciForm)) ∧
        Tendsto (fun ε => intDiv (𝒵 ε).Ω fun _ => 1) (𝓝[>] 0)
          (𝓝 (intDiv (SmoothForm.mpullback S.f S.f_contMDiff_real 𝒳.Ω) fun _ => 1)) := by
  obtain ⟨𝒵, h𝒵⟩ := S.exists_model
  obtain ⟨d, hd, Z, hred, f, hf, hfp, ord, hmon, J, a, hprin, hlift, e, he, θ, hθ, hamp⟩ := S
  change 𝒵.toSncModel = Z at h𝒵
  subst h𝒵
  let Q : PullData 𝒳 𝒵 := ⟨d, hd, f, hf, hfp, ord, hmon⟩
  obtain ⟨ε₀, c, C, 𝒯, h1, h2, h3, h4⟩ := Q.exists_family hred he hθ (fun y w hw h0 =>
    hamp y w hw ((rd_eq_complex hf y w).symm.trans h0))
  refine ⟨ε₀, c, C, 𝒯, h1, h2, fun ε h5 h6 => ⟨(h3 ε h5 h6).1, ?_, (h3 ε h5 h6).2⟩, h4⟩
  have h7 : (𝒯 ε).toSncModel.IsReduced := by rw [(h3 ε h5 h6).1]; exact hred
  exact h7

end Family

namespace SemistableModel

variable {𝒳 : Test D} (S : SemistableModel 𝒳)

/-- The perturbed classes on the reduction carry the structure of test configurations with reduced
central fibre. Their potentials differ from the pulled-back potential by at most `ε (c s + C)`. -/
theorem exists_tests : ∃ (ε₀ c C : ℝ) (𝒵 : ℝ → Test D), 0 < ε₀ ∧ 0 ≤ c ∧
    ∀ ε, 0 < ε → ε < ε₀ → (𝒵 ε).toSncModel = S.Z ∧ (𝒵 ε).IsReduced ∧
      ∀ s, 0 ≤ s → ∀ x, |(𝒵 ε).ray s x - 𝒳.ray (S.d * s) x| ≤ ε * (c * s + C) := by
  obtain ⟨ε₀, c, C, 𝒵, h1, h2, h3, -⟩ := S.exists_tests_aux
  exact ⟨ε₀, c, C, 𝒵, h1, h2, h3⟩

end SemistableModel

private theorem dist_toFin' (u w : D.Pot) : dist (D.toFin u) (D.toFin w) = D.d1 u w :=
  UniformSpace.Completion.dist_eq u w

/-- Two normalized potentials are at distance at most `2 δ` if they are `δ`-close up to a constant. -/
private theorem d1_le_of_normalized (hG : DarvasBermanLu D) (u w : D.Pot) (hu : D.energy u.1 = 0)
    (hw : D.energy w.1 = 0) (k δ : ℝ) (h : ∀ x, |u.1 x - w.1 x - k| ≤ δ) : D.d1 u w ≤ 2 * δ := by
  have := D.connected
  have hform : D.form (w.1 + ContMDiffMap.const k) = D.form w.1 := by
    have h0 : ddc (ContMDiffMap.const k : SmoothFun E M) = 0 := by
      rw [ddc, realIDelDelBar_const, smul_zero]
    have h1 : ddc (w.1 + ContMDiffMap.const k) = ddc w.1 + ddc (ContMDiffMap.const k) := by
      simp only [ddc, map_add, smul_add]
    rw [form, form, addDdc, addDdc, h1, h0, add_zero]
  let w' : D.Pot := ⟨w.1 + ContMDiffMap.const k, by
    change (D.form _).IsKahlerForm E
    rw [hform]; exact w.kahler, fun a x => congrArg (· + k) (w.invariant a x)⟩
  have hw' : ∀ x, w'.1 x = w.1 x + k := fun x => rfl
  have h1 : D.d1 u w' ≤ δ := KahlerTorus.d1_le_of_abs_le u w' δ fun x => by
    rw [hw', ← sub_sub]; exact h x
  have h2 : D.energy w'.1 = k := by rw [energy_add_const D.dim_pos w w' k hw', hw, zero_add]
  have h3 : |k| ≤ δ := by
    have h4 := (hG.energy_lipschitz u w').trans h1
    rwa [hu, h2, zero_sub, abs_neg] at h4
  refine KahlerTorus.d1_le_of_abs_le u w (2 * δ) fun x => ?_
  have h5 : u.1 x - w.1 x = (u.1 x - w.1 x - k) + k := by ring
  rw [h5]
  exact (abs_add_le _ _).trans (by linarith [h x])

/-- **Proposition 3.1.** -/
theorem KahlerTorus.reduction (hG : DarvasBermanLu D) (hM : ApostolovJubertLahdili D)
    (hS : SjostromDyrefelt D) (hX : ConfigurationRays D) (hK : SemistableReduction D) :
    D.Reduction := by
  intro 𝒳 U hU
  obtain ⟨S, hSlope⟩ := hK 𝒳
  obtain ⟨ε₀, c, C, 𝒵, hε₀, hc, hZ, Ω', hΩ', hlim1, hlim2⟩ := S.exists_tests_aux
  let ε : ℕ → ℝ := fun j => ε₀ / ((j : ℝ) + 2)
  have hεpos : ∀ j, 0 < ε j := fun j => by positivity
  have hεlt : ∀ j, ε j < ε₀ := fun j => by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hεlim' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hεlim, Eventually.of_forall hεpos⟩
  choose W hW using fun j => hX (𝒵 (ε j))
  have hd : (0 : ℝ) < S.d := by exact_mod_cast S.one_le_d
  refine ⟨S.d, fun j => 𝒵 (ε j), W, S.one_le_d, fun j => ⟨(hZ _ (hεpos j) (hεlt j)).2.1, hW j⟩, ?_, ?_⟩
  · have hbound : ∀ j, ∃ K : ℝ, ∀ s, 0 < s → dist (W j (s / S.d)) (U s) / s ≤
        K / s + 2 * ε j * c / S.d := by
      intro j
      obtain ⟨-, P, K₁, hP, hK₁⟩ := hW j
      obtain ⟨-, Q, K₂, hQ, hK₂⟩ := hU
      refine ⟨K₁ + K₂ + 2 * ε j * C, fun s hs => ?_⟩
      have ht : 0 ≤ s / S.d := (div_pos hs hd).le
      obtain ⟨hP0, a, ha⟩ := hP _ ht
      obtain ⟨hQ0, b, hb⟩ := hQ s hs.le
      have h1 : D.d1 (P (s / S.d)) (Q s) ≤ 2 * (ε j * (c * (s / S.d) + C)) := by
        refine d1_le_of_normalized hG _ _ hP0 hQ0 (b - a) _ fun x => ?_
        have h2 := (hZ _ (hεpos j) (hεlt j)).2.2 _ ht x
        rw [mul_div_cancel₀ _ hd.ne'] at h2
        rw [ha, hb]
        convert h2 using 2
        ring
      have h3 := hK₁ _ ht
      have h4 := hK₂ s hs.le
      rw [dist_comm] at h4
      have h5 : dist (W j (s / S.d)) (U s) ≤ K₁ + 2 * (ε j * (c * (s / S.d) + C)) + K₂ := by
        refine (dist_triangle4 _ (D.toFin (P (s / S.d))) (D.toFin (Q s)) _).trans ?_
        rw [dist_toFin']
        linarith
      rw [div_le_iff₀ hs]
      refine h5.trans (le_of_eq ?_)
      field_simp
      ring
    have hle : ∀ j, chordal (fun s => W j (s / S.d)) U ≤ 2 * ε j * c / S.d := by
      intro j
      obtain ⟨K, hK⟩ := hbound j
      have h1 : Tendsto (fun s : ℝ => K / s + 2 * ε j * c / S.d) atTop (𝓝 (0 + 2 * ε j * c / S.d)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      rw [zero_add] at h1
      rw [chordal, ← h1.limsup_eq]
      refine limsup_le_limsup ?_ ?_ h1.isBoundedUnder_le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using hK s hs
      · refine IsCoboundedUnder.of_frequently_ge (a := 0) (Eventually.frequently ?_)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        exact div_nonneg dist_nonneg hs.le
    have hge : ∀ j, 0 ≤ chordal (fun s => W j (s / S.d)) U := by
      intro j
      obtain ⟨K, hK⟩ := hbound j
      have h1 : Tendsto (fun s : ℝ => K / s + 2 * ε j * c / S.d) atTop (𝓝 (0 + 2 * ε j * c / S.d)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      refine le_limsup_of_frequently_le (Eventually.frequently ?_)
        (h1.isBoundedUnder_le.mono_le ?_)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        exact div_nonneg dist_nonneg hs.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using hK s hs
    refine squeeze_zero hge hle ?_
    have h2 := ((hεlim.const_mul 2).mul_const c).div_const (S.d : ℝ)
    simpa using h2
  · obtain ⟨θ, hθ⟩ := 𝒳.exists_isDivisorForm fun i => 1 - (𝒳.mult i : ℝ)
    have hUs : radial D.ordinary U = (𝒳.mabuchiNA θ : EReal) := ((hS 𝒳 θ hθ).1 U hU).limsup_eq
    have hWs : ∀ j, radial D.ordinary (W j) = ((𝒵 (ε j)).mabuchiNA 0 : EReal) := fun j =>
      ((hS _ 0 ((𝒵 (ε j)).mabuchiNA_zero (hZ _ (hεpos j) (hεlt j)).2.1).1).1 _ (hW j)).limsup_eq
    have hmix : ∀ j, intMixed (𝒵 (ε j)).Ω 0 = 0 := fun j => by
      have h := intMixed_smul (𝒵 (ε j)).Ω 0 0
      rwa [zero_smul, zero_mul] at h
    have hval : ∀ j, (𝒵 (ε j)).mabuchiNA 0 = -intDiv (𝒵 (ε j)).Ω (scal (𝒵 (ε j)).Ω) +
        8 * Real.pi * intDiv D.ω₀ (fun _ => 1) + D.scalAverage * intDiv (𝒵 (ε j)).Ω fun _ => 1 :=
      fun j => by rw [Test.mabuchiNA, hmix, mul_zero, add_zero]
    have hL := (((hlim1.comp hεlim').neg.add_const (8 * Real.pi * intDiv D.ω₀ fun _ => 1)).add
      ((hlim2.comp hεlim').const_mul D.scalAverage)).const_mul (S.d : ℝ)⁻¹
    have hE := hSlope θ hθ Ω' hΩ'
    rw [intMixed_smul] at hE
    have hval2 : (S.d : ℝ)⁻¹ * (-(2 * ((finrank ℂ E).factorial : ℝ)⁻¹ *
        intMixed (SmoothForm.mpullback S.f S.f_contMDiff_real 𝒳.Ω) hΩ'.ricciForm) +
          8 * Real.pi * intDiv D.ω₀ (fun _ => 1) + D.scalAverage *
            intDiv (SmoothForm.mpullback S.f S.f_contMDiff_real 𝒳.Ω) fun _ => 1) = 𝒳.mabuchiNA θ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [inv_mul_eq_iff_eq_mul₀ hd.ne', ← hE]
      field_simp
      ring
    rw [hval2] at hL
    rw [hUs]
    refine (EReal.tendsto_coe.2 hL).congr fun j => ?_
    rw [hWs, hval, EReal.coe_mul, EReal.coe_inv]
    rfl

end WeightedYTD
