/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Triangulation
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exponents of the monomial ideal

The heights of a regular unimodular triangulation are made rational, the denominators are cleared, and a common
linear form makes all exponents nonnegative.
-/

@[expose] public section

open Finset

namespace WeightedYTD

/-- A point of the convex hull of the vertices is a convex combination of them. -/
private lemma exists_of_mem_convexHull {ι : Type} [Fintype ι] {v : ι → ι → ℕ} {x : ι → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun k i => (v k i : ℝ))) :
    ∃ t : ι → ℝ, (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1 ∧ ∀ i, x i = ∑ k, t k * v k i := by
  classical
  let S : Set (ι → ℝ) :=
    {y | ∃ t : ι → ℝ, (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1 ∧ ∀ i, y i = ∑ k, t k * v k i}
  have hS : Convex ℝ S := by
    rintro y ⟨t, ht0, ht1, hty⟩ z ⟨s, hs0, hs1, hsz⟩ a b ha hb hab
    refine ⟨fun k => a * t k + b * s k,
      fun k => add_nonneg (mul_nonneg ha (ht0 k)) (mul_nonneg hb (hs0 k)), ?_, fun i => ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ht1, hs1, mul_one, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hty, hsz, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
  have hsub : (Set.range fun k i => (v k i : ℝ)) ⊆ S := by
    rintro _ ⟨k, rfl⟩
    exact ⟨fun k' => if k' = k then 1 else 0, fun k' => by dsimp only; split_ifs <;> norm_num, by simp,
      fun i => by simp⟩
  exact convexHull_min hsub hS hx

/-- If the differences of the vertices generate the integral vectors of height `0`, then the vertices generate
the integral vectors whose height is divisible by `d`. -/
private lemma mem_span_of_dvd {ι : Type} [Fintype ι] [Nonempty ι] {b : ι → ℕ} {d : ℕ} {v : ι → ι → ℕ}
    (hvd : ∀ k, ∑ i, b i * v k i = d)
    (hspan : ∀ z : ι → ℤ, ∑ i, (b i : ℤ) * z i = 0 →
      z ∈ Submodule.span ℤ {w | ∃ k k', w = fun i => (v k i : ℤ) - v k' i})
    (z : ι → ℤ) (hz : (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i) :
    z ∈ Submodule.span ℤ (Set.range fun k i => (v k i : ℤ)) := by
  obtain ⟨q, hq⟩ := hz
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hmem : ∀ k, (fun i => (v k i : ℤ)) ∈ Submodule.span ℤ (Set.range fun k i => (v k i : ℤ)) :=
    fun k => Submodule.subset_span ⟨k, rfl⟩
  have h1 : (fun i => z i - q * v k₀ i) ∈ Submodule.span ℤ (Set.range fun k i => (v k i : ℤ)) := by
    refine (Submodule.span_le.2 ?_) (hspan _ ?_)
    · rintro w ⟨k, k', rfl⟩
      exact Submodule.sub_mem _ (hmem k) (hmem k')
    · have h2 : ∑ i, (b i : ℤ) * v k₀ i = d := by exact_mod_cast hvd k₀
      have h3 : ∑ i, (b i : ℤ) * (z i - q * v k₀ i) =
          ∑ i, (b i : ℤ) * z i - q * ∑ i, (b i : ℤ) * v k₀ i := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [h3, h2, hq]
      ring
  have h3 := Submodule.add_mem _ h1 (Submodule.smul_mem _ q (hmem k₀))
  convert h3 using 1
  ext i
  simp

/-- The coordinates with respect to the vertices of a cell are unique. -/
private lemma coord_unique {ι : Type} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) {v : ι → ι → ℕ} {b : ι → ℕ}
    (hco : ∀ z : ι → ℤ, (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i → ∃ n : ι → ℤ, ∀ i, z i = ∑ k, n k * v k i)
    {s t : ι → ℝ} (h : ∀ i, ∑ k, s k * v k i = ∑ k, t k * v k i) : s = t := by
  classical
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hli : LinearIndependent ℝ (fun k i => (v k i : ℝ)) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    intro x _
    have hx : x = ∑ i, (x i / d) • (fun i' => (((Pi.single i (d : ℤ) : ι → ℤ) i' : ℤ) : ℝ)) := by
      ext i'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i']
      · simp [hd0]
      · intro i _ hi
        simp [Pi.single_eq_of_ne' hi]
      · simp
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    obtain ⟨n, hn⟩ := hco (Pi.single i (d : ℤ)) (by simp [Pi.single_apply])
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => (n k : ℝ), ?_⟩
    ext i'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hn i']
    push_cast
    rfl
  have h0 := Fintype.linearIndependent_iff.1 hli (fun k => s k - t k) (by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, h i, sub_self,
      Pi.zero_apply])
  ext k
  exact sub_eq_zero.1 (h0 k)

/-- The integral points of a cell are its vertices. -/
private lemma exists_vertex_eq {ι : Type} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) {v : ι → ι → ℕ} {b : ι → ℕ}
    (hco : ∀ z : ι → ℤ, (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i → ∃ n : ι → ℤ, ∀ i, z i = ∑ k, n k * v k i)
    {w : ι → ℕ} (hw : ∑ i, b i * w i = d) {t : ι → ℝ} (ht0 : ∀ k, 0 ≤ t k) (ht1 : ∑ k, t k = 1)
    (hwt : ∀ i, (w i : ℝ) = ∑ k, t k * v k i) : ∃ k, v k = w := by
  classical
  obtain ⟨n, hn⟩ := hco (fun i => (w i : ℤ)) ⟨1, by rw [mul_one]; exact_mod_cast hw⟩
  have hnt : (fun k => (n k : ℝ)) = t := by
    refine coord_unique hd hco fun i => ?_
    rw [← hwt i]
    exact_mod_cast (hn i).symm
  have hn0 : ∀ k, 0 ≤ n k := fun k => by
    have := ht0 k
    rw [← hnt] at this
    dsimp only at this
    exact_mod_cast this
  have hn1 : ∑ k, n k = 1 := by
    rw [← hnt] at ht1
    dsimp only at ht1
    exact_mod_cast ht1
  obtain ⟨k, hk⟩ : ∃ k, 1 ≤ n k := by
    by_contra hcon
    push Not at hcon
    have : ∑ k, n k ≤ 0 := sum_nonpos fun k _ => by have := hcon k; omega
    omega
  have hsplit := Finset.add_sum_erase univ n (mem_univ k)
  have hrest0 : 0 ≤ ∑ l ∈ univ.erase k, n l := sum_nonneg fun l _ => hn0 l
  have hk1 : n k = 1 := by omega
  have hrest : ∑ l ∈ univ.erase k, n l = 0 := by omega
  have hz := (sum_eq_zero_iff_of_nonneg fun l _ => hn0 l).1 hrest
  refine ⟨k, funext fun i => ?_⟩
  have h2 := hn i
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [hz l (by simp [hl]), zero_mul]) (by simp), hk1,
    one_mul] at h2
  exact_mod_cast h2.symm

/-- Integral linear forms with the same strict inequalities at the vertices as the real forms `ℓ j`. -/
private lemma exists_heights {ι : Type} [Fintype ι] {m d : ℕ} (hd : 1 ≤ d) {b : ι → ℕ}
    (ℓ : Fin m → ι → ℝ) (v : Fin m → ι → ι → ℕ) (hvd : ∀ j k, ∑ i, b i * v j k i = d)
    (hco : ∀ j (z : ι → ℤ), (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i →
      ∃ n : ι → ℤ, ∀ i, z i = ∑ k, n k * v j k i)
    (hmin : ∀ j k j', ∑ i, ℓ j i * v j k i ≤ ∑ i, ℓ j' i * v j k i)
    (hvert : ∀ j j' k', ∑ i, ℓ j i * v j' k' i ≤ ∑ i, ℓ j' i * v j' k' i → ∃ k, v j k = v j' k') :
    ∃ A p : Fin m → ι → ℤ, (∀ j k, ∑ i, A j i * v j k i = d * p j k) ∧
      (∀ j j' k', d * p j' k' ≤ ∑ i, A j i * v j' k' i) ∧
      ∀ j j' k', ∑ i, A j i * v j' k' i ≤ d * p j' k' → ∃ k, v j k = v j' k' := by
  classical
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  choose M hM using fun j j' k' => hco j (fun i => (v j' k' i : ℤ))
    ⟨1, by rw [mul_one]; exact_mod_cast hvd j' k'⟩
  choose n hn using fun j i => hco j (Pi.single i (d : ℤ)) (by simp [Pi.single_apply])
  -- a large common denominator
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j j' k',
      0 < ∑ i, ℓ j i * v j' k' i - ∑ i, ℓ j' i * v j' k' i →
      ∑ k, |(M j j' k' k : ℝ)| <
        N * (∑ i, ℓ j i * v j' k' i - ∑ i, ℓ j' i * v j' k' i) := by
    have hev : ∀ᶠ N : ℕ in Filter.atTop, ∀ j j' k',
        0 < ∑ i, ℓ j i * v j' k' i - ∑ i, ℓ j' i * v j' k' i →
        ∑ k, |(M j j' k' k : ℝ)| <
          N * (∑ i, ℓ j i * v j' k' i - ∑ i, ℓ j' i * v j' k' i) := by
      simp only [Filter.eventually_all]
      intro j j' k' hpos
      exact (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_gt_atTop _
    exact hev.exists
  let p : Fin m → ι → ℤ := fun j k => ⌊N * ∑ i, ℓ j i * v j k i⌋
  let A : Fin m → ι → ℤ := fun j i => ∑ l, n j i l * p j l
  have hdelta : ∀ j k l, ∑ i, (v j k i : ℤ) * n j i l = if l = k then (d : ℤ) else 0 := by
    intro j k
    have h1 : (fun l => ((∑ i, (v j k i : ℤ) * n j i l : ℤ) : ℝ)) =
        fun l => (((if l = k then (d : ℤ) else 0 : ℤ)) : ℝ) := by
      refine coord_unique hd (hco j) fun i' => ?_
      have h2 : ∑ l, (∑ i, (v j k i : ℤ) * n j i l) * (v j l i' : ℤ) =
          ∑ l, (if l = k then (d : ℤ) else 0) * (v j l i' : ℤ) := by
        calc ∑ l, (∑ i, (v j k i : ℤ) * n j i l) * (v j l i' : ℤ)
            = ∑ i, (v j k i : ℤ) * ∑ l, n j i l * v j l i' := by
              simp only [sum_mul, mul_sum]
              rw [sum_comm]
              exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          _ = ∑ i, (v j k i : ℤ) * (Pi.single i (d : ℤ) : ι → ℤ) i' :=
              sum_congr rfl fun i _ => by rw [hn j i i']
          _ = _ := by simp [Pi.single_apply, mul_comm]
      exact_mod_cast h2
    intro l
    exact_mod_cast congrFun h1 l
  have hA1 : ∀ j k, ∑ i, A j i * v j k i = d * p j k := by
    intro j k
    calc ∑ i, A j i * v j k i = ∑ l, (∑ i, (v j k i : ℤ) * n j i l) * p j l := by
          simp only [A, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by simp [hdelta]
  have hA2 : ∀ j j' k', ∑ i, A j i * v j' k' i = d * ∑ k, M j j' k' k * p j k := by
    intro j j' k'
    calc ∑ i, A j i * v j' k' i = ∑ i, A j i * ∑ k, M j j' k' k * v j k i :=
          sum_congr rfl fun i _ => by rw [← hM j j' k' i]
      _ = ∑ k, M j j' k' k * ∑ i, A j i * v j k i := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [hA1, mul_sum]
          exact sum_congr rfl fun _ _ => by ring
  have hstrict : ∀ j j' k', 0 < ∑ i, ℓ j i * v j' k' i - ∑ i, ℓ j' i * v j' k' i →
      p j' k' < ∑ k, M j j' k' k * p j k := by
    intro j j' k' hpos
    have h1 := hN j j' k' hpos
    have h2 : ∑ i, ℓ j i * (v j' k' i : ℝ) = ∑ k, (M j j' k' k : ℝ) * ∑ i, ℓ j i * v j k i := by
      calc ∑ i, ℓ j i * (v j' k' i : ℝ) = ∑ i, ℓ j i * ∑ k, (M j j' k' k : ℝ) * v j k i :=
            sum_congr rfl fun i _ => by
              have := hM j j' k' i
              rw [show (v j' k' i : ℝ) = ∑ k, (M j j' k' k : ℝ) * v j k i by exact_mod_cast this]
        _ = _ := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have h3 : (p j' k' : ℝ) ≤ N * ∑ i, ℓ j' i * v j' k' i := Int.floor_le _
    have h4 : N * ∑ i, ℓ j i * (v j' k' i : ℝ) - ∑ k, |(M j j' k' k : ℝ)| ≤
        ∑ k, (M j j' k' k : ℝ) * p j k := by
      rw [h2, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun k _ => ?_
      have h5 : |(N * ∑ i, ℓ j i * (v j k i : ℝ)) - p j k| ≤ 1 := by
        have h6 : (p j k : ℝ) ≤ N * ∑ i, ℓ j i * v j k i := Int.floor_le _
        have h7 : N * ∑ i, ℓ j i * (v j k i : ℝ) < p j k + 1 := Int.lt_floor_add_one _
        rw [abs_le]
        constructor <;> linarith
      have h8 : (M j j' k' k : ℝ) * ((N * ∑ i, ℓ j i * (v j k i : ℝ)) - p j k) ≤
          |(M j j' k' k : ℝ)| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) h5
      linarith
    have h9 : (p j' k' : ℝ) < ∑ k, (M j j' k' k : ℝ) * p j k := by linarith
    exact_mod_cast h9
  refine ⟨A, p, hA1, fun j j' k' => ?_, fun j j' k' hle => ?_⟩
  · rcases lt_or_ge 0 (∑ i, ℓ j i * v j' k' i - ∑ i, ℓ j' i * v j' k' i) with hpos | hneg
    · rw [hA2]
      exact mul_le_mul_of_nonneg_left (hstrict j j' k' hpos).le hdZ.le
    · obtain ⟨k, hk⟩ := hvert j j' k' (by linarith)
      have h1 : p j k = p j' k' := by
        have h2 := hmin j k j'
        have h3 := hmin j' k' j
        rw [hk] at h2
        simp only [p, hk, le_antisymm h2 h3]
      rw [← hk, hA1, h1]
  · refine hvert j j' k' ?_
    by_contra hcon
    have h1 := hstrict j j' k' (by linarith)
    rw [hA2] at hle
    exact absurd (le_of_mul_le_mul_left hle hdZ) (not_le.2 h1)

/-- For positive multiplicities `b` there are a degree `d` and exponents that subdivide the orthant into unimodular
cones. -/
theorem exists_isUnimodularFan (h : UnimodularTriangulation) {ι : Type} [Fintype ι] [Nonempty ι] (b : ι → ℕ)
    (hb : ∀ i, 0 < b i) : ∃ (d m : ℕ) (a : Fin m → ι → ℕ), 1 ≤ d ∧ IsUnimodularFan b d a := by
  classical
  have hd₀ : 1 ≤ ∏ i, b i := Finset.prod_pos fun i _ => hb i
  obtain ⟨c, m, ℓ, hc, hm, hcell⟩ := h ι b (∏ i, b i) hb hd₀ fun i => dvd_prod_of_mem b (mem_univ i)
  choose v hvd' hspan hcell using hcell
  obtain ⟨d, hdef⟩ : ∃ d, d = c * ∏ i, b i := ⟨_, rfl⟩
  have hd : 1 ≤ d := hdef ▸ Nat.mul_pos hc hd₀
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hvd : ∀ j k, ∑ i, b i * v j k i = d := fun j k => (hvd' j k).trans hdef.symm
  have hdcast : (c : ℝ) * ((∏ i, b i : ℕ) : ℝ) = d := by rw [hdef]; push_cast; rfl
  have hlat : ∀ j (z : ι → ℤ), (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i →
      z ∈ Submodule.span ℤ (Set.range fun k i => (v j k i : ℤ)) :=
    fun j => mem_span_of_dvd (hvd j) (hspan j)
  have hco : ∀ j (z : ι → ℤ), (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i →
      ∃ n : ι → ℤ, ∀ i, z i = ∑ k, n k * v j k i := by
    intro j z hz
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hlat j z hz)
    exact ⟨n, fun i => by rw [← hn]; simp⟩
  have hin : ∀ j (x : ι → ℝ), (∀ i, 0 ≤ x i) → ∑ i, (b i : ℝ) * x i = d →
      (∀ j', ∑ i, ℓ j i * x i ≤ ∑ i, ℓ j' i * x i) →
      ∃ t : ι → ℝ, (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1 ∧ ∀ i, x i = ∑ k, t k * v j k i := by
    intro j x hx0 hxd hxl
    refine exists_of_mem_convexHull ?_
    rw [← hcell j]
    exact ⟨hx0, hxd.trans hdcast.symm, hxl⟩
  have hmin : ∀ j k j', ∑ i, ℓ j i * v j k i ≤ ∑ i, ℓ j' i * v j k i := by
    intro j k j'
    have h1 : (fun i => (v j k i : ℝ)) ∈ convexHull ℝ (Set.range fun k i => (v j k i : ℝ)) :=
      subset_convexHull ℝ _ ⟨k, rfl⟩
    rw [← hcell j] at h1
    exact h1.2.2 j'
  have hvert : ∀ j j' k', ∑ i, ℓ j i * v j' k' i ≤ ∑ i, ℓ j' i * v j' k' i →
      ∃ k, v j k = v j' k' := by
    intro j j' k' hle
    obtain ⟨t, ht0, ht1, ht⟩ := hin j (fun i => (v j' k' i : ℝ)) (fun i => Nat.cast_nonneg _)
      (by exact_mod_cast hvd j' k') fun j'' => hle.trans (hmin j' k' j'')
    exact exists_vertex_eq hd (hco j) (hvd j' k') ht0 ht1 ht
  obtain ⟨A, p, hA1, hA2, hA3⟩ := exists_heights hd ℓ v hvd hco hmin hvert
  -- the comparison of the integral forms on the orthant
  have hcone : ∀ j (x : ι → ℝ),
      ((∀ i, 0 ≤ x i) ∧ ∀ j', ∑ i, (A j i : ℝ) * x i ≤ ∑ i, (A j' i : ℝ) * x i) ↔
        ∃ t : ι → ℝ, (∀ k, 0 ≤ t k) ∧ ∀ i, x i = ∑ k, t k * v j k i := by
    have hlin : ∀ j₁ j₂ (x t : ι → ℝ), (∀ i, x i = ∑ k, t k * v j₂ k i) →
        ∑ i, (A j₁ i : ℝ) * x i = ∑ k, t k * ((∑ i, A j₁ i * v j₂ k i : ℤ) : ℝ) := by
      intro j₁ j₂ x t hx
      push_cast
      simp only [hx, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    intro j x
    constructor
    · rintro ⟨hx0, hxA⟩
      -- the point lies in the cone of some cell `j'`
      obtain ⟨j', s, hs0, hs⟩ : ∃ (j' : Fin m) (s : ι → ℝ), (∀ k, 0 ≤ s k) ∧
          ∀ i, x i = ∑ k, s k * v j' k i := by
        have hterm : ∀ i ∈ univ, 0 ≤ (b i : ℝ) * x i :=
          fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx0 i)
        rcases (sum_nonneg hterm).eq_or_lt with hzero | hpos
        · have h1 := (sum_eq_zero_iff_of_nonneg hterm).1 hzero.symm
          refine ⟨j, fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
          have h2 : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
          simpa [h2] using h1 i (mem_univ i)
        · set H : ℝ := ∑ i, (b i : ℝ) * x i with hH
          have : Nonempty (Fin m) := ⟨j⟩
          obtain ⟨j', hj'⟩ := Finite.exists_min fun j' : Fin m => ∑ i, ℓ j' i * (d / H * x i)
          obtain ⟨t, ht0, -, ht⟩ := hin j' (fun i => d / H * x i)
            (fun i => mul_nonneg (div_nonneg hdR.le hpos.le) (hx0 i)) (by
              calc ∑ i, (b i : ℝ) * (d / H * x i) = d / H * ∑ i, (b i : ℝ) * x i := by
                    rw [mul_sum]
                    exact sum_congr rfl fun _ _ => by ring
                _ = d := by rw [← hH]; field_simp) hj'
          refine ⟨j', fun k => H / d * t k,
            fun k => mul_nonneg (div_nonneg hpos.le hdR.le) (ht0 k), fun i => ?_⟩
          calc x i = H / d * (d / H * x i) := by field_simp
            _ = _ := by
              rw [ht i, mul_sum]
              exact sum_congr rfl fun _ _ => by ring
      have h1 := hxA j'
      rw [hlin j j' x s hs, hlin j' j' x s hs, ← sub_nonpos, ← sum_sub_distrib] at h1
      have hge : ∀ k ∈ univ, 0 ≤ s k * ((∑ i, A j i * v j' k i : ℤ) : ℝ) -
          s k * ((∑ i, A j' i * v j' k i : ℤ) : ℝ) := by
        intro k _
        rw [← mul_sub, hA1 j' k]
        refine mul_nonneg (hs0 k) (sub_nonneg.2 ?_)
        exact_mod_cast hA2 j j' k
      have h2 := (sum_eq_zero_iff_of_nonneg hge).1 (le_antisymm h1 (sum_nonneg hge))
      have h3 : ∀ k, s k = 0 ∨ ∃ l, v j l = v j' k := by
        intro k
        have h4 := h2 k (mem_univ k)
        rw [← mul_sub] at h4
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact Or.inl h5
        · refine Or.inr (hA3 j j' k ?_)
          have h6 : ∑ i, A j i * (v j' k i : ℤ) = ∑ i, A j' i * (v j' k i : ℤ) := by
            exact_mod_cast sub_eq_zero.1 h5
          rw [h6, hA1]
      have hx : x = ∑ k, fun i => s k * (v j' k i : ℝ) := by
        ext i
        rw [hs i, Finset.sum_apply]
      rw [hx]
      refine Finset.sum_induction (fun k i => s k * (v j' k i : ℝ))
        (fun y : ι → ℝ => ∃ t : ι → ℝ, (∀ k, 0 ≤ t k) ∧ ∀ i, y i = ∑ k, t k * v j k i) ?_ ?_ ?_
      · rintro y z ⟨t, ht0, ht⟩ ⟨u, hu0, hu⟩
        exact ⟨fun k => t k + u k, fun k => add_nonneg (ht0 k) (hu0 k), fun i => by
          simp only [Pi.add_apply, ht, hu, add_mul, sum_add_distrib]⟩
      · exact ⟨fun _ => 0, fun _ => le_rfl, fun i => by simp⟩
      · intro k _
        rcases h3 k with h4 | ⟨l, hl⟩
        · exact ⟨fun _ => 0, fun _ => le_rfl, fun i => by simp [h4]⟩
        · exact ⟨fun k' => if k' = l then s k else 0,
            fun k' => by dsimp only; split_ifs; exacts [hs0 k, le_rfl], fun i => by simp [hl]⟩
    · rintro ⟨t, ht0, ht⟩
      refine ⟨fun i => ?_, fun j' => ?_⟩
      · rw [ht i]
        exact sum_nonneg fun k _ => mul_nonneg (ht0 k) (Nat.cast_nonneg _)
      · rw [hlin j j x t ht, hlin j' j x t ht]
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ht0 k)
        rw [hA1 j k]
        exact_mod_cast hA2 j' j k
  -- a common linear form makes the coefficients natural numbers
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ j i, 0 ≤ A j i + K := by
    refine ⟨∑ j, ∑ i, |A j i|, fun j i => ?_⟩
    have h1 : |A j i| ≤ ∑ i, |A j i| :=
      single_le_sum (f := fun i => |A j i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h2 : ∑ i, |A j i| ≤ ∑ j, ∑ i, |A j i| :=
      single_le_sum (f := fun j => ∑ i, |A j i|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ j)
    have h3 := neg_abs_le (A j i)
    linarith
  refine ⟨d, m, fun j i => (A j i + K).toNat, hd, hm, fun j => ⟨v j, hvd j, hlat j, fun x => ?_⟩⟩
  have hcast : ∀ j', ∑ i, (((A j' i + K).toNat : ℕ) : ℝ) * x i =
      ∑ i, (A j' i : ℝ) * x i + K * ∑ i, x i := by
    intro j'
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (((A j' i + K).toNat : ℕ) : ℝ) = A j' i + K := by
      exact_mod_cast Int.toNat_of_nonneg (hK j' i)
    rw [h1]
    ring
  simp only [hcast, add_le_add_iff_right]
  exact hcone j x

end WeightedYTD
