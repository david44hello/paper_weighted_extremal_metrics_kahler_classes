/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ToroidalLattice
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Positivity

/-!
# A unimodular subdivision of the orthant is regular on every stratum

The cones of a unimodular subdivision of the orthant of all components restrict to the coordinate faces that belong
to the strata of the central fibre, and the restricted cones are regular for the lattice of the base change.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- The generators of a unimodular cone of full dimension are linearly independent. -/
private lemma fan_linearIndependent {ι : Type} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) {v : ι → ι → ℕ} {b : ι → ℕ}
    (hco : ∀ z : ι → ℤ, (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i → ∃ n : ι → ℤ, ∀ i, z i = ∑ k, n k * v k i) :
    LinearIndependent ℝ (fun k i => (v k i : ℝ)) := by
  classical
  have hd0 : (d : ℝ) ≠ 0 := by positivity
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

/-- A sum over all generators whose coefficients vanish outside of `K` is a sum over `K`. -/
private lemma fan_sum_eq {ι : Type} [Fintype ι] {R : Type*} [CommSemiring R] {K : ι → Prop} [DecidablePred K] {n : ℕ}
    (e : Fin n ≃ {k // K k}) {t w : ι → R} (ht : ∀ k, ¬K k → t k = 0) :
    ∑ k, t k * w k = ∑ l, t (e l) * w (e l) := by
  rw [Equiv.sum_comp e fun k : {k // K k} => t k * w k,
    ← Finset.sum_subtype (Finset.univ.filter K) (by simp) fun k => t k * w k, Finset.sum_filter_of_ne]
  intro k _ hk
  by_contra hK
  exact hk (by rw [ht k hK, zero_mul])

/-- **Restriction to the strata.** A subdivision of the orthant into unimodular cones is a regular subdivision of the
cone of every stratum. -/
theorem SncModel.isRegularSubdivision (𝒴 : SncModel E M) {d m : ℕ} (hd : 1 ≤ d) {a : Fin m → 𝒴.ι → ℕ}
    (ha : IsUnimodularFan 𝒴.mult d a) : 𝒴.IsRegularSubdivision d a := by
  classical
  refine ⟨ha.1, fun y hy j => ?_⟩
  obtain ⟨v, hvd, hvN, hvc⟩ := ha.2 j
  have hco : ∀ z : 𝒴.ι → ℤ, (d : ℤ) ∣ ∑ i, (𝒴.mult i : ℤ) * z i →
      ∃ n : 𝒴.ι → ℤ, ∀ i, z i = ∑ k, n k * v k i := fun z hz => by
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hvN z hz)
    refine ⟨n, fun i => ?_⟩
    rw [← hn]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hli := fan_linearIndependent hd hco
  let K : 𝒴.ι → Prop := fun k => ∀ i, y ∉ 𝒴.comp i → v k i = 0
  let e : Fin (Fintype.card {k // K k}) ≃ {k // K k} := (Fintype.equivFin {k // K k}).symm
  refine ⟨Fintype.card {k // K k}, fun l => v (e l), ?_, ?_, ?_, ?_, fun l => hvd _⟩
  · exact hli.comp (fun l => (e l : 𝒴.ι)) (Subtype.val_injective.comp e.injective)
  · ext x
    constructor
    · rintro ⟨hx0, hxy, hxa⟩
      obtain ⟨t, ht0, ht⟩ := (hvc x).1 ⟨hx0, hxa⟩
      have htK : ∀ k, ¬K k → t k = 0 := fun k hk => by
        simp only [K, not_forall] at hk
        obtain ⟨i, hi, hvi⟩ := hk
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (ht0 k) (Nat.cast_nonneg (v k i))).1
          ((ht i).symm.trans (hxy i hi)) k (Finset.mem_univ k)
        exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_ne_zero.2 hvi)
      exact ⟨fun l => t (e l), fun l => ht0 _, fun i => (ht i).trans (fan_sum_eq e htK)⟩
    · rintro ⟨s, hs0, hs⟩
      let s' : 𝒴.ι → ℝ := fun k => if hk : K k then s (e.symm ⟨k, hk⟩) else 0
      have hs' : ∀ k, ¬K k → s' k = 0 := fun k hk => dif_neg hk
      have hse : ∀ l, s' (e l) = s l := fun l => by
        simp only [s', dif_pos (e l).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      have hs0' : ∀ k, 0 ≤ s' k := fun k => by
        by_cases hk : K k
        · simp only [s', dif_pos hk]
          exact hs0 _
        · exact (hs' k hk).ge
      obtain ⟨hx0, hxa⟩ := (hvc x).2 ⟨s', hs0', fun i => by
        rw [fan_sum_eq e hs']
        simp only [hse]
        exact hs i⟩
      refine ⟨hx0, fun i hi => ?_, hxa⟩
      rw [hs i]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 ((e l).2 i hi))
  · intro l
    refine (𝒴.mem_coverLattice_iff hd hy _).2 ⟨fun i hi => ?_, 1, ?_⟩
    · exact_mod_cast (e l).2 i hi
    · rw [mul_one]
      exact_mod_cast hvd (e l)
  · intro z hz hspan
    obtain ⟨n, hn⟩ := hco z ((𝒴.mem_coverLattice_iff hd hy z).1 hz).2
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
    let s' : 𝒴.ι → ℝ := fun k => if hk : K k then s (e.symm ⟨k, hk⟩) else 0
    have hs' : ∀ k, ¬K k → s' k = 0 := fun k hk => dif_neg hk
    have hse : ∀ l, s' (e l) = s l := fun l => by
      simp only [s', dif_pos (e l).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    have hns : ∀ k, (n k : ℝ) - s' k = 0 := Fintype.linearIndependent_iff.1 hli _ (by
      ext i
      have h1 : (z i : ℝ) = ∑ k, (n k : ℝ) * v k i := by exact_mod_cast hn i
      have h2 : (z i : ℝ) = ∑ k, s' k * v k i := by
        rw [fan_sum_eq e hs']
        simp only [hse]
        have h3 := congrFun hs i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        exact h3.symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
      rw [← h1, ← h2, sub_self])
    have hn0 : ∀ k, ¬K k → n k = 0 := fun k hk => by
      have h1 := hns k
      rw [hs' k hk, sub_zero] at h1
      exact_mod_cast h1
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun l => n (e l), ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hn i, fan_sum_eq e hn0]

variable {D : KahlerTorus E M r} [T2Space M]

/-- The toroidal blowup for a unimodular subdivision of the orthant. -/
theorem toroidalReduction (h : Published.ToroidalBlowups D) : Published.ToroidalReduction D :=
  fun 𝒳 d m a hd ha => h 𝒳 d m a hd (𝒳.toSncModel.isRegularSubdivision hd ha)

end WeightedYTD
