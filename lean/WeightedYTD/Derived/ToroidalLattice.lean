/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Toroidal

/-!
# The lattice of a base change

Near a central point the loops that lift to closed loops of the covering `ζ^d = τ` are those whose winding vector `z`
satisfies `d ∣ ∑ b_i z_i`, where the `b_i` are the multiplicities of the components.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Linearly independent functionals take arbitrary values. -/
private theorem lattice_exists_apply_eq {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite κ]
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

/-- Near a central point the base coordinate is the monomial with the multiplicities as exponents. -/
private theorem SncModel.lattice_base_eq (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) :
    𝒴.base p = ((∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i : ℂ) : OnePoint ℂ) := by
  obtain ⟨h1, h2⟩ := 𝒴.fibre_eq y hy p hp
  have h3 : ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = coordZero (𝒴.base p) := by
    rw [h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]
  rw [h3]
  generalize 𝒴.base p = b at h1
  induction b using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => simp [coordZero]

/-- The winding number of a monomial is the sum of the winding numbers with the exponents as weights. -/
private theorem lattice_prod_turn {κ : Type*} [Fintype κ] (b : κ → ℕ) (z : κ → ℤ) (g : κ → ℂ) (t : ℝ) :
    ∏ i, (Complex.exp (2 * Real.pi * Complex.I * z i * t) * g i) ^ b i =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, (b i : ℤ) * z i : ℤ) * t) * ∏ i, g i ^ b i := by
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A closed loop whose `d`-th power turns `N` times around `0` exists only for `d ∣ N`. -/
private theorem lattice_dvd_of_loop {d : ℕ} (hd : 1 ≤ d) {N : ℤ} {ζ : ℝ → ℂ} (hζ : Continuous ζ)
    (h1 : ζ 1 = ζ 0) (h0 : ζ 0 ≠ 0)
    (h : ∀ t : ℝ, ζ t ^ d = Complex.exp (2 * Real.pi * Complex.I * N * t) * ζ 0 ^ d) : (d : ℤ) ∣ N := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let c : ℝ → ℂ := fun t => ζ t * Complex.exp (-(2 * Real.pi * Complex.I * N * t / d))
  have hc : Continuous c := by fun_prop
  have hpow : ∀ t, c t ^ d = ζ 0 ^ d := by
    intro t
    simp only [c]
    rw [mul_pow, h t, ← Complex.exp_nat_mul, mul_right_comm, ← Complex.exp_add]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * N * t + d * -(2 * Real.pi * Complex.I * N * t / d) = 0 by
      field_simp; ring]
    simp
  have hfin : {w : ℂ | w ^ d = ζ 0 ^ d}.Finite := by
    refine (Polynomial.nthRoots d (ζ 0 ^ d)).toFinset.finite_toSet.subset fun w hw => ?_
    simpa [Polynomial.mem_nthRoots (show 0 < d by omega)] using hw
  have hconst : c 1 = c 0 := isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hc.continuousOn
    (fun t _ => hpow t) (Set.mem_univ _) (Set.mem_univ _)
  have hexp : Complex.exp (-(2 * Real.pi * Complex.I * N / d)) = 1 := by
    refine mul_left_cancel₀ h0 ?_
    simpa [c, h1] using hconst
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨-n, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h3 : (N : ℂ) = d * (-n : ℂ) := by
    refine mul_left_cancel₀ h2 ?_
    field_simp at hn
    linear_combination (-2 * Real.pi * Complex.I : ℂ) * hn
  exact_mod_cast h3

/-- For integers `z i` there is a small loop near a central point with these winding numbers. -/
private theorem SncModel.lattice_exists_loop (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y)
    {z : 𝒴.ι → ℤ} (hz : ∀ i, y ∉ 𝒴.comp i → z i = 0) :
    ∃ (γ : ℝ → 𝒴.Y) (g : 𝒴.ι → ℂ), Continuous γ ∧ γ 1 = γ 0 ∧ (∀ t, γ t ∈ (𝒴.chart y).source) ∧
      (∀ i, g i ≠ 0) ∧ ∀ i (t : ℝ),
        𝒴.localEqn y i (γ t) = Complex.exp (2 * Real.pi * Complex.I * z i * t) * g i := by
  classical
  have hdir : ∀ i, ∃ w, ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = if k = i then 1 else 0 := by
    intro i
    obtain ⟨w, hw⟩ := lattice_exists_apply_eq (𝒴.independent y hy) fun k => if (k : 𝒴.ι) = i then 1 else 0
    exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩
  choose e he using hdir
  let w : ℝ → E × ℂ := fun t => ∑ i, Complex.exp (2 * Real.pi * Complex.I * z i * t) • e i
  have hw : Continuous w := by fun_prop
  have hw1 : w 1 = w 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : Complex.exp (2 * Real.pi * Complex.I * z i) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨z i, by ring⟩
    simp [h1]
  have hbound : ∀ t, ‖w t‖ ≤ ∑ i, ‖e i‖ := by
    intro t
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * z i * t)‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * z i * t = ((2 * Real.pi * z i * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_smul, h1, one_mul]
  have hC : 0 ≤ ∑ i, ‖e i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (𝒴.chart y).open_target _
    ((𝒴.chart y).map_source (𝒴.chart_mem y).2)
  let ε : ℝ := δ / (∑ i, ‖e i‖ + 1)
  have hε : 0 < ε := by positivity
  have hεC : ε * ∑ i, ‖e i‖ < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let q : ℝ → E × ℂ := fun t => 𝒴.chart y y + (ε : ℂ) • w t
  have hq : ∀ t, q t ∈ (𝒴.chart y).target := by
    intro t
    refine hball ?_
    rw [mem_ball_iff_norm]
    simp only [q, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (hbound t) hε.le).trans_lt hεC
  have hqc : Continuous q := by fun_prop
  refine ⟨fun t => (𝒴.chart y).symm (q t), fun i => if y ∈ 𝒴.comp i then (ε : ℂ) else 1,
    (𝒴.chart y).continuousOn_symm.comp_continuous hqc hq, by simp only [q, hw1],
    fun t => (𝒴.chart y).map_target (hq t), fun i => ?_, fun i t => ?_⟩
  · dsimp only
    split_ifs
    · exact_mod_cast hε.ne'
    · exact one_ne_zero
  · by_cases hi : y ∈ 𝒴.comp i
    · simp only [localEqn, hi, if_true]
      rw [(𝒴.chart y).right_inv (hq t)]
      simp only [q, w, add_sub_cancel_left, map_smul, map_sum, he _ i hi, smul_eq_mul]
      simp [mul_comm]
    · simp [localEqn, hi, hz i hi]

/-- **The lattice of a branch.** The winding vectors of the loops near `y` that lift to closed loops of the covering
`ζ^d = τ` are the vectors `z` with support in the components through `y` and `d ∣ ∑ b_i z_i`. -/
theorem SncModel.mem_coverLattice_iff (𝒴 : SncModel E M) {d : ℕ} (hd : 1 ≤ d) {y : 𝒴.Y} (hy : 𝒴.Central y)
    (z : 𝒴.ι → ℤ) : z ∈ 𝒴.coverLattice d y ↔
      (∀ i, y ∉ 𝒴.comp i → z i = 0) ∧ (d : ℤ) ∣ ∑ i, (𝒴.mult i : ℤ) * z i := by
  constructor
  · rintro ⟨hz, γ, ζ, hγ, hζ, h1, hb⟩
    refine ⟨hz, ?_⟩
    have hturn : ∀ (t : ℝ) i, 𝒴.localEqn y i (γ t) =
        Complex.exp (2 * Real.pi * Complex.I * z i * t) * 𝒴.localEqn y i (γ 0) := by
      intro t i
      by_cases hi : y ∈ 𝒴.comp i
      · exact hγ.turn i hi t
      · simp [localEqn, hi, hz i hi]
    have hpow : ∀ t, ζ t ^ d = ∏ i, 𝒴.localEqn y i (γ t) ^ 𝒴.mult i := fun t =>
      OnePoint.coe_injective ((hb t).symm.trans (𝒴.lattice_base_eq hy (hγ.mem_source t)))
    have h0 : ζ 0 ≠ 0 := by
      intro h
      refine hγ.not_central 0 ((hb 0).trans ?_)
      rw [h, zero_pow (by omega)]
    refine lattice_dvd_of_loop hd hζ h1 h0 fun t => ?_
    rw [hpow t, hpow 0, ← lattice_prod_turn]
    exact Finset.prod_congr rfl fun i _ => by rw [hturn t i]
  · rintro ⟨hz, k, hk⟩
    obtain ⟨γ, g, hγ, h1, hs, hg, hloc⟩ := 𝒴.lattice_exists_loop hy hz
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, g i ^ 𝒴.mult i) (show 0 < d by omega)
    have hbase : ∀ t, 𝒴.base (γ t) =
        ((Complex.exp (2 * Real.pi * Complex.I * (∑ i, (𝒴.mult i : ℤ) * z i : ℤ) * t) *
          ∏ i, g i ^ 𝒴.mult i : ℂ) : OnePoint ℂ) := by
      intro t
      rw [𝒴.lattice_base_eq hy (hs t), ← lattice_prod_turn]
      simp_rw [hloc]
    refine ⟨hz, γ, fun t => Complex.exp (2 * Real.pi * Complex.I * k * t) * ρ,
      ⟨hγ, h1, hs, fun t ht => ?_, fun i _ t => ?_⟩, by fun_prop, ?_, fun t => ?_⟩
    · have h2 := OnePoint.coe_injective ((hbase t).symm.trans ht)
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hg i)) h2
    · rw [hloc i t, hloc i 0]
      simp
    · have h2 : Complex.exp (2 * Real.pi * Complex.I * k) = 1 :=
        Complex.exp_eq_one_iff.2 ⟨k, by ring⟩
      simp [h2]
    · rw [hbase t, mul_pow, hρ, ← Complex.exp_nat_mul, hk]
      congr 3
      push_cast
      ring

end WeightedYTD
