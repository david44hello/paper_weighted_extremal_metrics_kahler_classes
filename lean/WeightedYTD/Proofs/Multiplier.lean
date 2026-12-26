/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Multiplier
public import WeightedYTD.Proofs.ProductTest

/-!
# Multiplier ideals of invariant rays are invariant

The ray is invariant under the compact torus and the circle of the base, so its multiplier ideals are.
They are invariant under the complexified group by analytic continuation, because coherent ideals are
closed. So they become principal on models to which the torus lifts.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Complexification of a real flow that preserves an ideal -/

section Flow

open Published

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Type*} [TopologicalSpace W]
  [ChartedSpace F W]

private theorem holNear_const (c : ℂ) (p : W) : IsHolomorphicNear (F := F) (fun _ => c) p :=
  Filter.Eventually.of_forall fun _ => contMDiffAt_const

private theorem holNear_comp {f : W → ℂ} {g : W → W} {p : W}
    (hf : IsHolomorphicNear (F := F) f (g p)) (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ g) :
    IsHolomorphicNear (F := F) (f ∘ g) p := by
  filter_upwards [hg.continuous.continuousAt.eventually hf] with q hq
  exact ContMDiffAt.comp q hq (hg q)

private theorem ideal_smul_mem (I : HolIdeal F W) {p : W} {f : W → ℂ} (c : ℂ) (h : I.Mem p f) :
    I.Mem p (fun q => c * f q) :=
  I.mul (holNear_const c p) h

private theorem ideal_sum_mem (I : HolIdeal F W) {p : W} (h0 : I.Mem p 0) {ι : Type*} (s : Finset ι)
    (f : ι → W → ℂ) (h : ∀ i ∈ s, I.Mem p (f i)) : I.Mem p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (I.Mem p) (fun _ _ => I.add) h0 h

private theorem ideal_sub_mem (I : HolIdeal F W) {p : W} {f g : W → ℂ} (hf : I.Mem p f)
    (hg : I.Mem p g) : I.Mem p (fun q => f q - g q) := by
  have h1 := I.add hf (ideal_smul_mem I (-1) hg)
  refine I.congr h1 (Filter.Eventually.of_forall fun q => ?_)
  simp [sub_eq_add_neg]

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ W]

/-- A limit with an explicit uniform bound of sections of the ideal is a section. -/
private theorem ideal_limit_mem {I : HolIdeal F W} (hC : IdealsClosed F W) {O : Set W} (hO : IsOpen O)
    {f : ℕ → W → ℂ} {g : W → ℂ} {b : ℕ → ℝ} (hf : ∀ j, ∀ q ∈ O, I.Mem q (f j))
    (hb : ∀ j, ∀ q ∈ O, ‖f j q - g q‖ ≤ b j) (hb0 : Tendsto b atTop (𝓝 0)) :
    ∀ q ∈ O, I.Mem q g := by
  refine hC I O f g hO hf (TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hb0.eventually (gt_mem_nhds hε)] with j hj q hq
  rw [dist_comm, dist_eq_norm]
  exact (hb j q hq).trans_lt hj

/-- A function that is holomorphic in one complex parameter `t` and lies in the ideal for real `t`, lies
in the ideal for complex `t`. The Taylor coefficients in `t` are limits of real difference quotients. -/
private theorem ideal_mem_of_real {I : HolIdeal F W} (hC : IdealsClosed F W) {O : Set W} (hO : IsOpen O)
    (h0 : ∀ q ∈ O, I.Mem q 0) {Φ : ℂ → W → ℂ} {ρ B : ℝ} (hρ : 0 < ρ)
    (hd : ∀ q ∈ O, DifferentiableOn ℂ (fun t => Φ t q) (Metric.closedBall 0 ρ))
    (hB : ∀ q ∈ O, ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, ‖Φ t q‖ ≤ B)
    (hreal : ∀ t : ℝ, |t| < ρ → ∀ q ∈ O, I.Mem q (Φ t)) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ q ∈ O, I.Mem q (Φ t) := by
  set c : ℕ → W → ℂ := fun n q => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun t => Φ t q) 0 with hc
  have hcb : ∀ n, ∀ q ∈ O, ‖c n q‖ ≤ B / ρ ^ n := by
    intro n q hq
    have h1 : ‖iteratedDeriv n (fun t => Φ t q) 0‖ ≤ n.factorial * B / ρ ^ n := by
      refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ ?_ ?_
      · refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball _ hρ.ne']
        exact hd q hq
      · exact fun z hz => hB q hq z (Metric.sphere_subset_closedBall hz)
    have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [hc]
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n (fun t => Φ t q) 0‖
        ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * B / ρ ^ n) := by gcongr
      _ = B / ρ ^ n := by field_simp
  have hrem : ∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ q ∈ O, ∀ n,
      ‖(∑ k ∈ Finset.range n, t ^ k * c k q) - Φ t q‖ ≤ B * (‖t‖ / ρ) ^ n / (1 - ‖t‖ / ρ) := by
    intro t ht q hq n
    have ht' : ‖t‖ / ρ < 1 := by
      rw [div_lt_one hρ]; simpa using ht
    refine norm_sub_le_of_geometric_bound_of_hasSum ht' ?_ ?_ n
    · intro k
      rw [norm_mul, norm_pow, div_pow]
      calc ‖t‖ ^ k * ‖c k q‖ ≤ ‖t‖ ^ k * (B / ρ ^ k) := by gcongr; exact hcb k q hq
        _ = B * (‖t‖ ^ k / ρ ^ k) := by ring
    · have h1 := Complex.hasSum_taylorSeries_on_ball
        ((hd q hq).mono Metric.ball_subset_closedBall) ht
      refine h1.congr_fun ?_ |> fun h => h
      intro k
      simp only [hc, sub_zero, smul_eq_mul]
      ring
  have hcm : ∀ n, ∀ q ∈ O, I.Mem q (c n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      set τ : ℕ → ℝ := fun j => ρ / (j + 2) with hτ
      have hτ0 : ∀ j, 0 < τ j := fun j => by positivity
      have hτr : ∀ j, τ j / ρ = 1 / ((j : ℝ) + 2) := fun j => by
        rw [hτ]; field_simp
      have hτ2 : ∀ j, τ j / ρ ≤ 1 / 2 := fun j => by
        rw [hτr]
        exact one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      have hτl : ∀ j, τ j < ρ := fun j => by
        have := (div_le_iff₀ hρ).1 (hτ2 j); linarith
      have hnorm : ∀ j, ‖((τ j : ℝ) : ℂ)‖ = τ j := fun j => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hτ0 j).le]
      refine ideal_limit_mem (f := fun j q => ((τ j : ℂ) ^ n)⁻¹ *
        (Φ (τ j) q - (∑ k ∈ Finset.range n, fun q => (τ j : ℂ) ^ k * c k q) q))
        (b := fun j => 2 * |B| / ρ ^ n * (τ j / ρ)) hC hO ?_ ?_ ?_
      · intro j q hq
        refine ideal_smul_mem I _ (ideal_sub_mem I (hreal _ ?_ q hq) ?_)
        · rw [abs_of_pos (hτ0 j)]; exact hτl j
        · exact ideal_sum_mem I (h0 q hq) _ _ fun k hk =>
            ideal_smul_mem I _ (ih k (Finset.mem_range.1 hk) q hq)
      · intro j q hq
        have hne : ((τ j : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hτ0 j).ne')
        have h1 := hrem (τ j) (by simpa [hnorm, abs_of_pos (hτ0 j)] using hτl j) q hq (n + 1)
        rw [hnorm, Finset.sum_range_succ] at h1
        have h2 : ((τ j : ℂ) ^ n)⁻¹ *
            (Φ (τ j) q - (∑ k ∈ Finset.range n, fun q => (τ j : ℂ) ^ k * c k q) q) - c n q =
            -(((τ j : ℂ) ^ n)⁻¹ *
              (∑ k ∈ Finset.range n, (τ j : ℂ) ^ k * c k q + (τ j : ℂ) ^ n * c n q - Φ (τ j) q)) := by
          rw [Finset.sum_apply]
          field_simp
          ring
        rw [h2, norm_neg, norm_mul, norm_inv, norm_pow, hnorm]
        have h3 : B * (τ j / ρ) ^ (n + 1) / (1 - τ j / ρ) ≤ 2 * |B| * (τ j / ρ) ^ (n + 1) := by
          have h5 : 0 ≤ (τ j / ρ) ^ (n + 1) := by have := hτ0 j; positivity
          have h4 : (1 : ℝ) / 2 ≤ 1 - τ j / ρ := by linarith [hτ2 j]
          rw [div_le_iff₀ (by linarith)]
          calc B * (τ j / ρ) ^ (n + 1) ≤ |B| * (τ j / ρ) ^ (n + 1) := by gcongr; exact le_abs_self B
            _ = 2 * |B| * (τ j / ρ) ^ (n + 1) * (1 / 2) := by ring
            _ ≤ 2 * |B| * (τ j / ρ) ^ (n + 1) * (1 - τ j / ρ) := by gcongr
        calc (τ j ^ n)⁻¹ * _ ≤ (τ j ^ n)⁻¹ * (2 * |B| * (τ j / ρ) ^ (n + 1)) := by
              have := hτ0 j
              gcongr
              exact h1.trans h3
          _ = 2 * |B| / ρ ^ n * (τ j / ρ) := by
              have h5 := (hτ0 j).ne'
              generalize τ j = x at h5
              rw [pow_succ, div_pow]
              field_simp
      · have h1 : Tendsto (fun j : ℕ => τ j / ρ) atTop (𝓝 0) := by
          simp only [hτr]
          have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h2.congr fun j => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        simpa using h1.const_mul (2 * |B| / ρ ^ n)
  intro t ht
  have ht' : ‖t‖ / ρ < 1 := by
    rw [div_lt_one hρ]; simpa using ht
  refine ideal_limit_mem (f := fun n => ∑ k ∈ Finset.range n, fun q => t ^ k * c k q)
    (b := fun n => B * (‖t‖ / ρ) ^ n / (1 - ‖t‖ / ρ)) hC hO ?_ ?_ ?_
  · exact fun n q hq => ideal_sum_mem I (h0 q hq) _ _ fun k _ => ideal_smul_mem I _ (hcm k q hq)
  · intro n q hq
    rw [Finset.sum_apply]
    exact hrem t ht q hq n
  · have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ht').const_mul B).div_const
      (1 - ‖t‖ / ρ)
    simpa using h1

variable {A : ℂ → W → W}

private theorem flow_slice (hA : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞ fun p : ℂ × W => A p.1 p.2)
    (t : ℂ) : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (A t) :=
  hA.comp (contMDiff_const.prodMk contMDiff_id)

private theorem flow_orbit (hA : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞ fun p : ℂ × W => A p.1 p.2)
    (q : W) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ∞ fun t => A t q :=
  hA.comp (contMDiff_id.prodMk contMDiff_const)

/-- Local form for one section of the ideal. -/
private theorem flow_section {I : HolIdeal F W} (hC : IdealsClosed F W) (hne : ∀ p, I.Mem p 0)
    (hA0 : ∀ p, A 0 p = p)
    (hA : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞ fun p : ℂ × W => A p.1 p.2)
    (hreal : ∀ t : ℝ, I.Preserved (A t)) {p : W} {g : W → ℂ} (hg : I.Mem p g) :
    ∀ᶠ x : ℂ × W in 𝓝 (0, p), I.Mem x.2 (g ∘ A x.1) := by
  have h1 : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ g y := I.holomorphic hg
  have h2 : ∀ᶠ y in 𝓝 p, ‖g y‖ < ‖g p‖ + 1 :=
    h1.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h3 : Tendsto (fun x : ℂ × W => A x.1 x.2) (𝓝 (0, p)) (𝓝 p) := by
    have := hA.continuous.tendsto (0, p)
    simpa only [hA0] using this
  have h4 := h3.eventually (h1.and (h2.and (I.isOpen hg)))
  obtain ⟨S, O, hS, hS0, hO, hpO, hSO⟩ := mem_nhds_prod_iff'.1 h4
  obtain ⟨ρ, hρ, hρS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hS0)
  have h5 : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, ∀ q ∈ O, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ g (A t q) ∧
      ‖g (A t q)‖ < ‖g p‖ + 1 ∧ I.Mem (A t q) g := fun t ht q hq =>
    @hSO (t, q) ⟨hρS ht, hq⟩
  have h6 := ideal_mem_of_real (I := I) hC hO (fun q _ => hne q) (Φ := fun t => g ∘ A t) hρ
    (B := ‖g p‖ + 1) ?_ (fun q hq t ht => (h5 t ht q hq).2.1.le) ?_
  · have h7 : Metric.ball (0 : ℂ) ρ ×ˢ O ∈ 𝓝 ((0 : ℂ), p) :=
      prod_mem_nhds (Metric.ball_mem_nhds 0 hρ) (hO.mem_nhds hpO)
    filter_upwards [h7] with x hx
    exact h6 x.1 hx.1 x.2 hx.2
  · intro q hq t ht
    have h8 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun t => g (A t q)) t :=
      ContMDiffAt.comp t (h5 t ht q hq).1 (flow_orbit hA q t)
    exact ((contMDiffAt_iff_contDiffAt.1 h8).differentiableAt (by simp)).differentiableWithinAt
  · intro t ht q hq
    refine hreal t q g (h5 t ?_ q hq).2.2
    simpa using ht.le

/-- Local form: small complex times preserve the ideal near `p`. -/
private theorem flow_local {I : HolIdeal F W} (hC : IdealsClosed F W) (hne : ∀ p, I.Mem p 0)
    (hA0 : ∀ p, A 0 p = p)
    (hA : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞ fun p : ℂ × W => A p.1 p.2)
    (hreal : ∀ t : ℝ, I.Preserved (A t)) (p : W) :
    ∀ᶠ x : ℂ × W in 𝓝 (0, p), ∀ f, I.Mem (A x.1 x.2) f → I.Mem x.2 (f ∘ A x.1) := by
  obtain ⟨k, g, hg, hgen⟩ := I.coherent p
  have h3 : Tendsto (fun x : ℂ × W => A x.1 x.2) (𝓝 (0, p)) (𝓝 p) := by
    have := hA.continuous.tendsto (0, p)
    simpa only [hA0] using this
  filter_upwards [h3.eventually hgen,
    Filter.eventually_all.2 fun j => flow_section hC hne hA0 hA hreal (hg j)] with x hx hj f hf
  obtain ⟨a, ha, hfa⟩ := hx f hf
  have h4 : I.Mem x.2 (∑ j, (a j ∘ A x.1) * (g j ∘ A x.1)) :=
    ideal_sum_mem I (hne _) _ _ fun j _ => I.mul (holNear_comp (ha j) (flow_slice hA x.1)) (hj j)
  refine I.congr h4 ?_
  filter_upwards [(flow_slice hA x.1).continuous.continuousAt.eventually hfa] with q hq
  simp only [Function.comp_apply, Finset.sum_apply, Pi.mul_apply] at hq ⊢
  exact hq.symm

/-- **Complexification of a flow.** If the real times of a holomorphic action of `ℂ` preserve the ideal,
then all complex times do. -/
private theorem flow_preserved {I : HolIdeal F W} (hC : IdealsClosed F W) (hne : ∀ p, I.Mem p 0)
    (hA0 : ∀ p, A 0 p = p) (hAadd : ∀ s t p, A (s + t) p = A s (A t p))
    (hA : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞ fun p : ℂ × W => A p.1 p.2)
    (hreal : ∀ t : ℝ, I.Preserved (A t)) (t : ℂ) : I.Preserved (A t) := by
  intro p
  have hK : IsCompact ((fun σ : ℝ => A ((σ : ℂ) * t) p) '' Set.Icc 0 1) := by
    refine isCompact_Icc.image ((flow_orbit hA p).continuous.comp ?_)
    exact Complex.continuous_ofReal.mul continuous_const
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
    (P := fun s q => ∀ f, I.Mem (A s q) f → I.Mem q (f ∘ A s))
    fun q _ => flow_local hC hne hA0 hA hreal q
  have h2 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * t) atTop (𝓝 0) := by
    have h3 := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h3.mul_const t
  obtain ⟨n, hn⟩ := (h2.eventually h1).exists
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h4 : ∀ m : ℕ, m ≤ n + 1 → ∀ f, I.Mem (A (((m * δ : ℝ) : ℂ) * t) p) f →
      I.Mem p (f ∘ A (((m * δ : ℝ) : ℂ) * t)) := by
    intro m
    induction m with
    | zero =>
      intro _ f hf
      have h5 : A ((((0 : ℕ) * δ : ℝ) : ℂ) * t) = id := by
        funext q; simp [hA0]
      rw [h5] at hf ⊢
      exact hf
    | succ m ih =>
      intro hm f hf
      have h5 : A ((((m + 1 : ℕ) * δ : ℝ) : ℂ) * t) = A ((δ : ℂ) * t) ∘ A (((m * δ : ℝ) : ℂ) * t) := by
        funext q
        rw [Function.comp_apply, ← hAadd]
        congr 1
        push_cast
        ring
      rw [h5] at hf ⊢
      refine ih (by omega) _ (hn _ ⟨m * δ, ⟨by positivity, ?_⟩, rfl⟩ f hf)
      rw [hδ, mul_one_div, div_le_one hn0]
      have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      linarith
  have h6 := h4 (n + 1) le_rfl
  have h7 : (((((n + 1 : ℕ) : ℝ) * δ : ℝ) : ℂ) * t) = t := by
    have : ((n + 1 : ℕ) : ℝ) * δ = 1 := by
      rw [hδ]; push_cast; field_simp
    rw [this]; simp
  rw [h7] at h6
  exact h6

end Flow

/-! ### Change of variables in the multiplier integral -/

section ChangeOfVariables

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

private theorem lintegral_pullback_lt_top {G H : V → V} {p p' : V} (hH : ContDiffAt ℝ 1 H p')
    (hG : ContinuousAt G p) (hGp : G p = p') (hGH : ∀ᶠ w in 𝓝 p', G (H w) = w)
    (hHG : ∀ᶠ w in 𝓝 p, H (G w) = w) {f h : V → ENNReal} {S : Set V} (hS : μ S = 0)
    (hfh : ∀ᶠ w in 𝓝 p', w ∉ S → f (H w) = h w) {N : Set V} (hN : N ∈ 𝓝 p')
    (hfin : ∫⁻ w in N, h w ∂μ < ⊤) : ∃ N' ∈ 𝓝 p, ∫⁻ w in N', f w ∂μ < ⊤ := by
  have h1 : ∀ᶠ w in 𝓝 p', ContDiffAt ℝ 1 H w := hH.eventually (by simp)
  have h2 : ContinuousAt (fun w => |(fderiv ℝ H w).det|) p' := by
    have h3 : ContinuousAt (fderiv ℝ H) p' := hH.continuousAt_fderiv (by simp)
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp h3).abs
  set C : ℝ := |(fderiv ℝ H p').det| + 1 with hC
  have h4 : ∀ᶠ w in 𝓝 p', |(fderiv ℝ H w).det| < C := h2.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨O, hOs, hO, hpO⟩ := mem_nhds_iff.1 (h1.and (h4.and (hGH.and (hfh.and hN))))
  refine ⟨H '' O, ?_, ?_⟩
  · have h5 : ∀ᶠ w in 𝓝 p, G w ∈ O := hG.eventually (by rw [hGp]; exact hO.mem_nhds hpO)
    filter_upwards [h5, hHG] with w hw hw'
    exact ⟨G w, hw, hw'⟩
  · have hinj : Set.InjOn H O := fun w hw w' hw' hww => by
      rw [← (hOs hw).2.2.1, ← (hOs hw').2.2.1, hww]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hO.measurableSet
      (fun w hw => (((hOs hw).1.differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt) hinj]
    calc ∫⁻ w in O, ENNReal.ofReal |(fderiv ℝ H w).det| * f (H w) ∂μ
        ≤ ∫⁻ w in O, ENNReal.ofReal C * h w ∂μ := by
          refine lintegral_mono_ae ?_
          have h6 : ∀ᵐ w ∂μ, w ∉ S := measure_eq_zero_iff_ae_notMem.1 hS
          filter_upwards [ae_restrict_mem hO.measurableSet, ae_restrict_of_ae h6] with w hw hwS
          rw [(hOs hw).2.2.2.1 hwS]
          gcongr
          exact (hOs hw).2.1.le
      _ = ENNReal.ofReal C * ∫⁻ w in O, h w ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((lintegral_mono_set fun w hw => (hOs hw).2.2.2.2).trans_lt hfin)

end ChangeOfVariables

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- The function that represents a point of `𝓔^{1,T}` is invariant under the compact torus. -/
theorem KahlerTorus.RepresentsE.invariant {x : D.FinPot} {f : M → EReal} (h : D.RepresentsE x f)
    (a : Fin r → ℝ) (y : M) : f (D.T.real a y) = f y := by
  obtain ⟨u, -, hu, -⟩ := h
  refine tendsto_nhds_unique (hu (D.T.real a y)) ?_
  simpa only [(u _).invariant] using hu y

omit [T2Space M] [CompactSpace M] in
private theorem act_neg_act (T : TorusAction E M r) (z : Fin r → ℂ) (y : M) : T.act (-z) (T.act z y) = y := by
  rw [← T.act_add, neg_add_cancel, T.act_zero]

omit [T2Space M] [CompactSpace M] in
private theorem act_act_neg (T : TorusAction E M r) (z : Fin r → ℂ) (y : M) : T.act z (T.act (-z) y) = y := by
  rw [← T.act_add, add_neg_cancel, T.act_zero]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] in
/-- A map to `M × ℂ` with holomorphic components is holomorphic. -/
private theorem contMDiff_toProdLine {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ F' H'}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] {g₁ : W → M} {g₂ : W → ℂ}
    (h₁ : ContMDiff J 𝓘(ℂ, E) ∞ g₁) (h₂ : ContMDiff J 𝓘(ℂ, ℂ) ∞ g₂) :
    ContMDiff (M' := ProdLine M) J 𝓘(ℂ, E × ℂ) ∞ fun p => (g₁ p, g₂ p) := by
  rw [modelWithCornersSelf_prod]
  exact ContMDiff.prodMk (I' := 𝓘(ℂ, E)) (J' := 𝓘(ℂ, ℂ)) h₁ h₂

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] in
private theorem contMDiff_prodLine_fst : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ fun p : ProdLine M => p.1 := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, ℂ)) (M := M) (N := ℂ)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] in
private theorem contMDiff_prodLine_snd : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ fun p : ProdLine M => p.2 := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, ℂ)) (M := M) (N := ℂ)

omit [T2Space M] [CompactSpace M] in
private theorem contMDiff_act (T : TorusAction E M r) (z : Fin r → ℂ) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (T.act z) :=
  T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space M] [CompactSpace M] in
/-- The action of an element of the torus and a dilation of the base is holomorphic on `M × ℂ`. -/
private theorem contMDiff_actProd (T : TorusAction E M r) (z : Fin r → ℂ) (c : ℂ) :
    ContMDiff (M' := ProdLine M) 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞
      fun p : ProdLine M => (T.act z p.1, c * p.2) :=
  contMDiff_toProdLine ((contMDiff_act T z).comp contMDiff_prodLine_fst)
    ((contMDiff_const (c := c)).mul contMDiff_prodLine_snd)

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
/-- A holomorphic map of `M`, read in charts, times a dilation of the line. -/
private theorem contDiffAt_chartMap {g : M → M} (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g) (c : ℂ) (x y : M)
    (hxy : g x = y) : ContDiffAt ℂ ∞
      (fun w : E × ℂ => ((chartAt E y (g ((chartAt E x).symm w.1)), c * w.2) : E × ℂ))
      (chartAt E x x, 0) := by
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x).symm (chartAt E x x) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
      ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
  have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E y) y :=
    (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := y)).contMDiffAt
      ((chartAt E y).open_source.mem_nhds (mem_chart_source E y))
  have h3 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun w => chartAt E y (g ((chartAt E x).symm w)))
      (chartAt E x x) := by
    refine ContMDiffAt.comp (chartAt E x x) (g := chartAt E y)
      (f := fun w => g ((chartAt E x).symm w)) ?_ (hg.contMDiffAt.comp _ h1)
    rw [(chartAt E x).left_inv (mem_chart_source E x), hxy]
    exact h2
  exact ((contMDiffAt_iff_contDiffAt.1 h3).comp (chartAt E x x, (0 : ℂ)) contDiffAt_fst).prodMk
    (contDiffAt_const.mul contDiffAt_snd)

/-- The multiplier ideal is preserved by the compact torus and the rotations of the base. -/
theorem IsMultiplierIdeal.preserved_compact {u : ℝ → M → EReal} {k : ℕ}
    {I : HolIdeal (E × ℂ) (ProdLine M)} (hI : IsMultiplierIdeal u k I)
    (hu : ∀ s, 0 < s → ∀ (a : Fin r → ℝ) (y : M), u s (D.T.real a y) = u s y) (a : Fin r → ℝ) (b : ℝ) :
    I.Preserved fun p => (D.T.act (fun i => (a i : ℂ)) p.1, Complex.exp (Complex.I * b) * p.2) := by
  intro p f hf
  set z : Fin r → ℂ := fun i => (a i : ℂ) with hz
  set c : ℂ := Complex.exp (Complex.I * b) with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, mul_comm]; exact Complex.norm_exp_ofReal_mul_I b
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hf1, hf2⟩ := (hI _ _).1 hf
  refine (hI _ _).2 ⟨holNear_comp (F := E × ℂ) hf1 (contMDiff_actProd D.T z c), fun hp => ?_⟩
  obtain ⟨x, τ⟩ := p
  obtain rfl : τ = 0 := hp
  obtain ⟨N, hN, hfin⟩ := hf2 (mul_zero c)
  set y : M := D.T.act z x with hy
  have hyx : D.T.act (-z) y = x := act_neg_act D.T z x
  letI : MeasurableSpace (E × ℂ) := borel _
  haveI : BorelSpace (E × ℂ) := ⟨rfl⟩
  letI : NormedSpace ℝ (E × ℂ) := NormedSpace.restrictScalars ℝ ℂ (E × ℂ)
  haveI : FiniteDimensional ℝ (E × ℂ) := FiniteDimensional.complexToReal (E × ℂ)
  have hG := contDiffAt_chartMap (contMDiff_act D.T z) c x y rfl
  have hH := contDiffAt_chartMap (contMDiff_act D.T (-z)) c⁻¹ y x hyx
  -- near the central point the chart maps stay in the domains of the charts
  have hnear : ∀ (z' : Fin r → ℂ) (x' y' : M), D.T.act z' x' = y' →
      ∀ᶠ w : E × ℂ in 𝓝 (chartAt E x' x', 0), w.1 ∈ (chartAt E x').target ∧
        D.T.act z' ((chartAt E x').symm w.1) ∈ (chartAt E y').source := by
    intro z' x' y' hxy
    have h1 : ∀ᶠ e in 𝓝 (chartAt E x' x'), e ∈ (chartAt E x').target :=
      (chartAt E x').open_target.mem_nhds (mem_chart_target E x')
    have h2 : ContinuousAt (fun e => D.T.act z' ((chartAt E x').symm e)) (chartAt E x' x') :=
      (contMDiff_act D.T z').continuous.continuousAt.comp
        ((chartAt E x').continuousAt_symm (mem_chart_target E x'))
    have h3 : ∀ᶠ e in 𝓝 (chartAt E x' x'),
        D.T.act z' ((chartAt E x').symm e) ∈ (chartAt E y').source := by
      refine h2.eventually ((chartAt E y').open_source.mem_nhds ?_)
      change D.T.act z' ((chartAt E x').symm (chartAt E x' x')) ∈ _
      rw [(chartAt E x').left_inv (mem_chart_source E x'), hxy]
      exact mem_chart_source E y'
    exact (continuousAt_fst (p := ((chartAt E x' x', 0) : E × ℂ))).eventually (h1.and h3)
  have hS : (Module.finBasis ℝ (E × ℂ)).addHaar {w : E × ℂ | w.2 = 0} = 0 := by
    have h1 := Measure.addHaar_submodule (Module.finBasis ℝ (E × ℂ)).addHaar
      ((LinearMap.ker (LinearMap.snd ℂ E ℂ)).restrictScalars ℝ) (by
        intro h2
        have h3 : ((0, 1) : E × ℂ) ∈ (LinearMap.ker (LinearMap.snd ℂ E ℂ)).restrictScalars ℝ := by
          rw [h2]; trivial
        simp at h3)
    refine Eq.trans (congrArg _ ?_) h1
    ext w
    simp
  refine lintegral_pullback_lt_top (Module.finBasis ℝ (E × ℂ)).addHaar
    (G := fun w : E × ℂ => ((chartAt E y (D.T.act z ((chartAt E x).symm w.1)), c * w.2) : E × ℂ))
    (H := fun w : E × ℂ => ((chartAt E x (D.T.act (-z) ((chartAt E y).symm w.1)), c⁻¹ * w.2) : E × ℂ))
    (p := (chartAt E x x, 0)) (p' := (chartAt E y y, 0)) ((hH.restrict_scalars ℝ).of_le (by simp))
    hG.continuousAt ?_ ?_ ?_ hS ?_ hN hfin
  · simp only [mul_zero, (chartAt E x).left_inv (mem_chart_source E x)]
    rw [hy]
  · filter_upwards [hnear (-z) y x hyx] with w hw
    simp only [(chartAt E x).left_inv hw.2, act_act_neg, (chartAt E y).right_inv hw.1,
      mul_inv_cancel_left₀ hc0]
  · filter_upwards [hnear z x y rfl] with w hw
    simp only [(chartAt E y).left_inv hw.2, act_neg_act, (chartAt E x).right_inv hw.1,
      inv_mul_cancel_left₀ hc0]
  · have h1 : ∀ᶠ w : E × ℂ in 𝓝 (chartAt E y y, 0), ‖w.2‖ < 1 := by
      have h2 : ContinuousAt (fun w : E × ℂ => ‖w.2‖) (chartAt E y y, 0) :=
        continuousAt_snd.norm
      exact h2.eventually (gt_mem_nhds (by simp))
    filter_upwards [hnear (-z) y x hyx, h1] with w hw hw1 hw0
    have h2 : 0 < -Real.log ‖w.2‖ := by
      have := Real.log_neg (norm_pos_iff.2 hw0) hw1
      linarith
    have h3 := hu _ h2 a (D.T.act (-z) ((chartAt E y).symm w.1))
    have h4 : D.T.real a (D.T.act (-z) ((chartAt E y).symm w.1)) = (chartAt E y).symm w.1 :=
      act_act_neg D.T z _
    rw [h4] at h3
    have h5 : ‖c⁻¹ * w.2‖ = ‖w.2‖ := by rw [norm_mul, norm_inv, hc1, inv_one, one_mul]
    refine congrArg₂ (fun (v : ℂ) (l : EReal) =>
      ENNReal.ofReal (‖v‖ ^ 2) * EReal.exp (-((2 * k : ℝ) : EReal) * l)) ?_ ?_
    · refine congrArg f (Prod.ext ?_ (mul_inv_cancel_left₀ hc0 w.2))
      change D.T.act z ((chartAt E x).symm (chartAt E x (D.T.act (-z) ((chartAt E y).symm w.1)))) =
        (chartAt E y).symm w.1
      rw [(chartAt E x).left_inv hw.2, act_act_neg]
    · change u (-Real.log ‖c⁻¹ * w.2‖)
        ((chartAt E x).symm (chartAt E x (D.T.act (-z) ((chartAt E y).symm w.1)))) = _
      rw [(chartAt E x).left_inv hw.2, h5]
      exact h3.symm

/-- An ideal on `M × ℂ` that is trivial off `τ = 0` and preserved by the compact group is preserved by its
complexification. -/
theorem HolIdeal.preserved_complex (hC : IdealsClosed (E × ℂ) (ProdLine M))
    {I : HolIdeal (E × ℂ) (ProdLine M)} (hv : I.IsVertical)
    (h : ∀ (a : Fin r → ℝ) (b : ℝ),
      I.Preserved fun p => (D.T.act (fun i => (a i : ℂ)) p.1, Complex.exp (Complex.I * b) * p.2))
    (z : Fin r → ℂ) (s : ℂ) : I.Preserved fun p => (D.T.act z p.1, Complex.exp s * p.2) := by
  have hne : ∀ p, I.Mem p 0 := by
    intro p
    obtain ⟨k, g, hg, hgen⟩ := I.coherent p
    rcases k with _ | k
    · exfalso
      have h1 : Tendsto (fun t : ℂ => ((p.1, t) : ProdLine M)) (𝓝[≠] p.2) (𝓝 p) := by
        have h2 : Continuous fun t : ℂ => ((p.1, t) : ProdLine M) :=
          (Continuous.prodMk_right p.1 : Continuous fun t : ℂ => ((p.1, t) : M × ℂ))
        exact (h2.tendsto p.2).mono_left nhdsWithin_le_nhds
      have h3 : ∀ᶠ t : ℂ in 𝓝[≠] p.2, t ≠ 0 := by
        by_cases hp : p.2 = 0
        · rw [hp]; exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp)
      obtain ⟨t, ht, ht0⟩ := ((h1.eventually hgen).and h3).exists
      obtain ⟨a, -, h4⟩ := ht 1 (hv _ ht0)
      have h5 : (1 : ℂ) = 0 := by
        have h6 := h4.eq_of_nhds
        rw [Finset.univ_eq_empty, Finset.sum_empty] at h6
        exact h6
      exact one_ne_zero h5
    · have h1 := ideal_smul_mem I 0 (hg 0)
      refine I.congr h1 (Filter.Eventually.of_forall fun q => ?_)
      simp
  -- the one-parameter group in the direction of the imaginary parts
  set A : ℂ → ProdLine M → ProdLine M := fun t p =>
    (D.T.act (fun i => t * ((z i).im : ℂ)) p.1, Complex.exp (t * (Complex.I * ((-s.re : ℝ) : ℂ))) * p.2)
    with hAdef
  have hA0 : ∀ p, A 0 p = p := by
    rintro ⟨x, τ⟩
    have h1 : (fun i => (0 : ℂ) * ((z i).im : ℂ)) = 0 := by funext i; simp
    have h2 : D.T.act (fun i => (0 : ℂ) * ((z i).im : ℂ)) x = x := by rw [h1, D.T.act_zero]
    have h3 : Complex.exp (0 * (Complex.I * ((-s.re : ℝ) : ℂ))) * τ = τ := by simp
    exact Prod.ext h2 h3
  have hAadd : ∀ t t' p, A (t + t') p = A t (A t' p) := by
    rintro t t' ⟨x, τ⟩
    have h2 : D.T.act (fun i => (t + t') * ((z i).im : ℂ)) x =
        D.T.act (fun i => t * ((z i).im : ℂ)) (D.T.act (fun i => t' * ((z i).im : ℂ)) x) := by
      rw [← D.T.act_add]
      congr 1
      funext i
      simp [add_mul]
    have h3 : Complex.exp ((t + t') * (Complex.I * ((-s.re : ℝ) : ℂ))) * τ =
        Complex.exp (t * (Complex.I * ((-s.re : ℝ) : ℂ))) *
          (Complex.exp (t' * (Complex.I * ((-s.re : ℝ) : ℂ))) * τ) := by
      rw [add_mul, Complex.exp_add, mul_assoc]
    exact Prod.ext h2 h3
  have hA : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞
      fun p : ℂ × ProdLine M => A p.1 p.2 := by
    refine contMDiff_toProdLine ?_ ?_
    · have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞ fun t : ℂ => fun i => t * ((z i).im : ℂ) :=
        (contDiff_pi.2 fun i => contDiff_id.mul contDiff_const).contMDiff
      exact D.T.holomorphic.comp ((h1.comp contMDiff_fst).prodMk
        (contMDiff_prodLine_fst.comp contMDiff_snd))
    · have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞
          fun t : ℂ => Complex.exp (t * (Complex.I * ((-s.re : ℝ) : ℂ))) :=
        (contDiff_id.mul contDiff_const).cexp.contMDiff
      exact (h1.comp contMDiff_fst).mul (contMDiff_prodLine_snd.comp contMDiff_snd)
  have hreal : ∀ t : ℝ, I.Preserved (A t) := by
    intro t
    have h1 := h (fun i => t * (z i).im) (t * -s.re)
    have h2 : A t = fun p : ProdLine M => (D.T.act (fun i => ((t * (z i).im : ℝ) : ℂ)) p.1,
        Complex.exp (Complex.I * ((t * -s.re : ℝ) : ℂ)) * p.2) := by
      funext ⟨x, τ⟩
      have h3 : D.T.act (fun i => (t : ℂ) * ((z i).im : ℂ)) x =
          D.T.act (fun i => ((t * (z i).im : ℝ) : ℂ)) x := by
        congr 1
        funext i
        push_cast
        rfl
      have h4 : Complex.exp ((t : ℂ) * (Complex.I * ((-s.re : ℝ) : ℂ))) * τ =
          Complex.exp (Complex.I * ((t * -s.re : ℝ) : ℂ)) * τ := by
        congr 2
        push_cast
        ring
      exact Prod.ext h3 h4
    rw [h2]
    exact h1
  have h1 := flow_preserved hC hne hA0 hAadd hA hreal Complex.I
  have h2 := h (fun i => (z i).re) s.im
  have h3 : (fun p : ProdLine M => ((D.T.act z p.1, Complex.exp s * p.2) : ProdLine M)) =
      (fun p : ProdLine M => ((D.T.act (fun i => ((z i).re : ℂ)) p.1,
        Complex.exp (Complex.I * (s.im : ℂ)) * p.2) : ProdLine M)) ∘ A Complex.I := by
    funext ⟨x, τ⟩
    have h4 : D.T.act z x = D.T.act (fun i => ((z i).re : ℂ))
        (D.T.act (fun i => Complex.I * ((z i).im : ℂ)) x) := by
      rw [← D.T.act_add]
      congr 1
      funext i
      rw [Pi.add_apply, mul_comm]
      exact (Complex.re_add_im (z i)).symm
    have h5 : Complex.exp s * τ = Complex.exp (Complex.I * (s.im : ℂ)) *
        (Complex.exp (Complex.I * (Complex.I * ((-s.re : ℝ) : ℂ))) * τ) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      conv_lhs => rw [← Complex.re_add_im s]
      push_cast
      linear_combination (s.re : ℂ) * Complex.I_mul_I
    exact Prod.ext h4 h5
  rw [h3]
  intro p f hf
  exact h1 p _ (h2 _ f hf)

/-- **The estimate (4.1) on equivariant models.** -/
theorem KahlerTorus.equivariantMultiplier (hP : ModelFunctions E M) (hU : MultiplierIdeals D)
    (hC : IdealsClosed (E × ℂ) (ProdLine M)) (hB : Principalization D) :
    D.EquivariantMultiplier := by
  intro U φ hray hφ k hk
  obtain ⟨u, hrep, hval⟩ := hφ
  obtain ⟨C, -, hCk⟩ := hU U φ u hray hrep hval
  obtain ⟨I, hI, hest⟩ := hCk k hk
  have hv : I.IsVertical := fun p hp =>
    (hI p 1).2 ⟨holNear_const (F := E × ℂ) 1 p, fun h0 => absurd h0 hp⟩
  have hpres := HolIdeal.preserved_complex (D := D) hC hv
    (hI.preserved_compact fun s hs a y => by simp only [(hrep s hs).invariant a y])
  obtain ⟨𝒳, h𝒳⟩ := exists_isProduct D
  obtain ⟨𝒴, p, G, hp, hG⟩ := hB 𝒳 I h𝒳 hv hpres
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨𝒴, (C • fun i => (𝒴.mult i : ℝ)) + (-(k : ℝ)⁻¹) • fun i => (G i : ℝ), ⟨𝒳, p, h𝒳, hp⟩,
    fun v => ?_⟩
  obtain ⟨h1, h2⟩ := hest v
  rw [hG v] at h1 h2
  have h1' := EReal.coe_le_coe_iff.1 h1
  have h2' := EReal.coe_le_coe_iff.1 h2
  rw [hP.add, hP.smul, hP.smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP.one, mul_one]
  have h3 : -(k : ℝ)⁻¹ * 𝒴.modelFun (fun i => (G i : ℝ)) v = -𝒴.modelFun (fun i => (G i : ℝ)) v / k := by
    field_simp
  rw [h3]
  constructor
  · have h4 : φ.toFun v - C ≤ -𝒴.modelFun (fun i => (G i : ℝ)) v / k := by
      rw [le_div_iff₀ hk0]; linarith
    linarith
  · have h4 : -𝒴.modelFun (fun i => (G i : ℝ)) v / k ≤ φ.toFun v - C + (v.logDisc + 1) / k := by
      rw [div_le_iff₀ hk0, add_mul, div_mul_cancel₀ _ hk0.ne']; linarith
    linarith

end WeightedYTD
