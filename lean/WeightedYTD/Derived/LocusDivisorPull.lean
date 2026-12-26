/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonKahler
import all WeightedYTD.Proofs.WeightedSlope

/-!
# The pullback of a vertical divisor under a refinement

The local equations of the components pull back to monomials times holomorphic functions without zeros. So a
potential of the divisor `∑ d_i E_i` pulls back to a potential of a vertical divisor, and the coefficients of
this divisor are those of `pullDiv`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Products that vanish on a hyperplane -/

private theorem vanish_or_vanish {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {l : V →L[ℂ] ℂ} {P Q : V → ℂ} (hP : AnalyticAt ℂ P 0)
    (hQ : AnalyticAt ℂ Q 0) (h : ∀ᶠ x in 𝓝 (0 : V), l x = 0 → P x * Q x = 0) :
    (∀ᶠ x in 𝓝 (0 : V), l x = 0 → P x = 0) ∨ ∀ᶠ x in 𝓝 (0 : V), l x = 0 → Q x = 0 := by
  let K : Submodule ℂ V := LinearMap.ker (l : V →ₗ[ℂ] ℂ)
  let j : K →L[ℂ] V := K.subtypeL
  have hj0 : j 0 = 0 := map_zero j
  have hP' : AnalyticAt ℂ (P ∘ j) 0 := AnalyticAt.comp (by rw [hj0]; exact hP) (j.analyticAt 0)
  have hQ' : AnalyticAt ℂ (Q ∘ j) 0 := AnalyticAt.comp (by rw [hj0]; exact hQ) (j.analyticAt 0)
  have hjc : Tendsto j (𝓝 0) (𝓝 0) := by
    have := j.continuous.tendsto 0
    rwa [hj0] at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hP'.eventually_analyticAt.and hQ'.eventually_analyticAt).and (hjc.eventually h))
  have hback : ∀ {R : V → ℂ}, (∀ x ∈ Metric.ball (0 : K) ρ, R (j x) = 0) →
      ∀ᶠ x in 𝓝 (0 : V), l x = 0 → R x = 0 := fun {R} hR => by
    filter_upwards [Metric.ball_mem_nhds (0 : V) hρ] with x hx hlx
    exact hR ⟨x, hlx⟩ (by simpa using hx)
  by_cases h0 : ∀ x ∈ Metric.ball (0 : K) ρ, P (j x) = 0
  · exact Or.inl (hback h0)
  · push Not at h0
    obtain ⟨x, hx, hne⟩ := h0
    refine Or.inr (hback ?_)
    have h1 : ∀ᶠ y in 𝓝 x, (Q ∘ j) y = 0 := by
      have h2 : ∀ᶠ y in 𝓝 x, (P ∘ j) y ≠ 0 :=
        (hball x hx).1.1.continuousAt.eventually_ne hne
      filter_upwards [h2, Metric.isOpen_ball.mem_nhds hx] with y hy hyb
      exact (mul_eq_zero.1 ((hball y hyb).2 y.2)).resolve_left hy
    have h3 : AnalyticOnNhd ℂ (Q ∘ j) (Metric.ball (0 : K) ρ) := fun y hy => (hball y hy).1.2
    exact h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : K) ρ).isPreconnected hx h1

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SncModel

variable (𝒴 : SncModel E M)

/-! ### The lemmas on local equations for `localEqn` of `Inputs.Reduction` -/

theorem logDiv_eq' (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := 𝒴.logDiv_eq d y p

theorem localEqn_eq_zero_iff' {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i :=
  𝒴.localEqn_eq_zero_iff hy i hp

theorem eventually_holomorphic' (a : 𝒴.Y) (i : 𝒴.ι) {y : 𝒴.Y} (hy : y ∈ (𝒴.chart a).source) :
    ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn a i) p :=
  𝒴.eventually_holomorphic a i hy

private theorem exists_quotient' {a y : 𝒴.Y} (ha : 𝒴.Central a) (hya : y ∈ (𝒴.chart a).source) {i : 𝒴.ι}
    (hy : y ∈ 𝒴.comp i) {f : 𝒴.Y → ℂ} (hf : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ f p)
    (h0 : ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p = 0) :
    ∃ g : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ g p) ∧
      ∀ᶠ p in 𝓝 y, f p = g p * 𝒴.localEqn a i p := 𝒴.exists_quotient ha hya hy hf h0

private theorem eventually_localEqn_pt' (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v :=
  𝒴.eventually_localEqn_pt y

private theorem central_iff' {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) :
    𝒴.Central p ↔ ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = 0 := 𝒴.central_iff hy hp

/-! ### Monomials -/

theorem monomial_add (a b : 𝒴.ι → ℕ) (y p : 𝒴.Y) :
    𝒴.monomial (a + b) y p = 𝒴.monomial a y p * 𝒴.monomial b y p := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_zero (y p : 𝒴.Y) : 𝒴.monomial 0 y p = 1 := by simp [monomial]

theorem monomial_single (i : 𝒴.ι) (y p : 𝒴.Y) :
    𝒴.monomial (Pi.single i 1) y p = 𝒴.localEqn y i p := by
  rw [monomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem base_eq_monomial {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source) :
    coordZero (𝒴.base p) = 𝒴.monomial 𝒴.mult y p := by
  rw [(𝒴.fibre_eq y hy p hp).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

theorem monomial_holomorphic (a : 𝒴.ι → ℕ) (y : 𝒴.Y) :
    IsHolomorphicNear (F := E × ℂ) (𝒴.monomial a y) y := by
  have h1 : ∀ i, ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn y i) p := fun i =>
    𝒴.eventually_holomorphic' y i (𝒴.chart_mem y).2
  filter_upwards [eventually_all.2 h1] with p hp
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => ∏ i, 𝒴.localEqn y i p ^ a i) p :=
    contMDiffAt_finsetProd fun i _ => (hp i).pow (a i)
  exact h2

theorem localEqn_ne_zero' {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) : 𝒴.localEqn y i p ≠ 0 := fun h =>
  hc (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff' hy i hp).1 h))

theorem monomial_ne_zero (a : 𝒴.ι → ℕ) {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) : 𝒴.monomial a y p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (𝒴.localEqn_ne_zero' hy i hp hc)

theorem monomial_of_not_central (a : 𝒴.ι → ℕ) {y : 𝒴.Y} (hy : ¬𝒴.Central y) (p : 𝒴.Y) :
    𝒴.monomial a y p = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have h : y ∉ 𝒴.comp i := fun h => hy (𝒴.comp_subset i y h)
  simp [localEqn, h]

theorem log_monomial (a : 𝒴.ι → ℕ) {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) :
    Real.log ‖𝒴.monomial a y p‖ = 𝒴.logDiv (fun i => (a i : ℝ)) y p := by
  rw [monomial, norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.2
    (pow_ne_zero _ (𝒴.localEqn_ne_zero' hy i hp hc)), logDiv_eq']
  exact Finset.sum_congr rfl fun i _ => by rw [norm_pow, Real.log_pow]

theorem logDiv_smul (c : ℝ) (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv (fun i => c * d i) y p = c * 𝒴.logDiv d y p := by
  rw [logDiv_eq', logDiv_eq', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem logDiv_add (d d' : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv (fun i => d i + d' i) y p = 𝒴.logDiv d y p + 𝒴.logDiv d' y p := by
  rw [logDiv_eq', logDiv_eq', logDiv_eq', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem logDiv_sub (d d' : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv (fun i => d i - d' i) y p = 𝒴.logDiv d y p - 𝒴.logDiv d' y p := by
  rw [logDiv_eq', logDiv_eq', logDiv_eq', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Off the central fibre the logarithm of a vertical divisor is smooth and pluriharmonic. -/
theorem exists_logDiv_smooth (d : 𝒴.ι → ℝ) {a y : 𝒴.Y} (ha : 𝒴.Central a) (hy : ¬𝒴.Central y)
    (hya : y ∈ (𝒴.chart a).source) :
    ∃ L : SmoothFun (E × ℂ) 𝒴.Y, 𝒴.logDiv d a =ᶠ[𝓝 y] L ∧ ∀ v w : E × ℂ, (ddc L).eval₂ y v w = 0 :=
  𝒴.logDiv_pluriharmonic d ha hy hya

theorem isOpen_not_central' : IsOpen {y | ¬𝒴.Central y} := 𝒴.isClosed_central.isOpen_compl

theorem not_central_dense : Dense {y | ¬𝒴.Central y} := 𝒴.dense_not_central

theorem exists_eq_point {y : 𝒴.Y} (hy : ¬𝒴.Central y) : ∃ x l, y = 𝒴.point x l :=
  ⟨_, _, (𝒴.point_eq y hy).symm⟩

theorem not_central_point' (x : M) (l : ℂ) : ¬𝒴.Central (𝒴.point x l) := by
  unfold SncModel.Central
  rw [𝒴.base_point]
  by_cases hl : l = 0
  · simp [hl]
  · rw [if_neg hl]
    intro h
    exact inv_ne_zero hl (OnePoint.coe_injective h)

/-! ### Factors of monomials are monomials -/

private theorem analyticAt_pt {y : 𝒴.Y} {f : 𝒴.Y → ℂ} (hf : IsHolomorphicNear (F := E × ℂ) f y) :
    AnalyticAt ℂ (fun v => f (𝒴.pt y v)) 0 := by
  have h : ∀ᶠ v in 𝓝 (0 : E × ℂ), DifferentiableAt ℂ (fun v => f (𝒴.pt y v)) v := by
    filter_upwards [𝒴.eventually_pt y, (𝒴.pt_tendsto y).eventually hf] with v h1 h2
    exact (ContMDiffAt.comp v h2 h1.2.2).contDiffAt.differentiableAt (by simp)
  exact DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {v | DifferentiableAt ℂ (fun v => f (𝒴.pt y v)) v})
    (fun v hv => hv.differentiableWithinAt) h

/-- If a product vanishes on a component near `y`, then a factor does. -/
private theorem vanish_comp {y : 𝒴.Y} (hy : 𝒴.Central y) {i : 𝒴.ι} (hi : y ∈ 𝒴.comp i) {f g : 𝒴.Y → ℂ}
    (hf : IsHolomorphicNear (F := E × ℂ) f y) (hg : IsHolomorphicNear (F := E × ℂ) g y)
    (h : ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p * g p = 0) :
    (∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p = 0) ∨ ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → g p = 0 := by
  have hmem : ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.eqn y i v = 0 → 𝒴.pt y v ∈ 𝒴.comp i := by
    filter_upwards [𝒴.eventually_pt y, 𝒴.eventually_localEqn_pt' y] with v h1 h2 h3
    rw [← 𝒴.localEqn_eq_zero_iff' hy i h1.1, h2 i hi, h3]
  have hback : ∀ {R : 𝒴.Y → ℂ}, (∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.eqn y i v = 0 → R (𝒴.pt y v) = 0) →
      ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → R p = 0 := fun {R} hR => by
    have hc : Tendsto (fun p => 𝒴.chart y p - 𝒴.chart y y) (𝓝 y) (𝓝 0) := by
      have h1 := ((𝒴.chart y).continuousAt (𝒴.chart_mem y).2).tendsto.sub_const (𝒴.chart y y)
      rwa [sub_self] at h1
    filter_upwards [hc.eventually hR, (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2]
      with p h1 h2 h3
    have h4 := h1 ((𝒴.mem_comp_iff y hy i p h2).1 h3).2
    have h5 : 𝒴.pt y (𝒴.chart y p - 𝒴.chart y y) = p := by simp [pt, (𝒴.chart y).left_inv h2]
    rwa [h5] at h4
  refine (vanish_or_vanish (l := 𝒴.eqn y i) (𝒴.analyticAt_pt hf) (𝒴.analyticAt_pt hg) ?_).imp hback hback
  filter_upwards [hmem, (𝒴.pt_tendsto y).eventually h] with v h1 h2 h3
  exact h2 (h1 h3)

/-- Continuous functions that agree off the central fibre agree. -/
private theorem eventuallyEq_of_off {X : Type*} [TopologicalSpace X] [T2Space X] {f g : 𝒴.Y → X}
    {y : 𝒴.Y} (hf : ∀ᶠ p in 𝓝 y, ContinuousAt f p) (hg : ∀ᶠ p in 𝓝 y, ContinuousAt g p)
    (h : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → f p = g p) : f =ᶠ[𝓝 y] g := by
  filter_upwards [hf, hg, h.eventually_nhds] with p h1 h2 h3
  have : (𝓝[{p | ¬𝒴.Central p}] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (𝒴.dense_not_central p)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{q : 𝒴.Y | ¬𝒴.Central q}] p)
    (h1.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3] with q h4 h5
  exact h5 h4

private theorem IsHolomorphicNear.cont {f : 𝒴.Y → ℂ} {y : 𝒴.Y}
    (hf : IsHolomorphicNear (F := E × ℂ) f y) : ∀ᶠ p in 𝓝 y, ContinuousAt f p :=
  Eventually.mono hf fun _ hp => hp.continuousAt

private theorem hol_mul {f g : 𝒴.Y → ℂ} {y : 𝒴.Y} (hf : IsHolomorphicNear (F := E × ℂ) f y)
    (hg : IsHolomorphicNear (F := E × ℂ) g y) :
    IsHolomorphicNear (F := E × ℂ) (fun p => f p * g p) y := by
  filter_upwards [hf, hg] with p h1 h2 using h1.mul h2

private theorem exists_factor_aux {y : 𝒴.Y} (hy : 𝒴.Central y) (n : ℕ) :
    ∀ (b : 𝒴.ι → ℕ), ∑ i, b i = n → ∀ f g w : 𝒴.Y → ℂ, IsHolomorphicNear (F := E × ℂ) f y →
      IsHolomorphicNear (F := E × ℂ) g y → IsHolomorphicNear (F := E × ℂ) w y → w y ≠ 0 →
      (∀ᶠ p in 𝓝 y, f p * g p = w p * 𝒴.monomial b y p) →
        ∃ (a : 𝒴.ι → ℕ) (v : 𝒴.Y → ℂ), IsHolomorphicNear (F := E × ℂ) v y ∧ v y ≠ 0 ∧
          ∀ᶠ p in 𝓝 y, f p = v p * 𝒴.monomial a y p := by
  induction n with
  | zero =>
    intro b hb f g w hf hg hw hw0 h
    have hb0 : b = 0 := funext fun i => Finset.sum_eq_zero_iff.1 hb i (Finset.mem_univ i)
    refine ⟨0, f, hf, fun h0 => ?_, Eventually.of_forall fun p => by rw [monomial_zero, mul_one]⟩
    have h1 := h.self_of_nhds
    rw [hb0, monomial_zero, h0, zero_mul, mul_one] at h1
    exact hw0 h1.symm
  | succ n ih =>
    intro b hb f g w hf hg hw hw0 h
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hb
    let b' : 𝒴.ι → ℕ := b - Pi.single i 1
    have hbb : b = b' + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [b']; omega
      · simp [b', Pi.single_eq_of_ne hj]
    have hb' : ∑ j, b' j = n := by
      have h1 : ∑ j, b j = ∑ j, b' j + 1 := by
        conv_lhs => rw [hbb]
        simp [Finset.sum_add_distrib]
      omega
    have hmon : ∀ p, 𝒴.monomial b y p = 𝒴.monomial b' y p * 𝒴.localEqn y i p := fun p => by
      conv_lhs => rw [hbb]
      rw [monomial_add, monomial_single]
    by_cases hyi : y ∈ 𝒴.comp i
    swap
    · refine ih b' hb' f g w hf hg hw hw0 ?_
      filter_upwards [h] with p hp
      rw [hp, hmon]
      simp [localEqn, hyi]
    have hsrc := (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2
    have hprod : ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p * g p = 0 := by
      filter_upwards [h, hsrc] with p h1 h2 h3
      rw [h1, hmon, (𝒴.localEqn_eq_zero_iff' hy i h2).2 h3, mul_zero, mul_zero]
    have hcancel : ∀ {f₁ g₁ : 𝒴.Y → ℂ}, IsHolomorphicNear (F := E × ℂ) f₁ y →
        IsHolomorphicNear (F := E × ℂ) g₁ y →
        (∀ᶠ p in 𝓝 y, f₁ p * g₁ p * 𝒴.localEqn y i p = w p * 𝒴.monomial b y p) →
          ∀ᶠ p in 𝓝 y, f₁ p * g₁ p = w p * 𝒴.monomial b' y p := fun {f₁ g₁} hf₁ hg₁ h1 => by
      refine 𝒴.eventuallyEq_of_off (f := fun p => f₁ p * g₁ p)
        (g := fun p => w p * 𝒴.monomial b' y p) (IsHolomorphicNear.cont 𝒴 (𝒴.hol_mul hf₁ hg₁))
        (IsHolomorphicNear.cont 𝒴 (𝒴.hol_mul hw (𝒴.monomial_holomorphic b' y))) ?_
      filter_upwards [h1, hsrc] with p h2 h3 h4
      refine mul_right_cancel₀ (𝒴.localEqn_ne_zero' hy i h3 h4) ?_
      rw [h2, hmon, mul_assoc]
    rcases 𝒴.vanish_comp hy hyi hf hg hprod with h1 | h1
    · obtain ⟨f₁, hf₁, hff⟩ := 𝒴.exists_quotient' hy (𝒴.chart_mem y).2 hyi hf h1
      obtain ⟨a, v, hv, hv0, hfa⟩ := ih b' hb' f₁ g w hf₁ hg hw hw0 (hcancel hf₁ hg (by
        filter_upwards [h, hff] with p h2 h3
        rw [← h2, h3]; ring))
      refine ⟨a + Pi.single i 1, v, hv, hv0, ?_⟩
      filter_upwards [hff, hfa] with p h2 h3
      rw [h2, h3, monomial_add, monomial_single, mul_assoc]
    · obtain ⟨g₁, hg₁, hgg⟩ := 𝒴.exists_quotient' hy (𝒴.chart_mem y).2 hyi hg h1
      exact ih b' hb' f g₁ w hf hg₁ hw hw0 (hcancel hf hg₁ (by
        filter_upwards [h, hgg] with p h2 h3
        rw [← h2, h3]; ring))

/-! ### The coefficients are determined by the singularity -/

private theorem eq_zero_of_log_bounded {A C : ℝ}
    (h : ∀ᶠ t : ℂ in 𝓝[≠] 0, |A * Real.log ‖t‖| ≤ C) : A = 0 := by
  by_contra hA
  have h1 : Tendsto (fun t : ℂ => ‖t‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  have h2 : Tendsto (fun t : ℂ => |A| * |Real.log ‖t‖|) (𝓝[≠] 0) atTop :=
    (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)).const_mul_atTop
      (abs_pos.2 hA)
  obtain ⟨t, ht1, ht2⟩ := (h.and (h2.eventually_gt_atTop C)).exists
  rw [abs_mul] at ht1
  linarith

/-- A vertical divisor whose logarithm is bounded near `y` has coefficient `0` at the components through
`y`. -/
private theorem coeff_eq_zero {y : 𝒴.Y} (hy : 𝒴.Central y) {c : 𝒴.ι → ℝ} {C : ℝ}
    (h : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → |𝒴.logDiv c y p| ≤ C) {i : 𝒴.ι} (hi : y ∈ 𝒴.comp i) :
    c i = 0 := by
  classical
  obtain ⟨w₁, hw₁⟩ := 𝒴.exists_dir hy fun k => if k = i then 0 else 1
  obtain ⟨w₂, hw₂⟩ := 𝒴.exists_dir hy fun k => if k = i then 1 else 0
  let e : ℕ → 𝒴.ι → ℕ := fun n k => if k = i then n else 1
  have key : ∀ n : ℕ, 1 ≤ n → ∑ k, (if y ∈ 𝒴.comp k then c k * (e n k : ℝ) else 0) = 0 := by
    intro n hn
    refine eq_zero_of_log_bounded (C := C) ?_
    have ht : Tendsto (fun t : ℂ => t • w₁ + t ^ n • w₂) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Continuous fun t : ℂ => t • w₁ + t ^ n • w₂ := by fun_prop
      have h2 := h1.tendsto 0
      simp only [zero_smul, zero_pow (by omega : n ≠ 0), add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (𝒴.eventually_pt y), ht.eventually (𝒴.eventually_localEqn_pt' y),
      ht.eventually ((𝒴.pt_tendsto y).eventually h), self_mem_nhdsWithin] with t h1 h2 h3 h4
    have h40 : t ≠ 0 := h4
    have h5 : ∀ k, y ∈ 𝒴.comp k → 𝒴.localEqn y k (𝒴.pt y (t • w₁ + t ^ n • w₂)) = t ^ e n k := by
      intro k hk
      rw [h2 k hk, map_add, map_smul, map_smul, hw₁ k hk, hw₂ k hk]
      by_cases hki : k = i <;> simp [e, hki]
    have h6 : ∀ k, 𝒴.localEqn y k (𝒴.pt y (t • w₁ + t ^ n • w₂)) ≠ 0 := by
      intro k
      by_cases hk : y ∈ 𝒴.comp k
      · rw [h5 k hk]; exact pow_ne_zero _ h40
      · simp [localEqn, hk]
    have h7 : ¬𝒴.Central (𝒴.pt y (t • w₁ + t ^ n • w₂)) := by
      rw [𝒴.central_iff' hy h1.1, Finset.prod_eq_zero_iff]
      rintro ⟨k, -, hk⟩
      exact pow_ne_zero _ (h6 k) hk
    have h8 := h3 h7
    rw [logDiv_eq'] at h8
    convert h8 using 2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : y ∈ 𝒴.comp k
    · rw [if_pos hk, h5 k hk, norm_pow, Real.log_pow]; ring
    · simp [localEqn, hk]
  have h1 := key 1 le_rfl
  have h2 := key 2 (by norm_num)
  have h3 : ∑ k, (if y ∈ 𝒴.comp k then c k * (e 2 k : ℝ) else 0) -
      ∑ k, (if y ∈ 𝒴.comp k then c k * (e 1 k : ℝ) else 0) = c i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [e, hi]; ring
    · intro k _ hk
      simp [e, hk]
    · simp
  rw [h1, h2, sub_zero] at h3
  exact h3.symm

private theorem bounded_near (G : SmoothFun (E × ℂ) 𝒴.Y) (y : 𝒴.Y) :
    ∀ᶠ p in 𝓝 y, |G p| ≤ |G y| + 1 :=
  (G.contMDiff.continuous.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |G y|))).mono
    fun _ hp => hp.le

/-- Local coefficients of a singularity along the central fibre come from one vertical divisor. -/
private theorem exists_global_div {h : 𝒴.Y → ℝ}
    (hloc : ∀ y, 𝒴.Central y → ∃ (c : 𝒴.ι → ℝ) (G : SmoothFun (E × ℂ) 𝒴.Y),
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → h p = G p - 𝒴.logDiv c y p) :
    ∃ d : 𝒴.ι → ℝ, ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → h p = G p - 𝒴.logDiv d y p := by
  have hloc' : ∀ y, ∃ (c : 𝒴.ι → ℝ) (G : SmoothFun (E × ℂ) 𝒴.Y), 𝒴.Central y →
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → h p = G p - 𝒴.logDiv c y p := fun y => by
    by_cases hy : 𝒴.Central y
    · obtain ⟨c, G, hG⟩ := hloc y hy
      exact ⟨c, G, fun _ => hG⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose c G hG using hloc'
  have hconst : ∀ i, ∀ y ∈ 𝒴.comp i, ∀ y' ∈ 𝒴.comp i, c y i = c y' i := by
    intro i y hy y' hy'
    refine (𝒴.comp_connected i).isPreconnected.induction₂ (fun a b => c a i = c b i) (fun a ha => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) hy hy'
    have hac : 𝒴.Central a := 𝒴.comp_subset i a ha
    filter_upwards [nhdsWithin_le_nhds (hG a hac).eventually_nhds, self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((𝒴.chart a).open_source.mem_nhds (𝒴.chart_mem a).2)] with b h1 hb h2
    have hbc : 𝒴.Central b := 𝒴.comp_subset i b hb
    obtain ⟨H, ⟨L, hL, -⟩, hH⟩ := 𝒴.logDiv_change (c a) hac hbc h2
    have h3 : ∀ᶠ p in 𝓝 b, ¬𝒴.Central p → |𝒴.logDiv (fun k => c a k - c b k) b p| ≤
        (|G a b| + 1) + (|L b| + 1) + (|G b b| + 1) := by
      filter_upwards [h1, hL, hH, hG b hbc, 𝒴.bounded_near (G a) b, 𝒴.bounded_near L b,
        𝒴.bounded_near (G b) b] with p h4 h5 h6 h7 h8 h9 h10 hp
      have h11 : 𝒴.logDiv (fun k => c a k - c b k) b p = G a p - L p - G b p := by
        have h12 := h4 hp
        have h13 := h7 hp
        rw [h6 hp, h5] at h12
        rw [logDiv_sub]
        linarith
      rw [h11]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h8 h9)) h10)
    exact sub_eq_zero.1 (𝒴.coeff_eq_zero hbc h3 hb)
  choose z hz using fun i => (𝒴.comp_connected i).nonempty
  refine ⟨fun i => c (z i) i, fun y hy => ⟨G y, ?_⟩⟩
  filter_upwards [hG y hy] with p hp hpc
  rw [hp hpc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : y ∈ 𝒴.comp i
  · rw [if_pos hi, if_pos hi, hconst i y hi (z i) (hz i)]
  · rw [if_neg hi, if_neg hi]

end SncModel

/-! ### Refinements -/

namespace Refinement

variable {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴)

theorem base_map (z : 𝒵.Y) : 𝒴.base (p.map z) = 𝒵.base z := by
  refine congrFun (Continuous.ext_on 𝒵.not_central_dense
    (𝒴.base_continuous.comp p.holomorphic.continuous) 𝒵.base_continuous fun y hy => ?_) z
  obtain ⟨x, l, rfl⟩ := 𝒵.exists_eq_point hy
  change 𝒴.base (p.map _) = _
  rw [p.map_point, 𝒴.base_point, 𝒵.base_point]

theorem central_map {z : 𝒵.Y} : 𝒴.Central (p.map z) ↔ 𝒵.Central z := by
  rw [SncModel.Central, SncModel.Central, p.base_map]

theorem toM_map [T2Space M] : 𝒴.toM ∘ p.map = 𝒵.toM := by
  refine Continuous.ext_on 𝒵.not_central_dense
    (𝒴.toM_holomorphic.continuous.comp p.holomorphic.continuous) 𝒵.toM_holomorphic.continuous
    fun y hy => ?_
  obtain ⟨x, l, rfl⟩ := 𝒵.exists_eq_point hy
  change 𝒴.toM (p.map _) = _
  rw [p.map_point, 𝒴.toM_point, 𝒵.toM_point]

theorem hol_comp {f : 𝒴.Y → ℂ} {z : 𝒵.Y} (hf : IsHolomorphicNear (F := E × ℂ) f (p.map z)) :
    IsHolomorphicNear (F := E × ℂ) (fun q => f (p.map q)) z := by
  filter_upwards [(p.holomorphic.continuous.tendsto z).eventually hf] with q hq
  exact ContMDiffAt.comp q hq p.holomorphic.contMDiffAt

/-- The local equation of a component pulls back to a monomial times a function without zeros. -/
private theorem exists_ord (hm : ∀ j, 0 < 𝒴.mult j) {z : 𝒵.Y} (hz : 𝒵.Central z) (j : 𝒴.ι) :
    ∃ (a : 𝒵.ι → ℕ) (v : 𝒵.Y → ℂ), IsHolomorphicNear (F := E × ℂ) v z ∧ v z ≠ 0 ∧
      ∀ᶠ q in 𝓝 z, 𝒴.localEqn (p.map z) j (p.map q) = v q * 𝒵.monomial a z q := by
  have hy : 𝒴.Central (p.map z) := p.central_map.2 hz
  let b : 𝒴.ι → ℕ := 𝒴.mult - Pi.single j 1
  have hb : 𝒴.mult = Pi.single j 1 + b := by
    funext k
    by_cases hk : k = j
    · subst hk
      have := hm k
      simp [b]; omega
    · simp [b, Pi.single_eq_of_ne hk]
  refine 𝒵.exists_factor_aux hz _ 𝒵.mult rfl (fun q => 𝒴.localEqn (p.map z) j (p.map q))
    (fun q => 𝒴.monomial b (p.map z) (p.map q)) (fun _ => 1)
    (p.hol_comp (𝒴.eventually_holomorphic' _ j (𝒴.chart_mem _).2))
    (p.hol_comp (𝒴.monomial_holomorphic b _))
    (Eventually.of_forall fun _ => contMDiffAt_const) one_ne_zero ?_
  filter_upwards [(𝒵.chart z).open_source.mem_nhds (𝒵.chart_mem z).2,
    (p.holomorphic.continuous.tendsto z).eventually
      ((𝒴.chart (p.map z)).open_source.mem_nhds (𝒴.chart_mem (p.map z)).2)] with q h1 h2
  rw [one_mul, ← 𝒵.base_eq_monomial hz h1, ← p.base_map q, 𝒴.base_eq_monomial hy h2]
  conv_rhs => rw [hb]
  rw [SncModel.monomial_add, SncModel.monomial_single]

/-- A function with the singularities of a vertical divisor pulls back to such a function. -/
private theorem exists_pull_sing (hm : ∀ j, 0 < 𝒴.mult j) {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hg : ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ q in 𝓝 y, ¬𝒴.Central q → g q = G q - 𝒴.logDiv d y q) :
    ∃ d' : 𝒵.ι → ℝ, ∀ z, 𝒵.Central z → ∃ G : SmoothFun (E × ℂ) 𝒵.Y,
      ∀ᶠ q in 𝓝 z, ¬𝒵.Central q → g (p.map q) = G q - 𝒵.logDiv d' z q := by
  refine 𝒵.exists_global_div (h := fun q => g (p.map q)) fun z hz => ?_
  obtain ⟨G, hG⟩ := hg _ (p.central_map.2 hz)
  choose a v hv hv0 hfac using p.exists_ord hm hz
  obtain ⟨L, hL, -⟩ := IsPluriharmonicAt.sum Finset.univ
    (fun j => isPluriharmonicAt_log_norm (hv j) (hv0 j)) d
  let G' : SmoothFun (E × ℂ) 𝒵.Y := G.comp ⟨p.map, p.contMDiff_real⟩
  refine ⟨fun i => ∑ j, d j * (a j i : ℝ), G' - L, ?_⟩
  have hne : ∀ᶠ q in 𝓝 z, ∀ j, v j q ≠ 0 :=
    eventually_all.2 fun j => (hv j).self_of_nhds.continuousAt.eventually_ne (hv0 j)
  filter_upwards [(p.holomorphic.continuous.tendsto z).eventually hG, eventually_all.2 hfac, hL, hne,
    (𝒵.chart z).open_source.mem_nhds (𝒵.chart_mem z).2] with q h1 h2 h3 h4 h5 h6
  rw [h1 (fun h => h6 (p.central_map.1 h)), SncModel.logDiv_eq']
  have h7 : ∀ j, d j * Real.log ‖𝒴.localEqn (p.map z) j (p.map q)‖ = d j * Real.log ‖v j q‖ +
      ∑ i, d j * (a j i : ℝ) * Real.log ‖𝒵.localEqn z i q‖ := fun j => by
    rw [h2 j, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h4 j))
      (norm_ne_zero_iff.2 (𝒵.monomial_ne_zero _ hz h5 h6)), 𝒵.log_monomial _ hz h5 h6,
      SncModel.logDiv_eq', mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  change G (p.map q) - _ = G (p.map q) - L q - _
  rw [← h3, SncModel.logDiv_eq']
  simp only [h7, Finset.sum_add_distrib]
  rw [Finset.sum_comm, sub_sub]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

end Refinement

/-! ### Values at the vertices -/

namespace SncModel

/-- The coordinate of the base tends to infinity at the central fibre. -/
private theorem tendsto_log_coordInfty (𝒵 : SncModel E M) {q : 𝒵.Y} (hq : 𝒵.Central q) :
    Tendsto (fun y => Real.log ‖coordInfty (𝒵.base y)‖) (𝓝[{y | ¬𝒵.Central y}] q) atTop := by
  have hfin : 𝒵.base q ≠ OnePoint.infty := by rw [show 𝒵.base q = _ from hq]; simp
  have hopen : IsOpen {y | 𝒵.base y ≠ OnePoint.infty} :=
    isOpen_ne_fun 𝒵.base_continuous continuous_const
  have hc : ContinuousAt (fun y => coordZero (𝒵.base y)) q :=
    (𝒵.base_holomorphic.contMDiffAt (hopen.mem_nhds hfin)).continuousAt
  have h0 : coordZero (𝒵.base q) = 0 := by rw [show 𝒵.base q = _ from hq]; rfl
  have h1 : ∀ᶠ y in 𝓝[{y | ¬𝒵.Central y}] q, coordZero (𝒵.base y) ≠ 0 ∧
      coordInfty (𝒵.base y) = (coordZero (𝒵.base y))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hfin)] with y h2 h3
    have h4 : 𝒵.base y ≠ ((0 : ℂ) : OnePoint ℂ) := h2
    have h5 : 𝒵.base y ≠ OnePoint.infty := h3
    generalize 𝒵.base y = b at h4 h5
    induction b using OnePoint.rec with
    | infty => exact absurd rfl h5
    | coe t => exact ⟨fun h => h4 (by change t = 0 at h; rw [h]), rfl⟩
  have h2 : Tendsto (fun y => ‖coordZero (𝒵.base y)‖) (𝓝[{y | ¬𝒵.Central y}] q) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h1.mono fun y hy => norm_pos_iff.2 hy.1⟩
    have h3 := hc.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {y | ¬𝒵.Central y}))
    rwa [h0, norm_zero] at h3
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)).congr' ?_
  filter_upwards [h1] with y hy
  simp only [Function.comp_apply]
  rw [hy.2, norm_inv, Real.log_inv]

private theorem limsup_div_le {X : Type*} {F : Filter X} [F.NeBot] {a b L : X → ℝ} {C : ℝ}
    (hL : Tendsto L F atTop) (h : ∀ᶠ y in F, a y ≤ b y + C) :
    limsup (fun y => (a y : EReal) / (L y : EReal)) F ≤
      limsup (fun y => (b y : EReal) / (L y : EReal)) F := by
  have h1 : Tendsto (fun y => ((C / L y : ℝ) : EReal)) F (𝓝 0) :=
    (continuous_coe_real_ereal.tendsto 0).comp (hL.const_div_atTop C)
  have h2 := h1.limsup_eq
  calc limsup (fun y => (a y : EReal) / (L y : EReal)) F
      ≤ limsup ((fun y => (b y : EReal) / (L y : EReal)) + fun y => ((C / L y : ℝ) : EReal)) F := by
        refine limsup_le_limsup ?_
        filter_upwards [h, hL.eventually_gt_atTop 0] with y h3 h4
        change (a y : EReal) / (L y : EReal) ≤ (b y : EReal) / (L y : EReal) + ((C / L y : ℝ) : EReal)
        rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
        exact div_le_div_of_nonneg_right h3 h4.le
    _ ≤ limsup (fun y => (b y : EReal) / (L y : EReal)) F +
          limsup (fun y => ((C / L y : ℝ) : EReal)) F :=
        EReal.limsup_add_le (Or.inr (by rw [h2]; exact EReal.zero_ne_top))
          (Or.inr (by rw [h2]; exact EReal.zero_ne_bot))
    _ = _ := by rw [h2, add_zero]

/-- Functions with bounded difference near the central fibre have the same values at the vertices. -/
private theorem value_congr (𝒵 : SncModel E M) (i : 𝒵.ι) {g₁ g₂ : M → ℂ → ℝ}
    (h : ∀ q, 𝒵.Central q → ∃ C : ℝ, ∀ᶠ y in 𝓝 q, ¬𝒵.Central y →
      |g₁ (𝒵.toM y) (coordInfty (𝒵.base y)) - g₂ (𝒵.toM y) (coordInfty (𝒵.base y))| ≤ C) :
    (𝒵.vertex i).value (fun x l => (g₁ x l : EReal)) =
      (𝒵.vertex i).value fun x l => (g₂ x l : EReal) := by
  have key : ∀ q ∈ 𝒵.regularPart i,
      limsup (fun y => (g₁ (𝒵.toM y) (coordInfty (𝒵.base y)) : EReal) /
        (Real.log ‖coordInfty (𝒵.base y)‖ : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) =
      limsup (fun y => (g₂ (𝒵.toM y) (coordInfty (𝒵.base y)) : EReal) /
        (Real.log ‖coordInfty (𝒵.base y)‖ : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) := by
    intro q hq
    have hqc : 𝒵.Central q := 𝒵.comp_subset i q hq.1
    have : (𝓝[{y | ¬𝒵.Central y}] q).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (𝒵.not_central_dense q)
    obtain ⟨C, hC⟩ := h q hqc
    have hL := 𝒵.tendsto_log_coordInfty hqc
    refine le_antisymm (limsup_div_le (C := C) hL ?_) (limsup_div_le (C := C) hL ?_)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hC] with y h1 h2
      have := (abs_le.1 (h2 h1)).2
      linarith
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hC] with y h1 h2
      have := (abs_le.1 (h2 h1)).1
      linarith
  unfold DivPoint.value
  refine iInf_congr fun O => iInf_congr fun _ => iInf_congr fun _ => ?_
  exact iSup_congr fun q => iSup_congr fun hq => key q hq.2

theorem exists_divisorForm [T2Space M] [CompactSpace M] (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y, 𝒴.IsDivisorForm θ d :=
  𝒴.exists_isDivisorForm' d

private theorem divPotential_spec [T2Space M] [CompactSpace M] (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) :
    ∃ θ, 𝒴.IsPotential 0 θ (𝒴.divPotential d) d := by
  refine Classical.epsilon_spec (p := fun g => ∃ θ, 𝒴.IsPotential 0 θ g d) ?_
  obtain ⟨θ, g, h1, h2⟩ := 𝒴.exists_divisorForm d
  refine ⟨g, θ, fun y hy => ?_, h2⟩
  obtain ⟨G, hG, h3⟩ := h1 y hy
  refine ⟨G, hG, fun a b => ?_⟩
  rw [map_zero, zero_add]
  exact h3 a b

end SncModel

namespace Refinement

variable [T2Space M] [CompactSpace M] {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴)

open Published

/-- The coefficients of the pulled-back divisor are those of `pullDiv`. -/
private theorem pullDiv_eq (hP : ModelFunctions E M) {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} {d' : 𝒵.ι → ℝ}
    (hg : ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ q in 𝓝 y, ¬𝒴.Central q → g q = G q - 𝒴.logDiv d y q)
    (hg' : ∀ z, 𝒵.Central z → ∃ G : SmoothFun (E × ℂ) 𝒵.Y,
      ∀ᶠ q in 𝓝 z, ¬𝒵.Central q → g (p.map q) = G q - 𝒵.logDiv d' z q) :
    pullDiv 𝒵 𝒴 d = d' := by
  obtain ⟨_, h1⟩ := 𝒴.divPotential_spec d
  obtain ⟨_, h2⟩ := 𝒵.divPotential_spec d'
  funext i
  have hval : 𝒴.modelFun d (𝒵.vertex i) = 𝒵.modelFun d' (𝒵.vertex i) := by
    unfold SncModel.modelFun
    congr 1
    refine 𝒵.value_congr i (g₁ := fun x l => 𝒴.divPotential d (𝒴.point x l))
      (g₂ := fun x l => 𝒵.divPotential d' (𝒵.point x l)) fun q hq => ?_
    have hq' : 𝒴.Central (p.map q) := p.central_map.2 hq
    obtain ⟨G₁, hG₁⟩ := h1.near_centre _ hq'
    obtain ⟨G₂, hG₂⟩ := h2.near_centre q hq
    obtain ⟨G₃, hG₃⟩ := hg _ hq'
    obtain ⟨G₄, hG₄⟩ := hg' q hq
    have hpc := p.holomorphic.continuous.tendsto q
    refine ⟨(|G₁ (p.map q)| + 1) + (|G₃ (p.map q)| + 1) + ((|G₄ q| + 1) + (|G₂ q| + 1)), ?_⟩
    filter_upwards [hpc.eventually hG₁, hG₂, hpc.eventually hG₃, hG₄,
      hpc.eventually (𝒴.bounded_near G₁ _), 𝒵.bounded_near G₂ q,
      hpc.eventually (𝒴.bounded_near G₃ _), 𝒵.bounded_near G₄ q] with y a1 a2 a3 a4 b1 b2 b3 b4 hy
    have hy' : ¬𝒴.Central (p.map y) := fun h => hy (p.central_map.1 h)
    have e1 : 𝒵.point (𝒵.toM y) (coordInfty (𝒵.base y)) = y := 𝒵.point_eq y hy
    have e2 : 𝒴.point (𝒵.toM y) (coordInfty (𝒵.base y)) = p.map y := by rw [← p.map_point, e1]
    simp only [e1, e2]
    have e3 : 𝒴.divPotential d (p.map y) - 𝒵.divPotential d' y =
        (G₁ (p.map y) - G₃ (p.map y)) + (G₄ y - G₂ y) := by
      have a5 := a3 hy'
      rw [a4 hy] at a5
      rw [a1 hy', a2 hy]
      linarith
    rw [e3]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b1 b3))
      ((abs_sub _ _).trans (add_le_add b4 b2)))
  have hpos : (𝒵.mult i : ℝ) ≠ 0 := by exact_mod_cast (hP.mult_pos 𝒵 i).ne'
  rw [pullDiv, hval, hP.vertex]
  field_simp

/-- **The pullback of a potential** of a closed form relative to a vertical divisor is a potential of the
pulled-back form relative to the pulled-back divisor. -/
theorem isPotential_pullback (hP : ModelFunctions E M) {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Θ g d) :
    𝒵.IsPotential ω₀ (SmoothForm.mpullback p.map p.contMDiff_real Θ) (fun q => g (p.map q))
      (pullDiv 𝒵 𝒴 d) := by
  obtain ⟨d', hd'⟩ := p.exists_pull_sing (hP.mult_pos 𝒴) h.near_centre
  refine ⟨fun z hz => ?_, by rw [p.pullDiv_eq hP h.near_centre hd']; exact hd'⟩
  obtain ⟨G, hG, hform⟩ := h.off_centre _ (fun h => hz (p.central_map.1 h))
  let G' : SmoothFun (E × ℂ) 𝒵.Y := G.comp ⟨p.map, p.contMDiff_real⟩
  refine ⟨G', (p.holomorphic.continuous.tendsto z).eventually hG, fun a b => ?_⟩
  have h1 : SmoothForm.mpullback p.map p.contMDiff_real
      (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀) =
        SmoothForm.mpullback 𝒵.toM 𝒵.toM_contMDiff_real ω₀ :=
    (SmoothForm.mpullback_mpullback _ _ p.contMDiff_real 𝒴.toM_contMDiff_real ω₀).trans
      (SmoothForm.mpullback_congr _ _ p.toM_map ω₀)
  have h2 : SmoothForm.mpullback p.map p.contMDiff_real (ddc G) = ddc G' := by
    rw [ddc, ddc, map_smul, realIDelDelBar_comp p.holomorphic p.contMDiff_real]
  rw [← h1, ← h2, ← map_add]
  refine (SmoothForm.eval₂_mpullback p.map p.contMDiff_real Θ z a b).trans ?_
  exact (hform _ _).trans (SmoothForm.eval₂_mpullback p.map p.contMDiff_real _ z a b).symm

end Refinement

end WeightedYTD
