/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.Locus
public import WeightedYTD.Proofs.FujitaTest
public import WeightedYTD.Proofs.FujitaSlope
import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The equivariant Fujita approximation

Lemma 4.7: the ideals of Trusiani's construction depend only on the class, so they are preserved by
the connected group that acts, and they can be principalized on models to which the torus lifts. The
approximating classes carry the structure of test configurations, and the slopes converge.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Holomorphic divisors of a monomial -/

section Factor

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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The germs of holomorphic functions have no zero divisors. -/
private theorem vanish_or_vanish {f g : V → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ x in 𝓝 0, f x * g x = 0) : (∀ᶠ x in 𝓝 0, f x = 0) ∨ ∀ᶠ x in 𝓝 0, g x = 0 := by
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and h))
  by_cases hz : ∀ x ∈ Metric.ball (0 : V) ρ, f x = 0
  · left
    filter_upwards [Metric.ball_mem_nhds (0 : V) hρ] with x hx using hz x hx
  push Not at hz
  obtain ⟨x, hx, hfx⟩ := hz
  have h1 : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [(hB x hx).1.continuousAt.eventually_ne hfx, Metric.isOpen_ball.mem_nhds hx]
      with y h2 h3
    exact (mul_eq_zero.1 (hB y h3).2.2).resolve_left h2
  have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun y hy => (hB y hy).2.1) (convex_ball (0 : V) ρ).isPreconnected hx h1
  right
  filter_upwards [Metric.ball_mem_nhds (0 : V) hρ] with x hx using h2 hx

/-- If a product of holomorphic functions vanishes on a hyperplane, one of the factors does. -/
private theorem vanish_on_hyperplane {f g : V → ℂ} (l : V →L[ℂ] ℂ) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (h : ∀ᶠ x in 𝓝 0, l x = 0 → f x * g x = 0) :
    (∀ᶠ x in 𝓝 0, l x = 0 → f x = 0) ∨ ∀ᶠ x in 𝓝 0, l x = 0 → g x = 0 := by
  let W := LinearMap.ker (l : V →ₗ[ℂ] ℂ)
  have hback : ∀ P : V → Prop, (∀ᶠ x : W in 𝓝 0, P x) → ∀ᶠ x in 𝓝 0, l x = 0 → P x := by
    intro P hP
    rw [show (0 : W) = ⟨0, W.zero_mem⟩ from rfl, nhds_subtype_eq_comap, eventually_comap] at hP
    filter_upwards [hP] with x hx hlx
    exact hx ⟨x, hlx⟩ rfl
  have h0 : Tendsto (fun x : W => (x : V)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_subtype_val (p := fun x => x ∈ W)).tendsto 0
  have hf' : AnalyticAt ℂ (fun x : W => f x) 0 :=
    AnalyticAt.comp (g := f) (f := W.subtypeL) (by simpa using hf) (W.subtypeL.analyticAt 0)
  have hg' : AnalyticAt ℂ (fun x : W => g x) 0 :=
    AnalyticAt.comp (g := g) (f := W.subtypeL) (by simpa using hg) (W.subtypeL.analyticAt 0)
  exact (vanish_or_vanish hf' hg' (by
    filter_upwards [h0.eventually h] with x hx using hx x.2)).imp (hback _) (hback _)

private theorem prod_pow_add_single {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ℂ) (n : κ → ℕ)
    (k : κ) : ∏ j, a j ^ (n + Pi.single k 1 : κ → ℕ) j = a k * ∏ j, a j ^ n j := by
  have h : ∏ j, a j ^ (Pi.single k 1 : κ → ℕ) j = a k := by
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ k) h)]
    simp
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, h]
  ring

/-- A holomorphic function that divides a monomial in linear coordinates is a monomial times a unit. -/
private theorem exists_monomial_factor [FiniteDimensional ℂ V] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {l : κ → V →L[ℂ] ℂ} : ∀ (N : ℕ) (n : κ → ℕ) {f g u : V → ℂ}, ∑ k, n k = N →
      (∀ k, n k ≠ 0 → ∃ v, l k v = 1) → AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → AnalyticAt ℂ u 0 →
      u 0 ≠ 0 → (∀ᶠ x in 𝓝 0, f x * g x = u x * ∏ k, l k x ^ n k) →
        ∃ (c : κ → ℕ) (w : V → ℂ), c ≤ n ∧ AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧
          ∀ᶠ x in 𝓝 0, f x = w x * ∏ k, l k x ^ c k := by
  intro N
  induction N with
  | zero =>
    intro n f g u hn _ hf _ _ hu0 h
    have hn0 : ∀ k, n k = 0 := fun k => Finset.sum_eq_zero_iff.1 hn k (Finset.mem_univ k)
    refine ⟨0, f, fun k => Nat.zero_le _, hf, fun h0 => ?_, Eventually.of_forall fun x => by simp⟩
    have h1 := h.self_of_nhds
    simp only [hn0, pow_zero, Finset.prod_const_one, mul_one, h0, zero_mul] at h1
    exact hu0 h1.symm
  | succ N ih =>
    intro n f g u hn hl hf hg hu hu0 h
    obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at hn
    obtain ⟨n', rfl⟩ : ∃ n' : κ → ℕ, n = n' + Pi.single k 1 := by
      refine ⟨n - Pi.single k 1, funext fun j => ?_⟩
      by_cases hj : j = k
      · subst hj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hj]
    have hadd : ∀ j, (n' + Pi.single k 1 : κ → ℕ) j = n' j + (Pi.single k 1 : κ → ℕ) j := fun _ => rfl
    have hn' : ∑ j, n' j = N := by
      have h1 : ∑ j, (Pi.single k 1 : κ → ℕ) j = 1 := by simp
      rw [Finset.sum_congr rfl fun j _ => hadd j, Finset.sum_add_distrib, h1] at hn
      omega
    have hl' : ∀ j, n' j ≠ 0 → ∃ v, l j v = 1 := fun j hj => hl j (by
      rw [hadd]
      omega)
    obtain ⟨v, hv⟩ := hl k hk
    simp only [prod_pow_add_single] at h
    -- cancel the coordinate
    have hcancel : ∀ {f' g' : V → ℂ}, AnalyticAt ℂ f' 0 → AnalyticAt ℂ g' 0 →
        (∀ᶠ x in 𝓝 0, f' x * g' x * l k x = f x * g x) →
          ∀ᶠ x in 𝓝 0, f' x * g' x = u x * ∏ j, l j x ^ n' j := by
      intro f' g' hf' hg' hfg
      have hprod : AnalyticAt ℂ (fun x => ∏ j, l j x ^ n' j) 0 :=
        Finset.univ.analyticAt_fun_prod fun j _ => ((l j).analyticAt 0).pow (n' j)
      have hdiff : AnalyticAt ℂ (fun x => f' x * g' x - u x * ∏ j, l j x ^ n' j) 0 :=
        (hf'.mul hg').sub (hu.mul hprod)
      rcases vanish_or_vanish hdiff ((l k).analyticAt 0) (by
        filter_upwards [hfg, h] with x h1 h2
        rw [sub_mul, h1, h2]
        ring) with h3 | h3
      · filter_upwards [h3] with x hx using sub_eq_zero.1 hx
      · exfalso
        have h4 : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
          have h5 : ContinuousAt (fun t : ℂ => t • v) 0 := by fun_prop
          have h6 : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using h5
          exact h6.mono_left nhdsWithin_le_nhds
        obtain ⟨t, ht, ht0⟩ := ((h4.eventually h3).and self_mem_nhdsWithin).exists
        rw [map_smul, hv, smul_eq_mul, mul_one] at ht
        exact ht0 ht
    rcases vanish_on_hyperplane (l k) hf hg (by
      filter_upwards [h] with x hx hlx
      rw [hx, hlx]
      ring) with h1 | h1
    · obtain ⟨f', hf', hff'⟩ := exists_division hv (map_zero (l k)) hf h1
      obtain ⟨c, w, hc, hw, hw0, hfw⟩ := ih n' hn' hl' hf' hg hu hu0 (hcancel hf' hg (by
        filter_upwards [hff'] with x hx
        rw [hx]
        ring))
      refine ⟨c + Pi.single k 1, w, add_le_add_left hc _, hw, hw0, ?_⟩
      filter_upwards [hff', hfw] with x h2 h3
      rw [prod_pow_add_single, h2, h3]
      ring
    · obtain ⟨g', hg', hgg'⟩ := exists_division hv (map_zero (l k)) hg h1
      obtain ⟨c, w, hc, hw, hw0, hfw⟩ := ih n' hn' hl' hf hg' hu hu0 (hcancel hf hg' (by
        filter_upwards [hgg'] with x hx
        rw [hx]
        ring))
      exact ⟨c, w, hc.trans (le_add_of_nonneg_right fun _ => Nat.zero_le _), hw, hw0, hfw⟩

end Factor

/-! ### Local equations of the central fibre -/

section LocalEqn

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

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

/-- The logarithm of a vertical divisor in terms of the local equations. -/
private theorem logDiv_eq (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [SncModel.localEqn, h]

/-- The coordinate of the base is the monomial of the multiplicities. -/
private theorem coordZero_base {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source) :
    coordZero (𝒴.base p) = 𝒴.monomial 𝒴.mult y p := by
  rw [(𝒴.fibre_eq y hy p hp).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem localEqn_ne_zero {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source)
    (hc : ¬𝒴.Central p) (i : 𝒴.ι) : 𝒴.localEqn y i p ≠ 0 := fun h =>
  hc (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hy i hp).1 h))

private theorem log_monomial {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source)
    (hc : ¬𝒴.Central p) (d : 𝒴.ι → ℕ) :
    Real.log ‖𝒴.monomial d y p‖ = 𝒴.logDiv (fun i => (d i : ℝ)) y p := by
  rw [logDiv_eq, monomial, norm_prod, Real.log_prod fun i _ =>
    norm_ne_zero_iff.2 (pow_ne_zero _ (𝒴.localEqn_ne_zero hy hp hc i))]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_pow, Real.log_pow]

private theorem monomial_ne_zero {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source)
    (hc : ¬𝒴.Central p) (d : 𝒴.ι → ℕ) : 𝒴.monomial d y p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (𝒴.localEqn_ne_zero hy hp hc i)

private theorem eventually_source (y : 𝒴.Y) : ∀ᶠ p in 𝓝 y, p ∈ (𝒴.chart y).source :=
  (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2

end SncModel

end LocalEqn


/-! ### Model functions under refinement -/

section Pullback

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r} {𝒵 𝒴 : SncModel E M}

open Published

private theorem Refinement.base_map (p : Refinement 𝒵 𝒴) (z : 𝒵.Y) : 𝒴.base (p.map z) = 𝒵.base z := by
  have h : (fun z => 𝒴.base (p.map z)) = 𝒵.base := by
    refine Continuous.ext_on 𝒵.dense_not_central
      (𝒴.base_continuous.comp p.holomorphic.continuous) 𝒵.base_continuous fun z hz => ?_
    obtain ⟨x, l, hxl⟩ : ∃ x l, 𝒵.point x l = z := ⟨_, _, 𝒵.point_eq z hz⟩
    subst hxl
    change 𝒴.base (p.map _) = _
    rw [p.map_point, 𝒴.base_point, 𝒵.base_point]
  exact congrFun h z

private theorem Refinement.central_iff (p : Refinement 𝒵 𝒴) (z : 𝒵.Y) :
    𝒴.Central (p.map z) ↔ 𝒵.Central z := by
  rw [SncModel.Central, SncModel.Central, p.base_map]

open SncModel in
/-- The pullback of a monomial in the local equations is a monomial times a unit. -/
private theorem Refinement.exists_exponents (hP : ModelFunctions E M) (p : Refinement 𝒵 𝒴)
    (d : 𝒴.ι → ℕ) {q : 𝒵.Y} (hq : 𝒵.Central q) :
    ∃ (c : 𝒵.ι → ℕ) (B : ℝ), ∀ᶠ z in 𝓝 q, ¬𝒵.Central z →
      |Real.log ‖𝒴.monomial d (p.map q) (p.map z)‖ - Real.log ‖𝒵.monomial c q z‖| ≤ B := by
  classical
  have hy : 𝒴.Central (p.map q) := (p.central_iff q).2 hq
  have hpt : Tendsto (fun v => p.map (𝒵.pt q v)) (𝓝 0) (𝓝 (p.map q)) :=
    (p.holomorphic.continuous.tendsto q).comp (𝒵.pt_tendsto q)
  have hsrc := hpt.eventually (𝒴.eventually_source (p.map q))
  -- the pulled-back monomials are analytic
  have han : ∀ d : 𝒴.ι → ℕ, AnalyticAt ℂ (fun v => 𝒴.monomial d (p.map q) (p.map (𝒵.pt q v))) 0 := by
    intro d
    refine Finset.univ.analyticAt_fun_prod fun i _ => AnalyticAt.fun_pow ?_ _
    have hdiff : ∀ᶠ v in 𝓝 (0 : E × ℂ),
        DifferentiableAt ℂ (fun v => 𝒴.localEqn (p.map q) i (p.map (𝒵.pt q v))) v := by
      filter_upwards [hsrc, 𝒵.eventually_pt q] with v h1 h2
      have h3 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun v => p.map (𝒵.pt q v)) v :=
        ContMDiffAt.comp v (p.holomorphic (𝒵.pt q v)) h2.2.2
      exact (ContMDiffAt.comp v (𝒴.localEqn_contMDiffAt (p.map q) i h1)
        h3).contDiffAt.differentiableAt (by simp)
    exact DifferentiableOn.analyticAt_of_finiteDimensional
      (s := {v | DifferentiableAt ℂ (fun v => 𝒴.localEqn (p.map q) i (p.map (𝒵.pt q v))) v})
      (fun v hv => hv.differentiableWithinAt) hdiff
  let N : ℕ := ∑ i, d i
  let n : 𝒵.ι → ℕ := fun k => if q ∈ 𝒵.comp k then N * 𝒵.mult k else 0
  have hdN : ∀ i, d i + (N * 𝒴.mult i - d i) = N * 𝒴.mult i := fun i => by
    have h1 : d i ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : N ≤ N * 𝒴.mult i := Nat.le_mul_of_pos_right _ (hP.mult_pos 𝒴 i)
    omega
  have hmul : ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.monomial d (p.map q) (p.map (𝒵.pt q v)) *
      𝒴.monomial (fun i => N * 𝒴.mult i - d i) (p.map q) (p.map (𝒵.pt q v)) =
        1 * ∏ k, 𝒵.eqn q k v ^ n k := by
    filter_upwards [hsrc, 𝒵.eventually_pt q, 𝒵.eventually_localEqn_pt q] with v h1 h2 h3
    have h4 : 𝒴.monomial 𝒴.mult (p.map q) (p.map (𝒵.pt q v)) = 𝒵.monomial 𝒵.mult q (𝒵.pt q v) := by
      rw [← 𝒴.coordZero_base hy h1, ← 𝒵.coordZero_base hq h2.1, p.base_map]
    calc _ = 𝒴.monomial 𝒴.mult (p.map q) (p.map (𝒵.pt q v)) ^ N := by
          simp only [monomial, ← Finset.prod_mul_distrib, ← pow_add, hdN, ← Finset.prod_pow, ← pow_mul]
          exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
      _ = 𝒵.monomial 𝒵.mult q (𝒵.pt q v) ^ N := by rw [h4]
      _ = _ := by
          rw [one_mul, monomial, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hk : q ∈ 𝒵.comp k
          · rw [h3 k hk, ← pow_mul, mul_comm]
            simp [n, hk]
          · simp [n, hk, localEqn]
  obtain ⟨c, w, hc, hw, hw0, hfac⟩ := exists_monomial_factor (l := 𝒵.eqn q) _ n rfl (fun k hk => by
    have hk' : q ∈ 𝒵.comp k := by
      by_contra h
      simp [n, h] at hk
    obtain ⟨v, hv⟩ := 𝒵.exists_dir hq fun _ => 1
    exact ⟨v, hv k hk'⟩) (han d) (han _) analyticAt_const one_ne_zero hmul
  refine ⟨c, |Real.log ‖w 0‖| + 1, ?_⟩
  have hlog : ContinuousAt (fun v => |Real.log ‖w v‖|) 0 :=
    (hw.continuousAt.norm.log (norm_ne_zero_iff.2 hw0)).abs
  have hκ : Tendsto (fun z => 𝒵.chart q z - 𝒵.chart q q) (𝓝 q) (𝓝 0) := by
    have h1 := ((𝒵.chart q).continuousAt (𝒵.chart_mem q).2).sub_const (𝒵.chart q q)
    simpa [ContinuousAt] using h1
  filter_upwards [𝒵.eventually_source q, hκ.eventually hfac,
    hκ.eventually (hlog.eventually (gt_mem_nhds (lt_add_one _))),
    hκ.eventually (hw.continuousAt.eventually_ne hw0), hκ.eventually (𝒵.eventually_localEqn_pt q)]
    with z h1 h2 h3 h4 h5 hz
  rw [𝒵.pt_chart q h1] at h2 h5
  have h6 : ∏ k, 𝒵.eqn q k (𝒵.chart q z - 𝒵.chart q q) ^ c k = 𝒵.monomial c q z := by
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : q ∈ 𝒵.comp k
    · rw [h5 k hk]
    · have h7 : c k = 0 := Nat.le_zero.1 ((hc k).trans_eq (by simp [n, hk]))
      rw [h7, pow_zero, pow_zero]
  rw [h2, h6, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h4)
    (norm_ne_zero_iff.2 (𝒵.monomial_ne_zero hq h1 hz c)), add_sub_cancel_right]
  exact h3.le

/-- The function `g` differs from a potential of the vertical divisor `∑ d_i E_i` by a locally bounded
function. -/
private def SncModel.IsLogPot (𝒴 : SncModel E M) (g : 𝒴.Y → ℝ) (d : 𝒴.ι → ℕ) : Prop :=
  ∀ y, 𝒴.Central y → ∃ B, ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → |g p + Real.log ‖𝒴.monomial d y p‖| ≤ B

/-- The chosen potential of a vertical divisor has the right singularities. -/
private theorem SncModel.isLogPot_divPotential (D : KahlerTorus E M r) [T2Space M] [CompactSpace M]
    (𝒴 : SncModel E M) (d : 𝒴.ι → ℕ) : 𝒴.IsLogPot (𝒴.divPotential fun i => (d i : ℝ)) d := by
  obtain ⟨Θ, g, hg⟩ := 𝒴.exists_isPotential D fun i => (d i : ℝ)
  have hex : ∃ g θ, 𝒴.IsPotential 0 θ g fun i => (d i : ℝ) := by
    refine ⟨g, Θ - SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real D.ω₀, fun y hy => ?_, hg.near_centre⟩
    obtain ⟨G, hG, hΘ⟩ := hg.off_centre y hy
    refine ⟨G, hG, fun a b => ?_⟩
    have e1 := SmoothBundleForm.eval₂_add (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real D.ω₀)
      (ddc G) y a b
    rw [map_zero, zero_add]
    exact (SmoothBundleForm.eval₂_sub Θ _ y a b).trans ((congrArg (· - _) ((hΘ a b).trans e1)).trans
      (add_sub_cancel_left _ _))
  obtain ⟨θ, hθ⟩ := Classical.epsilon_spec hex
  intro y hy
  obtain ⟨G, hG⟩ := hθ.near_centre y hy
  refine ⟨|G y| + 1, ?_⟩
  have h1 : ContinuousAt (fun p => |G p|) y := G.contMDiff.continuous.continuousAt.abs
  filter_upwards [hG, 𝒴.eventually_source y, h1.eventually (gt_mem_nhds (lt_add_one _))]
    with p h2 h3 h4 hp
  rw [𝒴.log_monomial hy h3 hp]
  change |𝒴.divPotential _ p + _| ≤ _
  rw [divPotential, h2 hp, sub_add_cancel]
  exact h4.le

/-- The logarithm of the coordinate of the base tends to `-∞` at the central fibre. -/
private theorem SncModel.tendsto_log_base (𝒴 : SncModel E M) {y : 𝒴.Y} (hy : 𝒴.Central y) :
    Tendsto (fun p => Real.log ‖coordZero (𝒴.base p)‖) (𝓝[{p | ¬𝒴.Central p}] y) atBot := by
  have hne : 𝒴.base y ≠ OnePoint.infty := by
    rw [show 𝒴.base y = _ from hy]
    exact OnePoint.coe_ne_infty 0
  have h1 : ∀ᶠ p in 𝓝 y, 𝒴.base p ≠ OnePoint.infty :=
    𝒴.base_continuous.continuousAt.eventually_ne hne
  have h2 : ContinuousAt (fun p => coordZero (𝒴.base p)) y :=
    (𝒴.base_holomorphic.contMDiffAt h1).continuousAt
  have h3 : coordZero (𝒴.base y) = 0 := by rw [show 𝒴.base y = _ from hy]; rfl
  have h4 : Tendsto (fun p => coordZero (𝒴.base p)) (𝓝[{p | ¬𝒴.Central p}] y) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h3 ▸ h2.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p h5 h6 h7
    apply h6
    change 𝒴.base p = _
    revert h5 h7
    generalize 𝒴.base p = b
    induction b using OnePoint.rec with
    | infty => exact fun h => absurd rfl h
    | coe z => exact fun _ h => congrArg _ h
  exact Real.tendsto_log_nhdsNE_zero.comp ((tendsto_norm_nhdsNE_zero).mono_right
    (nhdsWithin_mono _ fun x hx => ne_of_gt hx) |>.comp h4)

private theorem SncModel.neBot_not_central (𝒴 : SncModel E M) (y : 𝒴.Y) :
    (𝓝[{p | ¬𝒴.Central p}] y).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (𝒴.dense_not_central y)

/-- At the points of a component that lie on no other component, the growth of a function with
logarithmic singularities is given by the coefficient. -/
private theorem SncModel.eventually_regular (𝒵 : SncModel E M) {H : 𝒵.Y → ℝ} {c : 𝒵.ι → ℕ} {B : ℝ}
    {q : 𝒵.Y} (hq : 𝒵.Central q)
    (h : ∀ᶠ z in 𝓝 q, ¬𝒵.Central z → |H z + Real.log ‖𝒵.monomial c q z‖| ≤ B) :
    ∀ᶠ r in 𝓝 q, ∀ j, r ∈ 𝒵.regularPart j → ∃ B', ∀ᶠ z in 𝓝 r, ¬𝒵.Central z →
      |𝒵.mult j * H z + c j * Real.log ‖coordZero (𝒵.base z)‖| ≤ B' := by
  classical
  filter_upwards [h.eventually_nhds, (𝒵.eventually_source q).eventually_nhds,
    𝒵.eventually_source q] with r h1 h2 h3 j hj
  let a : 𝒵.ι → ℝ := fun k => (c j : ℝ) * 𝒵.mult k - 𝒵.mult j * c k
  let S : 𝒵.Y → ℝ := fun z => ∑ k, a k * Real.log ‖𝒵.localEqn q k z‖
  have hS : ∃ B₁, ∀ᶠ z in 𝓝 r, |S z| ≤ B₁ := by
    have h4 : ∀ k, ∃ B₁, ∀ᶠ z in 𝓝 r, |a k * Real.log ‖𝒵.localEqn q k z‖| ≤ B₁ := by
      intro k
      by_cases hk : k = j
      · refine ⟨0, Eventually.of_forall fun z => ?_⟩
        have h5 : a k = 0 := by
          simp only [a, hk]
          ring
        rw [h5, zero_mul, abs_zero]
      · have h5 : 𝒵.localEqn q k r ≠ 0 := fun h0 => hj.2 k hk ((𝒵.localEqn_eq_zero_iff hq k h3).1 h0)
        have h6 : ContinuousAt (fun z => |a k * Real.log ‖𝒵.localEqn q k z‖|) r :=
          (((𝒵.localEqn_contMDiffAt q k h3).continuousAt.norm.log
            (norm_ne_zero_iff.2 h5)).const_mul (a k)).abs
        exact ⟨_, (h6.eventually (gt_mem_nhds (lt_add_one _))).mono fun z hz => hz.le⟩
    choose B₁ hB₁ using h4
    refine ⟨∑ k, B₁ k, ?_⟩
    filter_upwards [eventually_all.2 hB₁] with z hz
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hz k)
  obtain ⟨B₁, hB₁⟩ := hS
  refine ⟨𝒵.mult j * B + B₁, ?_⟩
  filter_upwards [h1, h2, hB₁] with z h4 h5 h6 hz
  have h7 : 𝒵.mult j * H z + c j * Real.log ‖coordZero (𝒵.base z)‖ =
      𝒵.mult j * (H z + Real.log ‖𝒵.monomial c q z‖) + S z := by
    rw [𝒵.coordZero_base hq h5, 𝒵.log_monomial hq h5 hz, 𝒵.log_monomial hq h5 hz, 𝒵.logDiv_eq,
      𝒵.logDiv_eq]
    simp only [S, a, sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
    ring
  rw [h7]
  refine (abs_add_le _ _).trans (add_le_add ?_ h6)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (h4 hz) (Nat.cast_nonneg _)

/-- The coefficient in the last lemma is unique. -/
private theorem SncModel.coeff_unique (𝒵 : SncModel E M) {H : 𝒵.Y → ℝ} {b c c' : ℕ} {B B' : ℝ}
    {r : 𝒵.Y} (hr : 𝒵.Central r)
    (h : ∀ᶠ z in 𝓝 r, ¬𝒵.Central z → |b * H z + c * Real.log ‖coordZero (𝒵.base z)‖| ≤ B)
    (h' : ∀ᶠ z in 𝓝 r, ¬𝒵.Central z → |b * H z + c' * Real.log ‖coordZero (𝒵.base z)‖| ≤ B') :
    c = c' := by
  haveI := 𝒵.neBot_not_central r
  by_contra hne
  have h1 : 0 < |(c : ℝ) - c'| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne))
  have h2 := (𝒵.tendsto_log_base hr).eventually_lt_atBot (-((B + B') / |(c : ℝ) - c'|))
  obtain ⟨z, h3, h4, h5, h6⟩ := (h2.and ((h.filter_mono nhdsWithin_le_nhds).and
    ((h'.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have h7 := (abs_sub _ _).trans (add_le_add (h4 h6) (h5 h6))
  rw [show ∀ x y w t : ℝ, x * y + w * t - (x * y + c' * t) = (w - c') * t from fun _ _ _ _ => by ring,
    abs_mul] at h7
  have h8 : (B + B') / |(c : ℝ) - c'| < |Real.log ‖coordZero (𝒵.base z)‖| :=
    lt_abs.2 (.inr (by linarith))
  rw [div_lt_iff₀ h1] at h8
  linarith

/-- The regular points of a component are dense in it. -/
private theorem SncModel.frequently_regular (𝒵 : SncModel E M) {q : 𝒵.Y} {j : 𝒵.ι}
    (hj : q ∈ 𝒵.comp j) : ∃ᶠ r in 𝓝 q, r ∈ 𝒵.regularPart j := by
  classical
  have hq : 𝒵.Central q := 𝒵.comp_subset j q hj
  obtain ⟨v, hv⟩ := 𝒵.exists_dir hq fun k => if k = j then 0 else 1
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) :=
    (line_tendsto v).mono_left nhdsWithin_le_nhds
  refine ((𝒵.pt_tendsto q).comp ht).frequently (Eventually.frequently ?_)
  filter_upwards [ht.eventually (𝒵.eventually_pt q), ht.eventually (𝒵.eventually_localEqn_pt q),
    self_mem_nhdsWithin] with t h1 h2 ht0
  refine ⟨(𝒵.localEqn_eq_zero_iff hq j h1.1).1 ?_, fun k hk hmem => ?_⟩
  · rw [h2 j hj, map_smul, hv j hj]
    simp
  · have h3 := (𝒵.localEqn_eq_zero_iff hq k h1.1).2 hmem
    have h4 := ((𝒵.mem_comp_iff q hq k _ h1.1).1 hmem).1
    rw [h2 k h4, map_smul, hv k h4] at h3
    simp only [hk, if_false, smul_eq_mul, mul_one] at h3
    exact ht0 h3

/-- Local exponents are the coefficients of one vertical divisor, because the components are
connected. -/
private theorem SncModel.exists_isLogPot (𝒵 : SncModel E M) {H : 𝒵.Y → ℝ}
    (h : ∀ q, 𝒵.Central q → ∃ (c : 𝒵.ι → ℕ) (B : ℝ), ∀ᶠ z in 𝓝 q, ¬𝒵.Central z →
      |H z + Real.log ‖𝒵.monomial c q z‖| ≤ B) : ∃ c, 𝒵.IsLogPot H c := by
  classical
  have h' : ∀ q, ∃ (c : 𝒵.ι → ℕ) (B : ℝ), 𝒵.Central q → ∀ᶠ z in 𝓝 q, ¬𝒵.Central z →
      |H z + Real.log ‖𝒵.monomial c q z‖| ≤ B := fun q => by
    by_cases hq : 𝒵.Central q
    · obtain ⟨c, B, hc⟩ := h q hq
      exact ⟨c, B, fun _ => hc⟩
    · exact ⟨0, 0, fun hq' => absurd hq' hq⟩
  choose c₀ B hB using h'
  have hconst : ∀ j, ∀ q ∈ 𝒵.comp j, ∀ q' ∈ 𝒵.comp j, c₀ q j = c₀ q' j := by
    intro j q hq q' hq'
    refine (𝒵.comp_connected j).isPreconnected.constant (f := fun q => c₀ q j) (fun s hs => ?_) hq hq'
    have hsc := 𝒵.comp_subset j s hs
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    filter_upwards [(𝒵.eventually_regular hsc (hB s hsc)).eventually_nhds.filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htj
    have htc := 𝒵.comp_subset j t htj
    obtain ⟨u, hu, hu1, hu2⟩ := ((𝒵.frequently_regular htj).and_eventually
      (ht.and (𝒵.eventually_regular htc (hB t htc)))).exists
    obtain ⟨B₁, h1⟩ := hu1 j hu
    obtain ⟨B₂, h2⟩ := hu2 j hu
    exact 𝒵.coeff_unique (𝒵.comp_subset j u hu.1) h2 h1
  choose o ho using fun j => (𝒵.comp_connected j).nonempty
  refine ⟨fun j => c₀ (o j) j, fun q hq => ⟨B q, ?_⟩⟩
  have h1 : 𝒵.monomial (fun j => c₀ (o j) j) q = 𝒵.monomial (c₀ q) q := by
    funext z
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : q ∈ 𝒵.comp k
    · exact congrArg (𝒵.localEqn q k z ^ ·) (hconst k (o k) (ho k) q hk)
    · simp [localEqn, hk]
  rw [h1]
  exact hB q hq

/-- The limits superior of two real functions agree when the difference tends to zero. -/
private theorem limsup_eq_of_sub {α : Type*} {f : Filter α} {u v : α → ℝ}
    (h : Tendsto (fun x => u x - v x) f (𝓝 0)) :
    limsup (fun x => (u x : EReal)) f = limsup (fun x => (v x : EReal)) f := by
  rcases f.eq_or_neBot with rfl | hf
  · simp [limsup_bot]
  have key : ∀ {u v : α → ℝ}, Tendsto (fun x => u x - v x) f (𝓝 0) →
      limsup (fun x => (u x : EReal)) f ≤ limsup (fun x => (v x : EReal)) f := by
    intro u v h
    have h1 : limsup (fun x => ((u x - v x : ℝ) : EReal)) f = 0 :=
      ((continuous_coe_real_ereal.tendsto 0).comp h).limsup_eq
    have h2 : (fun x => (u x : EReal)) = (fun x => (v x : EReal)) + fun x => ((u x - v x : ℝ) : EReal) := by
      funext x
      rw [Pi.add_apply, ← EReal.coe_add, add_sub_cancel]
    rw [h2]
    refine (EReal.limsup_add_le (.inr ?_) (.inr ?_)).trans ?_
    · rw [h1]; exact EReal.zero_ne_top
    · rw [h1]; exact EReal.zero_ne_bot
    · rw [h1, add_zero]
  exact le_antisymm (key h) (key (by simpa using h.neg))

/-- The value of a divisorial point at a function depends only on the singularities along the central
fibre of one model. -/
private theorem value_eq_of_isLogPot (p : Refinement 𝒵 𝒴) {g : 𝒴.Y → ℝ} {g' : 𝒵.Y → ℝ} {c : 𝒵.ι → ℕ}
    (h : 𝒵.IsLogPot (g ∘ p.map) c) (h' : 𝒵.IsLogPot g' c) (v : DivPoint E M) :
    (v.value fun x l => (g (𝒴.point x l) : EReal)) = v.value fun x l => (g' (𝒵.point x l) : EReal) := by
  have hT0 : ∀ b : OnePoint ℂ, Real.log ‖coordInfty b‖ = -Real.log ‖coordZero b‖ := by
    intro b
    induction b using OnePoint.rec with
    | infty => simp [coordInfty, coordZero]
    | coe z => simp [coordInfty, coordZero, Real.log_inv]
  -- the difference is small against the logarithm of the coordinate, uniformly near the central fibre
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝 ((0 : ℂ) : OnePoint ℂ), ∀ z, 𝒵.base z = b → ¬𝒵.Central z →
      |g (p.map z) - g' z| ≤ ε * Real.log ‖coordInfty b‖ ∧ 0 < Real.log ‖coordInfty b‖ := by
    intro ε hε
    have hcl : IsClosedMap 𝒵.base := 𝒵.base_continuous.isClosedMap
    refine (hcl.eventually_nhds_fiber (p := fun z => ¬𝒵.Central z →
      |g (p.map z) - g' z| ≤ ε * Real.log ‖coordInfty (𝒵.base z)‖ ∧
        0 < Real.log ‖coordInfty (𝒵.base z)‖) _ fun q hq => ?_).mono ?_
    · have hq' : 𝒵.Central q := hq
      obtain ⟨B, hB⟩ := h q hq'
      obtain ⟨B', hB'⟩ := h' q hq'
      have h1 := eventually_nhdsWithin_iff.1
        ((𝒵.tendsto_log_base hq').eventually_lt_atBot (min 0 (-((B + B') / ε))))
      filter_upwards [hB, hB', h1] with z h2 h3 h4 hz
      have h5 := h4 hz
      rw [hT0]
      refine ⟨?_, by linarith [min_le_left 0 (-((B + B') / ε))]⟩
      have h6 : (B + B') / ε < -Real.log ‖coordZero (𝒵.base z)‖ := by
        linarith [min_le_right 0 (-((B + B') / ε))]
      rw [div_lt_iff₀ hε] at h6
      have h7 := (abs_sub _ _).trans (add_le_add (h2 hz) (h3 hz))
      rw [add_sub_add_right_eq_sub] at h7
      exact h7.trans (by linarith)
    · rintro b hb z rfl
      exact hb z rfl
  unfold DivPoint.value
  refine iInf_congr fun O => iInf_congr fun _ => iInf_congr fun _ => iSup_congr fun q =>
    iSup_congr fun hq => ?_
  have hqc : v.Z.Central q := v.Z.comp_subset v.i q hq.2.1
  simp only [← EReal.coe_div]
  refine limsup_eq_of_sub ?_
  have hbase : Tendsto v.Z.base (𝓝[{y | ¬v.Z.Central y}] q) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    have h1 := v.Z.base_continuous.tendsto q
    rw [show v.Z.base q = _ from hqc] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbase.eventually (hsmall (ε / 2) (half_pos hε)), self_mem_nhdsWithin] with y h1 h2
  have h3 : 𝒵.base (𝒵.point (v.Z.toM y) (coordInfty (v.Z.base y))) = v.Z.base y := by
    rw [𝒵.base_point]
    have h4 : v.Z.base y ≠ ((0 : ℂ) : OnePoint ℂ) := h2
    revert h4
    generalize v.Z.base y = b
    induction b using OnePoint.rec with
    | infty => intro _; simp [coordInfty]
    | coe z =>
      intro h4
      have h5 : z ≠ 0 := fun h => h4 (by rw [h])
      simp [coordInfty, h5]
  obtain ⟨h5, h6⟩ := h1 _ h3 (by rw [SncModel.Central, h3]; exact h2)
  rw [p.map_point] at h5
  rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos h6, div_lt_iff₀ h6]
  nlinarith

/-- **Model functions under refinement.** The model function of an integral vertical divisor on `𝒴` is the
model function of an integral vertical divisor on a refinement. -/
private theorem Refinement.exists_modelFun_nat (D : KahlerTorus E M r) [T2Space M] [CompactSpace M]
    (hP : ModelFunctions E M) (p : Refinement 𝒵 𝒴) (d : 𝒴.ι → ℕ) :
    ∃ c : 𝒵.ι → ℕ, 𝒵.modelFun (fun j => (c j : ℝ)) = 𝒴.modelFun fun i => (d i : ℝ) := by
  have hd := 𝒴.isLogPot_divPotential D d
  obtain ⟨c, hc⟩ := 𝒵.exists_isLogPot (H := 𝒴.divPotential (fun i => (d i : ℝ)) ∘ p.map) fun q hq => by
    obtain ⟨c, B, hcB⟩ := p.exists_exponents hP d hq
    obtain ⟨B', hB'⟩ := hd _ ((p.central_iff q).2 hq)
    refine ⟨c, B' + B, ?_⟩
    filter_upwards [hcB, (p.holomorphic.continuous.tendsto q).eventually hB'] with z h1 h2 hz
    have h3 := abs_sub _ _ |>.trans (add_le_add (h2 (fun h => hz ((p.central_iff z).1 h))) (h1 hz))
    rw [Function.comp_apply]
    refine le_of_eq_of_le (congrArg _ ?_) h3
    ring
  refine ⟨c, funext fun v => ?_⟩
  exact congrArg EReal.toReal (value_eq_of_isLogPot p hc (𝒵.isLogPot_divPotential D c) v).symm

/-- The model functions of one model as a linear map. -/
private def modelLin (hP : ModelFunctions E M) (𝒴 : SncModel E M) :
    (𝒴.ι → ℝ) →ₗ[ℝ] (DivPoint E M → ℝ) where
  toFun := 𝒴.modelFun
  map_add' := hP.add 𝒴
  map_smul' := hP.smul 𝒴

/-- The pullback of a vertical divisor has the same model function. -/
private theorem Refinement.modelFun_pullDiv (D : KahlerTorus E M r) [T2Space M] [CompactSpace M]
    (hP : ModelFunctions E M) (p : Refinement 𝒵 𝒴) (d : 𝒴.ι → ℝ) :
    𝒵.modelFun (pullDiv 𝒵 𝒴 d) = 𝒴.modelFun d := by
  classical
  choose c hc using fun i => p.exists_modelFun_nat D hP (Pi.single i 1)
  have h1 : 𝒵.modelFun (∑ i, d i • fun j => (c i j : ℝ)) = 𝒴.modelFun d := by
    have h2 : d = ∑ i, d i • fun k => ((Pi.single i 1 : 𝒴.ι → ℕ) k : ℝ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h2]
    change modelLin hP 𝒵 _ = modelLin hP 𝒴 _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    exact congrArg _ (hc i)
  have h3 : pullDiv 𝒵 𝒴 d = ∑ i, d i • fun j => (c i j : ℝ) := by
    funext j
    have h4 : (𝒵.mult j : ℝ) ≠ 0 := by exact_mod_cast (hP.mult_pos 𝒵 j).ne'
    rw [pullDiv, ← h1, hP.vertex, mul_div_cancel₀ _ h4]
  rw [h3, h1]

/-- The reduced central fibre pulls back to a divisor with coefficients at least `1`. -/
private theorem Refinement.inv_mult_le (D : KahlerTorus E M r) [T2Space M] [CompactSpace M]
    (hP : ModelFunctions E M) (p : Refinement 𝒵 𝒴) (j : 𝒵.ι) :
    (𝒵.mult j : ℝ)⁻¹ ≤ 𝒴.modelFun (fun _ => 1) (𝒵.vertex j) := by
  obtain ⟨c, hc⟩ := p.exists_modelFun_nat D hP fun _ => 1
  have hb : (0 : ℝ) < 𝒵.mult j := by exact_mod_cast hP.mult_pos 𝒵 j
  have h1 : 𝒴.modelFun (fun _ => 1) (𝒵.vertex j) = c j / 𝒵.mult j := by
    rw [← hP.vertex 𝒵 (fun j => (c j : ℝ)) j, hc]
    simp
  let K : ℝ := 1 + ∑ i, (𝒴.mult i : ℝ)
  have hK : 0 < K := by positivity
  have h2 : 0 < 𝒴.modelFun (fun _ => 1) (𝒵.vertex j) := by
    have h3 := hP.mono 𝒴 (K⁻¹ • fun i => (𝒴.mult i : ℝ)) (fun _ => 1) (fun i => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hK, mul_one]
      have h4 : (𝒴.mult i : ℝ) ≤ ∑ i, (𝒴.mult i : ℝ) :=
        Finset.single_le_sum (f := fun i => (𝒴.mult i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ i)
      linarith) (𝒵.vertex j)
    rw [hP.smul, Pi.smul_apply, hP.one, smul_eq_mul, mul_one] at h3
    exact (inv_pos.2 hK).trans_le h3
  rw [h1] at h2 ⊢
  have h5 : 1 ≤ c j := by
    by_contra h
    have h6 : c j = 0 := by omega
    simp [h6] at h2
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h5) hb.le

end Pullback

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- A multiple of a form with a potential. -/
private theorem isPotential_smul {𝒴 : SncModel E M} {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ}
    {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential D.ω₀ Θ g d) (a : ℝ) :
    𝒴.IsPotential (a • D.ω₀) (a • Θ) (fun y => a * g y) fun i => a * d i where
  off_centre y hy := by
    obtain ⟨G, hG, hΘ⟩ := h.off_centre y hy
    refine ⟨a • G, hG.mono fun p hp => congrArg (a * ·) hp, fun u v => ?_⟩
    have h1 : SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real (a • D.ω₀) + ddc (a • G) =
        a • (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real D.ω₀ + ddc G) := by
      rw [map_smul, smul_add, ddc, ddc, map_smul, smul_comm a]
    rw [h1]
    exact (SmoothForm.eval₂_smul a Θ y u v).trans ((congrArg (a • ·) (hΘ u v)).trans
      (SmoothForm.eval₂_smul a _ y u v).symm)
  near_centre y hy := by
    obtain ⟨G, hG⟩ := h.near_centre y hy
    refine ⟨a • G, hG.mono fun p hp hc => ?_⟩
    change a * g p = a * G p - _
    rw [hp hc, 𝒴.logDiv_eq, 𝒴.logDiv_eq, mul_sub, Finset.mul_sum]
    simp only [mul_assoc]

omit [T2Space M] [CompactSpace M] in
/-- Model functions are bounded. -/
private theorem abs_modelFun_le (hP : ModelFunctions E M) (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) :
    ∃ K, ∀ v, |𝒴.modelFun d v| ≤ K := by
  refine ⟨∑ i, |d i|, fun v => ?_⟩
  have h1 : ∀ c : ℝ, 𝒴.modelFun (c • fun i => (𝒴.mult i : ℝ)) v = c := fun c => by
    rw [hP.smul, Pi.smul_apply, hP.one, smul_eq_mul, mul_one]
  have h2 : ∀ i, |d i| ≤ (∑ i, |d i|) * 𝒴.mult i := fun i => by
    have h3 : |d i| ≤ ∑ i, |d i| :=
      Finset.single_le_sum (f := fun i => |d i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h4 : (1 : ℝ) ≤ 𝒴.mult i := by exact_mod_cast hP.mult_pos 𝒴 i
    exact h3.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h3) h4)
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← h1 (-∑ i, |d i|)]
    refine hP.mono 𝒴 _ _ (fun i => ?_) v
    rw [Pi.smul_apply, smul_eq_mul, neg_mul]
    exact neg_le_of_abs_le (h2 i)
  · conv_rhs => rw [← h1 (∑ i, |d i|)]
    exact hP.mono 𝒴 _ _ (fun i => (le_abs_self _).trans (h2 i)) v

/-- A Kähler potential has finite energy: it lies above a shift of any potential of finite energy. -/
private theorem exists_naFin (hP : ModelFunctions E M) (hF : FiniteEnergy D) (ψ : D.NAFin)
    (f : D.NAKahler) : ∃ h : D.NAFin, h.toFun = f.toFun := by
  obtain ⟨g, hg⟩ := ψ.exists_approximates
  obtain ⟨K, hK⟩ := abs_modelFun_le hP f.Z f.d
  obtain ⟨K', hK'⟩ := abs_modelFun_le hP (g 0).Z (g 0).d
  obtain ⟨χ, hχ, -⟩ := hF.add_const ψ (-K - f.c - (K' - (g 0).c))
  have hle : ∀ v, χ.toFun v ≤ f.toFun v := fun v => by
    have h1 : ψ.toFun v ≤ (g 0).toFun v := (hg.1 v).le_of_tendsto (hg.2 v) 0
    have h2 := (abs_le.1 (hK' v)).2
    have h3 := (abs_le.1 (hK v)).1
    rw [hχ]
    simp only [NAKahler.toFun] at h1 ⊢
    linarith
  refine ⟨⟨f.toFun, ⟨fun _ => f, fun v => antitone_const, fun v => tendsto_const_nhds⟩,
    χ.bddBelow.mono ?_⟩, rfl⟩
  rintro _ ⟨f', hf', rfl⟩
  exact ⟨f', fun v => (hle v).trans (hf' v), rfl⟩

/-- A shift by a constant keeps the envelope property, with the divisor `d + c 𝒴_0`. -/
private theorem isNAEnvelope_shift (hP : ModelFunctions E M) (hF : FiniteEnergy D) {𝒴 : SncModel E M}
    {d : 𝒴.ι → ℝ} {ψ ψ' : D.NAFin} (hψ : D.IsNAEnvelope ψ (𝒴.modelFun d)) {c : ℝ}
    (h : ∀ v, ψ'.toFun v = ψ.toFun v + c) :
    D.IsNAEnvelope ψ' (𝒴.modelFun (d + c • fun i => (𝒴.mult i : ℝ))) := by
  have h1 : ∀ v, 𝒴.modelFun (d + c • fun i => (𝒴.mult i : ℝ)) v = 𝒴.modelFun d v + c := fun v => by
    rw [hP.add, hP.smul, Pi.add_apply, Pi.smul_apply, hP.one, smul_eq_mul, mul_one]
  refine ⟨fun v => ?_, fun g hg v => ?_⟩
  · rw [h1, h]
    exact add_le_add_left (hψ.1 v) c
  · obtain ⟨g', hg', -⟩ := hF.add_const g (-c)
    have h2 := hψ.2 g' (fun w => by rw [hg']; linarith [hg w, h1 w]) v
    rw [hg'] at h2
    rw [h]
    linarith

/-- A test configuration in a Kähler class, as a Kähler potential. -/
private theorem exists_test_potential (𝒴 : Model D) {d : 𝒴.ι → ℝ} (h : 𝒴.IsKahlerClass D.ω₀ d) :
    ∃ (𝒳 : Test D) (Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (pot : 𝒴.Y → ℝ)
      (hΩ : Ω.IsKahlerForm (E × ℂ)) (hpot : 𝒴.IsPotential D.ω₀ Ω pot d),
      (⟨𝒴.toSncModel, Ω, hΩ, pot, d, hpot, 0⟩ : D.NAKahler) =
        ⟨𝒳.toSncModel, 𝒳.Ω, 𝒳.kahler, 𝒳.pot, 𝒳.div, 𝒳.isPotential, 0⟩ := by
  obtain ⟨𝒳, h1, h2⟩ := 𝒴.exists_test h
  subst h1
  subst h2
  exact ⟨𝒳, 𝒳.Ω, 𝒳.pot, 𝒳.kahler, 𝒳.isPotential, rfl⟩

omit [T2Space M] [CompactSpace M] in
private theorem integralMA_sub (f : D.NAKahler) (h h' : DivPoint E M → ℝ) :
    f.integralMA (fun v => h v - h' v) = f.integralMA h - f.integralMA h' := by
  simp only [NAKahler.integralMA, mul_sub, Finset.sum_sub_distrib]

omit [T2Space M] [CompactSpace M] in
/-- The entropy of a measure on the vertices of a model is the integral of the model function of the
logarithmic canonical divisor. -/
private theorem entropy_eq (hP : ModelFunctions E M) (𝒴 : SncModel E M) {ν : NAMeasure E M}
    {w : 𝒴.ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hν : ∀ h, ν.toFun h = ∑ i, w i * h.1 (𝒴.vertex i)) :
    ν.entropy =
      (ν.toFun ⟨𝒴.modelFun 𝒴.logCanonical, Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal) := by
  refine le_antisymm (iSup_le fun 𝒲 => EReal.coe_le_coe ?_)
    (le_iSup (fun 𝒴 : SncModel E M => (ν.toFun ⟨𝒴.modelFun 𝒴.logCanonical,
      Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal)) 𝒴)
  rw [hν, hν]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  refine (hP.logCanonical_le 𝒲 _).trans_eq ?_
  have h1 : (𝒴.mult i : ℝ) ≠ 0 := by exact_mod_cast (hP.mult_pos 𝒴 i).ne'
  exact ((hP.vertex 𝒴 𝒴.logCanonical i).trans (mul_div_cancel_left₀ _ h1)).symm

omit [T2Space M] [CompactSpace M] in
/-- The logarithmic canonical divisor is the relative canonical divisor plus the reduced central fibre
minus the central fibre. -/
private theorem modelFun_logCanonical (hP : ModelFunctions E M) (𝒴 : SncModel E M)
    (v : DivPoint E M) :
    𝒴.modelFun 𝒴.logCanonical v = 𝒴.modelFun 𝒴.relCanonical v + 𝒴.modelFun (fun _ => 1) v - 1 := by
  have h1 : 𝒴.logCanonical = 𝒴.relCanonical + (fun _ => 1) + (-1 : ℝ) • fun i => (𝒴.mult i : ℝ) := by
    funext i
    simp only [SncModel.logCanonical, SncModel.relCanonical, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, hP.add, hP.add, hP.smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, hP.one, smul_eq_mul]
  ring

/-- Nonnegative rational numbers have a common denominator. -/
private theorem exists_denominator {κ : Type*} [Fintype κ] (e : κ → ℚ) (he : ∀ i, 0 ≤ e i) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i, ∃ m : ℕ, (N : ℚ) * e i = m := by
  refine ⟨∏ i, (e i).den, Finset.prod_pos fun i _ => (e i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (e i).den) (Finset.mem_univ i)
  refine ⟨k * (e i).num.toNat, ?_⟩
  have h1 : (((e i).num.toNat : ℤ) : ℚ) = (e i).num := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 (he i))]
  have h2 : ((e i).den : ℚ) * e i = (e i).num := by
    rw [mul_comm]
    exact Rat.mul_den_eq_num (e i)
  rw [hk]
  push_cast at h1 ⊢
  rw [h1, ← h2]
  ring

/-- **Lemma 4.7** in the form of `EquivariantFujita`. -/
theorem KahlerTorus.equivariantFujita (hP : ModelFunctions E M) (hF : FiniteEnergy D)
    (hB : PrincipalizationOn D) (hL : D.DivisorialLocus) (hO : EnvelopeMass D)
    (hS : SpecialFujita D) :
    D.EquivariantFujita := by
  intro 𝒴 d ψ m h𝒴 hψ hm
  -- a shift makes the divisor larger than the central fibre
  let c : ℝ := 1 + ∑ i, |d i|
  let d₁ : 𝒴.ι → ℝ := d + c • fun i => (𝒴.mult i : ℝ)
  have hd₁ : ∀ i, (𝒴.mult i : ℝ) ≤ d₁ i := fun i => by
    have h1 : |d i| ≤ ∑ i, |d i| :=
      Finset.single_le_sum (f := fun i => |d i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : (1 : ℝ) ≤ 𝒴.mult i := by exact_mod_cast hP.mult_pos 𝒴.toSncModel i
    have h3 := le_mul_of_one_le_right ((abs_nonneg _).trans h1) h2
    have h4 := neg_abs_le (d i)
    change _ ≤ d i + (1 + ∑ i, |d i|) * 𝒴.mult i
    linarith
  obtain ⟨ψ₁, hψ₁, hψ₁E, -, hψ₁m⟩ := hF.add_const ψ c
  have henv₁ : D.IsNAEnvelope ψ₁ (𝒴.modelFun d₁) := isNAEnvelope_shift hP hF hψ hψ₁
  obtain ⟨ν, t, hν, ht, hmeq⟩ := hψ₁m m hm
  -- the model on which the non-Kähler locus is a divisor
  obtain ⟨a, Θ', g', d', l, I, ha, hΘ', hI, hoff, hdiv⟩ := hL 𝒴.toSncModel d₁ h𝒴 hd₁
  obtain ⟨𝒴', p, G, hp, hG⟩ := hB 𝒴 I hoff (𝒴.preserved_minimalIdeal hΘ' hI)
  obtain ⟨e, he0, hK, hloc⟩ := hdiv 𝒴'.toSncModel p G hp hG
  have hfun := p.modelFun_pullDiv D hP d₁
  have hd₂ : ∀ j, (𝒴'.mult j : ℝ) ≤ pullDiv 𝒴'.toSncModel 𝒴.toSncModel d₁ j := fun j => by
    refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
    rw [← hP.one 𝒴.toSncModel (𝒴'.vertex j)]
    exact hP.mono 𝒴.toSncModel _ _ hd₁ _
  generalize pullDiv 𝒴'.toSncModel 𝒴.toSncModel d₁ = d₂ at hK hloc hfun hd₂
  have henv₂ : D.IsNAEnvelope ψ₁ (𝒴'.modelFun d₂) := hfun ▸ henv₁
  obtain ⟨Θ₂, g₂, hΘ₂⟩ := 𝒴'.exists_isPotential D d₂
  obtain ⟨N, hN, hNe⟩ := exists_denominator e he0
  -- the multiplier ideals and the models on which they are principal
  obtain ⟨J, hJ, hlim⟩ := hS 𝒴'.toSncModel d₂ e N Θ₂ g₂ ψ₁ ν t hΘ₂ hd₂ he0 hN hNe hK
    (hloc Θ₂ g₂ hΘ₂) henv₂ hν ht
  choose 𝒵 q Q hq hQ using fun k => hB 𝒴' (J k) (hJ k).2
    (𝒴'.preserved_minimalIdeal (isPotential_smul hΘ₂ N) (hJ k).1)
  obtain ⟨k₀, cc, hcc, hlim⟩ := hlim (fun k => (𝒵 k).toSncModel) q Q fun k => ⟨hq k, hQ k⟩
  choose 𝒳 Ω pot hΩ hpot heq using fun k => exists_test_potential (𝒵 (k₀ + k)) (hcc k).1
  obtain ⟨hE, hT, hint, hrel⟩ := hlim Ω pot hΩ hpot
  let f : ℕ → D.NAKahler := fun k =>
    ⟨(𝒵 (k₀ + k)).toSncModel, Ω k, hΩ k, pot k, cc k, hpot k, 0⟩
  let f' : ℕ → D.NAKahler := fun k =>
    ⟨(𝒳 k).toSncModel, (𝒳 k).Ω, (𝒳 k).kahler, (𝒳 k).pot, (𝒳 k).div, (𝒳 k).isPotential, 0⟩
  have hff' : f = f' := funext heq
  refine ⟨𝒳, c, fun j v => ?_, ?_, fun θ hθ => ?_⟩
  · -- a Kähler potential below the model function lies below the envelope
    obtain ⟨h, hh⟩ := exists_naFin hP hF ψ (f j)
    have h1 : ∀ v, h.toFun v ≤ 𝒴'.modelFun d₂ v := fun v => by
      rw [hh]
      exact (sub_zero _).trans_le ((hcc j).2 v)
    have h2 := henv₂.2 h h1 v
    rw [hh, hψ₁, hff'] at h2
    exact (sub_zero _).symm.trans_le h2
  · rw [← hψ₁E]
    refine Tendsto.congr (fun j => ?_) hE
    change (f j).energy = _
    rw [hff']
    exact sub_zero _
  · -- the entropy
    obtain ⟨w, hw0, hw⟩ := hO 𝒴'.toSncModel d₂ ψ₁ ν hd₂ henv₂ hν
    have hent := entropy_eq hP 𝒴'.toSncModel hw0 hw
    have hLlim := hint ⟨𝒴'.modelFun 𝒴'.logCanonical, Submodule.subset_span ⟨𝒴'.toSncModel, _, rfl⟩⟩
      ⟨_, rfl⟩
    generalize ν.toFun _ = H at hent hLlim
    have hdiff : Tendsto (fun k => (f k).integralMA fun v =>
        v.logDisc - 𝒴'.modelFun 𝒴'.logCanonical v) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => ?_) (fun k => ?_) hrel
      · exact (f k).integralMA_nonneg fun i => sub_nonneg.2 (hP.logCanonical_le _ _)
      · rw [← sub_nonneg]
        change 0 ≤ (f k).integralMA _ - (f k).integralMA _
        rw [← integralMA_sub]
        refine (f k).integralMA_nonneg fun i => ?_
        have h1 := (q (k₀ + k)).inv_mult_le D hP i
        have h2 := modelFun_logCanonical hP 𝒴'.toSncModel ((𝒵 (k₀ + k)).vertex i)
        change 0 ≤ ((𝒵 (k₀ + k)).vertex i).logDisc + 1 - ((𝒵 (k₀ + k)).mult i : ℝ)⁻¹ -
          𝒴'.modelFun 𝒴'.relCanonical ((𝒵 (k₀ + k)).vertex i) -
            (((𝒵 (k₀ + k)).vertex i).logDisc -
              𝒴'.modelFun 𝒴'.logCanonical ((𝒵 (k₀ + k)).vertex i))
        linarith
    have hA : Tendsto (fun k => (f k).integralMA fun v => v.logDisc) atTop (𝓝 H) := by
      have h1 := hLlim.add hdiff
      rw [add_zero] at h1
      refine h1.congr fun k => ?_
      change (f k).integralMA _ + _ = _
      rw [integralMA_sub]
      ring
    have hm' : m = H + D.scalAverage / (4 * Real.pi) * ψ₁.energy + t := by
      rw [hent, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hmeq
      rw [hmeq]
      ring
    rw [hm']
    refine (((hA.add (hE.const_mul _)).add hT).const_mul _).congr fun k => ?_
    rw [(𝒳 k).mabuchiNA_eq (hθ k)]
    change _ * ((f k).integralMA _ + _ * (f k).energy + (f k).twist) = _
    rw [hff']

end WeightedYTD
