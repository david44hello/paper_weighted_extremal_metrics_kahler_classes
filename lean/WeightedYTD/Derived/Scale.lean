/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Toroidal
import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import WeightedYTD.Proofs.ProductSphere
import WeightedYTD.Proofs.TorusLift

/-!
# The action on a toroidal blowup

The action of `ℂ^*` lifts to the normalized blowup of the base change by its universal property. The lemmas on
the local equations follow those for the torus in `Proofs.TorusLift`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

/-- Linearly independent functionals take arbitrary values. -/
private theorem exists_functional_eq {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite κ]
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
private theorem exists_linear_division {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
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
private def cpt (y : 𝒴.Y) (v : E × ℂ) : 𝒴.Y := (𝒴.chart y).symm (𝒴.chart y y + v)

private theorem cpt_zero (y : 𝒴.Y) : 𝒴.cpt y 0 = y := by
  simp [cpt, (𝒴.chart y).left_inv (𝒴.chart_mem y).2]

private theorem eventually_cpt_target (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.chart y y + v ∈ (𝒴.chart y).target := by
  have h : ContinuousAt (fun v : E × ℂ => 𝒴.chart y y + v) 0 := by fun_prop
  refine h.eventually_mem ?_
  simpa using (𝒴.chart y).open_target.mem_nhds ((𝒴.chart y).map_source (𝒴.chart_mem y).2)

private theorem eventually_cpt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.cpt y v ∈ (𝒴.chart y).source ∧
      𝒴.chart y (𝒴.cpt y v) - 𝒴.chart y y = v ∧
        ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.cpt y) v := by
  filter_upwards [𝒴.eventually_cpt_target y] with v hv
  refine ⟨(𝒴.chart y).map_target hv, by simp [cpt, (𝒴.chart y).right_inv hv], ?_⟩
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun v : E × ℂ => 𝒴.chart y y + v) v :=
    (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp v h1 h2

private theorem cpt_continuousAt (y : 𝒴.Y) : ContinuousAt (𝒴.cpt y) 0 :=
  (𝒴.eventually_cpt y).self_of_nhds.2.2.continuousAt

private theorem cpt_tendsto (y : 𝒴.Y) : Tendsto (𝒴.cpt y) (𝓝 0) (𝓝 y) := by
  simpa [ContinuousAt, cpt_zero] using 𝒴.cpt_continuousAt y

private theorem smul_tendsto_zero (w : E × ℂ) : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℂ => t • w) 0 := by fun_prop
  simpa [ContinuousAt] using h

private theorem cpt_chart (y : 𝒴.Y) {q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    𝒴.cpt y (𝒴.chart y q - 𝒴.chart y y) = q := by
  simp [cpt, (𝒴.chart y).left_inv hq]

private theorem contMDiffAt_localEqn (y : 𝒴.Y) (i : 𝒴.ι) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source) :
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

private theorem localEqn_zero_iff {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i := by
  rw [𝒴.mem_comp_iff y hy i p hp]
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem central_iff_prod {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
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

private theorem exists_direction {y : 𝒴.Y} (hy : 𝒴.Central y) (c : 𝒴.ι → ℂ) :
    ∃ w, ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = c k := by
  obtain ⟨w, hw⟩ := exists_functional_eq (𝒴.independent y hy) fun k => c k
  exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩

private theorem eventually_localEqn_cpt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.cpt y v) = 𝒴.eqn y i v := by
  filter_upwards [𝒴.eventually_cpt y] with v hv i hi
  simp [localEqn, hi, hv.2.1]

private theorem exists_eq_point {y : 𝒴.Y} (hy : ¬𝒴.Central y) : ∃ x l, y = 𝒴.point x l :=
  ⟨_, _, (𝒴.point_eq y hy).symm⟩

private theorem scale_continuous : Continuous fun p : ℂ × 𝒴.Y => 𝒴.scale p.1 p.2 :=
  𝒴.scale_holomorphic.continuous

private theorem scale_continuous_right (s : ℂ) : Continuous (𝒴.scale s) :=
  𝒴.scale_continuous.comp (Continuous.prodMk_right s)

private theorem scale_zero (y : 𝒴.Y) : 𝒴.scale 0 y = y := by
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central (𝒴.scale_continuous_right 0)
    continuous_id fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.exists_eq_point hy
  simp [𝒴.scale_point]

private theorem scale_add (s t : ℂ) (y : 𝒴.Y) : 𝒴.scale (s + t) y = 𝒴.scale s (𝒴.scale t y) := by
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central (𝒴.scale_continuous_right (s + t))
    ((𝒴.scale_continuous_right s).comp (𝒴.scale_continuous_right t)) fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.exists_eq_point hy
  simp only [Function.comp_apply, 𝒴.scale_point]
  rw [neg_add, Complex.exp_add, mul_assoc]

/-- The lift of `e^s` acts on the base by `τ ↦ e^s τ`. -/
private theorem base_scale (s : ℂ) (y : 𝒴.Y) : 𝒴.base (𝒴.scale s y) = Sphere.rot s (𝒴.base y) := by
  have hrot : Continuous (Sphere.rot s) :=
    Sphere.contMDiff_rot.continuous.comp (Continuous.prodMk_right s)
  refine congrFun (Continuous.ext_on 𝒴.dense_not_central
    (𝒴.base_continuous.comp (𝒴.scale_continuous_right s)) (hrot.comp 𝒴.base_continuous)
      fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒴.exists_eq_point hy
  simp only [Function.comp_apply, 𝒴.scale_point, 𝒴.base_point]
  by_cases hl : l = 0
  · simp [hl, Sphere.rot_infty]
  · rw [if_neg (mul_ne_zero (Complex.exp_ne_zero _) hl), if_neg hl, Sphere.rot_coe, mul_inv,
      Complex.exp_neg, inv_inv]

private theorem central_scale {y : 𝒴.Y} (hy : 𝒴.Central y) (s : ℂ) : 𝒴.Central (𝒴.scale s y) := by
  have h : 𝒴.base y = ((0 : ℂ) : OnePoint ℂ) := hy
  rw [Central, base_scale, h, Sphere.rot_coe, mul_zero]

private theorem central_scale_iff (y : 𝒴.Y) (s : ℂ) : 𝒴.Central (𝒴.scale s y) ↔ 𝒴.Central y := by
  refine ⟨fun h => ?_, fun h => 𝒴.central_scale h s⟩
  have h1 := 𝒴.central_scale h (-s)
  rwa [← scale_add, neg_add_cancel, scale_zero] at h1

private theorem scale_differentiableAt (y : 𝒴.Y) (i : 𝒴.ι) (z : ℂ) (q : 𝒴.Y) {s : ℂ}
    (hs : 𝒴.scale (s • z) q ∈ (𝒴.chart y).source) :
    DifferentiableAt ℂ (fun s : ℂ => 𝒴.localEqn y i (𝒴.scale (s • z) q)) s := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞ (fun s : ℂ => (s • z, q)) s :=
    ((contDiff_id.smul contDiff_const).contMDiff.contMDiffAt).prodMk contMDiffAt_const
  have h2 := (𝒴.contMDiffAt_localEqn y i hs).comp s
    (ContMDiffAt.comp s (𝒴.scale_holomorphic.contMDiffAt (x := (s • z, q))) h1)
  exact h2.contDiffAt.differentiableAt (by simp)

open SncModel in
/-- A point of a component stays in the component for small times. -/
private theorem eventually_scale_mem_comp (z : ℂ) {i : 𝒴.ι} {y : 𝒴.Y} (hy : y ∈ 𝒴.comp i) :
    ∀ᶠ s : ℂ in 𝓝 0, 𝒴.scale (s • z) y ∈ 𝒴.comp i := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hcont : Tendsto (fun p : ℂ × (E × ℂ) => 𝒴.scale (p.1 • z) (𝒴.cpt y p.2)) (𝓝 (0, 0)) (𝓝 y) := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => (p.1 • z, 𝒴.cpt y p.2)) (𝓝 (0, 0)) (𝓝 (0, y)) := by
      have h2 : ContinuousAt (fun t : ℂ => t • z) 0 := by fun_prop
      have h3 : Tendsto (fun t : ℂ => t • z) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using h2
      exact (h3.comp (continuous_fst.tendsto _)).prodMk_nhds
        ((𝒴.cpt_tendsto y).comp (continuous_snd.tendsto _))
    have h4 := (𝒴.scale_continuous.tendsto (0, y)).comp h1
    rw [𝒴.scale_zero] at h4
    exact h4
  have hsrc : ∀ᶠ p : ℂ × (E × ℂ) in 𝓝 (0, 0),
      𝒴.scale (p.1 • z) (𝒴.cpt y p.2) ∈ (𝒴.chart y).source ∧ 𝒴.cpt y p.2 ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.cpt y p.2) = 𝒴.eqn y i p.2 := by
    have h1 : Tendsto (fun p : ℂ × (E × ℂ) => p.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hcont.eventually ((𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2),
      h1.eventually (𝒴.eventually_cpt y), h1.eventually (𝒴.eventually_localEqn_cpt y)] with p h2 h3 h4
    exact ⟨h2, h3.1, h4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsrc
  have hball' : ∀ s ∈ Metric.ball (0 : ℂ) δ, ∀ v ∈ Metric.ball (0 : E × ℂ) δ,
      𝒴.scale (s • z) (𝒴.cpt y v) ∈ (𝒴.chart y).source ∧ 𝒴.cpt y v ∈ (𝒴.chart y).source ∧
        ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.cpt y v) = 𝒴.eqn y i v := fun s hs v hv =>
    hball (s, v) (by rw [← ball_prod_same]; exact ⟨hs, hv⟩)
  obtain ⟨w, hw⟩ := 𝒴.exists_direction hc fun k => if k = i then 0 else 1
  have key : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ s ∈ Metric.ball (0 : ℂ) δ,
      𝒴.localEqn y i (𝒴.scale (s • z) (𝒴.cpt y (t • w))) = 0 := by
    have h1 := ((smul_tendsto_zero w).eventually (Metric.ball_mem_nhds 0 hδ)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    obtain ⟨-, hq, heq⟩ := hball' 0 (Metric.mem_ball_self hδ) _ ht
    set q := 𝒴.cpt y (t • w) with hqdef
    have hqi : q ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_zero_iff hc i hq, heq i hy, map_smul, hw i hy]
      simp
    have hqc : 𝒴.Central q := 𝒴.comp_subset i q hqi
    have hs1 : ∀ s ∈ Metric.ball (0 : ℂ) δ, 𝒴.scale (s • z) q ∈ (𝒴.chart y).source :=
      fun s hs => (hball' s hs _ ht).1
    have hne : ∀ᶠ s : ℂ in 𝓝 0, ∀ k, k ≠ i → 𝒴.localEqn y k (𝒴.scale (s • z) q) ≠ 0 := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k = i
      · exact Eventually.of_forall fun s h => absurd hk h
      have h2 := (𝒴.scale_differentiableAt y k z q (hs1 0 (Metric.mem_ball_self hδ))).continuousAt
      have h3 : 𝒴.localEqn y k (𝒴.scale ((0 : ℂ) • z) q) ≠ 0 := by
        rw [zero_smul, 𝒴.scale_zero]
        by_cases hyk : y ∈ 𝒴.comp k
        · rw [heq k hyk, map_smul, hw k hyk]
          simpa [hk] using ht0'
        · simp [SncModel.localEqn, hyk]
      exact (h2.eventually_ne h3).mono fun s hs _ => hs
    have hzero : (fun s : ℂ => 𝒴.localEqn y i (𝒴.scale (s • z) q)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hne, Metric.ball_mem_nhds 0 hδ] with s h2 hs
      have h3 := (𝒴.central_iff_prod hc (hs1 s hs)).1 (𝒴.central_scale hqc _)
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h3
      have h4 : 𝒴.localEqn y k (𝒴.scale (s • z) q) = 0 := by
        by_contra h5
        exact pow_ne_zero _ h5 hk
      by_cases hki : k = i
      · subst hki; exact h4
      · exact absurd h4 (h2 k hki)
    have han : AnalyticOnNhd ℂ (fun s : ℂ => 𝒴.localEqn y i (𝒴.scale (s • z) q))
        (Metric.ball 0 δ) :=
      DifferentiableOn.analyticOnNhd (fun s hs =>
        (𝒴.scale_differentiableAt y i z q (hs1 s hs)).differentiableWithinAt) Metric.isOpen_ball
    intro s hs
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ) hzero hs
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  have hs0 : 𝒴.scale (s • z) y ∈ (𝒴.chart y).source := by
    simpa [cpt_zero] using (hball' s hs 0 (Metric.mem_ball_self hδ)).1
  rw [← 𝒴.localEqn_zero_iff hc i hs0]
  have hlim : Tendsto (fun t : ℂ => 𝒴.localEqn y i (𝒴.scale (s • z) (𝒴.cpt y (t • w)))) (𝓝[≠] 0)
      (𝓝 (𝒴.localEqn y i (𝒴.scale (s • z) y))) :=
    ((𝒴.contMDiffAt_localEqn y i hs0).continuousAt.tendsto.comp
      (((𝒴.scale_continuous_right (s • z)).tendsto y).comp
        ((𝒴.cpt_tendsto y).comp (smul_tendsto_zero w)))).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (key.mono fun t ht => (ht s hs).symm))

/-- The action preserves each component of the central fibre. -/
private theorem scale_mem_comp (z : ℂ) {i : 𝒴.ι} {y : 𝒴.Y} (hy : y ∈ 𝒴.comp i) :
    𝒴.scale z y ∈ 𝒴.comp i := by
  have hT : IsClopen {s : ℂ | 𝒴.scale (s • z) y ∈ 𝒴.comp i} := by
    have hline : Continuous fun s : ℂ => 𝒴.scale (s • z) y :=
      𝒴.scale_continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      have hc := 𝒴.central_scale (𝒴.comp_subset i y hy) (s • z)
      have h1 : ∀ᶠ s' in 𝓝 s, 𝒴.scale (s' • z) y ∈ (𝒴.chart (𝒴.scale (s • z) y)).source :=
        hline.continuousAt.eventually_mem
          ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
      filter_upwards [h1] with s' hs' hmem
      exact hs ((𝒴.mem_comp_iff _ hc i _ hs').1 hmem).1
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      have h2 : Tendsto (fun s' : ℂ => s' - s) (𝓝 s) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (f := fun s' : ℂ => s' - s) s
      filter_upwards [h2.eventually (𝒴.eventually_scale_mem_comp z hs)] with s' hs'
      rwa [← 𝒴.scale_add, ← add_smul, sub_add_cancel] at hs'
  have h1 : (1 : ℂ) ∈ {s : ℂ | 𝒴.scale (s • z) y ∈ 𝒴.comp i} := by
    rw [hT.eq_univ ⟨0, by simpa [𝒴.scale_zero] using hy⟩]
    trivial
  simpa using h1

open SncModel in
/-- The action multiplies the local equation of a component by a holomorphic function. -/
private theorem exists_scale_factor (z : ℂ) {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) :
    ∃ u : ℂ × 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 (z, y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ u p) ∧
        ∀ᶠ p in 𝓝 (z, y),
          𝒴.localEqn (𝒴.scale z y) i (𝒴.scale p.1 p.2) = u p * 𝒴.localEqn y i p.2 := by
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  have hc1 := 𝒴.central_scale hc z
  let P : ℂ × (E × ℂ) → ℂ := fun a =>
    𝒴.localEqn (𝒴.scale z y) i (𝒴.scale a.1 (𝒴.cpt y a.2))
  let l : ℂ × (E × ℂ) →L[ℂ] ℂ := (𝒴.eqn y i).comp (ContinuousLinearMap.snd ℂ _ _)
  obtain ⟨w, hw⟩ := 𝒴.exists_direction hc fun _ => 1
  have hsnd : Tendsto (fun a : ℂ × (E × ℂ) => a.2) (𝓝 (z, 0)) (𝓝 0) :=
    continuous_snd.tendsto _
  have ht : Tendsto (fun a : ℂ × (E × ℂ) => (a.1, 𝒴.cpt y a.2)) (𝓝 (z, 0)) (𝓝 (z, y)) :=
    (continuous_fst.tendsto (z, (0 : E × ℂ))).prodMk_nhds ((𝒴.cpt_tendsto y).comp hsnd)
  have hsrc : ∀ᶠ p : ℂ × 𝒴.Y in 𝓝 (z, y),
      𝒴.scale p.1 p.2 ∈ (𝒴.chart (𝒴.scale z y)).source :=
    (𝒴.scale_continuous.tendsto (z, y)).eventually
      ((𝒴.chart _).open_source.mem_nhds (𝒴.chart_mem _).2)
  have hP : ∀ᶠ a in 𝓝 (z, (0 : E × ℂ)), DifferentiableAt ℂ P a := by
    filter_upwards [ht.eventually hsrc, hsnd.eventually (𝒴.eventually_cpt y)] with a h1 h2
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ × (E × ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞
        (fun a : ℂ × (E × ℂ) => (a.1, 𝒴.cpt y a.2)) a :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (ContMDiffAt.comp (g := 𝒴.cpt y) (f := Prod.snd) a h2.2.2 contDiff_snd.contMDiff.contMDiffAt)
    have h4 := ContMDiffAt.comp a (𝒴.scale_holomorphic.contMDiffAt (x := (a.1, 𝒴.cpt y a.2))) h3
    exact (ContMDiffAt.comp a (𝒴.contMDiffAt_localEqn (𝒴.scale z y) i h1)
      h4).contDiffAt.differentiableAt (by simp)
  have hPa : AnalyticAt ℂ P (z, 0) := DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {a | DifferentiableAt ℂ P a}) (fun a ha => ha.differentiableWithinAt) hP
  have h0 : ∀ᶠ a in 𝓝 (z, (0 : E × ℂ)), l a = 0 → P a = 0 := by
    filter_upwards [ht.eventually hsrc, hsnd.eventually (𝒴.eventually_cpt y),
      hsnd.eventually (𝒴.eventually_localEqn_cpt y)] with a h1 h2 h3 h4
    have h5 : 𝒴.cpt y a.2 ∈ 𝒴.comp i := by
      rw [← 𝒴.localEqn_zero_iff hc i h2.1, h3 i hy]
      exact h4
    exact (𝒴.localEqn_zero_iff hc1 i h1).2 (𝒴.scale_mem_comp _ h5)
  obtain ⟨g, hg, hfac⟩ := exists_linear_division (l := l) (v₁ := (0, w)) (by simp [l, hw i hy])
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
    have h3 : P (κ p) = 𝒴.localEqn (𝒴.scale z y) i (𝒴.scale p.1 p.2) := by
      simp only [P, κ]
      rw [𝒴.cpt_chart y h1]
    rw [← h3, h2]
    simp [l, κ, SncModel.localEqn, hy]

/-- The action multiplies the local equation of a component by a nonvanishing holomorphic function. -/
private theorem exists_scale_unit_localEqn (z : ℂ) {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) :
    ∃ u : ℂ × 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 (z, y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ u p) ∧ u (z, y) ≠ 0 ∧
        ∀ᶠ p in 𝓝 (z, y),
          𝒴.localEqn (𝒴.scale z y) i (𝒴.scale p.1 p.2) = u p * 𝒴.localEqn y i p.2 := by
  by_cases hyi : y ∈ 𝒴.comp i
  swap
  · have h1 : 𝒴.scale z y ∉ 𝒴.comp i := fun h => hyi (by
      simpa [← 𝒴.scale_add, 𝒴.scale_zero] using 𝒴.scale_mem_comp (-z) h)
    exact ⟨fun _ => 1, Eventually.of_forall fun p => contMDiffAt_const, one_ne_zero,
      Eventually.of_forall fun p => by simp [SncModel.localEqn, hyi, h1]⟩
  obtain ⟨u, hu, hfac⟩ := 𝒴.exists_scale_factor z hyi
  obtain ⟨v, hv, hvfac⟩ := 𝒴.exists_scale_factor (-z) (𝒴.scale_mem_comp z hyi)
  have hback : 𝒴.scale (-z) (𝒴.scale z y) = y := by simp [← 𝒴.scale_add, 𝒴.scale_zero]
  rw [hback] at hvfac
  refine ⟨u, hu, ?_, hfac⟩
  obtain ⟨w, hw⟩ := 𝒴.exists_direction hy fun _ => 1
  have hl : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 0) :=
    (SncModel.smul_tendsto_zero w).mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun t : ℂ => 𝒴.cpt y (t • w)) (𝓝[≠] 0) (𝓝 y) := (𝒴.cpt_tendsto y).comp hl
  have h1 : Tendsto (fun t : ℂ => (z, 𝒴.cpt y (t • w))) (𝓝[≠] 0) (𝓝 (z, y)) :=
    tendsto_const_nhds.prodMk_nhds hq
  have h2 : Tendsto (fun t : ℂ => (-z, 𝒴.scale z (𝒴.cpt y (t • w)))) (𝓝[≠] 0)
      (𝓝 (-z, 𝒴.scale z y)) :=
    tendsto_const_nhds.prodMk_nhds (((𝒴.scale_continuous_right z).tendsto y).comp hq)
  have h3 : Tendsto (fun t : ℂ => v (-z, 𝒴.scale z (𝒴.cpt y (t • w))) * u (z, 𝒴.cpt y (t • w)))
      (𝓝[≠] 0) (𝓝 (v (-z, 𝒴.scale z y) * u (z, y))) :=
    (hv.self_of_nhds.continuousAt.tendsto.comp h2).mul
      (hu.self_of_nhds.continuousAt.tendsto.comp h1)
  have h4 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      1 = v (-z, 𝒴.scale z (𝒴.cpt y (t • w))) * u (z, 𝒴.cpt y (t • w)) := by
    filter_upwards [h1.eventually hfac, h2.eventually hvfac,
      hl.eventually (𝒴.eventually_localEqn_cpt y), self_mem_nhdsWithin] with t a1 a2 a3 a4
    have a5 : 𝒴.localEqn y i (𝒴.cpt y (t • w)) = t := by
      rw [a3 i hyi, map_smul, hw i hyi]
      simp
    rw [← 𝒴.scale_add, neg_add_cancel, 𝒴.scale_zero, a5, a1, a5] at a2
    have a6 : t ≠ 0 := a4
    refine mul_right_cancel₀ a6 ?_
    rw [one_mul, mul_assoc]
    exact a2
  have h5 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' h4)
  intro h6
  rw [h6, mul_zero] at h5
  exact zero_ne_one h5

/-- The monomials of the translate under the action are the old monomials times a nonvanishing function. -/
private theorem exists_scale_unit_monomial (z : ℂ) {y : 𝒴.Y} (hy : 𝒴.Central y) (b : 𝒴.ι → ℕ) :
    ∃ U : ℂ × 𝒴.Y → ℂ,
      (∀ᶠ p in 𝓝 (z, y), ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞ U p) ∧ U (z, y) ≠ 0 ∧
        ∀ᶠ p in 𝓝 (z, y),
          𝒴.monomial b (𝒴.scale z y) (𝒴.scale p.1 p.2) = U p * 𝒴.monomial b y p.2 := by
  choose u hu hu0 hfac using 𝒴.exists_scale_unit_localEqn z hy
  refine ⟨fun p => ∏ i, u i p ^ b i, ?_, Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hu0 i), ?_⟩
  · filter_upwards [eventually_all.2 hu] with p hp
    have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, 𝒴.ι → ℂ) ∞
        (fun p i => u i p) p := contMDiffAt_pi_space.2 hp
    have h2 : ContDiff ℂ ∞ fun c : 𝒴.ι → ℂ => ∏ i, c i ^ b i := by fun_prop
    exact ContMDiffAt.comp (g := fun c : 𝒴.ι → ℂ => ∏ i, c i ^ b i) p h2.contMDiff.contMDiffAt h1
  · filter_upwards [eventually_all.2 hfac] with p hp
    simp only [SncModel.monomial, hp, mul_pow, Finset.prod_mul_distrib]

end SncModel

private theorem coordZero_rot (s : ℂ) (x : OnePoint ℂ) :
    coordZero (Sphere.rot s x) = Complex.exp s * coordZero x := by
  induction x using OnePoint.rec with
  | infty => simp [Sphere.rot_infty, coordZero]
  | coe t => simp [Sphere.rot_coe, coordZero]

private theorem rot_eq_infty_iff (s : ℂ) (x : OnePoint ℂ) :
    Sphere.rot s x = OnePoint.infty ↔ x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => simp [Sphere.rot_infty]
  | coe t => simp [Sphere.rot_coe]

namespace SncSpace

variable (Z : SncSpace E M)

private theorem exists_eq_point {y : Z.Y} (hy : ¬Z.Central y) : ∃ x l, y = Z.point x l :=
  ⟨_, _, (Z.point_eq y hy).symm⟩

/-- The complement of the central fibre is dense. -/
private theorem dense_not_central : Dense {y | ¬Z.Central y} := by
  intro y
  by_cases hy : Z.Central y
  swap
  · exact subset_closure hy
  obtain ⟨w, hw⟩ := exists_functional_eq (Z.independent y hy) fun _ => 1
  have hmem : Z.chart y y ∈ (Z.chart y).target := (Z.chart y).map_source (Z.chart_mem y).2
  have hline : Tendsto (fun t : ℂ => Z.chart y y + t • w) (𝓝 0) (𝓝 (Z.chart y y)) := by
    have h : ContinuousAt (fun t : ℂ => Z.chart y y + t • w) 0 := by fun_prop
    simpa [ContinuousAt] using h
  have ht : Tendsto (fun t : ℂ => (Z.chart y).symm (Z.chart y y + t • w)) (𝓝[≠] 0) (𝓝 y) := by
    have h1 := ((Z.chart y).continuousAt_symm hmem).tendsto.comp hline
    rw [(Z.chart y).left_inv (Z.chart_mem y).2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [nhdsWithin_le_nhds (hline.eventually ((Z.chart y).open_target.mem_nhds hmem)),
    self_mem_nhdsWithin] with t h1 h2 h3
  have h2' : t ≠ 0 := h2
  have h3' : Z.base ((Z.chart y).symm (Z.chart y y + t • w)) = ((0 : ℂ) : OnePoint ℂ) := h3
  have h4 := (Z.fibre_eq y hy _ ((Z.chart y).map_target h1)).2
  rw [h3', (Z.chart y).right_inv h1, add_sub_cancel_left] at h4
  have h5 : coordZero ((0 : ℂ) : OnePoint ℂ) = 0 := rfl
  rw [h5] at h4
  refine Finset.prod_ne_zero_iff.2 (fun i _ => ?_) h4.symm
  split_ifs with hi
  · have h6 : Z.eqn y i w = 1 := hw ⟨i, hi⟩
    rw [map_smul, h6, smul_eq_mul, mul_one]
    exact pow_ne_zero _ h2'
  · exact one_ne_zero

end SncSpace

namespace ToroidalBlowup

variable {𝒳 : Test D} {d m : ℕ} {a : Fin m → 𝒳.ι → ℕ} (S : ToroidalBlowup 𝒳 d a)

private theorem base_f_infty (hd : 1 ≤ d) {p : S.Z.Y} (hp : S.Z.base p = OnePoint.infty) :
    𝒳.base (S.f p) = OnePoint.infty := by
  have hc : ¬S.Z.Central p := by simp [SncSpace.Central, hp]
  obtain ⟨x, l, rfl⟩ := S.Z.exists_eq_point hc
  have hl : l = 0 := by
    by_contra h
    simp [S.Z.base_point, h] at hp
  have hd : d ≠ 0 := by omega
  simp [S.isBlowup.point, 𝒳.base_point, hl, hd]

private theorem base_f_finite (hd : 1 ≤ d) {p : S.Z.Y} (hp : S.Z.base p ≠ OnePoint.infty) :
    𝒳.base (S.f p) = ((coordZero (S.Z.base p) ^ d : ℂ) : OnePoint ℂ) := by
  have hd : d ≠ 0 := by omega
  have hoff : ∀ q : S.Z.Y, S.Z.base q ≠ OnePoint.infty → ¬S.Z.Central q →
      𝒳.base (S.f q) = ((coordZero (S.Z.base q) ^ d : ℂ) : OnePoint ℂ) := by
    intro q hq hqc
    obtain ⟨x, l, rfl⟩ := S.Z.exists_eq_point hqc
    have hl : l ≠ 0 := by
      rintro rfl
      simp [S.Z.base_point] at hq
    simp [S.isBlowup.point, 𝒳.base_point, S.Z.base_point, hl, coordZero]
  have hopen : IsOpen {y | S.Z.base y ≠ OnePoint.infty} :=
    isOpen_compl_singleton.preimage S.Z.base_continuous
  have hA : Tendsto (fun q => 𝒳.base (S.f q)) (𝓝[{y | ¬S.Z.Central y}] p) (𝓝 (𝒳.base (S.f p))) :=
    ((𝒳.base_continuous.comp S.isBlowup.holomorphic.continuous).tendsto p).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun q => ((coordZero (S.Z.base q) ^ d : ℂ) : OnePoint ℂ))
      (𝓝[{y | ¬S.Z.Central y}] p) (𝓝 ((coordZero (S.Z.base p) ^ d : ℂ) : OnePoint ℂ)) := by
    have h1 := (S.Z.base_holomorphic.contMDiffAt (hopen.mem_nhds hp)).continuousAt
    exact ((OnePoint.continuous_coe.tendsto _).comp (h1.pow d).tendsto).mono_left
      nhdsWithin_le_nhds
  have : (𝓝[{y | ¬S.Z.Central y}] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (S.Z.dense_not_central p)
  refine tendsto_nhds_unique hA (hB.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hp)] with q h1 h2
  exact (hoff q h2 h1).symm

private theorem central_f_iff (hd : 1 ≤ d) (p : S.Z.Y) : 𝒳.Central (S.f p) ↔ S.Z.Central p := by
  have hd' : d ≠ 0 := by omega
  by_cases hp : S.Z.base p = OnePoint.infty
  · simp [SncModel.Central, SncSpace.Central, hp, S.base_f_infty hd hp]
  · rw [SncModel.Central, S.base_f_finite hd hp, SncSpace.Central]
    generalize S.Z.base p = b at hp
    induction b using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe t => simp [coordZero, hd']

/-- The space `ℂ × Z` as a manifold modelled on the normed space `ℂ × (E × ℂ)`. -/
@[reducible] private def lineCharted : ChartedSpace (ℂ × (E × ℂ)) (ℂ × S.Z.Y) :=
  prodChartedSpace ℂ ℂ (E × ℂ) S.Z.Y

attribute [local instance] lineCharted

private theorem contMDiffAt_line_iff {G N : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace N] [ChartedSpace G N] {k : ℂ × S.Z.Y → N} {p : ℂ × S.Z.Y} :
    ContMDiffAt 𝓘(ℂ, ℂ × (E × ℂ)) 𝓘(ℂ, G) ∞ k p ↔
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, G) ∞ k p := by
  rw [modelWithCornersSelf_prod]

private theorem isManifold_line : IsManifold 𝓘(ℂ, ℂ × (E × ℂ)) ∞ (ℂ × S.Z.Y) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (n := ∞) (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E × ℂ)) ℂ S.Z.Y

/-- The map `(s, p) ↦ e^{ds} · f(p)`. -/
private def scaleMap (p : ℂ × S.Z.Y) : 𝒳.Y := 𝒳.scale (d * p.1) (S.f p.2)

private theorem scalePair_contMDiff :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) ∞
      fun p : ℂ × S.Z.Y => ((d : ℂ) * p.1, S.f p.2) :=
  ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    (S.isBlowup.holomorphic.comp contMDiff_snd)

private theorem isPrincipalAt_scaleMap (hd : 1 ≤ d) (s : ℂ) {p : S.Z.Y} (hp : S.Z.Central p) :
    IsPrincipalAt (F := ℂ × (E × ℂ)) 𝒳.toSncModel a S.scaleMap (s, p) := by
  have hc : 𝒳.Central (S.f p) := (S.central_f_iff hd p).2 hp
  choose U hU hU0 hfac using fun j => 𝒳.toSncModel.exists_scale_unit_monomial (d * s) hc (a j)
  have ht : Tendsto (fun q : ℂ × S.Z.Y => ((d : ℂ) * q.1, S.f q.2)) (𝓝 (s, p))
      (𝓝 ((d : ℂ) * s, S.f p)) := S.scalePair_contMDiff.continuous.tendsto (s, p)
  have hs : Tendsto (fun q : ℂ × S.Z.Y => q.2) (𝓝 (s, p)) (𝓝 p) := continuous_snd.tendsto _
  obtain ⟨j, hj⟩ := S.isBlowup.principal p hp
  have hne : ∀ᶠ q : ℂ × S.Z.Y in 𝓝 (s, p), U j ((d : ℂ) * q.1, S.f q.2) ≠ 0 :=
    ht.eventually ((hU j).self_of_nhds.continuousAt.eventually_ne (hU0 j))
  refine ⟨j, fun j' => ?_⟩
  obtain ⟨u, hu, hufac⟩ := hj j'
  refine ⟨fun q => U j' ((d : ℂ) * q.1, S.f q.2) * u q.2 * (U j ((d : ℂ) * q.1, S.f q.2))⁻¹, ?_, ?_⟩
  · have hu' : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u q := hu
    filter_upwards [ht.eventually (hU j), ht.eventually (hU j'), hs.eventually hu', hne]
      with q h1 h2 h3 h4
    rw [contMDiffAt_line_iff]
    have k1 := ContMDiffAt.comp q h1 (S.scalePair_contMDiff.contMDiffAt (x := q))
    have k2 := ContMDiffAt.comp q h2 (S.scalePair_contMDiff.contMDiffAt (x := q))
    have k3 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞
        (fun q : ℂ × S.Z.Y => u q.2) q := ContMDiffAt.comp q h3 contMDiffAt_snd
    have k4 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ (fun c : ℂ × ℂ × ℂ => c.1 * c.2.1 * c.2.2⁻¹)
        (U j' ((d : ℂ) * q.1, S.f q.2), u q.2, U j ((d : ℂ) * q.1, S.f q.2)) := by
      have k5 : ContDiff ℂ ∞ fun c : ℂ × ℂ × ℂ => c.2.2 := by fun_prop
      have k6 : ContDiff ℂ ∞ fun c : ℂ × ℂ × ℂ => c.1 * c.2.1 := by fun_prop
      exact (k6.contDiffAt.mul (k5.contDiffAt.inv h4)).contMDiffAt
    exact ContMDiffAt.comp q k4 (k2.prodMk_space (k3.prodMk_space k1))
  · filter_upwards [ht.eventually (hfac j), ht.eventually (hfac j'), hs.eventually hufac, hne]
      with q h1 h2 h3 h4
    change 𝒳.monomial (a j') (𝒳.scale (d * s) (S.f p)) (𝒳.scale (d * q.1) (S.f q.2)) =
      _ * 𝒳.monomial (a j) (𝒳.scale (d * s) (S.f p)) (𝒳.scale (d * q.1) (S.f q.2))
    rw [h1, h2, h3]
    field_simp

/-- The lift of the action of `ℂ^*` to the new space. -/
private theorem exists_scale_lift (hd : 1 ≤ d) : ∃ H : ℂ × S.Z.Y → S.Z.Y,
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞ H ∧
      (∀ p, S.f (H p) = 𝒳.scale (d * p.1) (S.f p.2)) ∧
        ∀ p, S.Z.base (H p) = Sphere.rot p.1 (S.Z.base p.2) := by
  have := S.isManifold_line
  have hc : ∀ w, 𝒳.Central (S.scaleMap w) ↔ S.Z.Central w.2 := fun w => by
    rw [← S.central_f_iff hd, scaleMap, SncModel.central_scale_iff]
  have hopen : IsOpen {y | S.Z.base y ≠ OnePoint.infty} :=
    isOpen_compl_singleton.preimage S.Z.base_continuous
  have hfin : ∀ w : ℂ × S.Z.Y, Sphere.rot w.1 (S.Z.base w.2) ≠ OnePoint.infty →
      ContMDiffAt 𝓘(ℂ, ℂ × (E × ℂ)) 𝓘(ℂ, ℂ) ∞
        (fun p => coordZero (Sphere.rot p.1 (S.Z.base p.2))) w ∧
        𝒳.base (S.scaleMap w) =
          ((coordZero (Sphere.rot w.1 (S.Z.base w.2)) ^ d : ℂ) : OnePoint ℂ) := by
    intro w hw
    have hw' : S.Z.base w.2 ≠ OnePoint.infty := fun h => hw ((rot_eq_infty_iff _ _).2 h)
    refine ⟨S.contMDiffAt_line_iff.2 ?_, ?_⟩
    · simp only [coordZero_rot]
      have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞
          (fun p : ℂ × S.Z.Y => Complex.exp p.1) w :=
        (Complex.contDiff_exp.contMDiff.comp contMDiff_fst).contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, ℂ) ∞
          (fun p : ℂ × S.Z.Y => coordZero (S.Z.base p.2)) w :=
        ContMDiffAt.comp w (S.Z.base_holomorphic.contMDiffAt (hopen.mem_nhds hw')) contMDiffAt_snd
      exact h1.mul h2
    · rw [scaleMap, SncModel.base_scale, S.base_f_finite hd hw', Sphere.rot_coe, coordZero_rot, mul_pow,
        ← Complex.exp_nat_mul]
  have hinf : ∀ w : ℂ × S.Z.Y, Sphere.rot w.1 (S.Z.base w.2) = OnePoint.infty →
      𝒳.base (S.scaleMap w) = OnePoint.infty := by
    intro w hw
    rw [scaleMap, SncModel.base_scale, S.base_f_infty hd ((rot_eq_infty_iff _ _).1 hw), Sphere.rot_infty]
  have hdense : Dense {w | ¬𝒳.Central (S.scaleMap w)} := by
    have h4 : {w | ¬𝒳.Central (S.scaleMap w)} = Prod.snd ⁻¹' {y | ¬S.Z.Central y} := by
      ext w
      simp [hc]
    rw [h4]
    exact S.Z.dense_not_central.preimage isOpenMap_snd
  have hζ : Continuous fun p : ℂ × S.Z.Y => Sphere.rot p.1 (S.Z.base p.2) :=
    Sphere.contMDiff_rot.continuous.comp
      (continuous_fst.prodMk (S.Z.base_continuous.comp continuous_snd))
  obtain ⟨H, h1, h2, h3⟩ := S.isBlowup.universal (F := ℂ × (E × ℂ)) (W := ℂ × S.Z.Y)
    S.scaleMap (fun p => Sphere.rot p.1 (S.Z.base p.2))
    (fun w => S.contMDiffAt_line_iff.2 ((𝒳.scale_holomorphic.comp S.scalePair_contMDiff) w))
    hζ hfin hinf hdense (fun w hw => S.isPrincipalAt_scaleMap hd w.1 ((hc w).1 hw))
  exact ⟨H, fun w => S.contMDiffAt_line_iff.1 (h1 w), h2, h3⟩

end ToroidalBlowup

/-- The action of `ℂ^*` lifts to the toroidal blowup, over the action with weight one on the coordinate `ζ`. -/
theorem ToroidalBlowup.exists_scale {𝒳 : Test D} {d m : ℕ} {a : Fin m → 𝒳.ι → ℕ} (hd : 1 ≤ d)
    (S : ToroidalBlowup 𝒳 d a) : ∃ σ : ℂ → S.Z.Y → S.Z.Y,
      ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞ (fun p : ℂ × S.Z.Y => σ p.1 p.2) ∧
        ∀ s x l, σ s (S.Z.point x l) = S.Z.point x (Complex.exp (-s) * l) := by
  obtain ⟨H, h1, h2, h3⟩ := S.exists_scale_lift hd
  refine ⟨fun s p => H (s, p), h1, fun s x l => ?_⟩
  have hb : S.Z.base (H (s, S.Z.point x l)) =
      if l = 0 then OnePoint.infty else (((Complex.exp (-s) * l)⁻¹ : ℂ) : OnePoint ℂ) := by
    rw [h3, S.Z.base_point]
    by_cases hl : l = 0
    · simp [hl, Sphere.rot_infty]
    · simp only [if_neg hl, Sphere.rot_coe]
      rw [mul_inv, Complex.exp_neg, inv_inv]
  have hinf : coordInfty (S.Z.base (H (s, S.Z.point x l))) = Complex.exp (-s) * l := by
    rw [hb]
    by_cases hl : l = 0
    · simp [hl, coordInfty]
    · rw [if_neg hl]
      exact inv_inv _
  have hne : S.Z.base (H (s, S.Z.point x l)) ≠ ((0 : ℂ) : OnePoint ℂ) := by
    rw [hb]
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg hl]
      exact fun h => inv_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hl) (OnePoint.coe_injective h)
  have h4 := S.Z.point_eq _ hne
  rw [hinf] at h4
  have h5 := h2 (s, S.Z.point x l)
  rw [← h4] at h5
  simp only [S.isBlowup.point, 𝒳.scale_point] at h5
  have h6 := congrArg 𝒳.toM h5
  rw [𝒳.toM_point, 𝒳.toM_point] at h6
  change H (s, S.Z.point x l) = _
  rw [← h4, h6]

end WeightedYTD
