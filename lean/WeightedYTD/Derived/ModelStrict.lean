/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelLocal
import all WeightedYTD.Derived.ModelOrders
import all WeightedYTD.Derived.ModelJacobian
import Mathlib.Topology.ExtremallyDisconnected

/-!
# Strict transforms

For a refinement `p : 𝒵 → 𝒴` and a component `E_i` of `𝒴` there is exactly one component of `𝒵` that `p` maps locally
isomorphically to `E_i` at general points. The images of these points are dense in `E_i`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SncModel

/-- The projection to the kernel of a functional. -/
private theorem exists_projection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {μ : V →L[ℂ] ℂ} {e : V}
    (he : μ e = 1) : ∃ π : V →L[ℂ] LinearMap.ker (μ : V →ₗ[ℂ] ℂ),
      ∀ v : LinearMap.ker (μ : V →ₗ[ℂ] ℂ), π v = v := by
  refine ⟨(ContinuousLinearMap.id ℂ V - μ.smulRight e).codRestrict _ fun v => ?_, fun v => ?_⟩
  · change μ (v - μ v • e) = 0
    simp [he]
  · have h1 : μ v = 0 := v.2
    ext
    simp [h1]

private theorem finrank_ker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {μ : V →L[ℂ] ℂ} {e : V} (he : μ e = 1) : finrank ℂ (LinearMap.ker (μ : V →ₗ[ℂ] ℂ)) + 1 = finrank ℂ V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (μ : V →ₗ[ℂ] ℂ)
  have h2 : LinearMap.range (μ : V →ₗ[ℂ] ℂ) = ⊤ := LinearMap.range_eq_top.2 fun c => ⟨c • e, by simp [he]⟩
  rw [h2, finrank_top, finrank_self] at h1
  omega

/-- A continuous surjection has a closed set on which it is minimal. -/
private theorem exists_minimal_closed {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {S : Set Y} (hS : IsClosed S)
    (hsurj : S ⊆ Set.range f) : ∃ E₀ : Set X, IsClosed E₀ ∧ f '' E₀ = S ∧
      ∀ E₁ ⊆ E₀, IsClosed E₁ → f '' E₁ = S → E₁ = E₀ := by
  let D : Set X := f ⁻¹' S
  have : CompactSpace D := isCompact_iff_compactSpace.1 (hS.preimage hf).isCompact
  let g : D → S := fun d => ⟨f d, d.2⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgs : Function.Surjective g := fun s => by
    obtain ⟨x, hx⟩ := hsurj s.2
    exact ⟨⟨x, by change f x ∈ S; rw [hx]; exact s.2⟩, Subtype.ext hx⟩
  obtain ⟨E, hE, hEs, hmin⟩ := exists_compact_surjective_zorn_subset hg hgs
  refine ⟨Subtype.val '' E, ((isCompact_iff_compactSpace.2 hE).image continuous_subtype_val).isClosed,
    ?_, fun E₁ hE₁ hc h1 => ?_⟩
  · ext s
    constructor
    · rintro ⟨_, ⟨d, -, rfl⟩, rfl⟩
      exact d.2
    · intro hs
      obtain ⟨d, hd, h1⟩ : (⟨s, hs⟩ : S) ∈ g '' E := by rw [hEs]; trivial
      exact ⟨d, ⟨d, hd, rfl⟩, congrArg Subtype.val h1⟩
  · by_contra hne
    refine hmin {e | ((e : D) : X) ∈ E₁} (fun h => hne ?_) (hc.preimage (by fun_prop)) ?_
    · refine hE₁.antisymm ?_
      rintro _ ⟨d, hd, rfl⟩
      have h2 : (⟨d, hd⟩ : E) ∈ {e : E | ((e : D) : X) ∈ E₁} := h ▸ Set.mem_univ _
      exact h2
    · refine Set.eq_univ_of_forall fun s => ?_
      obtain ⟨x, hx, hxs⟩ : (s : Y) ∈ f '' E₁ := by rw [h1]; exact s.2
      obtain ⟨d, hd, rfl⟩ := hE₁ hx
      exact ⟨⟨d, hd⟩, hx, Subtype.ext hxs⟩

namespace Refinement

variable {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴)

theorem map_surjective : Function.Surjective p.map := by
  have h1 : IsClosed (Set.range p.map) := (isCompact_range p.holomorphic.continuous).isClosed
  intro q
  have h2 : closure {y : 𝒴.Y | ¬𝒴.Central y} ⊆ Set.range p.map := by
    refine closure_minimal (fun y hy => ?_) h1
    exact ⟨𝒵.point (𝒴.toM y) (coordInfty (𝒴.base y)), by rw [p.map_point, 𝒴.point_eq y hy]⟩
  exact h2 (𝒴.dense_not_central q)

/-- The regular points of the component `E_i` over which `p` is a local isomorphism from a neighbourhood of a regular
point of the component `E_k`. -/
def goodSet (k : 𝒵.ι) (i : 𝒴.ι) : Set 𝒴.Y :=
  {q | q ∈ 𝒴.regularPart i ∧ ∃ x ∈ 𝒵.regularPart k, p.map x = q ∧ p.IsLocIso x ∧ 𝒵.mult k = 𝒴.mult i}

/-- Near `q` the points of `goodSet k i` are dense in the component `E_i`. -/
def IsStrictAt (k : 𝒵.ι) (i : 𝒴.ι) (q : 𝒴.Y) : Prop :=
  ∀ᶠ z in 𝓝 q, z ∈ 𝒴.comp i → z ∈ closure (p.goodSet k i)

variable {p}

section Slice

variable [T2Space M]

/-- If the restriction of the refinement to the component `E_k` has a surjective derivative at a point over a regular
point of `E_i`, then `E_k` is the strict transform of `E_i` near this point. -/
theorem isStrictAt_of_surjective {k : 𝒵.ι} {i : 𝒴.ι} {y : 𝒵.Y} {a : 𝒴.Y} (hy : y ∈ 𝒵.comp k)
    (ha : a ∈ 𝒴.regularPart i)
    {π : E × ℂ →L[ℂ] LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ)} (hπ : ∀ v : LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ), π v = v)
    {v₀ : LinearMap.ker (𝒵.eqn y k : (E × ℂ) →ₗ[ℂ] ℂ)}
    (hv₀ : 𝒵.chart y y + v₀ ∈ (𝒵.chart y).target)
    (hpv : p.map ((𝒵.chart y).symm (𝒵.chart y y + v₀)) ∈ (𝒴.chart a).source)
    (hs : Function.Surjective (fderiv ℂ (fun v : LinearMap.ker (𝒵.eqn y k : (E × ℂ) →ₗ[ℂ] ℂ) =>
      π (p.chartMap (𝒵.chart y) (𝒴.chart a) (𝒵.chart y y + v) - 𝒴.chart a a)) v₀)) :
    p.IsStrictAt k i (p.map ((𝒵.chart y).symm (𝒵.chart y y + v₀))) := by
  have hyc := 𝒵.comp_subset k y hy
  have hac := 𝒴.comp_subset i a ha.1
  obtain ⟨w, hw⟩ := 𝒵.exists_dir hyc fun _ => 1
  obtain ⟨e, he⟩ := 𝒴.exists_dir hac fun _ => 1
  set A := 𝒵.chart y with hAdef
  set B := 𝒴.chart a with hBdef
  have hA := (𝒵.chart_mem y).1
  have hB := (𝒴.chart_mem a).1
  let K := LinearMap.ker (𝒵.eqn y k : (E × ℂ) →ₗ[ℂ] ℂ)
  let K' := LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ)
  let F : K → K' := fun v => π (p.chartMap A B (A y + v) - B a)
  let γ : K → 𝒵.Y := fun v => A.symm (A y + v)
  have hadd : ∀ v : K, AnalyticAt ℂ (fun v : K => A y + (v : E × ℂ)) v := fun v =>
    analyticAt_const.add (K.subtypeL.analyticAt v)
  have hγ : ∀ {v : K}, A y + v ∈ A.target → ContinuousAt γ v := fun {v} hv =>
    ContinuousAt.comp (g := A.symm) (A.continuousAt_symm hv) (hadd v).continuousAt
  have hR : ∀ {v : K}, A y + v ∈ A.target → p.map (γ v) ∈ B.source →
      AnalyticAt ℂ (p.chartMap A B) (A y + v) := fun {v} h1 h2 => by
    have h3 := chartMap_analyticAt (p := p) hA hB (A.map_target h1) h2
    rwa [A.right_inv h1] at h3
  have hF : ∀ {v : K}, A y + v ∈ A.target → p.map (γ v) ∈ B.source → AnalyticAt ℂ F v := fun {v} h1 h2 =>
    (π.analyticAt _).comp ((AnalyticAt.comp (g := p.chartMap A B) (f := fun v : K => A y + (v : E × ℂ)) (hR h1 h2) (hadd v)).sub analyticAt_const)
  have hFd : ∀ {v : K}, A y + v ∈ A.target → p.map (γ v) ∈ B.source → ∀ ξ : K,
      fderiv ℂ F v ξ = π (fderiv ℂ (p.chartMap A B) (A y + v) ξ) := fun {v} h1 h2 ξ => by
    have h3 : HasFDerivAt (fun v : K => A y + (v : E × ℂ)) K.subtypeL v :=
      K.subtypeL.hasFDerivAt.const_add (A y)
    have h4 : HasFDerivAt F (π.comp ((fderiv ℂ (p.chartMap A B) (A y + v)).comp K.subtypeL)) v :=
      π.hasFDerivAt.comp v (((hR h1 h2).differentiableAt.hasFDerivAt.comp v h3).sub_const _)
    rw [h4.fderiv]
    rfl
  have hdim : finrank ℂ K = finrank ℂ K' := by
    have h1 := finrank_ker (hw k hy)
    have h2 := finrank_ker (he i ha.1)
    exact Nat.add_right_cancel (h1.trans h2.symm)
  have hbij : Function.Bijective (fderiv ℂ F v₀) := by
    have h1 : Function.Surjective (fderiv ℂ F v₀ : K →ₗ[ℂ] K') := hs
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 h1, h1⟩
  obtain ⟨Θ, hΘ, hΘ0, hleft, hright⟩ := ModelAnalytic.exists_inverse (hF hv₀ hpv) hbij
  have hΘc : Tendsto Θ (𝓝 (F v₀)) (𝓝 v₀) := by
    have h1 := hΘ.continuousAt.tendsto
    rwa [hΘ0] at h1
  -- the conditions near `v₀`
  have hpγ : ContinuousAt (fun v => p.map (γ v)) v₀ :=
    ContinuousAt.comp (g := p.map) p.holomorphic.continuous.continuousAt (hγ hv₀)
  have htar : ∀ᶠ v : K in 𝓝 v₀, A y + v ∈ A.target :=
    (hadd v₀).continuousAt.eventually_mem (A.open_target.mem_nhds hv₀)
  have hsrc : ∀ᶠ v in 𝓝 v₀, p.map (γ v) ∈ B.source := hpγ.eventually_mem (B.open_source.mem_nhds hpv)
  have hinj : ∀ᶠ v in 𝓝 v₀, Function.Injective (fderiv ℂ F v) := by
    filter_upwards [htar, hsrc, hleft.eventually_nhds,
      (hF hv₀ hpv).continuousAt.eventually hΘ.eventually_analyticAt] with v h1 h2 h3 h4
    have h5 := h4.differentiableAt.hasFDerivAt.comp v (hF h1 h2).differentiableAt.hasFDerivAt
    have h6 : HasFDerivAt (Θ ∘ F) (ContinuousLinearMap.id ℂ K) v :=
      (hasFDerivAt_id v).congr_of_eventuallyEq h3
    have h7 := h5.unique h6
    intro ξ ξ' h8
    have h9 : ∀ ξ, fderiv ℂ Θ (F v) (fderiv ℂ F v ξ) = ξ := fun ξ => congrArg (fun T : K →L[ℂ] K => T ξ) h7
    rw [← h9 ξ, h8, h9]
  have hN := (htar.and (hsrc.and hinj)).eventually_nhds
  -- the points near the image
  let om : 𝒴.Y → K' := fun z => π (B z - B a)
  have hω : Tendsto om (𝓝 (p.map (γ v₀))) (𝓝 (F v₀)) := by
    have h1 : ContinuousAt om (p.map (γ v₀)) :=
      π.continuous.continuousAt.comp ((B.continuousAt hpv).sub continuousAt_const)
    exact h1.tendsto
  filter_upwards [hω.eventually (hright.and (hΘc.eventually hN)), B.open_source.mem_nhds hpv]
    with z h1 hz hzi
  obtain ⟨h2, h3⟩ := h1
  set v' : K := Θ (om z) with hv'
  obtain ⟨h4, h5, -⟩ := h3.self_of_nhds
  have h6 : γ v' ∈ 𝒵.comp k := by
    refine (𝒵.mem_comp_iff y hyc k _ (A.map_target h4)).2 ⟨hy, ?_⟩
    change 𝒵.eqn y k (A (A.symm (A y + v')) - A y) = 0
    rw [A.right_inv h4, add_sub_cancel_left]
    exact v'.2
  have hcoord : ∀ {q}, q ∈ 𝒴.comp i → q ∈ B.source → ((π (B q - B a) : K') : E × ℂ) = B q - B a :=
    fun {q} h7 h8 => by
      have h9 : B q - B a ∈ K' := ((𝒴.mem_comp_iff a hac i q h8).1 h7).2
      exact congrArg Subtype.val (hπ ⟨B q - B a, h9⟩)
  have h7 : p.map (γ v') ∈ 𝒴.comp i :=
    (𝒴.mem_regularPart_of_chart ha (p.central_map.2 (𝒵.comp_subset k _ h6)) h5).1
  have h8 : p.map (γ v') = z := by
    refine B.injOn h5 hz (sub_left_injective (b := B a) ?_)
    change B (p.map (γ v')) - B a = B z - B a
    rw [← hcoord h7 h5, ← hcoord hzi hz]
    exact congrArg Subtype.val h2
  rw [mem_closure_iff_frequently, ← h8]
  refine (p.holomorphic.continuous.tendsto (γ v')).frequently ?_
  suffices hreg : ∀ᶠ r in 𝓝 (γ v'), r ∈ 𝒵.regularPart k → p.map r ∈ p.goodSet k i from
    ((𝒵.frequently_regularPart h6).and_eventually hreg).mono fun r hr => hr.2 hr.1
  have h9 : Tendsto (fun r => A r - A y) (𝓝 (γ v')) (𝓝 (v' : E × ℂ)) := by
    have h10 := ((A.continuousAt (A.map_target h4)).tendsto.sub_const (A y))
    change Tendsto (fun r => A r - A y) (𝓝 (γ v')) (𝓝 (A (A.symm (A y + v')) - A y)) at h10
    rwa [A.right_inv h4, add_sub_cancel_left] at h10
  rw [nhds_subtype_eq_comap, eventually_comap] at h3
  filter_upwards [h9.eventually h3, A.open_source.mem_nhds (A.map_target h4)] with r h10 h11 h12
  have h13 : A r - A y ∈ K := ((𝒵.mem_comp_iff y hyc k r h11).1 h12.1).2
  obtain ⟨h14, h15, h16⟩ := h10 ⟨_, h13⟩ rfl
  have h17 : A y + (A r - A y) = A r := add_sub_cancel _ _
  have h18 : γ ⟨_, h13⟩ = r := by
    change A.symm (A y + (A r - A y)) = r
    rw [h17, A.left_inv h11]
  have hpr : p.map r ∈ B.source := by rw [← h18]; exact h15
  obtain ⟨h19, h20⟩ := isLocIso_of_slice (p := p) hy ha h12 h11 hpr fun ξ hξ h21 => by
    have h22 : fderiv ℂ F ⟨_, h13⟩ ⟨ξ, hξ⟩ = 0 := by
      rw [hFd h14 h15]
      change π (fderiv ℂ (p.chartMap A B) (A y + (A r - A y)) ξ) = 0
      rw [h17, h21, map_zero]
    exact congrArg Subtype.val (h16 (h22.trans (map_zero _).symm) : (⟨ξ, hξ⟩ : K) = 0)
  exact ⟨𝒴.mem_regularPart_of_chart ha (p.central_map.2 (𝒵.comp_subset k _ h12.1)) hpr, r, h12, rfl, h19, h20⟩

end Slice

end Refinement

end WeightedYTD
