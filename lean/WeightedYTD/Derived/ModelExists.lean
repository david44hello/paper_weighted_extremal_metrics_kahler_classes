/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelDense
import all WeightedYTD.Derived.ModelDense
import all WeightedYTD.Derived.ModelStrict
import all WeightedYTD.Derived.ModelJacobian
import all WeightedYTD.Proofs.TorusLift

/-!
# The strict transform of a component

One component of the refinement is the strict transform of `E_i` near every point of `E_i`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M]

open SncModel

namespace Refinement

variable {𝒵 𝒴 : SncModel E M} {p : Refinement 𝒵 𝒴}

/-- There is a strict transform near every regular point of `E_i`. -/
theorem exists_isStrictAt_regular {i : 𝒴.ι} {a : 𝒴.Y} (ha : a ∈ 𝒴.regularPart i) :
    ∃ k, p.IsStrictAt k i a := by
  classical
  by_contra hbad
  have hac := 𝒴.comp_subset i a ha.1
  set B := 𝒴.chart a with hBdef
  have hB := (𝒴.chart_mem a).1
  obtain ⟨C, hCn, hC, hCB⟩ := exists_mem_nhds_isClosed_subset
    (B.open_source.mem_nhds (𝒴.chart_mem a).2)
  -- the bad points near `a` and a minimal closed set above them
  let S : Set 𝒴.Y := (𝒴.comp i ∩ {q | ¬∃ k, p.IsStrictAt k i q}) ∩ C
  have hSc : IsClosed S := by
    refine ((𝒴.isClosed_comp i).inter ?_).inter hC
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
    obtain ⟨k, hk⟩ := not_not.1 hq
    filter_upwards [Filter.Eventually.eventually_nhds hk] with q' hq'
    exact not_not.2 ⟨k, hq'⟩
  obtain ⟨E₀, hE₀, hE₀S, hmin⟩ := exists_minimal_closed p.holomorphic.continuous hSc
    fun q _ => p.map_surjective q
  have hE₀c : ∀ x ∈ E₀, 𝒵.Central x := fun x hx => by
    have h1 : p.map x ∈ S := hE₀S ▸ Set.mem_image_of_mem _ hx
    exact p.central_map.1 (𝒴.comp_subset i _ h1.1.1)
  -- a point on as few components as possible
  let I : 𝒵.Y → Finset 𝒵.ι := fun x => Finset.univ.filter fun l => x ∈ 𝒵.comp l
  let S₀ : Set 𝒵.Y := {x | x ∈ E₀ ∧ p.map x ∈ interior C}
  have hS₀ : S₀.Nonempty := by
    have h1 : a ∈ p.map '' E₀ := by
      rw [hE₀S]
      exact ⟨⟨ha.1, hbad⟩, mem_of_mem_nhds hCn⟩
    obtain ⟨x, hx, hxa⟩ := h1
    exact ⟨x, hx, by rw [hxa]; exact mem_interior_iff_mem_nhds.2 hCn⟩
  obtain ⟨y, hyS, hymin⟩ := (measure fun x => (I x).card).wf.has_min S₀ hS₀
  have hyc := hE₀c y hyS.1
  obtain ⟨k, hyk⟩ := 𝒵.exists_mem_comp hyc
  set A := 𝒵.chart y with hAdef
  have hA := (𝒵.chart_mem y).1
  have hone : ∀ x ∈ S₀, x ∈ A.source → x ∈ 𝒵.comp k := by
    intro x hx hxs
    have h1 : I x ⊆ I y := fun l hl =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((𝒵.mem_comp_iff y hyc l x hxs).1 (Finset.mem_filter.1 hl).2).1⟩
    have h2 : I x = I y := Finset.eq_of_subset_of_card_le h1 (not_lt.1 (hymin x hx))
    have h3 : k ∈ I x := h2 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hyk⟩
    exact (Finset.mem_filter.1 h3).2
  obtain ⟨e, he⟩ := 𝒴.exists_dir hac fun _ => 1
  obtain ⟨π, hπ⟩ := exists_projection (he i ha.1)
  let K := LinearMap.ker (𝒵.eqn y k : (E × ℂ) →ₗ[ℂ] ℂ)
  let K' := LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ)
  let F : K → K' := fun v => π (p.chartMap A B (A y + v) - B a)
  let γ : K → 𝒵.Y := fun v => A.symm (A y + v)
  let Y : Set K := {v | A y + v ∈ A.target ∧ γ v ∈ S₀}
  have hYn : Y.Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · simpa using A.map_source (𝒵.chart_mem y).2
    · have h1 : γ 0 = y := by simp [γ, A.left_inv (𝒵.chart_mem y).2]
      rw [h1]
      exact hyS
  have hYB : ∀ v ∈ Y, p.map (γ v) ∈ B.source := fun v hv => hCB (interior_subset hv.2.2)
  have hF : ∀ v ∈ Y, AnalyticAt ℂ F v := fun v hv => by
    have h1 := chartMap_analyticAt (p := p) hA hB (A.map_target hv.1) (hYB v hv)
    rw [A.right_inv hv.1] at h1
    have h2 : AnalyticAt ℂ (fun v : K => A y + (v : E × ℂ)) v := analyticAt_const.add (K.subtypeL.analyticAt v)
    exact (π.analyticAt _).comp ((AnalyticAt.comp (g := p.chartMap A B)
      (f := fun v : K => A y + (v : E × ℂ)) h1 h2).sub analyticAt_const)
  have hns : ∀ v ∈ Y, ¬Function.Surjective (fderiv ℂ F v) := fun v hv hs => by
    have h1 := isStrictAt_of_surjective (p := p) hyk ha hπ hv.1 (hYB v hv) hs
    have h2 : p.map (γ v) ∈ S := hE₀S ▸ Set.mem_image_of_mem _ hv.2.1
    exact h2.1.2 ⟨k, h1⟩
  obtain ⟨v₁, hv₁, g, hg, hgne, hgz⟩ := ModelAnalytic.exists_thin (finrank ℂ K) K rfl Y F hYn hF hns
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hg.eventually_analyticAt
  have hnz : ∀ w ∈ Metric.ball (F v₁) ρ, ¬∀ᶠ w' in 𝓝 w, g w' = 0 := fun w hw h1 => by
    apply hgne
    have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hball
      (convex_ball (F v₁) ρ).isPreconnected hw h1
    filter_upwards [Metric.ball_mem_nhds (F v₁) hρ] with w' h3 using h2 h3
  -- a neighbourhood of the point with the coordinate `v₁`
  have hx₁s : γ v₁ ∈ A.source := A.map_target hv₁.1
  have hAx₁ : A (γ v₁) = A y + v₁ := A.right_inv hv₁.1
  have hpt : Tendsto p.map (𝓝 (γ v₁)) (𝓝 (p.map (γ v₁))) := p.holomorphic.continuous.tendsto _
  have hc1 : Tendsto (fun x => A x - A y) (𝓝 (γ v₁)) (𝓝 (v₁ : E × ℂ)) := by
    have h1 := (A.continuousAt hx₁s).tendsto.sub_const (A y)
    rwa [hAx₁, add_sub_cancel_left] at h1
  have hc2 : Tendsto (fun x => π (B (p.map x) - B a)) (𝓝 (γ v₁)) (𝓝 (F v₁)) := by
    have h1 := (π.continuous.tendsto _).comp
      ((((B.continuousAt (hYB v₁ hv₁)).tendsto).comp hpt).sub_const (B a))
    have h2 : F v₁ = π (B (p.map (γ v₁)) - B a) := rfl
    rw [h2]
    exact h1
  rw [nhds_subtype_eq_comap, eventually_comap] at hgz
  have hAs : ∀ᶠ x in 𝓝 (γ v₁), x ∈ A.source := A.open_source.mem_nhds hx₁s
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hAs.and
    ((hpt.eventually (isOpen_interior.mem_nhds hv₁.2.2)).and
      ((hc1.eventually hgz).and (hc2.eventually (Metric.ball_mem_nhds _ hρ)))))
  have hne : p.map '' (E₀ \ O) ≠ S := fun h1 => by
    have h2 := hmin _ Set.diff_subset (hE₀.sdiff hOo) h1
    have h3 : γ v₁ ∈ E₀ \ O := by rw [h2]; exact hv₁.2.1
    exact h3.2 hxO
  obtain ⟨b, hbS, hbn⟩ : ∃ b ∈ S, b ∉ p.map '' (E₀ \ O) := by
    by_contra hcon
    push Not at hcon
    exact hne (((Set.image_mono Set.diff_subset).trans hE₀S.subset).antisymm hcon)
  obtain ⟨x₂, hx₂, hx₂b⟩ : b ∈ p.map '' E₀ := by rw [hE₀S]; exact hbS
  have hx₂O : x₂ ∈ O := by
    by_contra h1
    exact hbn ⟨x₂, ⟨hx₂, h1⟩, hx₂b⟩
  obtain ⟨-, hbC, -, hbb⟩ := hO _ hx₂O
  rw [hx₂b] at hbC hbb
  have hbs : b ∈ B.source := hCB (interior_subset hbC)
  have hbK : B b - B a ∈ K' := ((𝒴.mem_comp_iff a hac i b hbs).1 hbS.1.1).2
  have hπb : ((π (B b - B a) : K') : E × ℂ) = B b - B a := congrArg Subtype.val (hπ ⟨B b - B a, hbK⟩)
  refine hbS.1.2 (exists_isStrictAt_of_thin (p := p) ha.1 hbS.1.1 hbs hπb (hball _ hbb) (hnz _ hbb) ?_)
  have hcl : IsClosed (p.map '' (E₀ \ O)) :=
    ((hE₀.sdiff hOo).isCompact.image p.holomorphic.continuous).isClosed
  filter_upwards [isOpen_interior.mem_nhds hbC, hcl.isOpen_compl.mem_nhds hbn] with z hzC hzn hzi hzb w hw
  obtain ⟨x₃, hx₃, hx₃z⟩ : z ∈ p.map '' E₀ := by
    rw [hE₀S]
    exact ⟨⟨hzi, hzb⟩, interior_subset hzC⟩
  have hx₃O : x₃ ∈ O := by
    by_contra h1
    exact hzn ⟨x₃, ⟨hx₃, h1⟩, hx₃z⟩
  obtain ⟨h1, h2, h3, -⟩ := hO _ hx₃O
  have h4 : x₃ ∈ 𝒵.comp k := hone x₃ ⟨hx₃, h2⟩ h1
  have h5 : A x₃ - A y ∈ K := ((𝒵.mem_comp_iff y hyc k x₃ h1).1 h4).2
  have h6 : γ ⟨_, h5⟩ = x₃ := by
    change A.symm (A y + (A x₃ - A y)) = x₃
    rw [add_sub_cancel, A.left_inv h1]
  have h7 : (⟨_, h5⟩ : K) ∈ Y := by
    refine ⟨?_, by rw [h6]; exact ⟨hx₃, h2⟩⟩
    change A y + (A x₃ - A y) ∈ A.target
    rw [add_sub_cancel]
    exact A.map_source h1
  have h8 := h3 ⟨_, h5⟩ rfl h7
  have h9 : F ⟨_, h5⟩ = w := by
    have h10 : F ⟨_, h5⟩ = π (B (p.map (γ ⟨_, h5⟩)) - B a) := rfl
    rw [h10, h6, hx₃z]
    have h11 : B z - B a = (w : E × ℂ) := hw.symm
    rw [h11]
    exact hπ w
  rwa [h9] at h8

/-- **The strict transform.** There is a component `E_k` of the refinement such that the regular points of `E_i` over
which `E_k` is mapped locally isomorphically are dense in `E_i`. -/
theorem exists_isStrict (p : Refinement 𝒵 𝒴) (i : 𝒴.ι) : ∃ k, 𝒴.comp i ⊆ closure (p.goodSet k i) := by
  classical
  have hall : ∀ b ∈ 𝒴.comp i, ∃ k, p.IsStrictAt k i b := by
    intro b hb
    have hbc := 𝒴.comp_subset i b hb
    let K' := LinearMap.ker (𝒴.eqn b i : (E × ℂ) →ₗ[ℂ] ℂ)
    let g : K' → ℂ := fun w => ∏ j ∈ Finset.univ.erase i, if b ∈ 𝒴.comp j then 𝒴.eqn b j w else 1
    have hg : AnalyticAt ℂ g 0 := by
      refine Finset.analyticAt_fun_prod _ fun j _ => ?_
      by_cases hj : b ∈ 𝒴.comp j
      · simp only [hj, if_true]
        exact ((𝒴.eqn b j).comp K'.subtypeL).analyticAt 0
      · simp only [hj, if_false]
        exact analyticAt_const
    obtain ⟨w, hw⟩ := 𝒴.exists_dir hbc fun j => if j = i then 0 else 1
    have hwK : w ∈ K' := by
      change 𝒴.eqn b i w = 0
      rw [hw i hb, if_pos rfl]
    refine exists_isStrictAt_of_thin (p := p) (g := g) (w₀ := 0) hb hb (𝒴.chart_mem b).2 (by simp) hg ?_ ?_
    · intro h0
      have h1 : Tendsto (fun t : ℂ => t • (⟨w, hwK⟩ : K')) (𝓝 0) (𝓝 0) := by
        have h2 : Continuous fun t : ℂ => t • (⟨w, hwK⟩ : K') := by fun_prop
        simpa using h2.tendsto 0
      obtain ⟨t, ht, ht0⟩ := (((h1.eventually h0).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 ht
      by_cases hbj : b ∈ 𝒴.comp j
      · rw [if_pos hbj] at hj0
        have h3 : 𝒴.eqn b j (t • w) = 0 := hj0
        rw [map_smul, hw j hbj, if_neg (Finset.ne_of_mem_erase hj), smul_eq_mul, mul_one] at h3
        exact ht0 h3
      · rw [if_neg hbj] at hj0
        exact one_ne_zero hj0
    · filter_upwards [(𝒴.chart b).open_source.mem_nhds (𝒴.chart_mem b).2] with z hz hzi hzb w' hw'
      have h1 : z ∉ 𝒴.regularPart i := fun h1 => hzb (exists_isStrictAt_regular h1)
      obtain ⟨j, hj, hzj⟩ : ∃ j, j ≠ i ∧ z ∈ 𝒴.comp j := by
        by_contra hcon
        push Not at hcon
        exact h1 ⟨hzi, hcon⟩
      obtain ⟨h2, h3⟩ := (𝒴.mem_comp_iff b hbc j z hz).1 hzj
      refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) ?_
      rw [if_pos h2, hw']
      exact h3
  obtain ⟨b, hb⟩ := (𝒴.comp_connected i).nonempty
  obtain ⟨k, hk⟩ := hall b hb
  exact ⟨k, fun q hq => (isStrictAt_const (𝒴.comp_connected i).isPreconnected subset_rfl hall hb hq
    hk).self_of_nhds hq⟩

end Refinement

end WeightedYTD
