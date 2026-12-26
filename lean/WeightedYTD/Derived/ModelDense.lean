/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelStrict
import all WeightedYTD.Derived.ModelStrict
import all WeightedYTD.Derived.ModelOrders
import all WeightedYTD.Derived.ModelJacobian

/-!
# Existence of strict transforms

The set over which no component is a strict transform is locally an image of small rank. So it does not separate
the component `E_i`, and as `E_i` is connected, one component is the strict transform near every point of `E_i`.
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

/-- The identity. -/
def refl (𝒵 : SncModel E M) : Refinement 𝒵 𝒵 where
  map := id
  holomorphic := contMDiff_id
  map_point _ _ := rfl

/-- The growth of the potential of a vertical divisor at a regular point. -/
theorem hasGrowth_self (𝒵 : SncModel E M) (d : 𝒵.ι → ℝ) {k : 𝒵.ι} {q : 𝒵.Y} (hq : q ∈ 𝒵.regularPart k) :
    𝒵.HasGrowth (fun x l => 𝒵.divPotential d (𝒵.point x l)) (d k / 𝒵.mult k) q := by
  obtain ⟨θ, hθ⟩ := 𝒵.exists_isPotential_divPotential d
  obtain ⟨G, hG⟩ := hθ.near_centre q (𝒵.comp_subset k q hq.1)
  exact Refinement.hasGrowth_of_sing (Refinement.refl 𝒵) hq ⟨G, hG⟩

/-- The strict transform is unique. -/
theorem IsStrictAt.unique {k k' : 𝒵.ι} {i : 𝒴.ι} {q : 𝒴.Y} (hq : q ∈ 𝒴.comp i) (h : p.IsStrictAt k i q)
    (h' : p.IsStrictAt k' i q) : k = k' := by
  classical
  by_contra hne
  obtain ⟨q₁, hq₁', hq₁i, x₁, hx₁, rfl, hl₁, -⟩ :=
    mem_closure_iff_nhds.1 (h.self_of_nhds hq) _ (Filter.Eventually.eventually_nhds h')
  have hg₁ := hl₁.hasGrowth (hasGrowth_self 𝒵 (Pi.single k 1) hx₁)
  have h1 : p.map x₁ ∈ closure (p.goodSet k' i) := Filter.Eventually.self_of_nhds hq₁' hq₁i.1
  obtain ⟨q₂, hq₂', hq₂i, x₂, hx₂, rfl, hl₂, -⟩ := mem_closure_iff_nhds.1 h1 _ hg₁.eventually
  have h2 := hq₂'.unique (𝒴.comp_subset i _ hq₂i.1)
    (hl₂.hasGrowth (hasGrowth_self 𝒵 (Pi.single k 1) hx₂))
  have h3 : (0 : ℝ) < 𝒵.mult k := by exact_mod_cast 𝒵.mult_pos' k
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), zero_div] at h2
  exact (one_div_pos.2 h3).ne' h2

/-- The strict transform is locally constant, so it is constant on connected sets. -/
theorem isStrictAt_const {i : 𝒴.ι} {T : Set 𝒴.Y} (hT : IsPreconnected T) (hTi : T ⊆ 𝒴.comp i)
    (hTs : ∀ q ∈ T, ∃ k, p.IsStrictAt k i q) {k : 𝒵.ι} {q q' : 𝒴.Y} (hq : q ∈ T) (hq' : q' ∈ T)
    (h : p.IsStrictAt k i q) : p.IsStrictAt k i q' := by
  refine hT.induction₂ (fun a b => ∀ k, p.IsStrictAt k i a → p.IsStrictAt k i b) ?_ ?_ ?_ hq hq' k h
  · intro a ha
    obtain ⟨k₀, hk₀⟩ := hTs a ha
    filter_upwards [nhdsWithin_le_nhds (Filter.Eventually.eventually_nhds hk₀)] with b hb k hk
    rw [hk.unique (hTi ha) hk₀]
    exact hb
  · exact fun a b c _ _ _ h1 h2 k hk => h2 k (h1 k hk)
  · intro a b ha hb hab k hk
    obtain ⟨k₀, hk₀⟩ := hTs a ha
    rw [hk.unique (hTi hb) (hab k₀ hk₀)]
    exact hk₀

/-- If near a point `b` of `E_i` there is a strict transform off the zeros of a holomorphic function on `E_i`, then
there is one at `b`. -/
theorem exists_isStrictAt_of_thin {i : 𝒴.ι} {a b : 𝒴.Y} (ha : a ∈ 𝒴.comp i) (hb : b ∈ 𝒴.comp i)
    (hbs : b ∈ (𝒴.chart a).source) {g : LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ) → ℂ}
    {w₀ : LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ)} (hw₀ : (w₀ : E × ℂ) = 𝒴.chart a b - 𝒴.chart a a)
    (hg : AnalyticAt ℂ g w₀) (hne : ¬∀ᶠ w in 𝓝 w₀, g w = 0)
    (h : ∀ᶠ z in 𝓝 b, z ∈ 𝒴.comp i → (¬∃ k, p.IsStrictAt k i z) →
      ∀ w : LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ), (w : E × ℂ) = 𝒴.chart a z - 𝒴.chart a a → g w = 0) :
    ∃ k, p.IsStrictAt k i b := by
  have hac := 𝒴.comp_subset i a ha
  set B := 𝒴.chart a with hBdef
  let K' := LinearMap.ker (𝒴.eqn a i : (E × ℂ) →ₗ[ℂ] ℂ)
  let ψ : K' → 𝒴.Y := fun w => B.symm (B a + w)
  have hadd : Continuous fun w : K' => B a + (w : E × ℂ) := continuous_const.add continuous_subtype_val
  have hw₀' : B a + (w₀ : E × ℂ) = B b := by rw [hw₀, add_sub_cancel]
  have hψ₀ : ψ w₀ = b := by
    change B.symm (B a + w₀) = b
    rw [hw₀', B.left_inv hbs]
  have hψc : ∀ {w : K'}, B a + w ∈ B.target → ContinuousAt ψ w := fun {w} hw =>
    ContinuousAt.comp (g := B.symm) (B.continuousAt_symm hw) hadd.continuousAt
  have htar₀ : B a + (w₀ : E × ℂ) ∈ B.target := by rw [hw₀']; exact B.map_source hbs
  have hψt : Tendsto ψ (𝓝 w₀) (𝓝 b) := by
    have h1 := (hψc htar₀).tendsto
    rwa [hψ₀] at h1
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.eventually_analyticAt.and
    ((hadd.continuousAt.eventually_mem (B.open_target.mem_nhds htar₀)).and (hψt.eventually h)))
  have hsrc : ∀ {w : K'}, B a + w ∈ B.target → ψ w ∈ B.source ∧ B (ψ w) - B a = w := fun {w} hw =>
    ⟨B.map_target hw, by
      change B (B.symm (B a + w)) - B a = w
      rw [B.right_inv hw, add_sub_cancel_left]⟩
  have hcomp : ∀ {w : K'}, B a + w ∈ B.target → ψ w ∈ 𝒴.comp i := fun {w} hw => by
    refine (𝒴.mem_comp_iff a hac i _ (hsrc hw).1).2 ⟨ha, ?_⟩
    change 𝒴.eqn a i (B (ψ w) - B a) = 0
    rw [(hsrc hw).2]
    exact w.2
  let T' : Set K' := Metric.ball w₀ ρ \ {w | g w = 0}
  have hT' : IsPreconnected T' := ModelAnalytic.isPreconnected_diff_zeros Metric.isOpen_ball (convex_ball _ _)
    fun w hw => (hball w hw).1
  have hT : IsPreconnected (ψ '' T') :=
    hT'.image _ fun w hw => (hψc (hball w hw.1).2.1).continuousWithinAt
  have hTi : ψ '' T' ⊆ 𝒴.comp i := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcomp (hball w hw.1).2.1
  have hTs : ∀ q ∈ ψ '' T', ∃ k, p.IsStrictAt k i q := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra hcon
    obtain ⟨-, h1, h2⟩ := hball w hw.1
    exact hw.2 (h2 (hcomp h1) hcon w (hsrc h1).2.symm)
  have hdense : ∀ w ∈ Metric.ball w₀ ρ, ∃ᶠ w' in 𝓝 w, w' ∈ T' := by
    intro w hw hcon
    apply hne
    have h1 : ∀ᶠ w' in 𝓝 w, g w' = 0 := by
      filter_upwards [hcon, Metric.isOpen_ball.mem_nhds hw] with w' h2 h3
      by_contra h4
      exact h2 ⟨h3, h4⟩
    have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w hw => (hball w hw).1)
      (convex_ball w₀ ρ).isPreconnected hw h1
    filter_upwards [Metric.ball_mem_nhds w₀ hρ] with w' h3 using h2 h3
  obtain ⟨w₁, hw₁⟩ := (hdense w₀ (Metric.mem_ball_self hρ)).exists
  obtain ⟨k, hk⟩ := hTs _ ⟨w₁, hw₁, rfl⟩
  refine ⟨k, ?_⟩
  have h1 : Tendsto (fun z => B z - B a) (𝓝 b) (𝓝 (w₀ : E × ℂ)) := by
    rw [hw₀]
    exact (B.continuousAt hbs).tendsto.sub_const _
  filter_upwards [B.open_source.mem_nhds hbs, h1.eventually (Metric.ball_mem_nhds _ hρ)] with z h2 h3 h4
  have h5 : B z - B a ∈ K' := ((𝒴.mem_comp_iff a hac i z h2).1 h4).2
  have h6 : (⟨_, h5⟩ : K') ∈ Metric.ball w₀ ρ := h3
  have h7 : ψ ⟨_, h5⟩ = z := by
    change B.symm (B a + (B z - B a)) = z
    rw [add_sub_cancel, B.left_inv h2]
  have h8 := (hψc (hball _ h6).2.1).tendsto.frequently (p := fun q => q ∈ closure (p.goodSet k i))
    ((hdense _ h6).mono fun w hw =>
      (isStrictAt_const hT hTi hTs ⟨w₁, hw₁, rfl⟩ ⟨w, hw, rfl⟩ hk).self_of_nhds (hcomp (hball w hw.1).2.1))
  rw [h7] at h8
  rw [← closure_closure]
  exact mem_closure_iff_frequently.2 h8

end Refinement

end WeightedYTD
