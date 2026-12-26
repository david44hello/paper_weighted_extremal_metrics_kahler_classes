/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonKahler
public import WeightedYTD.Derived.PrincipalValue
public import WeightedYTD.Derived.LocusDivisorPull
import all WeightedYTD.Derived.LocusDivisorPull

/-!
# Orders of pulled-back components

The values of a model function at the vertices of a refinement.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-! ### Functions of logarithmic growth -/

namespace SncModel

/-- Near the central point `q` the function `g` on `M × ℂ^*` differs from `κ s` by a bounded function, where
`s = -log |τ|`. -/
def HasGrowth (𝒵 : SncModel E M) (g : M → ℂ → ℝ) (κ : ℝ) (q : 𝒵.Y) : Prop :=
  ∃ C : ℝ, ∀ᶠ y in 𝓝 q, ¬𝒵.Central y →
    |g (𝒵.toM y) (coordInfty (𝒵.base y)) - κ * 𝒵.sVar y| ≤ C

variable {𝒵 : SncModel E M} {g : M → ℂ → ℝ} {κ κ' : ℝ} {q : 𝒵.Y}

theorem HasGrowth.eventually (h : 𝒵.HasGrowth g κ q) : ∀ᶠ q' in 𝓝 q, 𝒵.HasGrowth g κ q' := by
  obtain ⟨C, hC⟩ := h
  filter_upwards [hC.eventually_nhds] with q' h1 using ⟨C, h1⟩

theorem HasGrowth.unique (hq : 𝒵.Central q) (h : 𝒵.HasGrowth g κ q) (h' : 𝒵.HasGrowth g κ' q) :
    κ = κ' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  have : (𝓝[{y | ¬𝒵.Central y}] q).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (𝒵.dense_not_central q)
  by_contra hne
  have h1 : 0 < |κ - κ'| := abs_pos.2 (sub_ne_zero.2 hne)
  have h0 : ∀ᶠ y in 𝓝[{y | ¬𝒵.Central y}] q, ¬𝒵.Central y := self_mem_nhdsWithin
  obtain ⟨y, h2, h3, h4, h5⟩ := ((hC.filter_mono nhdsWithin_le_nhds).and
    ((hC'.filter_mono nhdsWithin_le_nhds).and (h0.and
      ((tendsto_sVar hq).eventually_gt_atTop (max 0 ((C + C') / |κ - κ'|)))))).exists
  have h6 : (C + C') / |κ - κ'| < 𝒵.sVar y := (le_max_right _ _).trans_lt h5
  have h7 : 0 < 𝒵.sVar y := (le_max_left _ _).trans_lt h5
  rw [div_lt_iff₀ h1] at h6
  have h8 : |(κ - κ') * 𝒵.sVar y| ≤ C + C' := by
    have h9 : (κ - κ') * 𝒵.sVar y = (g (𝒵.toM y) (coordInfty (𝒵.base y)) - κ' * 𝒵.sVar y) -
        (g (𝒵.toM y) (coordInfty (𝒵.base y)) - κ * 𝒵.sVar y) := by ring
    rw [h9, add_comm C C']
    exact (abs_sub _ _).trans (add_le_add (h3 h4) (h2 h4))
  rw [abs_mul, abs_of_pos h7] at h8
  linarith [mul_comm |κ - κ'| (𝒵.sVar y)]

theorem HasGrowth.limsup_eq (hq : 𝒵.Central q) (h : 𝒵.HasGrowth g κ q) :
    limsup (fun y => (g (𝒵.toM y) (coordInfty (𝒵.base y)) : EReal) /
      (Real.log ‖coordInfty (𝒵.base y)‖ : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) = κ := by
  obtain ⟨C, hC⟩ := h
  refine le_antisymm (limsup_le_of_bound hq (C := C) ?_) (le_limsup_of_bound hq (C := -C) ?_)
  · filter_upwards [hC] with y h1 h2 h3
    change (g _ _ : EReal) / ((𝒵.sVar y : ℝ) : EReal) ≤ _
    rw [← EReal.coe_div]
    refine EReal.coe_le_coe_iff.2 ?_
    rw [div_le_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
    linarith [(abs_le.1 (h1 h2)).2]
  · filter_upwards [hC] with y h1 h2 h3
    change _ ≤ (g _ _ : EReal) / ((𝒵.sVar y : ℝ) : EReal)
    rw [← EReal.coe_div]
    refine EReal.coe_le_coe_iff.2 ?_
    rw [le_div_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
    linarith [(abs_le.1 (h1 h2)).1]

/-- The value at a divisorial point is the growth at the points of a dense set. -/
theorem value_eq_of_hasGrowth {i : 𝒵.ι}
    (h : 𝒵.regularPart i ⊆ closure ({q | 𝒵.HasGrowth g κ q} ∩ 𝒵.regularPart i)) :
    (𝒵.vertex i).value (fun x l => (g x l : EReal)) = κ := by
  have hc : ∀ q ∈ 𝒵.regularPart i, 𝒵.Central q := fun q hq => 𝒵.comp_subset i q hq.1
  obtain ⟨q₀, hq₀⟩ := 𝒵.regularPart_nonempty i
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le {q | 𝒵.HasGrowth g κ q} (iInf_le_of_le ?_ (iInf_le_of_le h ?_))
    · exact isOpen_iff_mem_nhds.2 fun q hq => HasGrowth.eventually hq
    · exact iSup₂_le fun q hq => (HasGrowth.limsup_eq (hc q hq.2) hq.1).le
  · refine le_iInf fun O => le_iInf fun hO => le_iInf fun hcl => ?_
    obtain ⟨q₁, hq₁⟩ : ({q | 𝒵.HasGrowth g κ q} ∩ 𝒵.regularPart i).Nonempty :=
      closure_nonempty_iff.1 ⟨q₀, h hq₀⟩
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 (hcl hq₁.2) _ (HasGrowth.eventually hq₁.1)
    exact le_iSup₂_of_le q hq' (HasGrowth.limsup_eq (hc q hq'.2) hq).ge

/-- Near a regular point of a component the logarithm of a vertical divisor is a multiple of `s`. -/
theorem logDiv_regular (𝒵 : SncModel E M) {i : 𝒵.ι} {q : 𝒵.Y} (hq : q ∈ 𝒵.regularPart i) (d : 𝒵.ι → ℝ) :
    ∀ᶠ y in 𝓝 q, ¬𝒵.Central y → 𝒵.logDiv d q y = -(d i / 𝒵.mult i * 𝒵.sVar y) := by
  have hc : 𝒵.Central q := 𝒵.comp_subset i q hq.1
  have hb : (𝒵.mult i : ℝ) ≠ 0 := by exact_mod_cast (𝒵.mult_pos' i).ne'
  have key : ∀ (d : 𝒵.ι → ℝ) y, 𝒵.logDiv d q y = d i * Real.log ‖𝒵.localEqn q i y‖ := fun d y => by
    rw [𝒵.logDiv_eq', Finset.sum_eq_single i]
    · intro j _ hj
      have h1 : 𝒵.localEqn q j y = 1 := by simp [localEqn, hq.2 j hj]
      rw [h1, norm_one, Real.log_one, mul_zero]
    · simp
  filter_upwards [(𝒵.chart q).open_source.mem_nhds (𝒵.chart_mem q).2] with y h1 h2
  rw [sVar_eq, 𝒵.base_eq_monomial hc h1, 𝒵.log_monomial _ hc h1 h2, key, key]
  field_simp

end SncModel

open SncModel

section Pull

variable [T2Space M] [CompactSpace M] {𝒵 𝒴 : SncModel E M}

private theorem Refinement.point_map (p : Refinement 𝒵 𝒴) {y : 𝒵.Y} (hy : ¬𝒵.Central y) :
    𝒴.point (𝒵.toM y) (coordInfty (𝒵.base y)) = p.map y := by
  conv_rhs => rw [← 𝒵.point_eq y hy, p.map_point]

private theorem Refinement.hasGrowth_of_sing (p : Refinement 𝒵 𝒴) {k : 𝒵.ι} {q : 𝒵.Y}
    (hq : q ∈ 𝒵.regularPart k) {d : 𝒴.ι → ℝ} {d' : 𝒵.ι → ℝ}
    (h : ∃ G : SmoothFun (E × ℂ) 𝒵.Y,
      ∀ᶠ y in 𝓝 q, ¬𝒵.Central y → 𝒴.divPotential d (p.map y) = G y - 𝒵.logDiv d' q y) :
    𝒵.HasGrowth (fun x l => 𝒴.divPotential d (𝒴.point x l)) (d' k / 𝒵.mult k) q := by
  obtain ⟨G, hG⟩ := h
  refine ⟨|G q| + 1, ?_⟩
  filter_upwards [hG, 𝒵.logDiv_regular hq d', 𝒵.bounded_near G q] with y h1 h2 h3 h4
  rw [p.point_map h4, h1 h4, h2 h4]
  convert h3 using 2
  ring

private theorem Refinement.exists_growth_single (p : Refinement 𝒵 𝒴) (d : 𝒴.ι → ℝ) :
    ∃ e : 𝒵.ι → ℝ, ∀ (k : 𝒵.ι), ∀ q ∈ 𝒵.regularPart k,
      𝒵.HasGrowth (fun x l => 𝒴.divPotential d (𝒴.point x l)) (e k / 𝒵.mult k) q := by
  obtain ⟨θ, hθ⟩ := 𝒴.exists_isPotential_divPotential d
  obtain ⟨e, he⟩ := p.exists_pull_sing 𝒴.mult_pos' hθ.near_centre
  exact ⟨e, fun k q hq => p.hasGrowth_of_sing hq (he q (𝒵.comp_subset k q hq.1))⟩

private theorem Refinement.exists_growth_local (p : Refinement 𝒵 𝒴) {k : 𝒵.ι} {q : 𝒵.Y}
    (hq : q ∈ 𝒵.regularPart k) : ∃ a : 𝒴.ι → ℕ, ∀ d : 𝒴.ι → ℝ,
      𝒵.HasGrowth (fun x l => 𝒴.divPotential d (𝒴.point x l)) ((∑ i, a i * d i) / 𝒵.mult k) q := by
  have hz : 𝒵.Central q := 𝒵.comp_subset k q hq.1
  choose a v hv hv0 hfac using p.exists_ord 𝒴.mult_pos' hz
  refine ⟨fun i => a i k, fun d => ?_⟩
  obtain ⟨θ, hθ⟩ := 𝒴.exists_isPotential_divPotential d
  obtain ⟨G, hG⟩ := hθ.near_centre _ (p.central_map.2 hz)
  obtain ⟨L, hL, -⟩ := IsPluriharmonicAt.sum Finset.univ
    (fun j => isPluriharmonicAt_log_norm (hv j) (hv0 j)) d
  let G' : SmoothFun (E × ℂ) 𝒵.Y := G.comp ⟨p.map, p.contMDiff_real⟩
  refine p.hasGrowth_of_sing (d' := fun i => ∑ j, (a j i : ℝ) * d j) hq ⟨G' - L, ?_⟩
  have hne : ∀ᶠ q in 𝓝 q, ∀ j, v j q ≠ 0 :=
    eventually_all.2 fun j => (hv j).self_of_nhds.continuousAt.eventually_ne (hv0 j)
  filter_upwards [(p.holomorphic.continuous.tendsto q).eventually hG, eventually_all.2 hfac, hL, hne,
    (𝒵.chart q).open_source.mem_nhds (𝒵.chart_mem q).2] with y h1 h2 h3 h4 h5 h6
  rw [h1 (fun h => h6 (p.central_map.1 h)), SncModel.logDiv_eq']
  have h7 : ∀ j, d j * Real.log ‖𝒴.localEqn (p.map q) j (p.map y)‖ = d j * Real.log ‖v j y‖ +
      ∑ i, (a j i : ℝ) * d j * Real.log ‖𝒵.localEqn q i y‖ := fun j => by
    rw [h2 j, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h4 j))
      (norm_ne_zero_iff.2 (𝒵.monomial_ne_zero _ hz h5 h6)), 𝒵.log_monomial _ hz h5 h6,
      SncModel.logDiv_eq', mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  change G (p.map y) - _ = G (p.map y) - L y - _
  rw [← h3, SncModel.logDiv_eq']
  simp only [h7, Finset.sum_add_distrib]
  rw [Finset.sum_comm, sub_sub]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

/-- The chosen potential of a divisor on the coarser model grows at the regular points of the refinement
according to the orders of the pulled-back components. -/
theorem Refinement.exists_hasGrowth (p : Refinement 𝒵 𝒴) :
    ∃ c : 𝒵.ι → 𝒴.ι → ℕ, ∀ (d : 𝒴.ι → ℝ) (k : 𝒵.ι), ∀ q ∈ 𝒵.regularPart k,
      𝒵.HasGrowth (fun x l => 𝒴.divPotential d (𝒴.point x l)) ((∑ i, c k i * d i) / 𝒵.mult k) q := by
  classical
  choose o ho using 𝒵.regularPart_nonempty
  choose c hc using fun k => p.exists_growth_local (ho k)
  choose e he using fun i : 𝒴.ι => p.exists_growth_single (Pi.single i 1)
  refine ⟨c, fun d k q hq => ?_⟩
  obtain ⟨a, ha⟩ := p.exists_growth_local hq
  have hb : (𝒵.mult k : ℝ) ≠ 0 := by exact_mod_cast (𝒵.mult_pos' k).ne'
  have h1 : a = c k := by
    funext i
    have h2 := (ha (Pi.single i 1)).unique (𝒵.comp_subset k q hq.1) (he i k q hq)
    have h3 := (hc k (Pi.single i 1)).unique (𝒵.comp_subset k _ (ho k).1) (he i k _ (ho k))
    have h4 := h2.trans h3.symm
    rw [div_left_inj' hb] at h4
    simpa [Pi.single_apply] using h4
  rw [← h1]
  exact ha d

end Pull

variable [T2Space M] [CompactSpace M]

/-- The orders of the pulled-back components, and the value of a model function at the vertices of a
refinement and at every divisorial point of a coarser model. -/
theorem Refinement.exists_orders {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴) :
    ∃ c : 𝒵.ι → 𝒴.ι → ℕ, (∀ k, ∑ i, c k i * 𝒴.mult i = 𝒵.mult k) ∧
      ∀ (d : 𝒴.ι → ℝ) (k : 𝒵.ι), 𝒴.modelFun d (𝒵.vertex k) = (∑ i, c k i * d i) / 𝒵.mult k := by
  obtain ⟨c, hc⟩ := p.exists_hasGrowth
  refine ⟨c, fun k => ?_, fun d k => ?_⟩
  · obtain ⟨q, hq⟩ := 𝒵.regularPart_nonempty k
    have hz : 𝒵.Central q := 𝒵.comp_subset k q hq.1
    have hy : 𝒴.Central (p.map q) := p.central_map.2 hz
    have hb : (𝒵.mult k : ℝ) ≠ 0 := by exact_mod_cast (𝒵.mult_pos' k).ne'
    obtain ⟨θ, hθ⟩ := 𝒴.exists_isPotential_divPotential fun i => (𝒴.mult i : ℝ)
    obtain ⟨G, hG⟩ := hθ.near_centre _ hy
    have hp := p.holomorphic.continuous.tendsto q
    have h1 : 𝒵.HasGrowth (fun x l => 𝒴.divPotential (fun i => (𝒴.mult i : ℝ)) (𝒴.point x l)) 1 q := by
      refine ⟨|G (p.map q)| + 1, ?_⟩
      filter_upwards [hp.eventually hG, hp.eventually (𝒴.bounded_near G _),
        hp.eventually ((𝒴.chart (p.map q)).open_source.mem_nhds (𝒴.chart_mem _).2)] with y h2 h3 h4 h5
      have h6 : ¬𝒴.Central (p.map y) := fun h => h5 (p.central_map.1 h)
      have h7 : 𝒴.logDiv (fun i => (𝒴.mult i : ℝ)) (p.map q) (p.map y) = -𝒵.sVar y := by
        rw [← 𝒴.log_monomial _ hy h4 h6, ← 𝒴.base_eq_monomial hy h4, p.base_map, sVar_eq, neg_neg]
      rw [p.point_map h5, h2 h6, h7]
      convert h3 using 2
      ring
    have h2 := (hc (fun i => (𝒴.mult i : ℝ)) k q hq).unique hz h1
    rw [div_eq_one_iff_eq hb] at h2
    exact_mod_cast h2
  · have h1 := value_eq_of_hasGrowth (𝒵 := 𝒵) (i := k)
      (g := fun x l => 𝒴.divPotential d (𝒴.point x l)) (κ := (∑ i, c k i * d i) / 𝒵.mult k)
      (subset_closure.trans (closure_mono fun q hq => ⟨hc d k q hq, hq⟩))
    exact (congrArg EReal.toReal h1).trans (EReal.toReal_coe _)

end WeightedYTD
