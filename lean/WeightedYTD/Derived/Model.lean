/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelOrders
public import WeightedYTD.Derived.ModelCanonical
public import WeightedYTD.Derived.ModelExists
import all WeightedYTD.Derived.ModelOrders
import all WeightedYTD.Derived.LocusDivisorPull

/-!
# Model functions from common refinements

The values of model functions at divisorial points and the comparison of the log discrepancies, from the
existence of a common refinement of two models.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

open SncModel

/-- The growth of a function at the regular points of the strict transform is its value at the component below. -/
private theorem value_of_goodSet {𝒵 𝒴 : SncModel E M} {p : Refinement 𝒵 𝒴} {k : 𝒵.ι} {i : 𝒴.ι}
    (h : 𝒴.comp i ⊆ closure (p.goodSet k i)) {g : M → ℂ → ℝ} {κ : ℝ}
    (hg : ∀ x ∈ 𝒵.regularPart k, 𝒵.HasGrowth g κ x) :
    𝒴.regularPart i ⊆ closure ({q | 𝒴.HasGrowth g κ q} ∩ 𝒴.regularPart i) := by
  refine fun q hq => closure_mono ?_ (h hq.1)
  rintro _ ⟨h1, x, hx, rfl, hl, -⟩
  exact ⟨hl.hasGrowth (hg x hx), h1⟩

/-- The value of a model function at a vertex from the growth at the regular points. -/
private theorem modelFun_vertex_eq {𝒲 𝒴 : SncModel E M} {k : 𝒲.ι} {d : 𝒴.ι → ℝ} {κ : ℝ}
    (h : ∀ x ∈ 𝒲.regularPart k, 𝒲.HasGrowth (fun x l => 𝒴.divPotential d (𝒴.point x l)) κ x) :
    𝒴.modelFun d (𝒲.vertex k) = κ :=
  (congrArg EReal.toReal (value_eq_of_hasGrowth (𝒵 := 𝒲) (i := k)
    (g := fun x l => 𝒴.divPotential d (𝒴.point x l)) (κ := κ)
    (subset_closure.trans (closure_mono fun q hq => ⟨h q hq, hq⟩)))).trans (EReal.toReal_coe _)

/-- A refinement is a local isomorphism near a point at which it is one. -/
private theorem isLocIso_eventually {𝒵 𝒴 : SncModel E M} {p : Refinement 𝒵 𝒴} {x : 𝒵.Y} (h : p.IsLocIso x) :
    ∀ᶠ x' in 𝓝 x, p.IsLocIso x' := by
  have hA := 𝒵.chart_mem x
  have hB := 𝒴.chart_mem (p.map x)
  filter_upwards [(Refinement.chartJac_continuousAt hA.1 hB.1 hA.2 hB.2).eventually_ne h,
    (𝒵.chart x).open_source.mem_nhds hA.2,
    (p.holomorphic.continuous.tendsto x).eventually ((𝒴.chart (p.map x)).open_source.mem_nhds hB.2)]
    with x' h1 h2 h3
  exact (Refinement.isLocIso_iff hA.1 hB.1 h2 h3).2 h1

/-- The potential of the pulled-back divisor and the pullback of the potential have the same growth on every
refinement. -/
private theorem hasGrowth_pull {𝒲 𝒵 𝒴 : SncModel E M} (q : Refinement 𝒲 𝒵) (p : Refinement 𝒵 𝒴) (d : 𝒴.ι → ℝ)
    {x : 𝒲.Y} (hx : 𝒲.Central x) {κ : ℝ}
    (h : 𝒲.HasGrowth (fun x l => 𝒵.divPotential (fun k => 𝒵.mult k * 𝒴.modelFun d (𝒵.vertex k))
      (𝒵.point x l)) κ x) : 𝒲.HasGrowth (fun x l => 𝒴.divPotential d (𝒴.point x l)) κ x := by
  obtain ⟨θ, hθ⟩ := 𝒴.exists_isPotential_divPotential d
  obtain ⟨d'', hd⟩ := p.exists_pull_sing 𝒴.mult_pos' hθ.near_centre
  have hdd : (fun k => 𝒵.mult k * 𝒴.modelFun d (𝒵.vertex k)) = d'' := by
    funext k
    have hb : (𝒵.mult k : ℝ) ≠ 0 := by exact_mod_cast (𝒵.mult_pos' k).ne'
    have h1 : 𝒴.modelFun d (𝒵.vertex k) = d'' k / 𝒵.mult k := modelFun_vertex_eq fun q hq =>
      p.hasGrowth_of_sing hq (hd q (𝒵.comp_subset k q hq.1))
    rw [h1, mul_div_cancel₀ _ hb]
  rw [hdd] at h
  obtain ⟨θ', hθ'⟩ := 𝒵.exists_isPotential_divPotential d''
  obtain ⟨C, hC⟩ := h
  have hz : 𝒵.Central (q.map x) := q.central_map.2 hx
  obtain ⟨G, hG⟩ := hd _ hz
  obtain ⟨G', hG'⟩ := hθ'.near_centre _ hz
  have hq := q.holomorphic.continuous.tendsto x
  refine ⟨C + ((|G (q.map x)| + 1) + (|G' (q.map x)| + 1)), ?_⟩
  filter_upwards [hC, hq.eventually hG, hq.eventually hG', hq.eventually (𝒵.bounded_near G _),
    hq.eventually (𝒵.bounded_near G' _)] with y h1 h2 h3 h4 h5 h6
  have h7 : ¬𝒵.Central (q.map y) := fun h => h6 (q.central_map.1 h)
  have h8 := h1 h6
  rw [q.point_map h6, h3 h7] at h8
  have h9 : 𝒴.point (𝒲.toM y) (coordInfty (𝒲.base y)) = p.map (q.map y) := (q.comp p).point_map h6
  rw [h9, h2 h7]
  have h10 : G (q.map y) - 𝒵.logDiv d'' (q.map x) (q.map y) - κ * 𝒲.sVar y =
      (G' (q.map y) - 𝒵.logDiv d'' (q.map x) (q.map y) - κ * 𝒲.sVar y) +
        (G (q.map y) - G' (q.map y)) := by ring
  rw [h10]
  exact (abs_add_le _ _).trans (add_le_add h8 ((abs_sub _ _).trans (add_le_add h4 h5)))

/-- A divisorial point of a model is a vertex of every refinement: the strict transform of the component has the
same values and the same log discrepancy. -/
theorem Refinement.exists_strict (h : Published.CommonRefinement E M) {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴)
    (i : 𝒴.ι) :
    ∃ k : 𝒵.ι, 𝒵.mult k = 𝒴.mult i ∧ (𝒵.vertex k).logDisc = (𝒴.vertex i).logDisc ∧
      ∀ (𝒲 : SncModel E M) (d : 𝒲.ι → ℝ), 𝒲.modelFun d (𝒵.vertex k) = 𝒲.modelFun d (𝒴.vertex i) := by
  obtain ⟨k, hk⟩ := p.exists_isStrict i
  obtain ⟨b, hb⟩ := (𝒴.comp_connected i).nonempty
  obtain ⟨_, hyi, x, hx, rfl, hl, hm⟩ := closure_nonempty_iff.1 ⟨b, hk hb⟩
  refine ⟨k, hm, hl.logDisc_eq hx hyi hm, fun 𝒲 d => ?_⟩
  -- the growth on a common refinement of `𝒵` and `𝒲`
  obtain ⟨𝒱, ⟨q⟩, ⟨r⟩⟩ := h 𝒵 𝒲
  obtain ⟨c, hc⟩ := r.exists_hasGrowth
  obtain ⟨j, hj⟩ := q.exists_isStrict k
  obtain ⟨j', hj'⟩ := (q.comp p).exists_isStrict i
  have h1 := value_of_goodSet hj (hc d j)
  have h2 := value_of_goodSet hj' (hc d j')
  -- the two growths agree near the point `x`
  obtain ⟨x', ⟨hx', hx'r⟩, hx'l⟩ : ∃ x', (𝒵.HasGrowth (fun x l => 𝒲.divPotential d (𝒲.point x l))
      ((∑ i, c j i * d i) / 𝒱.mult j) x' ∧ x' ∈ 𝒵.regularPart k) ∧ p.IsLocIso x' ∧
        p.map x' ∈ 𝒴.regularPart i := by
    have h3 : ∀ᶠ x' in 𝓝 x, 𝒵.Central x' → p.map x' ∈ 𝒴.regularPart i := by
      filter_upwards [(p.holomorphic.continuous.tendsto x).eventually
        ((𝒴.chart (p.map x)).open_source.mem_nhds (𝒴.chart_mem _).2)] with x' h4 h5
      exact 𝒴.mem_regularPart_of_chart hyi (p.central_map.2 h5) h4
    obtain ⟨x', ⟨h4, h5⟩, h6⟩ := mem_closure_iff_nhds.1 (h1 hx) _ ((isLocIso_eventually hl).and h3)
    exact ⟨x', h6, h4, h5 (𝒵.comp_subset k _ h6.2.1)⟩
  have h3 := hx'l.1.hasGrowth hx'
  obtain ⟨y, h4, h5, h6⟩ := mem_closure_iff_nhds.1 (h2 hx'l.2) _ h3.eventually
  have h5' : 𝒴.HasGrowth (fun x l => 𝒲.divPotential d (𝒲.point x l))
    ((∑ i, c j' i * d i) / 𝒱.mult j') y := h5
  have h7 := HasGrowth.unique (𝒴.comp_subset i y h6.1) h4 h5'
  have h8 := value_eq_of_hasGrowth h1
  have h9 := value_eq_of_hasGrowth h2
  rw [← h7] at h9
  exact congrArg EReal.toReal (h8.trans h9.symm)

/-- The rules for model functions. -/
theorem modelFunctions (h : Published.CommonRefinement E M) : Published.ModelFunctions E M := by
  -- the vertices of a refinement
  have key : ∀ (𝒴 : SncModel E M) (v : DivPoint E M), ∃ (𝒲 : SncModel E M) (_ : Refinement 𝒲 𝒴) (k : 𝒲.ι),
      (𝒲.vertex k).logDisc = v.logDisc ∧ ∀ (𝒳 : SncModel E M) d, 𝒳.modelFun d (𝒲.vertex k) = 𝒳.modelFun d v := by
    rintro 𝒴 ⟨Z, i⟩
    obtain ⟨𝒲, ⟨p⟩, ⟨q⟩⟩ := h Z 𝒴
    obtain ⟨k, -, h1, h2⟩ := p.exists_strict h i
    exact ⟨𝒲, q, k, h1, h2⟩
  have hpos : ∀ (𝒴 : SncModel E M) i, (0 : ℝ) < 𝒴.mult i := fun 𝒴 i => by exact_mod_cast 𝒴.mult_pos' i
  have hval : ∀ (𝒴 : SncModel E M) (v : DivPoint E M), ∃ (c : 𝒴.ι → ℕ) (b : ℝ), 0 < b ∧
      ∑ i, (c i : ℝ) * 𝒴.mult i = b ∧ ∀ d, 𝒴.modelFun d v = (∑ i, c i * d i) / b := by
    intro 𝒴 v
    obtain ⟨𝒲, q, k, -, h2⟩ := key 𝒴 v
    obtain ⟨c, hc1, hc2⟩ := q.exists_orders
    exact ⟨c k, 𝒲.mult k, hpos 𝒲 k, by exact_mod_cast hc1 k, fun d => by rw [← h2, hc2]⟩
  have hvertex : ∀ (𝒴 : SncModel E M) d i, 𝒴.modelFun d (𝒴.vertex i) = d i / 𝒴.mult i := by
    intro 𝒴 d i
    exact modelFun_vertex_eq fun q hq => Refinement.hasGrowth_self 𝒴 d hq
  have hmono : ∀ (𝒴 : SncModel E M) d d', d ≤ d' → ∀ v, 𝒴.modelFun d v ≤ 𝒴.modelFun d' v := by
    intro 𝒴 d d' hd v
    obtain ⟨c, b, hb, -, h2⟩ := hval 𝒴 v
    rw [h2, h2]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hd i) (Nat.cast_nonneg _)) hb.le
  -- the pullback of a divisor to a refinement
  have hpull : ∀ {𝒵 𝒴 : SncModel E M}, Refinement 𝒵 𝒴 → ∀ d,
      𝒵.modelFun (fun k => 𝒵.mult k * 𝒴.modelFun d (𝒵.vertex k)) = 𝒴.modelFun d := by
    intro 𝒵 𝒴 p d
    funext v
    obtain ⟨𝒲, q, k, -, h2⟩ := key 𝒵 v
    obtain ⟨c, hc⟩ := q.exists_hasGrowth
    have h3 := hc (fun k => 𝒵.mult k * 𝒴.modelFun d (𝒵.vertex k)) k
    rw [← h2, ← h2]
    exact (modelFun_vertex_eq h3).trans (modelFun_vertex_eq fun x hx =>
      hasGrowth_pull q p d (𝒲.comp_subset k x hx.1) (h3 x hx)).symm
  have hlog : ∀ (𝒴 : SncModel E M) v, 𝒴.modelFun 𝒴.logCanonical v ≤ v.logDisc := by
    intro 𝒴 v
    obtain ⟨𝒲, q, k, h1, h2⟩ := key 𝒴 v
    rw [← h2, ← h1]
    exact q.logCanonical_le_logDisc k
  refine ⟨fun 𝒴 d d' => ?_, fun 𝒴 a d => ?_, hvertex, fun 𝒴 => 𝒴.mult_pos', hmono, fun 𝒴 v => ?_, fun 𝒴 𝒴' => ?_, hlog⟩
  · funext v
    obtain ⟨c, b, hb, -, h2⟩ := hval 𝒴 v
    simp only [Pi.add_apply, h2, mul_add, Finset.sum_add_distrib, add_div]
  · funext v
    obtain ⟨c, b, hb, -, h2⟩ := hval 𝒴 v
    simp only [Pi.smul_apply, h2, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, mul_div_assoc]
  · obtain ⟨c, b, hb, h1, h2⟩ := hval 𝒴 v
    rw [h2, h1, div_self hb.ne']
  · obtain ⟨𝒵, ⟨p⟩, ⟨p'⟩⟩ := h 𝒴 𝒴'
    refine ⟨𝒵, fun d => ⟨_, hpull p d⟩, fun d => ⟨_, hpull p' d⟩, fun v => ?_⟩
    rw [← hpull p]
    refine hmono 𝒵 _ _ (fun k => ?_) v
    exact mul_le_mul_of_nonneg_left (p.logCanonical_le_logDisc k) (hpos 𝒵 k).le

end WeightedYTD
