/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelChart
public import WeightedYTD.Derived.ModelSlice
import all WeightedYTD.Derived.ModelChart
import all WeightedYTD.Derived.ModelJacobian
import all WeightedYTD.Proofs.TorusLift
import all WeightedYTD.Derived.PrincipalOrder

/-!
# Refinements near a component

If a refinement `p` maps a component `E_k` locally isomorphically to a component `E_i` near a regular point, then `p` is
a local isomorphism at the regular points of `E_k` near by, because it is injective off the central fibre.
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

namespace SncModel

variable (𝒴 : SncModel E M)

/-- Every central point lies on a component. -/
theorem exists_mem_comp {q : 𝒴.Y} (hq : 𝒴.Central q) : ∃ i, q ∈ 𝒴.comp i := by
  have h1 := (mj_central_iff 𝒴 hq (𝒴.chart_mem q).2).1 hq
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
  refine ⟨i, (mj_loc_zero_iff 𝒴 hq i (𝒴.chart_mem q).2).1 ?_⟩
  by_contra h
  exact pow_ne_zero _ h hi

theorem isClosed_comp (i : 𝒴.ι) : IsClosed (𝒴.comp i) := by
  refine isClosed_iff_clusterPt.2 fun q hq => ?_
  rw [← mem_closure_iff_clusterPt] at hq
  have hc : 𝒴.Central q := by
    have h1 : closure (𝒴.comp i) ⊆ {y | 𝒴.Central y} :=
      closure_minimal (fun y hy => 𝒴.comp_subset i y hy) 𝒴.isClosed_central'
    exact h1 hq
  obtain ⟨q', h1, h2⟩ := mem_closure_iff_nhds.1 hq _ ((𝒴.chart q).open_source.mem_nhds (𝒴.chart_mem q).2)
  exact ((𝒴.mem_comp_iff q hc i q' h1).1 h2).1

/-- The regular points of a component are dense in it. -/
theorem frequently_regularPart {q : 𝒴.Y} {j : 𝒴.ι} (hj : q ∈ 𝒴.comp j) : ∃ᶠ r in 𝓝 q, r ∈ 𝒴.regularPart j := by
  classical
  have hc := 𝒴.comp_subset j q hj
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun k => if k = j then 0 else 1
  have ht : Tendsto (fun t : ℂ => 𝒴.pt q (t • w)) (𝓝[≠] 0) (𝓝 q) :=
    ((𝒴.pt_tendsto q).comp (line_tendsto w)).mono_left nhdsWithin_le_nhds
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [((line_tendsto w).eventually ((𝒴.eventually_pt q).and
    (𝒴.eventually_localEqn_pt q))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3
  have h3' : t ≠ 0 := h3
  refine ⟨?_, fun k hk hk' => ?_⟩
  · rw [← 𝒴.localEqn_eq_zero_iff hc j h2.1.1, h2.2 j hj, map_smul, hw j hj]
    simp
  · rw [← 𝒴.localEqn_eq_zero_iff hc k h2.1.1] at hk'
    by_cases hqk : q ∈ 𝒴.comp k
    · rw [h2.2 k hqk, map_smul, hw k hqk] at hk'
      simp [hk] at hk'
      exact h3' hk'
    · simp [localEqn, hqk] at hk'

/-- A central point in the chart at a regular point of a component is a regular point of the component. -/
theorem mem_regularPart_of_chart {a q : 𝒴.Y} {i : 𝒴.ι} (ha : a ∈ 𝒴.regularPart i) (hq : 𝒴.Central q)
    (hs : q ∈ (𝒴.chart a).source) : q ∈ 𝒴.regularPart i := by
  have hc := 𝒴.comp_subset i a ha.1
  refine regularPart_near ha hs ((mj_loc_zero_iff 𝒴 hc i hs).1 ?_)
  have h1 := mj_coordZero 𝒴 hc hs
  rw [mj_monomial_regular 𝒴 ha, show 𝒴.base q = ((0 : ℂ) : OnePoint ℂ) from hq] at h1
  by_contra h
  exact pow_ne_zero _ h h1.symm

/-- The local equation of a component is the linear equation in the chart. -/
theorem localEqn_apply {a : 𝒴.Y} {i : 𝒴.ι} (ha : a ∈ 𝒴.comp i) (q : 𝒴.Y) :
    𝒴.localEqn a i q = 𝒴.eqn a i (𝒴.chart a q - 𝒴.chart a a) := by simp [localEqn, ha]

end SncModel

private theorem analyticAt_symm {𝒵 : SncModel E M} {A : OpenPartialHomeomorph 𝒵.Y (E × ℂ)}
    (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒵.Y) {x : 𝒵.Y} (hx : x ∈ A.source) {F : 𝒵.Y → ℂ}
    (hF : IsHolomorphicNear (F := E × ℂ) F x) : AnalyticAt ℂ (fun w => F (A.symm w)) (A x) := by
  have h0 : Tendsto A.symm (𝓝 (A x)) (𝓝 x) := by
    have h1 := (A.continuousAt_symm (A.map_source hx)).tendsto
    rwa [A.left_inv hx] at h1
  have h1 : ∀ᶠ w in 𝓝 (A x), DifferentiableAt ℂ (fun w => F (A.symm w)) w := by
    filter_upwards [h0.eventually hF, A.open_target.mem_nhds (A.map_source hx)] with w h2 h3
    exact (ContMDiffAt.comp w h2 (contMDiffAt_symm_of_mem_maximalAtlas hA h3)).contDiffAt.differentiableAt
      (by simp)
  exact DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {w | DifferentiableAt ℂ (fun w => F (A.symm w)) w}) (fun w hw => hw.differentiableWithinAt) h1

namespace Refinement

variable [T2Space M] {𝒵 𝒴 : SncModel E M} {p : Refinement 𝒵 𝒴}

/-- A refinement is injective off the central fibre. -/
theorem eq_of_map_eq (p : Refinement 𝒵 𝒴) {x x' : 𝒵.Y} (hx : ¬𝒵.Central x) (hx' : ¬𝒵.Central x')
    (h : p.map x = p.map x') : x = x' := by
  have h1 : 𝒵.toM x = 𝒵.toM x' := by
    rw [← congrFun p.toM_map x, ← congrFun p.toM_map x', Function.comp_apply, Function.comp_apply, h]
  have h2 : 𝒵.base x = 𝒵.base x' := by rw [← p.base_map x, ← p.base_map x', h]
  rw [← 𝒵.point_eq x hx, ← 𝒵.point_eq x' hx', h1, h2]

/-- If the derivative of the refinement along the component `E_k` is injective at a regular point that is mapped to a
regular point, then the refinement is a local isomorphism there. -/
theorem isLocIso_of_slice {k : 𝒵.ι} {i : 𝒴.ι} {y x : 𝒵.Y} {a : 𝒴.Y} (hy : y ∈ 𝒵.comp k)
    (ha : a ∈ 𝒴.regularPart i) (hx : x ∈ 𝒵.regularPart k) (hxs : x ∈ (𝒵.chart y).source)
    (hpx : p.map x ∈ (𝒴.chart a).source)
    (hker : ∀ ξ, 𝒵.eqn y k ξ = 0 →
      fderiv ℂ (p.chartMap (𝒵.chart y) (𝒴.chart a)) (𝒵.chart y x) ξ = 0 → ξ = 0) :
    p.IsLocIso x ∧ 𝒵.mult k = 𝒴.mult i := by
  classical
  have hyc := 𝒵.comp_subset k y hy
  have hac := 𝒴.comp_subset i a ha.1
  have hxc := 𝒵.comp_subset k x hx.1
  let A := 𝒵.chart y
  let B := 𝒴.chart a
  have hA := (𝒵.chart_mem y).1
  have hB := (𝒴.chart_mem a).1
  obtain ⟨w, hw⟩ := 𝒵.exists_dir hyc fun _ => 1
  obtain ⟨e, he⟩ := 𝒴.exists_dir hac fun _ => 1
  have hpr : p.map x ∈ 𝒴.regularPart i :=
    𝒴.mem_regularPart_of_chart ha (p.central_map.2 hxc) hpx
  have hx0 : 𝒵.eqn y k (A x - A y) = 0 := ((𝒵.mem_comp_iff y hyc k x hxs).1 hx.1).2
  have hpx0 : 𝒴.eqn a i (B (p.map x) - B a) = 0 := ((𝒴.mem_comp_iff a hac i _ hpx).1 hpr.1).2
  let n : 𝒵.ι → ℕ := Function.update 𝒵.mult k 0
  let U : E × ℂ → ℂ := fun v => 𝒵.monomial n y (A.symm (A x + v))
  let P : E × ℂ → E × ℂ := fun v => p.chartMap A B (A x + v) - B (p.map x)
  have hadd : AnalyticAt ℂ (fun v : E × ℂ => A x + v) 0 := analyticAt_const.add analyticAt_id
  have hR := chartMap_analyticAt (p := p) hA hB hxs hpx
  have hR0 : AnalyticAt ℂ (p.chartMap A B) (A x + 0) := by rwa [add_zero]
  have hP : AnalyticAt ℂ P 0 := (AnalyticAt.comp (g := p.chartMap A B) hR0 hadd).sub analyticAt_const
  have hPd : fderiv ℂ P 0 = fderiv ℂ (p.chartMap A B) (A x) := by
    have h1 : HasFDerivAt (fun v : E × ℂ => A x + v) (ContinuousLinearMap.id ℂ (E × ℂ)) 0 :=
      (hasFDerivAt_id (0 : E × ℂ)).const_add (A x)
    have h2 : HasFDerivAt P ((fderiv ℂ (p.chartMap A B) (A x + 0)).comp (ContinuousLinearMap.id ℂ _)) 0 :=
      (hR0.differentiableAt.hasFDerivAt.comp (0 : E × ℂ) h1).sub_const _
    rw [h2.fderiv, add_zero, ContinuousLinearMap.comp_id]
  have hUh : IsHolomorphicNear (F := E × ℂ) (𝒵.monomial n y) x := by
    filter_upwards [A.open_source.mem_nhds hxs] with q hq
    exact contMDiffAt_finsetProd fun j _ => (mj_loc_holo 𝒵 y j hq).pow (n j)
  have hU : AnalyticAt ℂ U 0 := by
    refine AnalyticAt.comp (g := fun w => 𝒵.monomial n y (A.symm w)) ?_ hadd
    rw [add_zero]
    exact analyticAt_symm hA hxs hUh
  have hU0 : U 0 ≠ 0 := by
    simp only [U, add_zero, A.left_inv hxs]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    by_cases hj : j = k
    · subst hj
      simp [n]
    · exact pow_ne_zero _ fun h => hx.2 j hj ((mj_loc_zero_iff 𝒵 hyc j hxs).1 h)
  -- the points near `x`
  have hsymm : Tendsto (fun v => A.symm (A x + v)) (𝓝 0) (𝓝 x) := by
    have h1 := (A.continuousAt_symm (A.map_source hxs)).tendsto
    rw [A.left_inv hxs] at h1
    refine h1.comp ?_
    have h2 := hadd.continuousAt.tendsto
    rwa [add_zero] at h2
  have hnear : ∀ᶠ v in 𝓝 (0 : E × ℂ), A.symm (A x + v) ∈ A.source ∧ A (A.symm (A x + v)) = A x + v ∧
      p.map (A.symm (A x + v)) ∈ B.source := by
    have h1 : ∀ᶠ v in 𝓝 (0 : E × ℂ), A x + v ∈ A.target := by
      refine hadd.continuousAt.eventually_mem ?_
      rw [add_zero]
      exact A.open_target.mem_nhds (A.map_source hxs)
    filter_upwards [h1, ((p.holomorphic.continuous.tendsto x).comp hsymm).eventually
      (B.open_source.mem_nhds hpx)] with v h2 h3
    exact ⟨A.map_target h2, A.right_inv h2, h3⟩
  have hmon : ∀ q, 𝒵.monomial 𝒵.mult y q = 𝒵.monomial n y q * 𝒵.localEqn y k q ^ 𝒵.mult k := by
    intro q
    unfold monomial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase _ (fun j => _ ^ n j)
      (Finset.mem_univ k)]
    have h1 : ∏ j ∈ Finset.univ.erase k, 𝒵.localEqn y j q ^ n j =
        ∏ j ∈ Finset.univ.erase k, 𝒵.localEqn y j q ^ 𝒵.mult j :=
      Finset.prod_congr rfl fun j hj => by simp [n, Finset.ne_of_mem_erase hj]
    rw [h1]
    simp [n, mul_comm]
  have hbase : ∀ᶠ v in 𝓝 (0 : E × ℂ), coordZero (𝒵.base (A.symm (A x + v))) =
      U v * 𝒵.eqn y k v ^ 𝒵.mult k := by
    filter_upwards [hnear] with v hv
    rw [mj_coordZero 𝒵 hyc hv.1, hmon, 𝒵.localEqn_apply hy]
    change _ * (𝒵.eqn y k (A (A.symm (A x + v)) - A y)) ^ _ = _
    rw [hv.2.1, add_sub_right_comm, map_add, hx0, zero_add]
  have hfac : ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.eqn a i (P v) ^ 𝒴.mult i = U v * 𝒵.eqn y k v ^ 𝒵.mult k := by
    filter_upwards [hnear, hbase] with v hv hv'
    rw [← hv', ← p.base_map, mj_coordZero 𝒴 hac hv.2.2, mj_monomial_regular 𝒴 ha, 𝒴.localEqn_apply ha.1]
    have h1 : P v = (B (p.map (A.symm (A x + v))) - B a) - (B (p.map x) - B a) := by
      simp [P, chartMap]
    rw [h1, map_sub, hpx0, sub_zero]
  have hinj : ∃ O ∈ 𝓝 (0 : E × ℂ), ∀ v ∈ O, ∀ v' ∈ O, 𝒵.eqn y k v ≠ 0 → 𝒵.eqn y k v' ≠ 0 →
      P v = P v' → v = v' := by
    refine ⟨_, hnear.and (hbase.and (hU.continuousAt.eventually_ne hU0)), ?_⟩
    rintro v ⟨h1, h2, h3⟩ v' ⟨h1', h2', h3'⟩ h4 h4' h5
    have hnc : ∀ {v}, coordZero (𝒵.base (A.symm (A x + v))) = U v * 𝒵.eqn y k v ^ 𝒵.mult k → U v ≠ 0 →
        𝒵.eqn y k v ≠ 0 → ¬𝒵.Central (A.symm (A x + v)) := fun {v} h6 h7 h8 h9 => by
      rw [show 𝒵.base _ = ((0 : ℂ) : OnePoint ℂ) from h9] at h6
      exact mul_ne_zero h7 (pow_ne_zero _ h8) h6.symm
    have h6 : B (p.map (A.symm (A x + v))) = B (p.map (A.symm (A x + v'))) := sub_left_injective h5
    have h7 := p.eq_of_map_eq (hnc h2 h3 h4) (hnc h2' h3' h4') (B.injOn h1.2.2 h1'.2.2 h6)
    have h8 := congrArg A h7
    rw [h1.2.1, h1'.2.1] at h8
    exact add_left_cancel h8
  obtain ⟨hbij, hmult⟩ := ModelAnalytic.bijective_of_slice hP hU (hw k hy) (he i ha.1) (map_zero _)
    (𝒴.mult_pos' i) (𝒵.mult_pos' k) hU0 hfac hinj (by rw [hPd]; exact hker)
  refine ⟨(isLocIso_iff hA hB hxs hpx).2 ?_, hmult.symm⟩
  rw [hPd] at hbij
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
    (fderiv ℂ (p.chartMap A B) (A x) : (E × ℂ) →ₗ[ℂ] (E × ℂ)) hbij)).ne_zero

end Refinement

end WeightedYTD
