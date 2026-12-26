/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelOrders
import WeightedYTD.Derived.LocusDivisorPull
import WeightedYTD.Derived.ModelCanonicalDet
import WeightedYTD.Derived.ModelCanonicalOrders
import all WeightedYTD.Proofs.TorusLift
import all WeightedYTD.Derived.LocusDivisorPull
import all WeightedYTD.Derived.ModelCanonicalOrders

/-!
# Log discrepancies under refinements

A simple normal crossing pair is log canonical.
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

open SncModel Asymptotics

/-- The Jacobian of the finer model, times the local equation of the component, is divisible by the pullback of the
Jacobian of the coarser model times the local equations of all components. -/
private theorem Refinement.jacobian_mul_isBigO {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴) {k : 𝒵.ι} {q : 𝒵.Y}
    (hq : q ∈ 𝒵.regularPart k) {m : 𝒴.ι → ℕ} {u : 𝒴.Y → ℂ} (hu : ContinuousAt u (p.map q))
    (hm : ∀ᶠ z in 𝓝 (p.map q), mc_J 𝒴 (𝒴.chart (p.map q)) (chartAt E (𝒴.toM (p.map q)))
      (fun y => coordZero (𝒴.base y)) z = u z * 𝒴.monomial m (p.map q) z) :
    (fun y => mc_J 𝒵 (𝒵.chart q) (chartAt E (𝒵.toM q)) (fun y => coordZero (𝒵.base y)) y * 𝒵.localEqn q k y)
      =O[𝓝 q] fun y => 𝒴.monomial (fun i => m i + 1) (p.map q) (p.map y) := by
  classical
  have hc : 𝒵.Central q := 𝒵.comp_subset k q hq.1
  have hc' : 𝒴.Central (p.map q) := p.central_map.2 hc
  have htoM : ∀ y, 𝒴.toM (p.map y) = 𝒵.toM y := fun y => congrFun p.toM_map y
  set A := 𝒵.chart q with hA
  set A' := 𝒴.chart (p.map q) with hA'
  have hAm := (𝒵.chart_mem q).1
  have hAm' := (𝒴.chart_mem (p.map q)).1
  have hqA : q ∈ A.source := (𝒵.chart_mem q).2
  have hqA' : p.map q ∈ A'.source := (𝒴.chart_mem (p.map q)).2
  have hpc : Tendsto p.map (𝓝 q) (𝓝 (p.map q)) := p.holomorphic.continuous.tendsto q
  let P : E × ℂ → E × ℂ := fun x => A' (p.map (A.symm x))
  have hsymm : ∀ {y}, y ∈ A.source → Tendsto A.symm (𝓝 (A y)) (𝓝 y) := fun {y} hy => by
    have h := (A.continuousAt_symm (A.map_source hy)).tendsto
    rwa [A.left_inv hy] at h
  have hP : ∀ {y}, y ∈ A.source → p.map y ∈ A'.source → ContDiffAt ℂ ∞ P (A y) := fun {y} hy hy' => by
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun z => A' (p.map z)) (A.symm (A y)) := by
      rw [A.left_inv hy]
      exact ContMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hAm' hy') p.holomorphic.contMDiffAt
    exact (h1.comp (A y) (mc_symm_contMDiffAt hAm hy)).contDiffAt
  have hnear : ∀ᶠ y in 𝓝 q, y ∈ A.source ∧ p.map y ∈ A'.source :=
    Filter.Eventually.and (A.open_source.mem_nhds hqA) (hpc.eventually (A'.open_source.mem_nhds hqA'))
  -- the chain rule
  have hchain : ∀ᶠ y in 𝓝 q, mc_J 𝒵 A (chartAt E (𝒵.toM q)) (fun y => coordZero (𝒵.base y)) y =
      mc_J 𝒴 A' (chartAt E (𝒴.toM (p.map q))) (fun y => coordZero (𝒴.base y)) (p.map y) *
        (fderiv ℂ P (A y)).det := by
    filter_upwards [hnear, hpc.eventually (mc_eventually_base 𝒴 hc'),
      hpc.eventually (mc_eventually_toM 𝒴 (p.map q))] with y h1 h2 h3
    have hPy : P (A y) = A' (p.map y) := by simp only [P, A.left_inv h1.1]
    have d1 := ((mc_W_contDiffAt 𝒴 hAm' (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞)
      (𝒴.toM (p.map q))) h1.2 h3 (mc_tau_holo 𝒴 h2)).differentiableAt (by simp)).hasFDerivAt
    have d2 := HasFDerivAt.comp (A y) (hPy ▸ d1) ((hP h1.1 h1.2).differentiableAt (by simp)).hasFDerivAt
    have h4 : mc_W 𝒵 A (chartAt E (𝒵.toM q)) (fun y => coordZero (𝒵.base y)) =ᶠ[𝓝 (A y)]
        mc_W 𝒴 A' (chartAt E (𝒴.toM (p.map q))) (fun y => coordZero (𝒴.base y)) ∘ P := by
      filter_upwards [(hsymm h1.1).eventually ((p.holomorphic.continuous.tendsto y).eventually
        (A'.open_source.mem_nhds h1.2))] with x hx
      simp only [mc_W, Function.comp_apply, P, A'.left_inv hx, htoM, p.base_map]
    unfold mc_J
    rw [(d2.congr_of_eventuallyEq h4).fderiv, mc_det_comp, hPy]
  -- the pulled-back local equations
  choose a v hv hv0 hfac using fun j => p.exists_ord 𝒴.mult_pos' hc j
  choose w hw using fun i : 𝒴.ι => 𝒴.exists_dir hc' fun j => if j = i then 1 else 0
  obtain ⟨w₀, hw₀⟩ := 𝒵.exists_dir hc fun _ => 1
  let S : Finset 𝒴.ι := Finset.univ.filter fun i => p.map q ∈ 𝒴.comp i
  have hS : ∀ {i}, i ∈ S ↔ p.map q ∈ 𝒴.comp i := fun {i} => by simp [S]
  have hbig := isBigO_det_fderiv_mul (P := P) (x₀ := A q) (y₀ := A' (p.map q)) (hP hqA hqA') S
    (e := fun i => 𝒴.eqn (p.map q) i) (w := w)
    (fun i hi => by rw [hw i i (hS.1 hi), if_pos rfl])
    (fun i hi j _ hij => by rw [hw j i (hS.1 hi), if_neg hij])
    (l := 𝒵.eqn q k) (w₀ := w₀) (hw₀ k hq.1) (U := fun i x => v i (A.symm x)) (c := fun i => a i k)
    (fun i _ => by
      have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (v i) (A.symm (A q)) := by
        rw [A.left_inv hqA]
        exact (hv i).self_of_nhds
      exact (h1.comp (A q) (mc_symm_contMDiffAt hAm hqA)).contDiffAt)
    (fun i _ => by
      rw [A.left_inv hqA]
      exact hv0 i)
    (fun i hi => by
      filter_upwards [(hsymm hqA).eventually (hfac i), A.open_target.mem_nhds (A.map_source hqA)]
        with x h1 h2
      rw [mc_monomial_regular 𝒵 hq] at h1
      simpa only [localEqn, hS.1 hi, hq.1, if_true, ← hA, ← hA', A.right_inv h2] using h1)
  have hbig' := hbig.comp_tendsto (A.continuousAt hqA)
  have hu' : (fun y => u (p.map y) * 𝒴.monomial m (p.map q) (p.map y)) =O[𝓝 q]
      fun y => 𝒴.monomial m (p.map q) (p.map y) := by
    have h1 : ContinuousAt (fun y => u (p.map y)) q := ContinuousAt.comp (g := u) hu hpc
    refine ((h1.isBigO_one ℂ).mul (isBigO_refl (fun y => 𝒴.monomial m (p.map q) (p.map y)) (𝓝 q))).congr'
      EventuallyEq.rfl (Eventually.of_forall fun y => one_mul _)
  refine (hu'.mul hbig').congr' ?_ ?_
  · filter_upwards [hchain, hpc.eventually hm] with y h1 h2
    rw [h1, h2, Function.comp_apply]
    simp only [localEqn, hq.1, if_true, ← hA]
    ring
  · filter_upwards [hnear] with y h1
    have h2 : ∏ i ∈ S, 𝒴.eqn (p.map q) i (P (A y) - A' (p.map q)) =
        ∏ i, 𝒴.localEqn (p.map q) i (p.map y) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h3 : p.map q ∈ 𝒴.comp i
      · simp only [localEqn, h3, if_true, P, A.left_inv h1.1, ← hA']
      · simp only [localEqn, h3, if_false]
    rw [Function.comp_apply, h2]
    simp only [monomial, pow_succ, Finset.prod_mul_distrib]

/-- Log canonicity of a simple normal crossing pair: the log discrepancy of a component of a refinement is at least
the value of the function that is affine on the faces. -/
theorem Refinement.logCanonical_le_logDisc {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴) (k : 𝒵.ι) :
    𝒴.modelFun 𝒴.logCanonical (𝒵.vertex k) ≤ (𝒵.vertex k).logDisc := by
  obtain ⟨m, hm, hdisc⟩ := mc_exists_orders 𝒴
  obtain ⟨m', hm', hdisc'⟩ := mc_exists_orders 𝒵
  have hb : (0 : ℝ) < 𝒵.mult k := by exact_mod_cast 𝒵.mult_pos' k
  have hc : ∀ q ∈ 𝒵.regularPart k, 𝒵.Central q := fun q hq => 𝒵.comp_subset k q hq.1
  have hκ : (𝒵.vertex k).logDisc = (m' k + 1) / 𝒵.mult k - 1 := by
    have h1 := hdisc' k
    field_simp
    linarith
  let g : 𝒵.Y → ℝ := fun y => 𝒴.divPotential 𝒴.logCanonical (p.map y)
  -- the potential near a regular point
  have hg : ∀ q ∈ 𝒵.regularPart k, ∃ B : ℝ, ∀ᶠ y in 𝓝 q, ¬𝒵.Central y →
      -B - 𝒵.sVar y ≤ g y ∧ g y ≤ B + (𝒵.vertex k).logDisc * 𝒵.sVar y := by
    intro q hq
    have hcq := hc q hq
    have hcq' : 𝒴.Central (p.map q) := p.central_map.2 hcq
    have hpc : Tendsto p.map (𝓝 q) (𝓝 (p.map q)) := p.holomorphic.continuous.tendsto q
    obtain ⟨u, hu, -, hfac⟩ := hm _ hcq'
    obtain ⟨u', hu', hu0', hfac'⟩ := hm' q hcq
    obtain ⟨θ, hθ⟩ := 𝒴.exists_isPotential_divPotential 𝒴.logCanonical
    obtain ⟨G, hG⟩ := hθ.near_centre _ hcq'
    obtain ⟨C, hC, hbig⟩ := (p.jacobian_mul_isBigO hq hu.self_of_nhds.continuousAt hfac).exists_pos
    have hpos : 0 < ‖u' q‖ := norm_pos_iff.2 hu0'
    have h1 : ∀ᶠ y in 𝓝 q, ‖u' q‖ / 2 < ‖u' y‖ :=
      hu'.self_of_nhds.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hpos))
    have h2 : ∀ᶠ y in 𝓝 q, |G (p.map y)| < |G (p.map q)| + 1 :=
      hpc.eventually (G.contMDiff.continuous.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one _)))
    set Q : 𝒵.Y → ℂ := fun y => 𝒴.monomial (fun i => m i + 1) (p.map q) (p.map y) with hQ
    have h3 : ∀ᶠ y in 𝓝 q, ‖Q y‖ < ‖Q q‖ + 1 := by
      have h4 := (𝒴.monomial_holomorphic (fun i => m i + 1) (p.map q)).self_of_nhds.continuousAt
      exact (ContinuousAt.comp (f := p.map) h4 hpc).norm.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨|G (p.map q)| + 1 + |Real.log (‖Q q‖ + 1)| + |Real.log C - Real.log (‖u' q‖ / 2)|, ?_⟩
    filter_upwards [h1, h2, h3, hbig.bound, hfac', hpc.eventually hG,
      (𝒵.chart q).open_source.mem_nhds (𝒵.chart_mem q).2,
      hpc.eventually ((𝒴.chart (p.map q)).open_source.mem_nhds (𝒴.chart_mem (p.map q)).2)]
      with y k1 k2 k3 k4 k5 k6 k7 k8 hy
    have hy' : ¬𝒴.Central (p.map y) := fun h => hy (p.central_map.1 h)
    have hl : 𝒵.localEqn q k y ≠ 0 := 𝒵.localEqn_ne_zero' hcq k k7 hy
    have hQ0 : 0 < ‖Q y‖ := norm_pos_iff.2 (𝒴.monomial_ne_zero _ hcq' k8 hy')
    -- the variable `s`
    have hs : 𝒵.sVar y = -(𝒵.mult k * Real.log ‖𝒵.localEqn q k y‖) := by
      rw [sVar_eq, 𝒵.base_eq_monomial hcq k7, mc_monomial_regular 𝒵 hq, norm_pow, Real.log_pow]
    have hs' : 𝒴.logDiv (fun i => (𝒴.mult i : ℝ)) (p.map q) (p.map y) = -𝒵.sVar y := by
      rw [← 𝒴.log_monomial _ hcq' k8 hy', ← 𝒴.base_eq_monomial hcq' k8, p.base_map, sVar_eq, neg_neg]
    have hgy : g y = G (p.map y) - Real.log ‖Q y‖ - 𝒵.sVar y := by
      have h4 : 𝒴.logCanonical = fun i => ((m i + 1 : ℕ) : ℝ) - (𝒴.mult i : ℝ) := by
        funext i
        rw [logCanonical, hdisc i]
        push_cast
        ring
      have h5 : 𝒴.logDiv 𝒴.logCanonical (p.map q) (p.map y) = Real.log ‖Q y‖ + 𝒵.sVar y := by
        rw [h4, 𝒴.logDiv_sub, hs', hQ, 𝒴.log_monomial _ hcq' k8 hy']
        ring
      change 𝒴.divPotential _ (p.map y) = _
      rw [k6 hy', h5]
      ring
    obtain ⟨g1, g2⟩ := abs_lt.1 k2
    have hB1 := le_abs_self (Real.log (‖Q q‖ + 1))
    have hB2 := le_abs_self (Real.log C - Real.log (‖u' q‖ / 2))
    have hB3 := abs_nonneg (Real.log (‖Q q‖ + 1))
    have hB4 := abs_nonneg (Real.log C - Real.log (‖u' q‖ / 2))
    constructor
    · have h4 := Real.log_le_log hQ0 k3.le
      rw [hgy]
      linarith
    · have hl0 : 0 < ‖𝒵.localEqn q k y‖ := norm_pos_iff.2 hl
      have h4 : ‖u' q‖ / 2 * ‖𝒵.localEqn q k y‖ ^ (m' k + 1) ≤ C * ‖Q y‖ := by
        refine le_trans ?_ k4
        rw [k5, mc_monomial_regular 𝒵 hq, norm_mul, norm_mul, norm_pow, mul_assoc, ← pow_succ]
        gcongr
      have h5 := Real.log_le_log (by positivity) h4
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul hC.ne' hQ0.ne'] at h5
      have h6 : (𝒵.vertex k).logDisc * 𝒵.sVar y =
          -(((m' k + 1 : ℕ) : ℝ) * Real.log ‖𝒵.localEqn q k y‖) - 𝒵.sVar y := by
        rw [hκ, sub_mul, one_mul, hs]
        push_cast
        field_simp
      rw [hgy, h6]
      linarith
  -- the upper limits at the regular points
  have hval : ∀ y, ¬𝒵.Central y → 𝒴.divPotential 𝒴.logCanonical
      (𝒴.point (𝒵.toM y) (coordInfty (𝒵.base y))) = g y := fun y hy => by
    change _ = 𝒴.divPotential _ (p.map y)
    rw [← p.map_point, 𝒵.point_eq y hy]
  have hup : ∀ q ∈ 𝒵.regularPart k, limsup (fun y => (𝒴.divPotential 𝒴.logCanonical
      (𝒴.point (𝒵.toM y) (coordInfty (𝒵.base y))) : EReal) / (Real.log ‖coordInfty (𝒵.base y)‖ : EReal))
        (𝓝[{y | ¬𝒵.Central y}] q) ≤ ((𝒵.vertex k).logDisc : EReal) := fun q hq => by
    obtain ⟨B, hB⟩ := hg q hq
    refine limsup_le_of_bound (hc q hq) (C := B) ?_
    filter_upwards [hB] with y h1 h2 h3
    rw [hval y h2]
    change _ / ((𝒵.sVar y : ℝ) : EReal) ≤ _
    rw [← EReal.coe_div]
    refine EReal.coe_le_coe_iff.2 ?_
    rw [div_le_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
    linarith [(h1 h2).2]
  have hlow : ∀ q ∈ 𝒵.regularPart k, ((-1 : ℝ) : EReal) ≤ limsup (fun y => (𝒴.divPotential 𝒴.logCanonical
      (𝒴.point (𝒵.toM y) (coordInfty (𝒵.base y))) : EReal) / (Real.log ‖coordInfty (𝒵.base y)‖ : EReal))
        (𝓝[{y | ¬𝒵.Central y}] q) := fun q hq => by
    obtain ⟨B, hB⟩ := hg q hq
    refine le_limsup_of_bound (hc q hq) (C := -B) ?_
    filter_upwards [hB] with y h1 h2 h3
    rw [hval y h2]
    change _ ≤ _ / ((𝒵.sVar y : ℝ) : EReal)
    rw [← EReal.coe_div]
    refine EReal.coe_le_coe_iff.2 ?_
    rw [le_div_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
    linarith [(h1 h2).1]
  -- the value
  obtain ⟨q₀, hq₀⟩ := 𝒵.regularPart_nonempty k
  refine (EReal.toReal_le_toReal (y := ((𝒵.vertex k).logDisc : EReal)) ?_ ?_ (EReal.coe_ne_top _)).trans_eq
    (EReal.toReal_coe _)
  · refine iInf_le_of_le Set.univ (iInf_le_of_le isOpen_univ (iInf_le_of_le ?_ ?_))
    · rw [Set.univ_inter]
      exact subset_closure
    · exact iSup₂_le fun q hq => hup q hq.2
  · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-1)) ?_
    refine le_iInf fun O => le_iInf fun _ => le_iInf fun hcl => ?_
    obtain ⟨q, hq⟩ : (O ∩ 𝒵.regularPart k).Nonempty := closure_nonempty_iff.1 ⟨q₀, hcl hq₀⟩
    exact le_iSup₂_of_le q hq (hlow q hq.2)

end WeightedYTD
