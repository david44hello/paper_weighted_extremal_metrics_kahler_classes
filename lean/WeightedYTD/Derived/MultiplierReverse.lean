/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Rays
public import WeightedYTD.Derived.PrincipalOrder
import WeightedYTD.Derived.MultiplierReverseJacobian
import all WeightedYTD.Proofs.TorusLift
import all WeightedYTD.Derived.PrincipalOrder

/-!
# The reverse estimate for multiplier ideals

The integrability condition is pulled back to a general point of a component of a model.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory Asymptotics
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

section Local

open SncModel

variable {𝒴 : SncModel E M} {i : 𝒴.ι}

/-- The integrability condition at a regular point `q`. If the Jacobian has at most the order `κ`, the function `f`
at most the order `m` and `U` at most the growth `a` against `s`, then `κ + m + 1 + k b a > 0`. -/
private theorem order_of_integrable {U : ℝ → M → EReal} {k : ℕ} {I : HolIdeal (E × ℂ) (ProdLine M)}
    (hI : IsMultiplierIdeal U k I) {q : 𝒴.Y} (hq : q ∈ 𝒴.regularPart i) {f : ProdLine M → ℂ}
    (hf : I.Mem (𝒴.toProd q) f) {κ m : ℕ} {a c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : ∀ᶠ p in 𝓝 q, c₁ * ‖𝒴.localEqn q i p‖ ^ κ ≤ 𝒴.jacobian q p)
    (h₂ : ∀ᶠ p in 𝓝 q, ¬𝒴.Central p → c₂ * ‖𝒴.localEqn q i p‖ ^ m ≤ ‖f (𝒴.toProd p)‖)
    (h₃ : ∀ᶠ p in 𝓝 q, ¬𝒴.Central p → U (𝒴.sVar p) (𝒴.toM p) ≤ ((a * 𝒴.sVar p : ℝ) : EReal)) :
    0 < κ + m + 1 + k * 𝒴.mult i * a := by
  by_contra hneg
  have hc : 𝒴.Central q := 𝒴.comp_subset i q hq.1
  have hτ : coordZero (𝒴.base q) = 0 := by rw [show 𝒴.base q = ((0 : ℂ) : OnePoint ℂ) from hc]; rfl
  obtain ⟨N, hN, hfin⟩ := ((hI _ _).1 hf).2 hτ
  refine hfin.ne ?_
  have hd := inDomain_self hc
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  -- the map in the coordinates centred at `q`
  let ψ : E × ℂ → E × ℂ := fun v => 𝒴.chartProd q (𝒴.chart q q + v)
  have hψ : Tendsto ψ (𝓝 0) (𝓝 ((chartAt E (𝒴.toM q) (𝒴.toM q), 0) : E × ℂ)) := by
    have h4 : ContinuousAt (fun v : E × ℂ => 𝒴.chart q q + v) 0 := by fun_prop
    have h5 := (chartProd_contDiffAt hd).continuousAt.tendsto
    rw [chartProd_chart hd.1, hτ] at h5
    refine h5.comp ?_
    simpa [ContinuousAt] using h4
  have hl1 : ∀ᶠ v : E × ℂ in 𝓝 0, ‖𝒴.eqn q i v‖ < 1 := by
    have h4 : Continuous fun v : E × ℂ => ‖𝒴.eqn q i v‖ := by fun_prop
    exact (h4.tendsto 0).eventually (gt_mem_nhds (by simp))
  have hall := (𝒴.eventually_pt q).and ((𝒴.eventually_localEqn_pt q).and ((hψ.eventually hN).and (hl1.and
    ((𝒴.pt_tendsto q).eventually (hd.eventually.and (h₁.and (h₂.and h₃)))))))
  obtain ⟨O, hOs, hO, hO0⟩ := eventually_nhds_iff.1 hall
  have hnc : ∀ v ∈ O ∩ {v | 𝒴.eqn q i v ≠ 0}, ¬𝒴.Central (𝒴.pt q v) := fun v hv => by
    obtain ⟨h4, h5, -⟩ := hOs v hv.1
    rw [not_central_iff_localEqn hq h4.1, h5 i hq.1]
    exact hv.2
  have hchart : ∀ v ∈ O, 𝒴.chart q (𝒴.pt q v) = 𝒴.chart q q + v := fun v hv => by
    have h4 := (hOs v hv).1.2.1
    rw [sub_eq_iff_eq_add] at h4
    rw [h4, add_comm]
  have hψv : ∀ v ∈ O, ψ v = (chartAt E (𝒴.toM q) (𝒴.toM (𝒴.pt q v)), coordZero (𝒴.base (𝒴.pt q v))) :=
    fun v _ => rfl
  have hback : ∀ v ∈ O, (chartAt E (𝒴.toM q)).symm (ψ v).1 = 𝒴.toM (𝒴.pt q v) := fun v hv =>
    (chartAt E (𝒴.toM q)).left_inv (hOs v hv).2.2.2.2.1.2.2
  letI : MeasurableSpace (E × ℂ) := borel _
  haveI : BorelSpace (E × ℂ) := ⟨rfl⟩
  letI : NormedSpace ℝ (E × ℂ) := NormedSpace.restrictScalars ℝ ℂ (E × ℂ)
  haveI : IsScalarTower ℝ ℂ (E × ℂ) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : FiniteDimensional ℝ (E × ℂ) := FiniteDimensional.complexToReal (E × ℂ)
  refine lintegral_eq_top_of_pullback (Module.finBasis ℝ (E × ℂ)).addHaar (l := 𝒴.eqn q i) (hw i hq.1) hO hO0
    (ψ := ψ) (ψ' := fun v => fderiv ℂ (𝒴.chartProd q) (𝒴.chart q q + v)) (fun v hv => ?_) ?_
    (fun v hv => (hOs v hv.1).2.2.1) (c := c₁ ^ 2 * c₂ ^ 2) (by positivity) fun v hv => ?_
  · have h4 := ((chartProd_contDiffAt (hOs v hv.1).2.2.2.2.1).differentiableAt (by simp)).hasFDerivAt
    rw [hchart v hv.1] at h4
    exact (hasFDerivAt_comp_add_left (𝒴.chart q q)).2 h4
  · intro v hv v' hv' hvv
    have h4 : 𝒴.toM (𝒴.pt q v) = 𝒴.toM (𝒴.pt q v') := by
      rw [← hback v hv.1, ← hback v' hv'.1, hvv]
    have h5 : coordZero (𝒴.base (𝒴.pt q v)) = coordZero (𝒴.base (𝒴.pt q v')) := congrArg Prod.snd hvv
    have h6 : 𝒴.pt q v = 𝒴.pt q v' := by
      rw [← 𝒴.point_eq _ (hnc v hv), ← 𝒴.point_eq _ (hnc v' hv'), coordInfty_eq, coordInfty_eq, h4, h5]
    have h7 := hchart v hv.1
    rw [h6, hchart v' hv'.1] at h7
    exact (add_left_cancel h7).symm
  · obtain ⟨h4, h5, -, h6, -, h7, h8, h9⟩ := hOs v hv.1
    have hncv := hnc v hv
    have h8 := h8 hncv
    have h9 := h9 hncv
    have hl : 0 < ‖𝒴.eqn q i v‖ := norm_pos_iff.2 hv.2
    rw [h5 i hq.1] at h7 h8
    -- the variable `s`
    have hs : 𝒴.sVar (𝒴.pt q v) = -(𝒴.mult i * Real.log ‖𝒴.eqn q i v‖) := by
      rw [sVar_eq, (coordZero_regular hq h4.1).2, h5 i hq.1, norm_pow, Real.log_pow]
    have hJ : ‖(fderiv ℂ (𝒴.chartProd q) (𝒴.chart q q + v)).det‖ = 𝒴.jacobian q (𝒴.pt q v) := by
      rw [jacobian_eq_norm, jacDet, hchart v hv.1]
    set t : ℝ := Real.log ‖𝒴.eqn q i v‖ with ht
    have ht0 : t ≤ 0 := Real.log_nonpos hl.le h6.le
    have hle : ‖𝒴.eqn q i v‖ = Real.exp t := (Real.exp_log hl).symm
    have h2' : ψ v = (chartAt E (𝒴.toM q) (𝒴.toM (𝒴.pt q v)), coordZero (𝒴.base (𝒴.pt q v))) := hψv v hv.1
    have hexp : ENNReal.ofReal (Real.exp (-(2 * k) * (a * 𝒴.sVar (𝒴.pt q v)))) ≤
        EReal.exp (-((2 * k : ℝ) : EReal) * U (𝒴.sVar (𝒴.pt q v)) (𝒴.toM (𝒴.pt q v))) := by
      rw [← EReal.exp_coe]
      refine EReal.exp_monotone ?_
      rw [EReal.coe_mul, EReal.coe_neg, mul_comm _ ((a * 𝒴.sVar (𝒴.pt q v) : ℝ) : EReal),
        mul_comm _ (U _ _)]
      refine EReal.mul_le_mul_of_nonpos_right h9 ?_
      rw [← EReal.coe_neg]
      exact EReal.coe_nonpos.2 (by simp)
    have hF : ENNReal.ofReal ((c₂ * ‖𝒴.eqn q i v‖ ^ m) ^ 2) *
        ENNReal.ofReal (Real.exp (-(2 * k) * (a * 𝒴.sVar (𝒴.pt q v)))) ≤
        ENNReal.ofReal (‖f ((chartAt E (𝒴.toM q)).symm (ψ v).1, (ψ v).2)‖ ^ 2) *
          EReal.exp (-((2 * k : ℝ) : EReal) * U (-Real.log ‖(ψ v).2‖) ((chartAt E (𝒴.toM q)).symm (ψ v).1)) := by
      rw [hback v hv.1]
      have h10 : (ψ v).2 = coordZero (𝒴.base (𝒴.pt q v)) := rfl
      rw [h10, ← sVar_eq]
      gcongr
      exact h8
    refine le_trans ?_ (mul_le_mul_right hF _)
    rw [hJ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h11 : (c₁ * ‖𝒴.eqn q i v‖ ^ κ) ^ 2 ≤ 𝒴.jacobian q (𝒴.pt q v) ^ 2 := by gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h11 (by positivity))
    rw [hs, hle, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
    have h12 : (c₁ * Real.exp (κ * t)) ^ 2 * ((c₂ * Real.exp (m * t)) ^ 2 *
        Real.exp (-(2 * k) * (a * -(𝒴.mult i * t)))) =
        c₁ ^ 2 * c₂ ^ 2 * Real.exp (2 * (κ + m + k * 𝒴.mult i * a) * t) := by
      have h13 : 2 * (κ + m + k * 𝒴.mult i * a) * t =
          (κ * t + κ * t) + ((m * t + m * t) + -(2 * k) * (a * -(𝒴.mult i * t))) := by ring
      rw [h13, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    rw [h12]
    gcongr
    push_cast
    nlinarith [not_lt.1 hneg]

/-- A function in the ideal that vanishes to the order `m` along the component has the growth at most `-m / b`. -/
private theorem limsup_le_of_order {q : 𝒴.Y} (hq : q ∈ 𝒴.regularPart i) {f : ProdLine M → ℂ} {m : ℕ}
    (hO : (fun p => f (𝒴.toProd p)) =O[𝓝 q] fun p => 𝒴.localEqn q i p ^ m) :
    limsup (fun y => open scoped Classical in
      if f (𝒴.toM y, coordZero (𝒴.base y)) = 0 then (⊥ : EReal) else
        ((Real.log ‖f (𝒴.toM y, coordZero (𝒴.base y))‖ /
          Real.log ‖coordInfty (𝒴.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬𝒴.Central y}] q) ≤
      ((-(m / 𝒴.mult i) : ℝ) : EReal) := by
  obtain ⟨C, hC, hb⟩ := hO.exists_pos
  refine limsup_le_of_bound (𝒴.comp_subset i q hq.1) (C := Real.log C) ?_
  filter_upwards [hb.bound, (𝒴.chart q).open_source.mem_nhds (𝒴.chart_mem q).2] with y h2 h3 h4 h5
  split_ifs with h6
  · exact bot_le
  · refine EReal.coe_le_coe_iff.2 ?_
    rw [norm_pow, sVar_regular hq h3 h4 m] at h2
    have h7 := Real.log_le_log (norm_pos_iff.2 h6) h2
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
    change _ / 𝒴.sVar y ≤ _
    rw [div_le_iff₀ h5, add_mul, div_mul_cancel₀ _ h5.ne']
    refine h7.trans (le_of_eq ?_)
    ring

end Local

open SncModel

/-- The estimate for one component: the generic order of a function in the multiplier ideal is at least
`k ν - 1 - ord K`. -/
private theorem idealValue_le {u : ℝ → M → EReal} {C : ℝ} {k : ℕ} {I : HolIdeal (E × ℂ) (ProdLine M)}
    (hI : IsMultiplierIdeal (fun s x => u s x - ((C * s : ℝ) : EReal)) k I) (v : DivPoint E M) {a : ℝ}
    (ha : (a : EReal) = v.value fun x l => u (Real.log ‖l‖) x) :
    v.idealValue I ≤ ((k * (a - C) + (v.logDisc + 1) : ℝ) : EReal) := by
  classical
  obtain ⟨κ, hκ, hJ⟩ := v.exists_logDisc
  have hb : (0 : ℝ) < v.Z.mult v.i := by exact_mod_cast v.Z.mult_pos' v.i
  refine iSup₂_le fun q hq => iSup₂_le fun f hf => ?_
  have hc := v.Z.comp_subset v.i q hq.1
  have hbq := Central.base_ne hc
  have hqs := (v.Z.chart_mem q).2
  have hhol := isHolomorphicNear_toProd hbq (I.holomorphic hf)
  suffices h : ∃ m : ℕ, (fun p => f (v.Z.toProd p)) =O[𝓝 q] (fun p => v.Z.localEqn q v.i p ^ m) ∧
      -(m / v.Z.mult v.i : ℝ) ≤ k * (a - C) + (v.logDisc + 1) by
    obtain ⟨m, hO, hm⟩ := h
    exact (limsup_le_of_order hq hO).trans (EReal.coe_le_coe_iff.2 hm)
  by_cases hall : ∀ m : ℕ, (fun p => f (v.Z.toProd p)) =O[𝓝 q] fun p => v.Z.localEqn q v.i p ^ m
  · obtain ⟨m, hm⟩ := exists_nat_ge (-(k * (a - C) + (v.logDisc + 1)) * v.Z.mult v.i)
    refine ⟨m, hall m, ?_⟩
    rw [neg_le, ← mul_le_mul_iff_left₀ hb, div_mul_cancel₀ _ hb.ne']
    exact hm
  push_neg at hall
  obtain ⟨m, hO, hO'⟩ : ∃ m : ℕ, (fun p => f (v.Z.toProd p)) =O[𝓝 q] (fun p => v.Z.localEqn q v.i p ^ m) ∧
      ¬(fun p => f (v.Z.toProd p)) =O[𝓝 q] fun p => v.Z.localEqn q v.i p ^ (m + 1) := by
    have h2 := Nat.find_spec hall
    have h3 : Nat.find hall ≠ 0 := fun h => by
      rw [h] at h2
      apply h2
      simpa using hhol.self_of_nhds.continuousAt.isBigO_one ℂ
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h3
    refine ⟨m, not_not.1 (Nat.find_min hall (by omega)), ?_⟩
    rw [hm] at h2
    exact h2
  refine ⟨m, hO, le_of_forall_pos_lt_add fun ε hε => ?_⟩
  -- a general point for the value of the ray
  set ε' : ℝ := ε / (k + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have hval : (v.value fun x l => u (Real.log ‖l‖) x) < ((a + ε' : ℝ) : EReal) := by
    rw [← ha]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  simp only [DivPoint.value, iInf_lt_iff] at hval
  obtain ⟨O, hOo, hcl, hsup⟩ := hval
  -- a general point for the function `f`
  obtain ⟨w, hw⟩ := v.Z.exists_dir hc fun _ => 1
  have hl0 : v.Z.eqn q v.i (v.Z.chart q q - v.Z.chart q q) = 0 := by simp
  obtain ⟨G, hG, hfac⟩ := exists_pow_division (hw v.i hq.1) hl0 m (analyticAt_pt hqs hhol)
    ((isBigO_pt_iff hq.1 hqs).1 hO)
  have hfr := frequently_ne_zero (hw v.i hq.1) hl0 hG hfac fun h => hO' ((isBigO_pt_iff hq.1 hqs).2 h)
  have hmem : ∀ᶠ p in 𝓝 q, I.Mem (v.Z.toProd p) f :=
    (toProd_contMDiffAt hbq).continuousAt.eventually (I.isOpen hf)
  obtain ⟨x, ⟨hlx, hGx⟩, hx1, hx2, hx3, hx4⟩ := (hfr.and_eventually ((target_at hqs).and
    (((pt_tendsto_at hqs).eventually hmem.eventually_nhds).and
      (hG.eventually_analyticAt.and hfac.eventually_nhds)))).exists
  have hq₁ : v.Z.pt q x ∈ v.Z.comp v.i :=
    (v.Z.mem_comp_iff q hc v.i _ hx1.1).2 ⟨hq.1, by rw [hx1.2.1, hlx]⟩
  have hpos : 0 < ‖G x‖ := norm_pos_iff.2 hGx
  have h2 : ∀ᶠ x' in 𝓝 x, ‖G x‖ / 2 < ‖G x'‖ :=
    hx3.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hpos))
  have h3 := chart_tendsto_at hx1.1
  rw [hx1.2.1] at h3
  have hW := ((h3.eventually (h2.and hx4)).and ((v.Z.chart q).open_source.mem_nhds hx1.1)).eventually_nhds.and hx2
  obtain ⟨q', ⟨hW1, hW2⟩, hq'O, hq'⟩ :=
    mem_closure_iff_nhds.1 (hcl (regularPart_near hq hx1.1 hq₁)) _ hW
  obtain ⟨c₁, hc₁, hJ'⟩ := hJ q' hq'
  -- the growth of the ray at the general point
  have hlim : limsup (fun y => u (Real.log ‖coordInfty (v.Z.base y)‖) (v.Z.toM y) /
      (Real.log ‖coordInfty (v.Z.base y)‖ : EReal)) (𝓝[{y | ¬v.Z.Central y}] q') < ((a + ε' : ℝ) : EReal) :=
    lt_of_le_of_lt (le_iSup₂_of_le q' ⟨hq'O, hq'⟩ le_rfl) hsup
  have hc' := v.Z.comp_subset v.i q' hq'.1
  have hgr : ∀ᶠ p in 𝓝 q', ¬v.Z.Central p →
      u (v.Z.sVar p) (v.Z.toM p) - ((C * v.Z.sVar p : ℝ) : EReal) ≤ (((a + ε' - C) * v.Z.sVar p : ℝ) : EReal) := by
    suffices hw' : ∀ᶠ p in 𝓝[{y | ¬v.Z.Central y}] q', u (v.Z.sVar p) (v.Z.toM p) -
        ((C * v.Z.sVar p : ℝ) : EReal) ≤ (((a + ε' - C) * v.Z.sVar p : ℝ) : EReal) from
      eventually_nhdsWithin_iff.1 hw'
    filter_upwards [eventually_lt_of_limsup_lt hlim, (tendsto_sVar hc').eventually_gt_atTop 0] with p h4 h5
    have h6 := (EReal.div_lt_iff (EReal.coe_pos.2 h5) (EReal.coe_ne_top _)).1 h4
    rw [← EReal.coe_mul] at h6
    refine (EReal.sub_le_sub h6.le le_rfl).trans (le_of_eq ?_)
    rw [← EReal.coe_sub]
    congr 1
    change _ * v.Z.sVar p - _ = _
    ring
  have hlow : ∀ᶠ p in 𝓝 q', ¬v.Z.Central p →
      ‖G x‖ / 2 * ‖v.Z.localEqn q' v.i p‖ ^ m ≤ ‖f (v.Z.toProd p)‖ := by
    filter_upwards [hW1, (v.Z.chart q').open_source.mem_nhds (v.Z.chart_mem q').2] with p h4 h5 h6
    have h7 := h4.1.2
    simp only [v.Z.pt_chart q h4.2] at h7
    have h8 : v.Z.eqn q v.i (v.Z.chart q p - v.Z.chart q q) = v.Z.localEqn q v.i p := by
      simp [localEqn, hq.1]
    rw [sVar_regular hq' h5 h6 m, ← sVar_regular hq h4.2 h6 m, h7, h8, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left h4.1.1.le (by positivity)
  have key := order_of_integrable hI hq' hW2 hc₁ (half_pos hpos) hJ' hlow hgr
  have h4 : k * ε' < ε := by
    rw [hε', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h5 : -(m / v.Z.mult v.i : ℝ) < k * (a - C) + (κ + 1) / v.Z.mult v.i + k * ε' := by
    rw [← mul_lt_mul_iff_left₀ hb]
    have h6 : (k * (a - C) + (κ + 1) / v.Z.mult v.i + k * ε') * v.Z.mult v.i =
        k * v.Z.mult v.i * (a + ε' - C) + (κ + 1) := by
      field_simp
      ring
    rw [h6, neg_mul, div_mul_cancel₀ _ hb.ne']
    linarith
  rw [hκ]
  linarith

variable [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- Pulling back the integrability condition gives `ord_E I + 1 + ord_E K ≥ k ν_E`. -/
theorem boundedMultiplierIdeals (h : CoherentMultiplierIdeals D) : BoundedMultiplierIdeals D := by
  intro U φ u C hU hu hφ hC k hk
  obtain ⟨I, hI, hlow⟩ := h U φ u C hU hu hφ hC k hk
  exact ⟨I, hI, fun v => ⟨hlow v, idealValue_le hI v (hφ v)⟩⟩

end WeightedYTD
