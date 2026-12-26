/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PrincipalValue
public import WeightedYTD.Derived.MultiplierReverseIntegral
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import all WeightedYTD.Proofs.TorusLift
import all WeightedYTD.Derived.PrincipalOrder
import all WeightedYTD.Derived.PrincipalValue

/-!
# The order of the Jacobian along a component of the central fibre

The Jacobian of the map from a model to `M × ℂ` vanishes to a constant order `κ` along a component `E_i` of the
central fibre, and at the points of `E_i` that lie on no other component it is a unit times `z_i ^ κ`. So the log
discrepancy is `(1 + κ) / b_i - 1`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology Asymptotics
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem contDiffAt_det_fderiv {f : V → V} {x : V} (hf : ContDiffAt ℂ ∞ f x) :
    ContDiffAt ℂ ∞ (fun y => (fderiv ℂ f y).det) x :=
  (ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := V) (r := ∞)).contDiffAt.comp x
    (hf.fderiv_right (m := ∞) (by simp))

private theorem det_comp_clm (A B : V →L[ℂ] V) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp _ _

end Calculus

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The map `y ↦ (toM y, τ(y))` in the chart at `q` and the chart at the image. -/
def chartProd (q : 𝒴.Y) (w : E × ℂ) : E × ℂ :=
  (chartAt E (𝒴.toM q) (𝒴.toM ((𝒴.chart q).symm w)), coordZero (𝒴.base ((𝒴.chart q).symm w)))

/-- The holomorphic Jacobian of the map to `M × ℂ` in the charts at `q`. -/
def jacDet (q y : 𝒴.Y) : ℂ := (fderiv ℂ (𝒴.chartProd q) (𝒴.chart q y)).det

theorem jacobian_eq_norm (q y : 𝒴.Y) : 𝒴.jacobian q y = ‖𝒴.jacDet q y‖ := rfl

/-- The point `p` lies in the domain where the map is written in the charts at `q`. -/
def InDomain (q p : 𝒴.Y) : Prop :=
  p ∈ (𝒴.chart q).source ∧ 𝒴.base p ≠ OnePoint.infty ∧ 𝒴.toM p ∈ (chartAt E (𝒴.toM q)).source

variable {𝒴}

theorem inDomain_self {q : 𝒴.Y} (hq : 𝒴.Central q) : 𝒴.InDomain q q :=
  ⟨(𝒴.chart_mem q).2, Central.base_ne hq, mem_chart_source E _⟩

theorem InDomain.eventually {q p : 𝒴.Y} (h : 𝒴.InDomain q p) : ∀ᶠ p' in 𝓝 p, 𝒴.InDomain q p' := by
  filter_upwards [(𝒴.chart q).open_source.mem_nhds h.1, 𝒴.isOpen_base_ne.mem_nhds h.2.1,
    𝒴.toM_holomorphic.continuous.continuousAt.eventually
      ((chartAt E (𝒴.toM q)).open_source.mem_nhds h.2.2)] with p' h1 h2 h3 using ⟨h1, h2, h3⟩

private theorem symm_contMDiffAt {q p : 𝒴.Y} (hp : p ∈ (𝒴.chart q).source) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.chart q).symm (𝒴.chart q p) :=
  contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem q).1 ((𝒴.chart q).map_source hp)

private theorem symm_tendsto {q p : 𝒴.Y} (hp : p ∈ (𝒴.chart q).source) :
    Tendsto (𝒴.chart q).symm (𝓝 (𝒴.chart q p)) (𝓝 p) := by
  have h := (symm_contMDiffAt hp).continuousAt.tendsto
  rwa [(𝒴.chart q).left_inv hp] at h

theorem chartProd_chart {q p : 𝒴.Y} (hp : p ∈ (𝒴.chart q).source) :
    𝒴.chartProd q (𝒴.chart q p) = (chartAt E (𝒴.toM q) (𝒴.toM p), coordZero (𝒴.base p)) := by
  rw [chartProd, (𝒴.chart q).left_inv hp]

theorem chartProd_contDiffAt {q p : 𝒴.Y} (hp : 𝒴.InDomain q p) :
    ContDiffAt ℂ ∞ (𝒴.chartProd q) (𝒴.chart q p) := by
  have h1 := symm_contMDiffAt hp.1
  have h0 : (𝒴.chart q).symm (𝒴.chart q p) = p := (𝒴.chart q).left_inv hp.1
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun y => chartAt E (𝒴.toM q) (𝒴.toM y)) p :=
    ContMDiffAt.comp p ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := 𝒴.toM q)).contMDiffAt
      ((chartAt E (𝒴.toM q)).open_source.mem_nhds hp.2.2)) (𝒴.toM_holomorphic p)
  have h3 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun y => coordZero (𝒴.base y)) p :=
    𝒴.base_holomorphic.contMDiffAt (𝒴.isOpen_base_ne.mem_nhds hp.2.1)
  rw [← h0] at h2 h3
  exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ h2 h1)).prodMk
    (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ h3 h1))

private theorem chart_contMDiffAt {q p : 𝒴.Y} (hp : p ∈ (𝒴.chart q).source) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.chart q) p :=
  contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem q).1 hp

/-- The Jacobian is holomorphic. -/
theorem isHolomorphicNear_jacDet {q p : 𝒴.Y} (hp : 𝒴.InDomain q p) :
    IsHolomorphicNear (F := E × ℂ) (𝒴.jacDet q) p := by
  filter_upwards [hp.eventually] with p' h
  exact ContMDiffAt.comp p' (g := fun w => (fderiv ℂ (𝒴.chartProd q) w).det)
    (contDiffAt_det_fderiv (chartProd_contDiffAt h)).contMDiffAt
    (chart_contMDiffAt h.1)

/-- The Jacobians in different charts are comparable. -/
theorem jacDet_isBigO {q₁ q₂ p : 𝒴.Y} (h₁ : 𝒴.InDomain q₁ p) (h₂ : 𝒴.InDomain q₂ p) :
    𝒴.jacDet q₁ =O[𝓝 p] 𝒴.jacDet q₂ := by
  let σ : E × ℂ → E × ℂ := fun w => 𝒴.chart q₂ ((𝒴.chart q₁).symm w)
  let τ : E × ℂ → E × ℂ := fun z =>
    (chartAt E (𝒴.toM q₁) ((chartAt E (𝒴.toM q₂)).symm z.1), z.2)
  have hσ : ∀ {p'}, 𝒴.InDomain q₁ p' → 𝒴.InDomain q₂ p' → ContDiffAt ℂ ∞ σ (𝒴.chart q₁ p') :=
    fun {p'} h h' => by
      have h1 := chart_contMDiffAt h'.1
      rw [← (𝒴.chart q₁).left_inv h.1] at h1
      exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ h1 (symm_contMDiffAt h.1))
  have hτ : ∀ {p'}, 𝒴.InDomain q₁ p' → 𝒴.InDomain q₂ p' →
      ContDiffAt ℂ ∞ τ (𝒴.chartProd q₂ (𝒴.chart q₂ p')) := fun {p'} h h' => by
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E (𝒴.toM q₂)).symm
        (chartAt E (𝒴.toM q₂) (𝒴.toM p')) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := 𝒴.toM q₂)).contMDiffAt
        ((chartAt E (𝒴.toM q₂)).open_target.mem_nhds ((chartAt E (𝒴.toM q₂)).map_source h'.2.2))
    have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E (𝒴.toM q₁)) (𝒴.toM p') :=
      (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := 𝒴.toM q₁)).contMDiffAt
        ((chartAt E (𝒴.toM q₁)).open_source.mem_nhds h.2.2)
    rw [← (chartAt E (𝒴.toM q₂)).left_inv h'.2.2] at h2
    have h3 := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ h2 h1)
    rw [chartProd_chart h'.1]
    exact (h3.comp (chartAt E (𝒴.toM q₂) (𝒴.toM p'), coordZero (𝒴.base p')) contDiffAt_fst).prodMk
      contDiffAt_snd
  have hfac : ∀ᶠ p' in 𝓝 p, 𝒴.jacDet q₁ p' =
      (fderiv ℂ τ (𝒴.chartProd q₂ (𝒴.chart q₂ p'))).det * (fderiv ℂ σ (𝒴.chart q₁ p')).det *
        𝒴.jacDet q₂ p' := by
    filter_upwards [h₁.eventually, h₂.eventually] with p' h h'
    have hσp : σ (𝒴.chart q₁ p') = 𝒴.chart q₂ p' := by
      simp only [σ, (𝒴.chart q₁).left_inv h.1]
    have heq : 𝒴.chartProd q₁ =ᶠ[𝓝 (𝒴.chart q₁ p')] τ ∘ (𝒴.chartProd q₂ ∘ σ) := by
      filter_upwards [(symm_tendsto h.1).eventually h'.eventually] with w hw
      simp only [Function.comp_apply, σ, τ, chartProd_chart hw.1,
        (chartAt E (𝒴.toM q₂)).left_inv hw.2.2]
      rfl
    have h1 := (hσ h h').differentiableAt (by simp)
    have h2 : DifferentiableAt ℂ (𝒴.chartProd q₂) (σ (𝒴.chart q₁ p')) := by
      rw [hσp]
      exact (chartProd_contDiffAt h').differentiableAt (by simp)
    have h3 : DifferentiableAt ℂ τ ((𝒴.chartProd q₂ ∘ σ) (𝒴.chart q₁ p')) := by
      rw [Function.comp_apply, hσp]
      exact (hτ h h').differentiableAt (by simp)
    rw [jacDet, heq.fderiv_eq, fderiv_comp _ h3 (h2.comp _ h1), fderiv_comp _ h2 h1, det_comp_clm,
      det_comp_clm, Function.comp_apply, hσp, jacDet]
    ring
  have hA : ContinuousAt (fun p' => (fderiv ℂ τ (𝒴.chartProd q₂ (𝒴.chart q₂ p'))).det *
      (fderiv ℂ σ (𝒴.chart q₁ p')).det) p := by
    refine ContinuousAt.mul ?_ ?_
    · refine ContinuousAt.comp (f := fun p' => 𝒴.chartProd q₂ (𝒴.chart q₂ p'))
        (g := fun z => (fderiv ℂ τ z).det) (contDiffAt_det_fderiv (hτ h₁ h₂)).continuousAt ?_
      exact ContinuousAt.comp (f := 𝒴.chart q₂) (chartProd_contDiffAt h₂).continuousAt
        ((𝒴.chart q₂).continuousAt h₂.1)
    · exact ContinuousAt.comp (f := 𝒴.chart q₁) (g := fun z => (fderiv ℂ σ z).det)
        (contDiffAt_det_fderiv (hσ h₁ h₂)).continuousAt ((𝒴.chart q₁).continuousAt h₁.1)
  refine (((hA.isBigO_one ℂ).mul (isBigO_refl (𝒴.jacDet q₂) (𝓝 p))).congr' ?_ ?_)
  · filter_upwards [hfac] with p' h using h.symm
  · exact Eventually.of_forall fun p' => one_mul _

/-- The Jacobian does not vanish off the central fibre. -/
theorem jacDet_ne_zero {q p : 𝒴.Y} (hp : 𝒴.InDomain q p) (hc : ¬𝒴.Central p) : 𝒴.jacDet q p ≠ 0 := by
  let G : E × ℂ → E × ℂ := fun z => 𝒴.chart q (𝒴.point ((chartAt E (𝒴.toM q)).symm z.1) z.2⁻¹)
  have hpt : ∀ {y : 𝒴.Y}, ¬𝒴.Central y → 𝒴.point (𝒴.toM y) (coordZero (𝒴.base y))⁻¹ = y := fun {y} hy => by
    rw [← coordInfty_eq]
    exact 𝒴.point_eq y hy
  have h0 := coordZero_ne_zero hp.2.1 hc
  have hG : ContDiffAt ℂ ∞ G (𝒴.chartProd q (𝒴.chart q p)) := by
    rw [chartProd_chart hp.1]
    set z₀ : E × ℂ := (chartAt E (𝒴.toM q) (𝒴.toM p), coordZero (𝒴.base p)) with hz₀
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E (𝒴.toM q)).symm z₀.1 :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := 𝒴.toM q)).contMDiffAt
        ((chartAt E (𝒴.toM q)).open_target.mem_nhds ((chartAt E (𝒴.toM q)).map_source hp.2.2))
    have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞
        (fun z : E × ℂ => (chartAt E (𝒴.toM q)).symm z.1) z₀ :=
      ContMDiffAt.comp z₀ h1 contDiffAt_fst.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun z : E × ℂ => z.2⁻¹) z₀ :=
      (contDiffAt_snd.inv h0).contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞
        (fun z : E × ℂ => 𝒴.point ((chartAt E (𝒴.toM q)).symm z.1) z.2⁻¹) z₀ :=
      ContMDiffAt.comp z₀ (g := fun p : M × ℂ => 𝒴.point p.1 p.2) (𝒴.point_holomorphic _) (h2.prodMk h3)
    have h5 : 𝒴.point ((chartAt E (𝒴.toM q)).symm z₀.1) z₀.2⁻¹ = p := by
      rw [hz₀]
      simp only [(chartAt E (𝒴.toM q)).left_inv hp.2.2]
      exact hpt hc
    have h6 := chart_contMDiffAt hp.1
    rw [← h5] at h6
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp z₀ h6 h4)
  have hid : G ∘ 𝒴.chartProd q =ᶠ[𝓝 (𝒴.chart q p)] id := by
    have h1 : ∀ᶠ y in 𝓝 p, ¬𝒴.Central y := 𝒴.isClosed_central'.isOpen_compl.mem_nhds hc
    filter_upwards [(symm_tendsto hp.1).eventually (hp.eventually.and h1),
      (𝒴.chart q).open_target.mem_nhds ((𝒴.chart q).map_source hp.1)] with w h2 h3
    simp only [Function.comp_apply, G, chartProd, (chartAt E (𝒴.toM q)).left_inv h2.1.2.2, hpt h2.2,
      (𝒴.chart q).right_inv h3, id]
  have h1 := fderiv_comp _ (hG.differentiableAt (by simp))
    ((chartProd_contDiffAt hp).differentiableAt (by simp))
  rw [hid.fderiv_eq, fderiv_id] at h1
  have h2 := congrArg ContinuousLinearMap.det h1
  rw [det_comp_clm] at h2
  have h3 : (ContinuousLinearMap.id ℂ (E × ℂ)).det = 1 := LinearMap.det_id
  rw [h3] at h2
  exact right_ne_zero_of_mul (h2 ▸ one_ne_zero)

/-- The Jacobian vanishes along `E_i` at least to the order `m` near `q`. -/
private def JacGE (i : 𝒴.ι) (m : ℕ) (q : 𝒴.Y) : Prop :=
  𝒴.jacDet q =O[𝓝 q] fun p => 𝒴.localEqn q i p ^ m

private theorem jacGE_local {i : 𝒴.ι} (m : ℕ) {q : 𝒴.Y} (hq : q ∈ 𝒴.comp i) :
    ∀ᶠ q' in 𝓝 q, q' ∈ 𝒴.comp i → (JacGE i m q' ↔ JacGE i m q) := by
  have hd := inDomain_self (𝒴.comp_subset i q hq)
  filter_upwards [isBigO_local hq (isHolomorphicNear_jacDet hd) m, hd.eventually] with q' h1 h2 h3
  have hd' := inDomain_self (𝒴.comp_subset i q' h3)
  rw [JacGE, JacGE, ← h1 h3]
  exact ⟨fun h => (jacDet_isBigO h2 hd').trans h, fun h => (jacDet_isBigO hd' h2).trans h⟩

private theorem jacGE_iff {i : 𝒴.ι} (m : ℕ) {q q' : 𝒴.Y} (hq : q ∈ 𝒴.comp i) (hq' : q' ∈ 𝒴.comp i) :
    JacGE i m q ↔ JacGE i m q' := by
  have : PreconnectedSpace (𝒴.comp i) := Subtype.preconnectedSpace (𝒴.comp_connected i).isPreconnected
  have h1 : IsLocallyConstant fun p : 𝒴.comp i => JacGE i m p.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      filter_upwards [(continuous_subtype_val.tendsto p).eventually (jacGE_local m p.2)] with p' h
      exact propext (h p'.2)
  exact iff_of_eq (h1.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨q', hq'⟩)

/-- At a regular point the central fibre is given by the equation of the component. -/
theorem not_central_iff_localEqn {q p : 𝒴.Y} {i : 𝒴.ι} (hq : q ∈ 𝒴.regularPart i)
    (hp : p ∈ (𝒴.chart q).source) : ¬𝒴.Central p ↔ 𝒴.localEqn q i p ≠ 0 := by
  have hc := 𝒴.comp_subset i q hq.1
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (coordZero_regular hq hp).2
    rw [show 𝒴.base p = ((0 : ℂ) : OnePoint ℂ) from h] at h1
    exact pow_eq_zero_iff (𝒴.mult_pos' i).ne' |>.1 h1.symm
  · exact 𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hc i hp).1 h)

private theorem exists_not_jacGE {i : 𝒴.ι} {q : 𝒴.Y} (hq : q ∈ 𝒴.regularPart i) : ∃ m, ¬JacGE i m q := by
  by_contra hall
  push_neg at hall
  have hc := 𝒴.comp_subset i q hq.1
  have hd := inDomain_self hc
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have ht : Tendsto (fun t : ℂ => 𝒴.pt q (t • w)) (𝓝 0) (𝓝 q) := (𝒴.pt_tendsto q).comp (line_tendsto w)
  have h1 : ∀ᶠ t : ℂ in 𝓝 0, 𝒴.jacDet q (𝒴.pt q (t • w)) = 0 := by
    have hA := analyticAt_pt (𝒴.chart_mem q).2 (isHolomorphicNear_jacDet hd)
    rw [sub_self] at hA
    have hA' : AnalyticAt ℂ (fun t : ℂ => 𝒴.jacDet q (𝒴.pt q (t • w))) 0 := by
      refine AnalyticAt.comp (g := fun v => 𝒴.jacDet q (𝒴.pt q v)) (f := fun t : ℂ => t • w) ?_
        (analyticAt_id.smul analyticAt_const)
      simpa using hA
    refine eventually_zero_of_isBigO hA' fun m => ?_
    refine ((hall m).comp_tendsto ht).congr' EventuallyEq.rfl ?_
    filter_upwards [(line_tendsto w).eventually (𝒴.eventually_localEqn_pt q)] with t h2
    simp [h2 i hq.1, hw i hq.1]
  have h2 : ∀ᶠ t : ℂ in 𝓝[≠] 0, False := by
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, (ht.eventually hd.eventually).filter_mono
      nhdsWithin_le_nhds, ((line_tendsto w).eventually (𝒴.eventually_localEqn_pt q)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h3 h4 h5 h6
    refine jacDet_ne_zero h4 ((not_central_iff_localEqn hq h4.1).2 ?_) h3
    rw [h5 i hq.1, map_smul, hw i hq.1]
    simpa using h6
  exact (h2.exists).elim fun _ h => h

/-- At the points of `E_i` that lie on no other component the Jacobian is comparable to `|z_i| ^ κ`. -/
theorem exists_jacobian_order (𝒴 : SncModel E M) (i : 𝒴.ι) : ∃ κ : ℕ, ∀ q ∈ 𝒴.regularPart i,
    ∃ c > 0, ∃ C > 0, ∀ᶠ p in 𝓝 q, c * ‖𝒴.localEqn q i p‖ ^ κ ≤ 𝒴.jacobian q p ∧
      𝒴.jacobian q p ≤ C * ‖𝒴.localEqn q i p‖ ^ κ := by
  classical
  obtain ⟨q₀, hq₀⟩ := 𝒴.regularPart_nonempty i
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ, JacGE i κ q₀ ∧ ¬JacGE i (κ + 1) q₀ := by
    have h1 := exists_not_jacGE hq₀
    have h2 := Nat.find_spec h1
    have h3 : Nat.find h1 ≠ 0 := fun h => by
      rw [h] at h2
      apply h2
      have h4 := (isHolomorphicNear_jacDet (inDomain_self
        (𝒴.comp_subset i q₀ hq₀.1))).self_of_nhds.continuousAt.isBigO_one ℂ
      simpa [JacGE] using h4
    obtain ⟨κ, hκ⟩ := Nat.exists_eq_succ_of_ne_zero h3
    refine ⟨κ, not_not.1 (Nat.find_min h1 (by omega)), ?_⟩
    rw [hκ] at h2
    exact h2
  refine ⟨κ, fun q hq => ?_⟩
  have hc := 𝒴.comp_subset i q hq.1
  have hd := inDomain_self hc
  have hqs := (𝒴.chart_mem q).2
  have hO := (jacGE_iff κ hq₀.1 hq.1).1 hκ
  have hO' : ¬JacGE i (κ + 1) q := fun h => hκ' ((jacGE_iff (κ + 1) hq₀.1 hq.1).2 h)
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have hl0 : 𝒴.eqn q i (𝒴.chart q q - 𝒴.chart q q) = 0 := by simp
  obtain ⟨G, hG, hfac⟩ := exists_pow_division (hw i hq.1) hl0 κ
    (analyticAt_pt hqs (isHolomorphicNear_jacDet hd)) ((isBigO_pt_iff hq.1 hqs).1 hO)
  have hfr := frequently_ne_zero (hw i hq.1) hl0 hG hfac fun h => hO' ((isBigO_pt_iff hq.1 hqs).2 h)
  have hoff : ∀ᶠ v in 𝓝 (𝒴.chart q q - 𝒴.chart q q), 𝒴.eqn q i v ≠ 0 → G v ≠ 0 := by
    filter_upwards [hfac, (pt_tendsto_at hqs).eventually hd.eventually, target_at hqs] with v h1 h2 h3 h4 h5
    refine jacDet_ne_zero h2 ((not_central_iff_localEqn hq h2.1).2 ?_) (by rw [h1, h5, mul_zero])
    simpa [localEqn, hq.1, h3.2.1] using h4
  have hG0 := ne_zero_of_zeros_subset (hw i hq.1) hl0 hG hoff hfr
  have hpos : 0 < ‖G (𝒴.chart q q - 𝒴.chart q q)‖ := norm_pos_iff.2 hG0
  refine ⟨_, half_pos hpos, _, add_pos hpos one_pos, ?_⟩
  have h2 := hG.continuousAt.norm.eventually ((lt_mem_nhds (half_lt_self hpos)).and
    (gt_mem_nhds (lt_add_one _)))
  filter_upwards [(chart_tendsto_at hqs).eventually (h2.and hfac),
    (𝒴.chart q).open_source.mem_nhds hqs] with p h4 h5
  have h7 := h4.2
  simp only [𝒴.pt_chart q h5] at h7
  have h8 : 𝒴.eqn q i (𝒴.chart q p - 𝒴.chart q q) = 𝒴.localEqn q i p := by simp [localEqn, hq.1]
  rw [jacobian_eq_norm, h7, h8, norm_mul, norm_pow, mul_comm (‖𝒴.localEqn q i p‖ ^ κ)]
  exact ⟨by gcongr; exact h4.1.1.le, by gcongr; exact h4.1.2.le⟩

end SncModel

open SncModel

/-- The log discrepancy is `(1 + κ) / b_i - 1`, where `κ` is the order of the Jacobian along `E_i`. -/
theorem DivPoint.exists_logDisc (v : DivPoint E M) : ∃ κ : ℕ,
    v.logDisc + 1 = (κ + 1) / v.Z.mult v.i ∧ ∀ q ∈ v.Z.regularPart v.i, ∃ c > 0, ∀ᶠ p in 𝓝 q,
      c * ‖v.Z.localEqn q v.i p‖ ^ κ ≤ v.Z.jacobian q p := by
  obtain ⟨κ, hκ⟩ := v.Z.exists_jacobian_order v.i
  refine ⟨κ, ?_, fun q hq => ?_⟩
  swap
  · obtain ⟨c, hc, C, hC, h⟩ := hκ q hq
    exact ⟨c, hc, h.mono fun p hp => hp.1⟩
  have hlim : ∀ q ∈ v.Z.regularPart v.i, limsup (fun y => ((-Real.log (v.Z.jacobian q y) /
      Real.log ‖coordInfty (v.Z.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬v.Z.Central y}] q) =
        ((κ / v.Z.mult v.i : ℝ) : EReal) := by
    intro q hq
    have hcq := v.Z.comp_subset v.i q hq.1
    obtain ⟨c, hc, C, hC, h⟩ := hκ q hq
    have hs := (v.Z.chart q).open_source.mem_nhds (v.Z.chart_mem q).2
    refine le_antisymm (limsup_le_of_bound hcq (C := -Real.log c) ?_)
      (le_limsup_of_bound hcq (C := -Real.log C) ?_)
    · filter_upwards [h, hs] with y h1 h2 h3 h4
      refine EReal.coe_le_coe_iff.2 ?_
      change _ / v.Z.sVar y ≤ _
      have h5 := h1.1
      rw [sVar_regular hq h2 h3 κ] at h5
      have h6 := Real.log_le_log (mul_pos hc (Real.exp_pos _)) h5
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h6
      rw [div_le_iff₀ h4, add_mul, div_mul_cancel₀ _ h4.ne']
      linarith
    · filter_upwards [h, hs] with y h1 h2 h3 h4
      refine EReal.coe_le_coe_iff.2 ?_
      change _ ≤ _ / v.Z.sVar y
      have h5 := h1.2
      have h0 := h1.1
      rw [sVar_regular hq h2 h3 κ] at h5 h0
      have h6 := Real.log_le_log ((mul_pos hc (Real.exp_pos _)).trans_le h0) h5
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h6
      rw [le_div_iff₀ h4, add_mul, div_mul_cancel₀ _ h4.ne']
      linarith
  have hsup : (⨆ q ∈ v.Z.regularPart v.i, limsup (fun y => ((-Real.log (v.Z.jacobian q y) /
      Real.log ‖coordInfty (v.Z.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬v.Z.Central y}] q)) =
        ((κ / v.Z.mult v.i : ℝ) : EReal) := by
    obtain ⟨q₀, hq₀⟩ := v.Z.regularPart_nonempty v.i
    exact le_antisymm (iSup₂_le fun q hq => (hlim q hq).le) (le_iSup₂_of_le q₀ hq₀ (hlim q₀ hq₀).ge)
  rw [DivPoint.logDisc, hsup, EReal.toReal_coe, DivPoint.mult]
  ring

end WeightedYTD
