/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelOrders
public import WeightedYTD.Derived.ModelJacobian
import all WeightedYTD.Derived.ModelJacobian

/-!
# The points at which a refinement is a local isomorphism

At a point where the Jacobian of a refinement does not vanish the refinement is a local isomorphism. So the growth of
functions and the log discrepancies agree above and below.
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

namespace Refinement

variable {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴)

/-- The refinement in the charts `A` and `B`. -/
def chartMap (A : OpenPartialHomeomorph 𝒵.Y (E × ℂ)) (B : OpenPartialHomeomorph 𝒴.Y (E × ℂ)) (w : E × ℂ) :
    E × ℂ := B (p.map (A.symm w))

/-- The Jacobian of the refinement in the charts `A` and `B`. -/
def chartJac (A : OpenPartialHomeomorph 𝒵.Y (E × ℂ)) (B : OpenPartialHomeomorph 𝒴.Y (E × ℂ)) (x : 𝒵.Y) : ℂ :=
  (fderiv ℂ (p.chartMap A B) (A x)).det

/-- The refinement is a local isomorphism at `x`. -/
def IsLocIso (x : 𝒵.Y) : Prop := p.chartJac (𝒵.chart x) (𝒴.chart (p.map x)) x ≠ 0

variable {p} {A A' : OpenPartialHomeomorph 𝒵.Y (E × ℂ)} {B B' : OpenPartialHomeomorph 𝒴.Y (E × ℂ)} {x : 𝒵.Y}

theorem chartMap_contDiffAt (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒵.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y) (hx : x ∈ A.source) (hpx : p.map x ∈ B.source) :
    ContDiffAt ℂ ∞ (p.chartMap A B) (A x) := by
  have h0 := mj_symm_contMDiffAt hA hx
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun q => B (p.map q)) (A.symm (A x)) := by
    rw [A.left_inv hx]
    exact ContMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hB hpx) p.holomorphic.contMDiffAt
  exact (h1.comp (A x) h0).contDiffAt

theorem chartMap_analyticAt (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒵.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y) (hx : x ∈ A.source) (hpx : p.map x ∈ B.source) :
    AnalyticAt ℂ (p.chartMap A B) (A x) := by
  have h1 : ContDiffAt ℂ 1 (p.chartMap A B) (A x) := (chartMap_contDiffAt hA hB hx hpx).of_le (by simp)
  have h2 : ∀ᶠ w in 𝓝 (A x), DifferentiableAt ℂ (p.chartMap A B) w :=
    (h1.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  exact DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {w | DifferentiableAt ℂ (p.chartMap A B) w}) (fun w hw => hw.differentiableWithinAt) h2

theorem chartJac_continuousAt (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒵.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y) (hx : x ∈ A.source) (hpx : p.map x ∈ B.source) :
    ContinuousAt (p.chartJac A B) x :=
  (mj_det_holo hA hx (chartMap_contDiffAt hA hB hx hpx)).continuousAt

/-- The change of the Jacobian under a change of the charts. -/
theorem chartJac_change (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒵.Y)
    (hA' : A' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒵.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y)
    (hB' : B' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y) (hx : x ∈ A.source) (hx' : x ∈ A'.source)
    (hpx : p.map x ∈ B.source) (hpx' : p.map x ∈ B'.source) :
    p.chartJac A' B' x ≠ 0 ↔ p.chartJac A B x ≠ 0 := by
  have h1 : (A ∘ A'.symm) (A' x) = A x := by simp [A'.left_inv hx']
  have h2 : p.chartMap A B (A x) = B (p.map x) := by simp [chartMap, A.left_inv hx]
  have d1 := ((mj_trans_contDiffAt hA' hA hx' hx).differentiableAt (by simp)).hasFDerivAt
  have d2 := ((chartMap_contDiffAt hA hB hx hpx).differentiableAt (by simp)).hasFDerivAt
  have d3 := ((mj_trans_contDiffAt hB hB' hpx hpx').differentiableAt (by simp)).hasFDerivAt
  rw [← h2] at d3
  have d5 := d3.comp (A x) d2
  rw [← h1] at d5
  have d6 := HasFDerivAt.comp (A' x) d5 d1
  have h3 : p.chartMap A' B' =ᶠ[𝓝 (A' x)] ((B' ∘ B.symm) ∘ p.chartMap A B) ∘ (A ∘ A'.symm) := by
    have h4 : ContinuousAt A'.symm (A' x) := A'.continuousAt_symm (A'.map_source hx')
    have h5 : ∀ᶠ w in 𝓝 (A' x), A'.symm w ∈ A.source :=
      h4.eventually_mem (by rw [A'.left_inv hx']; exact A.open_source.mem_nhds hx)
    have h6 : ∀ᶠ w in 𝓝 (A' x), p.map (A'.symm w) ∈ B.source := by
      refine (ContinuousAt.comp (g := p.map) p.holomorphic.continuous.continuousAt h4).eventually_mem ?_
      change B.source ∈ 𝓝 (p.map (A'.symm (A' x)))
      rw [A'.left_inv hx']; exact B.open_source.mem_nhds hpx
    filter_upwards [h5, h6] with w h7 h8
    simp [chartMap, A.left_inv h7, B.left_inv h8]
  have d7 := (d6.congr_of_eventuallyEq h3).fderiv
  have h4 : p.chartJac A' B' x = mj_t B B' (p.map x) * p.chartJac A B x * mj_t A' A x := by
    unfold chartJac
    rw [d7, mj_det_comp, mj_det_comp, h1, h2]
    rfl
  rw [h4]
  have h5 := mj_t_ne hB hB' hpx hpx'
  have h6 := mj_t_ne hA' hA hx' hx
  simp [h5, h6]

theorem isLocIso_iff (hA : A ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒵.Y)
    (hB : B ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ 𝒴.Y) (hx : x ∈ A.source) (hpx : p.map x ∈ B.source) :
    p.IsLocIso x ↔ p.chartJac A B x ≠ 0 :=
  chartJac_change hA (𝒵.chart_mem x).1 hB (𝒴.chart_mem _).1 hx (𝒵.chart_mem x).2 hpx (𝒴.chart_mem _).2

/-- A local isomorphism maps neighbourhoods onto neighbourhoods. -/
theorem IsLocIso.map_nhds (h : p.IsLocIso x) : Filter.map p.map (𝓝 x) = 𝓝 (p.map x) := by
  have : CompleteSpace (E × ℂ) := FiniteDimensional.complete ℂ _
  let A := 𝒵.chart x
  let B := 𝒴.chart (p.map x)
  have hx : x ∈ A.source := (𝒵.chart_mem x).2
  have hpx : p.map x ∈ B.source := (𝒴.chart_mem _).2
  let L := fderiv ℂ (p.chartMap A B) (A x)
  let e : (E × ℂ) ≃L[ℂ] (E × ℂ) :=
    ((L : (E × ℂ) →ₗ[ℂ] (E × ℂ)).equivOfDetNeZero h).toContinuousLinearEquiv
  have he : (e : (E × ℂ) →L[ℂ] (E × ℂ)) = L := by ext v <;> rfl
  have h1 : HasStrictFDerivAt (p.chartMap A B) (e : (E × ℂ) →L[ℂ] (E × ℂ)) (A x) := by
    rw [he]
    exact (chartMap_analyticAt (𝒵.chart_mem x).1 (𝒴.chart_mem _).1 hx hpx).hasStrictFDerivAt
  have h2 := h1.map_nhds_eq_of_equiv
  have h3 : p.chartMap A B (A x) = B (p.map x) := by simp [chartMap, A.left_inv hx]
  have h4 : Filter.map A.symm (𝓝 (A x)) = 𝓝 x := by
    have h5 := A.symm.map_nhds_eq (A.map_source hx)
    rwa [A.left_inv hx] at h5
  have h5 : Filter.map B.symm (𝓝 (B (p.map x))) = 𝓝 (p.map x) := by
    have h6 := B.symm.map_nhds_eq (B.map_source hpx)
    rwa [B.left_inv hpx] at h6
  rw [h3] at h2
  rw [← h5, ← h2, Filter.map_map]
  conv_lhs => rw [← h4, Filter.map_map]
  refine Filter.map_congr ?_
  have h6 : Tendsto (fun w => p.map (A.symm w)) (𝓝 (A x)) (𝓝 (p.map x)) :=
    (p.holomorphic.continuous.tendsto x).comp h4.le
  filter_upwards [h6.eventually (B.open_source.mem_nhds hpx)] with w hw
  exact (B.left_inv hw).symm

theorem sVar_map (p : Refinement 𝒵 𝒴) (y : 𝒵.Y) : 𝒴.sVar (p.map y) = 𝒵.sVar y := by
  rw [sVar, sVar, p.base_map]

/-- The growth of a function is the same above and below at a local isomorphism. -/
theorem IsLocIso.hasGrowth [T2Space M] (h : p.IsLocIso x) {g : M → ℂ → ℝ} {κ : ℝ} (hg : 𝒵.HasGrowth g κ x) :
    𝒴.HasGrowth g κ (p.map x) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  rw [← h.map_nhds, eventually_map]
  filter_upwards [hC] with y hy hc
  have h1 : 𝒴.toM (p.map y) = 𝒵.toM y := congrFun p.toM_map y
  rw [h1, p.base_map, p.sVar_map]
  exact hy fun h => hc (p.central_map.2 h)

end Refinement

/-- A multiple of `s` that is bounded near a central point is zero. -/
theorem SncModel.coeff_eq_zero_of_bounded {𝒵 : SncModel E M} {q : 𝒵.Y} (hq : 𝒵.Central q) {c C : ℝ}
    (h : ∀ᶠ y in 𝓝 q, ¬𝒵.Central y → |c * 𝒵.sVar y| ≤ C) : c = 0 := by
  refine HasGrowth.unique (g := fun _ _ => 0) hq ⟨C, ?_⟩ ⟨0, ?_⟩
  · filter_upwards [h] with y h1 h2
    rw [zero_sub, abs_neg]
    exact h1 h2
  · exact Eventually.of_forall fun y _ => by simp

private theorem abs_log_near {W : Type*} [TopologicalSpace W] {u : W → ℂ} {q : W} (hu : ContinuousAt u q)
    (h0 : u q ≠ 0) : ∀ᶠ y in 𝓝 q, u y ≠ 0 ∧ |Real.log ‖u y‖| ≤ |Real.log ‖u q‖| + 1 := by
  have h1 : ContinuousAt (fun y => |Real.log ‖u y‖|) q := (hu.norm.log (norm_ne_zero_iff.2 h0)).abs
  filter_upwards [hu.eventually_ne h0, h1.eventually (gt_mem_nhds (lt_add_one _))] with y h2 h3
  exact ⟨h2, h3.le⟩

/-- The local equation of a component at a regular point in terms of `s`. -/
private theorem log_localEqn_regular {𝒵 : SncModel E M} {i : 𝒵.ι} {q : 𝒵.Y} (hq : q ∈ 𝒵.regularPart i) :
    ∀ᶠ y in 𝓝 q, ¬𝒵.Central y → 𝒵.localEqn q i y ≠ 0 ∧
      Real.log ‖𝒵.localEqn q i y‖ = -(𝒵.sVar y / 𝒵.mult i) := by
  have hc : 𝒵.Central q := 𝒵.comp_subset i q hq.1
  have hb : (𝒵.mult i : ℝ) ≠ 0 := by exact_mod_cast (𝒵.mult_pos' i).ne'
  filter_upwards [(𝒵.chart q).open_source.mem_nhds (𝒵.chart_mem q).2] with y h1 h2
  refine ⟨mj_loc_ne 𝒵 hc i h1 h2, ?_⟩
  rw [sVar_eq, mj_coordZero 𝒵 hc h1, mj_monomial_regular 𝒵 hq, norm_pow, Real.log_pow]
  field_simp

/-- The log discrepancies agree if there is a point at which the refinement is a local isomorphism. -/
theorem Refinement.IsLocIso.logDisc_eq [T2Space M] {𝒵 𝒴 : SncModel E M} {p : Refinement 𝒵 𝒴} {x : 𝒵.Y}
    (h : p.IsLocIso x) {k : 𝒵.ι} {i : 𝒴.ι} (hx : x ∈ 𝒵.regularPart k) (hpx : p.map x ∈ 𝒴.regularPart i)
    (hm : 𝒵.mult k = 𝒴.mult i) : (𝒵.vertex k).logDisc = (𝒴.vertex i).logDisc := by
  have hzc : 𝒵.Central x := 𝒵.comp_subset k x hx.1
  have hyc : 𝒴.Central (p.map x) := 𝒴.comp_subset i _ hpx.1
  have hb : (𝒵.mult k : ℝ) ≠ 0 := by exact_mod_cast (𝒵.mult_pos' k).ne'
  have hp : Tendsto p.map (𝓝 x) (𝓝 (p.map x)) := p.holomorphic.continuous.tendsto x
  obtain ⟨m, hm1, hm2⟩ := mj_exists_orders 𝒵
  obtain ⟨m', hm1', hm2'⟩ := mj_exists_orders 𝒴
  obtain ⟨u, hu, hu0, hfac⟩ := hm1 x hzc
  obtain ⟨u', hu', hu0', hfac'⟩ := hm1' _ hyc
  let A := 𝒵.chart x
  let B := 𝒴.chart (p.map x)
  let C := chartAt E (𝒵.toM x)
  have hA := (𝒵.chart_mem x).1
  have hB := (𝒴.chart_mem (p.map x)).1
  have hC : C ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have htoM : ∀ y, 𝒴.toM (p.map y) = 𝒵.toM y := congrFun p.toM_map
  have hchart : chartAt E (𝒴.toM (p.map x)) = C := congrArg (chartAt E) (htoM x)
  rw [hchart] at hfac'
  -- the chain rule for the Jacobians
  have hchain : ∀ᶠ y in 𝓝 x, mj_J 𝒵 A C (fun q => coordZero (𝒵.base q)) y =
      mj_J 𝒴 B C (fun q => coordZero (𝒴.base q)) (p.map y) * p.chartJac A B y := by
    filter_upwards [A.open_source.mem_nhds (𝒵.chart_mem x).2,
      hp.eventually (B.open_source.mem_nhds (𝒴.chart_mem _).2), mj_eventually_toM 𝒵 x,
      mj_eventually_base 𝒵 hzc] with y h1 h2 h3 h4
    have h5 : 𝒴.toM (p.map y) ∈ C.source := by rw [htoM]; exact h3
    have h6 : 𝒴.base (p.map y) ≠ OnePoint.infty := by rwa [p.base_map]
    have h7 : p.chartMap A B (A y) = B (p.map y) := by simp [Refinement.chartMap, A.left_inv h1]
    have d1 := ((mj_W_contDiffAt 𝒴 hB hC h2 h5 (mj_tau_holo 𝒴 h6)).differentiableAt (by simp)).hasFDerivAt
    have d2 := ((Refinement.chartMap_contDiffAt hA hB h1 h2).differentiableAt (by simp)).hasFDerivAt
    rw [← h7] at d1
    have d3 := d1.comp (A y) d2
    have h8 : mj_W 𝒵 A C (fun q => coordZero (𝒵.base q)) =ᶠ[𝓝 (A y)]
        mj_W 𝒴 B C (fun q => coordZero (𝒴.base q)) ∘ p.chartMap A B := by
      have h9 : ContinuousAt (fun w => p.map (A.symm w)) (A y) :=
        ContinuousAt.comp p.holomorphic.continuous.continuousAt (A.continuousAt_symm (A.map_source h1))
      have h10 : ∀ᶠ w in 𝓝 (A y), p.map (A.symm w) ∈ B.source :=
        h9.eventually_mem (by rw [A.left_inv h1]; exact B.open_source.mem_nhds h2)
      filter_upwards [h10] with w h11
      simp [mj_W, Refinement.chartMap, B.left_inv h11, htoM, p.base_map]
    unfold mj_J Refinement.chartJac
    rw [(d3.congr_of_eventuallyEq h8).fderiv, mj_det_comp, h7]
  have hkey : (m k : ℝ) / 𝒵.mult k = m' i / 𝒴.mult i := by
    refine sub_eq_zero.1 (coeff_eq_zero_of_bounded hzc
      (C := (|Real.log ‖u x‖| + 1) + (|Real.log ‖u' (p.map x)‖| + 1) +
        (|Real.log ‖p.chartJac A B x‖| + 1)) ?_)
    filter_upwards [hchain, hfac, hp.eventually hfac', abs_log_near hu.self_of_nhds.continuousAt hu0,
      hp.eventually (abs_log_near hu'.self_of_nhds.continuousAt hu0'),
      abs_log_near (Refinement.chartJac_continuousAt hA hB (𝒵.chart_mem x).2 (𝒴.chart_mem _).2) h,
      log_localEqn_regular hx, hp.eventually (log_localEqn_regular hpx)]
      with y h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨h10, h11⟩ := h7 h9
    obtain ⟨h12, h13⟩ := h8 fun h => h9 (p.central_map.1 h)
    rw [h2, h3, mj_monomial_regular 𝒵 hx, mj_monomial_regular 𝒴 hpx] at h1
    have h14 := congrArg (fun z : ℂ => Real.log ‖z‖) h1
    simp only [norm_mul, norm_pow] at h14
    rw [Real.log_mul (norm_ne_zero_iff.2 h4.1) (pow_ne_zero _ (norm_ne_zero_iff.2 h10)),
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 h5.1) (pow_ne_zero _ (norm_ne_zero_iff.2 h12)))
        (norm_ne_zero_iff.2 h6.1),
      Real.log_mul (norm_ne_zero_iff.2 h5.1) (pow_ne_zero _ (norm_ne_zero_iff.2 h12)), Real.log_pow,
      Real.log_pow, h11, h13, p.sVar_map] at h14
    have h15 : ((m k : ℝ) / 𝒵.mult k - m' i / 𝒴.mult i) * 𝒵.sVar y =
        Real.log ‖u y‖ - Real.log ‖u' (p.map y)‖ - Real.log ‖p.chartJac A B y‖ := by
      linear_combination -h14
    rw [h15]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h4.2 h5.2)) h6.2)
  have h1 := hm2 k
  have h2 := hm2' i
  rw [← hm] at h2 hkey
  rw [div_left_inj' hb] at hkey
  rw [← hkey, ← h1] at h2
  exact (mul_left_cancel₀ hb h2).symm

end WeightedYTD
