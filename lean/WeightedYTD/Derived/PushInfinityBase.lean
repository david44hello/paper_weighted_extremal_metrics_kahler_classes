/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure
import WeightedYTD.Proofs.WeightedSlope
import all WeightedYTD.Proofs.WeightedSlope
import WeightedYTD.Library.TauCeti.Analysis.Complex.RiemannExtension
import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure.Submersion

/-!
# The coordinate of the base near the fibre at infinity

The coordinate `1/τ` is holomorphic on the total space off the central fibre. It is continuous, and it is
holomorphic off the fibre at infinity, which is the set where `y = point (toM y) 0`. So the Riemann extension
theorem applies. The trace of the round form then extends to a positive continuous function.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold Pointwise

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

private theorem coordInfty_eq_inv (p : OnePoint ℂ) : coordInfty p = (coordZero p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty => exact inv_zero.symm
  | coe z => rfl

private theorem coordZero_eq_inv (p : OnePoint ℂ) : coordZero p = (coordInfty p)⁻¹ := by
  rw [coordInfty_eq_inv, inv_inv]

namespace SncModel

variable (𝒴 : SncModel E M)

private theorem coordInfty_point (x : M) (l : ℂ) : coordInfty (𝒴.base (𝒴.point x l)) = l := by
  rw [𝒴.base_point]
  split_ifs with h
  · exact h.symm
  · exact inv_inv l

private theorem not_central_pt (x : M) (l : ℂ) : ¬𝒴.Central (𝒴.point x l) := by
  unfold SncModel.Central
  rw [𝒴.base_point]
  split_ifs with h
  · exact OnePoint.infty_ne_coe _
  · exact fun h1 => inv_ne_zero h (OnePoint.coe_injective h1)

private theorem continuousAt_lam {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ContinuousAt (fun p => coordInfty (𝒴.base p)) y :=
  (continuousAt_coordInfty hy).comp 𝒴.base_continuous.continuousAt

private theorem contMDiffAt_lam_finite {y : 𝒴.Y} (hy : ¬𝒴.Central y) (h : 𝒴.base y ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordInfty (𝒴.base p)) y := by
  have hU : IsOpen {y | 𝒴.base y ≠ OnePoint.infty} :=
    (isClosed_singleton.preimage 𝒴.base_continuous).isOpen_compl
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordZero (𝒴.base p)) y :=
    𝒴.base_holomorphic.contMDiffAt (hU.mem_nhds h)
  have h0 : coordZero (𝒴.base y) ≠ 0 := by
    intro h2
    revert h h2 hy
    unfold SncModel.Central
    induction 𝒴.base y using OnePoint.rec with
    | infty => exact fun _ h => (h rfl).elim
    | coe z => exact fun h _ h2 => h (congrArg (fun z : ℂ => (z : OnePoint ℂ)) h2)
  have h2 : (fun p => coordInfty (𝒴.base p)) = fun p => (coordZero (𝒴.base p))⁻¹ :=
    funext fun p => coordInfty_eq_inv _
  rw [h2]
  have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun z : ℂ => z⁻¹) (coordZero (𝒴.base y)) :=
    (contDiffAt_inv ℂ h0).contMDiffAt
  exact h3.comp y h1

/-- The section at infinity. -/
private def sec (p : 𝒴.Y) : 𝒴.Y := 𝒴.point (𝒴.toM p) 0

private theorem contMDiff_sec : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ 𝒴.sec :=
  𝒴.point_holomorphic.comp (𝒴.toM_holomorphic.prodMk contMDiff_const)

private theorem sec_eq_iff (p : 𝒴.Y) : 𝒴.sec p = p ↔ 𝒴.base p = OnePoint.infty := by
  constructor
  · intro h
    rw [← h, sec, 𝒴.base_point]
    simp
  · intro h
    have h1 := 𝒴.point_eq p (by rw [h]; exact OnePoint.infty_ne_coe _)
    rw [h] at h1
    exact h1

/-- The coordinate `1/τ` is holomorphic off the central fibre. -/
theorem contMDiffAt_coordInfty_base {y : 𝒴.Y} (hy : ¬𝒴.Central y) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun p => coordInfty (𝒴.base p)) y := by
  by_cases hinf : 𝒴.base y = OnePoint.infty
  swap
  · exact 𝒴.contMDiffAt_lam_finite hy hinf
  let lam : 𝒴.Y → ℂ := fun p => coordInfty (𝒴.base p)
  let e := extChartAt 𝓘(ℂ, E × ℂ) y
  have hsec : Continuous 𝒴.sec := 𝒴.contMDiff_sec.continuous
  have hcen : IsOpen {p | ¬𝒴.Central p} := 𝒴.isClosed_central.isOpen_compl
  let W : Set 𝒴.Y := 𝒴.sec ⁻¹' e.source ∩ {p | ¬𝒴.Central p}
  have hW : IsOpen W := ((isOpen_extChartAt_source y).preimage hsec).inter hcen
  let U : Set (E × ℂ) := e.target ∩ e.symm ⁻¹' W
  have hU : IsOpen U := (continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y) hW
  have hyU : e y ∈ U := by
    refine ⟨mem_extChartAt_target y, ?_⟩
    change e.symm (e y) ∈ W
    rw [extChartAt_to_inv]
    refine ⟨?_, hy⟩
    change 𝒴.sec y ∈ e.source
    rw [(𝒴.sec_eq_iff y).2 hinf]
    exact mem_extChartAt_source y
  have hsymm : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ e.symm z := fun z hz =>
    (contMDiffOn_extChartAt_symm (n := ∞) y).contMDiffAt ((isOpen_extChartAt_target y).mem_nhds hz.1)
  let g : (StrongDual ℂ (E × ℂ)) → E × ℂ → ℂ := fun L z => L (z - e (𝒴.sec (e.symm z)))
  have hg : ∀ L, AnalyticOnNhd ℂ (g L) U := fun L => by
    refine DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun z hz => ?_) hU
    have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ e (𝒴.sec (e.symm z)) :=
      contMDiffAt_extChartAt' (by simpa [e] using hz.2.1)
    have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun z => e (𝒴.sec (e.symm z))) z :=
      h1.comp z ((𝒴.contMDiff_sec _).comp z (hsymm z hz))
    have h3 := h2.contDiffAt.differentiableAt (by simp)
    exact (L.differentiableAt.comp z (differentiableAt_id.sub h3)).differentiableWithinAt
  have hA : ∀ z ∈ U, (∀ L, g L z = 0) ↔ 𝒴.base (e.symm z) = OnePoint.infty := fun z hz => by
    rw [← 𝒴.sec_eq_iff]
    have hzs : e.symm z ∈ e.source := e.map_target hz.1
    constructor
    · intro h
      have h1 := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) h
      have h2 : e (e.symm z) = e (𝒴.sec (e.symm z)) := by
        rw [e.right_inv hz.1]; exact sub_eq_zero.1 h1
      exact (e.injOn hzs hz.2.1 h2).symm
    · intro h L
      simp only [g]
      rw [h, e.right_inv hz.1, sub_self, map_zero]
  have hfc : ∀ z ∈ U, ContinuousAt (lam ∘ e.symm) z := fun z hz =>
    ContinuousAt.comp (𝒴.continuousAt_lam hz.2.2) (hsymm z hz).continuousAt
  obtain ⟨G, hG, hGf⟩ := exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero hU hg (f := lam ∘ e.symm)
    (fun z hz => by
      have h1 : 𝒴.base (e.symm z) ≠ OnePoint.infty := fun h => hz.2 ((hA z hz.1).2 h)
      have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (lam ∘ e.symm) z :=
        (𝒴.contMDiffAt_lam_finite hz.1.2.2 h1).comp z (hsymm z hz.1)
      exact (h2.contDiffAt.differentiableAt (by simp)).differentiableWithinAt)
    (fun z hz => by
      refine ⟨{w | ‖(lam ∘ e.symm) w‖ < ‖(lam ∘ e.symm) z‖ + 1},
        (hfc z hz).norm.eventually_lt continuousAt_const (lt_add_one _), ⟨‖(lam ∘ e.symm) z‖ + 1, ?_⟩⟩
      rintro _ ⟨w, hw, rfl⟩
      exact le_of_lt hw.1)
  have hall : ∀ z ∈ U, (lam ∘ e.symm) z = G z := fun z hz => by
    by_cases hzA : ∀ L, g L z = 0
    swap
    · exact (hGf ⟨hz, hzA⟩).symm
    set p := e.symm z with hp
    have hsp : 𝒴.sec p = p := (𝒴.sec_eq_iff p).2 ((hA z hz).1 hzA)
    let x := 𝒴.toM p
    have hc : Continuous fun l : ℂ => 𝒴.point x l :=
      𝒴.point_holomorphic.continuous.comp (continuous_const.prodMk continuous_id)
    have hc0 : Tendsto (fun l : ℂ => 𝒴.point x l) (𝓝 0) (𝓝 p) := by
      have h1 := hc.tendsto 0
      rwa [show 𝒴.point x 0 = p from hsp] at h1
    have hps : p ∈ e.source := e.map_target hz.1
    have hep : e p = z := e.right_inv hz.1
    have hz0 : Tendsto (fun l : ℂ => e (𝒴.point x l)) (𝓝[≠] 0) (𝓝 z) := by
      have h1 : ContinuousAt e p := continuousAt_extChartAt' (by simpa [e] using hps)
      rw [← hep]
      exact (h1.tendsto.comp hc0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ l : ℂ in 𝓝[≠] 0, (lam ∘ e.symm) (e (𝒴.point x l)) = G (e (𝒴.point x l)) := by
      have h2 : ∀ᶠ l : ℂ in 𝓝[≠] 0, 𝒴.point x l ∈ e.source :=
        (hc0.eventually ((isOpen_extChartAt_source y).mem_nhds hps)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hz0.eventually (hU.mem_nhds hz), h2, self_mem_nhdsWithin] with l hl hls hl0
      refine (hGf ⟨hl, fun h => ?_⟩).symm
      have h3 := (hA _ hl).1 h
      rw [e.left_inv hls, 𝒴.base_point, ite_eq_right (show ¬l = 0 from hl0)] at h3
      exact OnePoint.coe_ne_infty _ h3
    exact tendsto_nhds_unique (((hfc z hz).tendsto.comp hz0).congr' hev)
      ((hG z hz).continuousAt.tendsto.comp hz0)
  have h1 : (fun p => coordInfty (𝒴.base p)) =ᶠ[𝓝 y] G ∘ e := by
    filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℂ, E × ℂ)) y).eventually_mem (hU.mem_nhds hyU),
      extChartAt_source_mem_nhds (I := 𝓘(ℂ, E × ℂ)) y] with p hp hps
    have h2 := hall _ hp
    simp only [Function.comp_apply] at h2 ⊢
    rw [e.left_inv hps] at h2
    exact h2
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  exact ((hG _ hyU).contDiffAt.contMDiffAt).comp y contMDiffAt_extChartAt

/-- The differential of the coordinate `1/τ` as a linear form on the model space. -/
def inftyDeriv (y : 𝒴.Y) : E × ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun p => coordInfty (𝒴.base p)) y

private theorem exists_inftyDeriv_eq_one (x : M) (l : ℂ) :
    ∃ w : E × ℂ, 𝒴.inftyDeriv (𝒴.point x l) w = 1 := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ fun l => 𝒴.point x l :=
    𝒴.point_holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 := mfderiv_comp_apply l
    ((𝒴.contMDiffAt_coordInfty_base (𝒴.not_central_pt x l)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (x := l) (by simp)) (1 : ℂ)
  have h2 : ((fun y => coordInfty (𝒴.base y)) ∘ fun l => 𝒴.point x l) = id :=
    funext fun l => 𝒴.coordInfty_point x l
  rw [h2, mfderiv_id] at h1
  exact ⟨mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) (fun l => 𝒴.point x l) l (1 : ℂ), h1.symm⟩

/-- The fibre at infinity is a null set. -/
theorem isNullSet_infty [MeasurableSpace (E × ℂ)] [BorelSpace (E × ℂ)] :
    IsNullSet 𝓘(ℝ, E × ℂ) {y | 𝒴.base y = OnePoint.infty} := by
  have : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
  have h0 : IsNullSet 𝓘(ℝ, ℂ) ({0} : Set ℂ) := by
    rw [isNullSet_iff]
    intro x μ _
    refine measure_mono_null (Set.image_mono Set.inter_subset_left) ?_
    rw [Set.image_singleton]
    exact measure_singleton _
  have hcen : IsOpen {p | ¬𝒴.Central p} := 𝒴.isClosed_central.isOpen_compl
  have h1 : {y | 𝒴.base y = OnePoint.infty} =
      {p | ¬𝒴.Central p} ∩ (fun p => coordInfty (𝒴.base p)) ⁻¹' {0} := by
    ext p
    constructor
    · intro h
      refine ⟨fun hc => ?_, ?_⟩
      · rw [SncModel.Central, show 𝒴.base p = OnePoint.infty from h] at hc
        exact OnePoint.infty_ne_coe _ hc
      · change coordInfty (𝒴.base p) = 0
        rw [show 𝒴.base p = OnePoint.infty from h]; rfl
    · rintro ⟨hc, h⟩
      have h2 := 𝒴.point_eq p hc
      rw [show coordInfty (𝒴.base p) = 0 from h] at h2
      exact (𝒴.sec_eq_iff p).1 h2
  rw [h1]
  have hdiff : ∀ p, ¬𝒴.Central p → MDifferentiableAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ)
      (fun p => coordInfty (𝒴.base p)) p := fun p hp =>
    (𝒴.contMDiffAt_coordInfty_base hp).mdifferentiableAt (by simp)
  refine h0.inter_preimage_of_surjective_mfderiv (fun p hp => ?_) hcen fun p hp c' => ?_
  · have h2 := (𝒴.contMDiffAt_coordInfty_base hp).restrictScalars ℝ
    simp only [modelWithCornersSelf_restrictScalars] at h2
    exact (h2.of_le (by simp)).contMDiffWithinAt
  · obtain ⟨x, l, rfl⟩ := 𝒴.eq_point hp.1
    let c : ℂ := c'
    obtain ⟨w, hw⟩ := 𝒴.exists_inftyDeriv_eq_one x l
    refine ⟨(c • w : E × ℂ), ?_⟩
    refine ((hdiff _ hp.1).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (c • w : E × ℂ)).trans ?_
    refine ((𝒴.inftyDeriv (𝒴.point x l)).map_smul c w).trans ?_
    rw [hw, smul_eq_mul, mul_one]

end SncModel

/-- The norm of a linear form that is not zero is positive. -/
private theorem sSup_norm_sq_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
    [FiniteDimensional ℂ F] {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (y : N) (L : F →L[ℂ] ℂ) {w : F} (hw : L w ≠ 0) :
    0 < sSup {a : ℝ | ∃ w : F, β.eval₂ y w (Complex.I • w : F) ≤ 1 ∧ a = ‖L w‖ ^ 2} := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  let Q : F → ℝ := fun w => β.eval₂ y w (Complex.I • w : F)
  have hQs : ∀ (c : ℝ) w, Q (c • w) = c ^ 2 * Q w := fun c w => eval₂_real_smul β y c w
  have hQp : ∀ w, w ≠ 0 → 0 < Q w := fun w hw => kahler_pos hβ y hw
  have hQc : Continuous Q := by
    have h : Q = fun w : F => (β.val y : F [⋀^Fin 2]→L[ℝ] ℝ) ![w, Complex.I • w] :=
      funext fun w => SmoothBundleForm.eval₂_apply β y _ _
    rw [h]
    exact ((β.val y : F [⋀^Fin 2]→L[ℝ] ℝ).cont).comp (by fun_prop)
  have hw0 : w ≠ 0 := fun h => hw (by rw [h, map_zero])
  have hne : ∀ v ∈ Metric.sphere (0 : F) 1, v ≠ 0 := fun v hv h => by simp [h] at hv
  have hc : ContinuousOn (fun v => ‖L v‖ ^ 2 / Q v) (Metric.sphere (0 : F) 1) :=
    ((L.continuous.norm.pow 2).continuousOn).div hQc.continuousOn fun v hv => (hQp v (hne v hv)).ne'
  have hbdd := ((isCompact_sphere (0 : F) 1).image_of_continuousOn hc).bddAbove
  refine lt_of_lt_of_eq ?_ (sSup_norm_sq_eq hQc hQs hQp L).symm
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hv : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  refine lt_of_lt_of_le ?_ (le_csSup hbdd ⟨_, hv, rfl⟩)
  refine div_pos (pow_pos (norm_pos_iff.2 fun h0 => hw ?_) 2) (hQp _ (hne _ hv))
  have h2 : L (‖w‖⁻¹ • w) = ‖w‖⁻¹ • L w := (L.restrictScalars ℝ).map_smul _ _
  rw [h2] at h0
  exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero hn)

/-- The trace of the round form extends to a positive continuous function near the fibre at infinity. -/
theorem Test.exists_trace_extension {D : KahlerTorus E M r} (𝒳 : Test D) :
    ∃ T : 𝒳.Y → ℝ, (∀ x l, 0 < T (𝒳.point x l)) ∧ (∀ x l, ContinuousAt T (𝒳.point x l)) ∧
      ∀ x l, l ≠ 0 → T (𝒳.point x l) = 𝒳.baseTrace (𝒳.point x l) := by
  refine ⟨fun y => 4 / (1 + ‖coordInfty (𝒳.base y)‖ ^ 2) ^ 2 *
    sSup {a : ℝ | ∃ w : E × ℂ, 𝒳.Ω.eval₂ y w (Complex.I • w : E × ℂ) ≤ 1 ∧
      a = ‖𝒳.inftyDeriv y w‖ ^ 2}, fun x l => ?_, fun x l => ?_, fun x l hl => ?_⟩
  · obtain ⟨w, hw⟩ := 𝒳.exists_inftyDeriv_eq_one x l
    exact mul_pos (by positivity) (sSup_norm_sq_pos 𝒳.kahler _ (𝒳.inftyDeriv (𝒳.point x l)) (w := w)
      (by rw [hw]; exact one_ne_zero))
  · have hy := 𝒳.not_central_pt x l
    have h1 := 𝒳.continuousAt_lam hy
    have h2 := continuousAt_norm_sq_mfderiv 𝒳.kahler (𝒳.contMDiffAt_coordInfty_base hy)
    exact (continuousAt_const.div ((continuousAt_const.add (h1.norm.pow 2)).pow 2)
      (by positivity : (0 : ℝ) < (1 + ‖coordInfty (𝒳.base (𝒳.point x l))‖ ^ 2) ^ 2).ne').mul h2
  · set y := 𝒳.point x l with hy
    have hlam : coordInfty (𝒳.base y) = l := 𝒳.coordInfty_point x l
    have hd : ∀ w : E × ℂ, 𝒳.baseDeriv y w = -(l ^ 2)⁻¹ * 𝒳.inftyDeriv y w := fun w => by
      have h1 : (fun p => coordZero (𝒳.base p)) = (fun z : ℂ => z⁻¹) ∘ fun p => coordInfty (𝒳.base p) :=
        funext fun p => coordZero_eq_inv _
      have h0 : coordInfty (𝒳.base y) ≠ 0 := by rw [hlam]; exact hl
      have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℂ => z⁻¹) (coordInfty (𝒳.base y)) :=
        (differentiableAt_inv h0).mdifferentiableAt
      have h3 := mfderiv_comp_apply y h2
        ((𝒳.contMDiffAt_coordInfty_base (𝒳.not_central_pt x l)).mdifferentiableAt (by simp)) w
      rw [← h1] at h3
      refine h3.trans ?_
      refine (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℂ) (f := fun z : ℂ => z⁻¹)
        (x := coordInfty (𝒳.base y))) (𝒳.inftyDeriv y w)).trans ?_
      rw [(hasDerivAt_inv h0).hasFDerivAt.fderiv, hlam]
      change 𝒳.inftyDeriv y w * -(l ^ 2)⁻¹ = _
      ring
    have hset : {a : ℝ | ∃ w : E × ℂ, 𝒳.Ω.eval₂ y w (Complex.I • w : E × ℂ) ≤ 1 ∧
        a = ‖𝒳.baseDeriv y w‖ ^ 2} = (‖l‖ ^ 4)⁻¹ • {a : ℝ | ∃ w : E × ℂ,
          𝒳.Ω.eval₂ y w (Complex.I • w : E × ℂ) ≤ 1 ∧ a = ‖𝒳.inftyDeriv y w‖ ^ 2} := by
      have h1 : ∀ w : E × ℂ, ‖𝒳.baseDeriv y w‖ ^ 2 = (‖l‖ ^ 4)⁻¹ • ‖𝒳.inftyDeriv y w‖ ^ 2 := fun w => by
        rw [hd, norm_mul, norm_neg, norm_inv, norm_pow, smul_eq_mul, mul_pow, inv_pow, ← pow_mul]
      ext a
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, (h1 w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, (h1 w).symm⟩
    have hz : coordZero (𝒳.base y) = l⁻¹ := by rw [coordZero_eq_inv, hlam]
    have hn : ‖l‖ ≠ 0 := norm_ne_zero_iff.2 hl
    change 4 / (1 + ‖coordInfty (𝒳.base y)‖ ^ 2) ^ 2 * sSup _ =
      4 / (1 + ‖coordZero (𝒳.base y)‖ ^ 2) ^ 2 * sSup _
    rw [hset, Real.sSup_smul_of_nonneg (by positivity), hz, hlam, smul_eq_mul, ← mul_assoc, norm_inv]
    congr 1
    field_simp
    ring

end WeightedYTD
