/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Blowup
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import WeightedYTD.Proofs.ProductSpace
import WeightedYTD.Proofs.ProductSphere
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# The product test configuration

The product of `M` with the projective line, with the class of `ω` plus the Fubini–Study form of area one, is a
test configuration. Its divisor is the central fibre.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Construction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {r : ℕ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
private theorem chartAt_central {y : ProdSphere M} (hy : y.base = ((0 : ℂ) : OnePoint ℂ)) :
    chartAt (E × ℂ) y = (chartAt E y.toM).prod OnePoint.affineChart := by
  have h : chartAt (E × ℂ) y = (chartAt E y.toM).prod (chartAt ℂ y.base) := rfl
  rw [h, hy, OnePoint.chartAt_coe]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
private theorem chart_snd {y : ProdSphere M} (hy : y.base = ((0 : ℂ) : OnePoint ℂ)) (p : ProdSphere M) :
    (chartAt (E × ℂ) y p - chartAt (E × ℂ) y y).2 = OnePoint.affineChart p.base := by
  rw [chartAt_central hy]
  have h : OnePoint.affineChart y.base = 0 := by rw [hy, OnePoint.affineChart_coe]
  change OnePoint.affineChart p.base - OnePoint.affineChart y.base = _
  rw [h, sub_zero]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
private theorem base_ne_infty {y p : ProdSphere M} (hy : y.base = ((0 : ℂ) : OnePoint ℂ))
    (hp : p ∈ (chartAt (E × ℂ) y).source) : p.base ≠ OnePoint.infty := by
  rw [chartAt_central hy] at hp
  have h : p.base ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := hp.2
  simpa using h

private theorem coordZero_eq (t : OnePoint ℂ) : coordZero t = OnePoint.affineChart t := by
  induction t using OnePoint.rec with
  | infty => rw [OnePoint.affineChart_infty]; rfl
  | coe z => rw [OnePoint.affineChart_coe]; rfl

private theorem affineChart_eq_zero_iff {t : OnePoint ℂ} (ht : t ≠ OnePoint.infty) :
    OnePoint.affineChart t = 0 ↔ t = ((0 : ℂ) : OnePoint ℂ) := by
  induction t using OnePoint.rec with
  | infty => exact absurd rfl ht
  | coe z => rw [OnePoint.affineChart_coe, OnePoint.coe_eq_coe]

private theorem coordInfty_eq (t : OnePoint ℂ) : coordInfty t = OnePoint.invChart t := by
  induction t using OnePoint.rec with
  | infty => rw [OnePoint.invChart_infty]; rfl
  | coe z => rw [OnePoint.invChart_coe]; rfl

/-- The product with the projective line as a model. -/
private def prodSnc (D : KahlerTorus E M r) : SncModel E M :=
  haveI := D.compact
  haveI := D.connected
  { Y := ProdSphere M
    exists_kahler := ⟨_, ProdSphere.isKahlerForm_prodForm D.kahler⟩
    toM := ProdSphere.toM
    base := ProdSphere.base
    toM_holomorphic := ProdSphere.contMDiff_toM
    base_continuous := ProdSphere.continuous_base
    base_holomorphic := by
      have h := (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞)
        OnePoint.affineChart_mem_maximalAtlas).comp (ProdSphere.contMDiff_base (M := M) (E := E)).contMDiffOn
          (s := {y | y.base ≠ OnePoint.infty}) (fun y hy => by simpa using hy)
      exact h.congr fun y _ => coordZero_eq _
    point := fun x l => ProdSphere.mk x (OnePoint.invChart.symm l)
    point_holomorphic := by
      have h0 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (OnePoint.invChart.symm : ℂ → OnePoint ℂ) :=
        OnePoint.contMDiff_invChart_symm.of_le le_top
      exact ProdSphere.contMDiff_mk contMDiff_fst (h0.comp contMDiff_snd)
    toM_point := fun _ _ => rfl
    base_point := fun x l => by
      change OnePoint.invChart.symm l = _
      by_cases hl : l = 0
      · rw [if_pos hl, hl, OnePoint.invChart_symm_zero]
      · rw [if_neg hl, OnePoint.invChart_symm_of_ne_zero hl]
    point_eq := fun y hy => by
      rw [coordInfty_eq, OnePoint.invChart.left_inv (by simpa using hy)]
      exact ProdSphere.mk_toM_base y
    scale := fun s y => ProdSphere.mk y.toM (Sphere.rot s y.base)
    scale_holomorphic := ProdSphere.contMDiff_mk (ProdSphere.contMDiff_toM.comp contMDiff_snd)
      (Sphere.contMDiff_rot.comp (contMDiff_fst.prodMk (ProdSphere.contMDiff_base.comp contMDiff_snd)))
    scale_point := fun s x l => by
      have h : Sphere.rot s (OnePoint.invChart.symm l) = OnePoint.invChart.symm (Complex.exp (-s) * l) := by
        rw [Sphere.rot_eq_inv s (by simpa using OnePoint.invChart.map_target (x := l) (by simp)),
          OnePoint.invChart.right_inv (by simp)]
      exact congrArg (ProdSphere.mk x) h
    ι := Unit
    comp := fun _ => {y | y.base = ((0 : ℂ) : OnePoint ℂ)}
    mult := fun _ => 1
    comp_connected := fun _ => by
      have h : {y : ProdSphere M | y.base = ((0 : ℂ) : OnePoint ℂ)} =
          Set.range fun x : M => ProdSphere.mk x ((0 : ℂ) : OnePoint ℂ) := by
        ext y
        exact ⟨fun hy => ⟨y.toM, (congrArg (ProdSphere.mk y.toM) hy).symm⟩, by rintro ⟨x, rfl⟩; rfl⟩
      rw [h]
      exact isConnected_range (continuous_id.prodMk continuous_const)
    comp_subset := fun _ _ hy => hy
    eqn := fun _ _ => ContinuousLinearMap.snd ℂ E ℂ
    chart := fun y => chartAt (E × ℂ) y
    chart_mem := fun y => ⟨IsManifold.chart_mem_maximalAtlas y, mem_chart_source _ y⟩
    independent := fun y _ => by
      refine (linearIndependent_subsingleton_index_iff _).2 fun _ h => ?_
      exact one_ne_zero (DFunLike.congr_fun h ((0, 1) : E × ℂ))
    mem_comp_iff := fun y hy _ p hp => by
      change p.base = _ ↔ y.base = _ ∧ (chartAt (E × ℂ) y p - chartAt (E × ℂ) y y).2 = 0
      rw [chart_snd hy, affineChart_eq_zero_iff (base_ne_infty hy hp)]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    fibre_eq := fun y hy p hp => by
      refine ⟨base_ne_infty hy hp, ?_⟩
      rw [Fintype.prod_unique, if_pos (show y ∈ {y : ProdSphere M | y.base = _} from hy), pow_one]
      exact (coordZero_eq _).trans (chart_snd hy p).symm }

/-- The torus acts on the first factor of the product. -/
private def prodModel (D : KahlerTorus E M r) : Model D where
  toSncModel := prodSnc D
  torus z y := ProdSphere.mk (D.T.act z (ProdSphere.toM y)) (ProdSphere.base y)
  torus_holomorphic := ProdSphere.contMDiff_mk
    (D.T.holomorphic.comp (contMDiff_fst.prodMk (ProdSphere.contMDiff_toM.comp contMDiff_snd)))
    (ProdSphere.contMDiff_base.comp contMDiff_snd)
  torus_point _ _ _ := rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] [T2Space M] in
private theorem contMDiff_act [IsManifold 𝓘(ℂ, E) ∞ M] (T : TorusAction E M r) (z : Fin r → ℂ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (T.act z) := by
  have h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (T.act z) :=
    T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars ℝ

/-- The field of the lift is the field on `M`. -/
private theorem prodModel_field (D : KahlerTorus E M r) (i : Fin r) (y : ProdSphere M) :
    (prodModel D).field i y = (D.T.field i y.toM, (0 : ℂ)) := by
  have h1 : ContMDiff 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) ∞ fun z => D.T.act z y.toM := by
    have h : ContMDiff 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, E) ∞ fun z => D.T.act z y.toM :=
      D.T.holomorphic.comp (contMDiff_id.prodMk contMDiff_const)
    simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars ℝ
  have h2 : ContDiff ℝ ∞ fun a : ℝ => (Pi.single i (a : ℂ) : Fin r → ℂ) := by
    refine contDiff_pi.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      have h : ContDiff ℝ ∞ (Complex.ofRealCLM : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      have e : (fun a : ℝ => (Pi.single j (a : ℂ) : Fin r → ℂ) j) = Complex.ofRealCLM := by
        funext a; simp
      rw [e]
      exact h
    · simpa [hj] using contDiff_const
  have h3 : (fun a : ℝ => D.T.act (Pi.single i (a : ℂ)) y.toM) =
      fun a : ℝ => D.T.real (Pi.single i a) y.toM := by
    funext a
    refine congrArg (fun z => D.T.act z y.toM) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h4 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a : ℝ => D.T.act (Pi.single i (a : ℂ)) y.toM) 0 :=
    (h1.comp h2.contMDiff).mdifferentiableAt (by simp)
  have h5 := ProdSphere.hasMFDerivAt_mk h4.hasMFDerivAt
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (Sphere.rot 0 y.base) (0 : ℝ))
  have h6 := DFunLike.congr_fun h5.mfderiv (1 : ℝ)
  refine Eq.trans h6 (Prod.ext ?_ rfl)
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a : ℝ => D.T.act (Pi.single i (a : ℂ)) y.toM) 0 (1 : ℝ) : E) = _
  rw [h3]
  rfl

omit [T2Space M] in
/-- Near the central fibre the potential plus `log |τ|` is smooth. -/
private theorem pot_add_log {t : OnePoint ℂ} (ht : t ≠ OnePoint.infty) (ht0 : t ≠ ((0 : ℂ) : OnePoint ℂ)) :
    Sphere.pot (OnePoint.invChart t) = Sphere.pot (OnePoint.affineChart t) -
      Real.log ‖OnePoint.affineChart t‖ := by
  induction t using OnePoint.rec with
  | infty => exact absurd rfl ht
  | coe z =>
    have hz : z ≠ 0 := fun h => ht0 (congrArg _ h)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [OnePoint.invChart_coe, OnePoint.affineChart_coe, Sphere.pot, Sphere.pot, norm_inv]
    have h1 : 1 + ‖z‖⁻¹ ^ 2 = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 := by field_simp; ring
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring

private theorem prodIsPotential (D : KahlerTorus E M r) :
    (prodSnc D).IsPotential D.ω₀ (ProdSphere.prodForm D.ω₀)
      (fun y : ProdSphere M => Sphere.pot (OnePoint.invChart y.base)) fun _ => 1 where
  off_centre := fun (y : ProdSphere M) hy => by
    obtain ⟨G, hG, hG'⟩ := Sphere.exists_potential (x := y.base) hy
    refine ⟨G.comp ⟨ProdSphere.base, ProdSphere.contMDiff_base_real⟩,
      ProdSphere.continuous_base.continuousAt.eventually hG, fun a b => ?_⟩
    have h1 : SmoothForm.mpullback ProdSphere.base ProdSphere.contMDiff_base_real (ddc G) =
        ddc (G.comp ⟨ProdSphere.base, ProdSphere.contMDiff_base_real⟩ : SmoothFun (E × ℂ) (ProdSphere M)) := by
      rw [ddc, ddc, map_smul, ← mpullback_realIDelDelBar ProdSphere.contMDiff_base G]
    have h2 : (ddc (G.comp ⟨ProdSphere.base, ProdSphere.contMDiff_base_real⟩ :
        SmoothFun (E × ℂ) (ProdSphere M))).eval₂ y a b = (ddc G).eval₂ y.base a.2 b.2 := by
      rw [← h1]
      exact ProdSphere.mpullback_base_eval₂ _ _ _ _
    refine (ProdSphere.prodForm_eval₂ D.ω₀ y a b).trans (Eq.trans ?_ (SmoothBundleForm.eval₂_add
      (SmoothForm.mpullback ProdSphere.toM ProdSphere.contMDiff_toM_real D.ω₀)
      (ddc (G.comp ⟨ProdSphere.base, ProdSphere.contMDiff_base_real⟩ : SmoothFun (E × ℂ) (ProdSphere M)))
      y a b).symm)
    exact congrArg₂ (· + ·) (ProdSphere.mpullback_toM_eval₂ _ _ _ _).symm ((hG' _ _).trans h2.symm)
  near_centre := fun (y : ProdSphere M) hy => by
    have hy : y.base = ((0 : ℂ) : OnePoint ℂ) := hy
    have hne : y.base ≠ OnePoint.infty := by rw [hy]; exact OnePoint.coe_ne_infty 0
    have hU : {p : ProdSphere M | p.base ≠ OnePoint.infty} ∈ 𝓝 y :=
      (isOpen_compl_singleton.preimage ProdSphere.continuous_base).mem_nhds hne
    have hR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.affineChart : OnePoint ℂ → ℂ)
        (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞)
          OnePoint.affineChart_mem_maximalAtlas).restrictScalars ℝ
    have hS : ContMDiffOn 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞
        (fun p : ProdSphere M => Sphere.pot (OnePoint.affineChart p.base))
          {p : ProdSphere M | p.base ≠ OnePoint.infty} :=
      Sphere.contDiff_pot.contMDiff.comp_contMDiffOn
        (hR.comp ProdSphere.contMDiff_base_real.contMDiffOn fun p hp => by simpa using hp)
    haveI : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
    obtain ⟨G, hG⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := ⊤) hS hU
    refine ⟨G, ?_⟩
    filter_upwards [hG, hU] with p hp hpU hpc
    have h1 : (prodSnc D).logDiv (fun _ => 1) y p = Real.log ‖OnePoint.affineChart p.base‖ := by
      refine (Fintype.sum_unique (ι := Unit) _).trans ?_
      refine (if_pos (show y ∈ {y : ProdSphere M | y.base = _} from hy)).trans ?_
      rw [one_mul]
      exact congrArg (fun z => Real.log ‖z‖) (chart_snd hy p)
    exact (pot_add_log hpU hpc).trans (congrArg₂ (· - ·) (Eq.symm hp) h1.symm)

omit [T2Space M] in
/-- A function that near `y` is the potential has no derivative along `M`. -/
private theorem dcAt_eq_zero {y : ProdSphere M} (hy : y.base ≠ ((0 : ℂ) : OnePoint ℂ))
    (G : SmoothFun (E × ℂ) (ProdSphere M))
    (hG : (fun y : ProdSphere M => Sphere.pot (OnePoint.invChart y.base)) =ᶠ[𝓝 y] G) (v : E) :
    dcAt G y ((v, 0) : E × ℂ) = 0 := by
  obtain ⟨G', hG', -⟩ := Sphere.exists_potential hy
  have h1 : (G : ProdSphere M → ℝ) =ᶠ[𝓝 y] G' ∘ ProdSphere.base :=
    hG.symm.trans (ProdSphere.continuous_base.continuousAt.eventually hG')
  refine mul_eq_zero_of_right _ ?_
  rw [h1.mvfderiv_eq]
  refine (mvfderiv_comp_apply y (G'.contMDiff.mdifferentiableAt (by simp))
    (ProdSphere.contMDiff_base_real.mdifferentiableAt (by simp)) _).trans ?_
  have h3 := ProdSphere.mfderiv_base y (Complex.I • ((v, (0 : ℂ)) : E × ℂ))
  have h4 : (Complex.I • ((v, (0 : ℂ)) : E × ℂ)).2 = 0 := by simp
  refine (congrArg (fun w : ℂ => mvfderiv 𝓘(ℝ, ℂ) G' y.base w) (h3.trans h4)).trans ?_
  exact map_zero (mvfderiv 𝓘(ℝ, ℂ) G' y.base)

/-- The product test configuration. -/
private def prodTest (D : KahlerTorus E M r) : Test D where
  toModel := prodModel D
  Ω := ProdSphere.prodForm D.ω₀
  kahler := ProdSphere.isKahlerForm_prodForm D.kahler
  invariant a b y p q := ProdSphere.prodForm_map (contMDiff_act D.T _) (Sphere.contMDiff_rot_real _)
    (D.preserves a) (Sphere.fubiniStudy_rot b) y p q
  pot := fun y : ProdSphere M => Sphere.pot (OnePoint.invChart y.base)
  div _ := 1
  isPotential := prodIsPotential D
  mom i := (D.m i).comp ⟨ProdSphere.toM, ProdSphere.contMDiff_toM_real⟩
  moment := fun i (y : ProdSphere M) p => by
    have h1 : mvfderiv 𝓘(ℝ, E × ℂ) ((D.m i).comp ⟨ProdSphere.toM, ProdSphere.contMDiff_toM_real⟩) y p =
        mvfderiv 𝓘(ℝ, E) (D.m i) y.toM (p.1 : E) :=
      (mvfderiv_comp_apply y ((D.m i).contMDiff.mdifferentiableAt (by simp))
        (ProdSphere.contMDiff_toM_real.mdifferentiableAt (by simp)) p).trans
          (congrArg (fun v : E => mvfderiv 𝓘(ℝ, E) (D.m i) y.toM v) (ProdSphere.mfderiv_toM y p))
    refine h1.trans ((D.moment i _ _).trans (congrArg Neg.neg ?_))
    rw [prodModel_field]
    exact ((ProdSphere.prodForm_eval₂ D.ω₀ y (D.T.field i y.toM, (0 : ℂ)) p).trans
      (add_eq_left.2 (SmoothBundleForm.eval₂_zero_left _ _ _))).symm
  mom_normalized := fun i (y : ProdSphere M) hy G hG => by
    have h2 : dcAt G y ((prodModel D).field i y) = 0 := by
      rw [prodModel_field]
      exact dcAt_eq_zero hy G hG _
    exact (add_eq_left.2 h2).symm

end Construction

/-- The product with the projective line is a test configuration. -/
theorem exists_isProduct {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {r : ℕ}
    (D : KahlerTorus E M r) : ∃ 𝒳 : Test D, 𝒳.IsProduct :=
  ⟨prodTest D, Function.bijective_id, fun _ => rfl, fun _ => rfl⟩

end WeightedYTD
