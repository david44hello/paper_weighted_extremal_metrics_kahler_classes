/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Inputs.Symmetry
public import WeightedYTD.Derived.PushBase
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import WeightedYTD.Library.TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Tools for the weighted energy on curves, part 2

Weights, integrals, the trace of the round form. Copied from the proof of the slope formula.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

namespace KahlerTorus

omit [T2Space M] [CompactSpace M] in
theorem continuous_mom (u : SmoothFun E M) : Continuous (D.mom u) := by
  refine continuous_pi fun i => ?_
  have h := (mdifferentiable_dc_field (D.T.field_holomorphic i) u).continuous
  exact (D.m i).contMDiff.continuous.add (continuous_const.mul h)

omit [T2Space M] in
theorem isCompact_polytope : IsCompact D.polytope :=
  isCompact_range (continuous_pi fun i => (D.m i).contMDiff.continuous)

omit [T2Space M] [CompactSpace M] in
theorem mom_zero_mem (x : M) : D.mom 0 x ∈ D.polytope := by
  refine ⟨x, funext fun i => ?_⟩
  have h : mvfderiv 𝓘(ℝ, E) (0 : SmoothFun E M) x = 0 := by
    have h0 : ((0 : SmoothFun E M) : M → ℝ) = fun _ => 0 := rfl
    rw [h0]; simp [mvfderiv, mfderiv_const]
  rw [mom, dcAt, h]
  exact ((congrArg (D.m i x + ·) (mul_zero _)).trans (add_zero _)).symm

omit [T2Space M] [CompactSpace M] in
theorem ddc_add_const (u : SmoothFun E M) (c : ℝ) :
    ddc (u + ContMDiffMap.const c) = ddc u := by
  have h1 : ddc (ContMDiffMap.const c : SmoothFun E M) = 0 := by
    rw [ddc, realIDelDelBar_const, smul_zero]
  have h : ddc (u + ContMDiffMap.const c) = ddc u + ddc (ContMDiffMap.const c) := by
    simp only [ddc, map_add, smul_add]
  rw [h, h1, add_zero]

omit [T2Space M] [CompactSpace M] in
theorem form_add_const (u : SmoothFun E M) (c : ℝ) :
    D.form (u + ContMDiffMap.const c) = D.form u := by
  rw [form, form, addDdc, addDdc, ddc_add_const]

omit [T2Space M] [CompactSpace M] in
theorem mom_add_const (u : SmoothFun E M) (c : ℝ) :
    D.mom (u + ContMDiffMap.const c) = D.mom u := by
  funext x i
  have h1 : mvfderiv 𝓘(ℝ, E) (u + ContMDiffMap.const c : SmoothFun E M) x =
      mvfderiv 𝓘(ℝ, E) u x := by
    have h2 := mvfderiv_add (u.contMDiff.mdifferentiableAt (x := x) (by simp))
      (mdifferentiableAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (c := c))
    rw [mvfderiv_const, add_zero] at h2
    exact h2
  rw [mom, mom, dcAt, dcAt, h1]

omit [T2Space M] [CompactSpace M] in
theorem form_smul (u : SmoothFun E M) (t : ℝ) :
    D.form (t • u) = (1 - t) • D.ω₀ + t • D.form u := by
  simp only [form, addDdc, ddc, map_smul]
  module

omit [T2Space M] [CompactSpace M] in
theorem isKahlerForm_smul (u : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (D.form (t • u.1)).IsKahlerForm E := by
  rw [form_smul]
  exact SmoothTwoForm.IsKahler.convex_combination (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t) D.kahler u.kahler

/-- The potential `t u + a`. -/
def segPot (u : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) : D.Pot :=
  ⟨t • u.1 + ContMDiffMap.const a, by
    have h := form_add_const (D := D) (t • u.1) a
    unfold form at h
    rw [h]; exact isKahlerForm_smul u ht, fun b x => by
    change t * u.1 (D.T.real b x) + a = t * u.1 x + a
    rw [u.invariant]⟩

/-- The path `t ↦ t u + a`. -/
def segPath (u : D.Pot) (a : ℝ) : D.SmoothPath (segPot u (Set.left_mem_Icc.2 zero_le_one) a)
    (segPot u (Set.right_mem_Icc.2 zero_le_one) a) where
  toFun t := t • u.1 + ContMDiffMap.const a
  smooth := (contMDiff_fst.mul (u.1.contMDiff.comp contMDiff_snd)).add contMDiff_const
  mem _ ht := ⟨(segPot u ht a).kahler, (segPot u ht a).invariant⟩
  source := rfl
  target := rfl

/-- The path `s ↦ t u + s`. -/
def constPath (u : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    D.SmoothPath (segPot u ht 0) (segPot u ht 1) where
  toFun s := t • u.1 + ContMDiffMap.const s
  smooth := (contMDiff_const.mul (u.1.contMDiff.comp contMDiff_snd)).add contMDiff_fst
  mem s _ := ⟨(segPot u ht s).kahler, (segPot u ht s).invariant⟩
  source := rfl
  target := rfl

omit [CompactSpace M] in
theorem continuous_scal' {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) :
    Continuous (scal β) := by
  have h : scal β = hβ.toContMDiffRiemannianMetric.scalarCurvature := funext fun x => by
    rw [scal, dite_eq_left hβ]
  rw [h]
  exact Bundle.ContMDiffRiemannianMetric.continuous_scalarCurvature _

omit [CompactSpace M] in
/-- The weighted scalar curvature for the weight `1`. -/
theorem scalV_one (β : SmoothTwoForm 𝓘(ℝ, E) M) (ξ : Fin r → M → E) (m : M → Fin r → ℝ)
    (x : M) : scalV β ξ m (fun _ => 1) x = scal β x := by
  have h : iteratedFDeriv ℝ 2 (fun _ : Fin r → ℝ => (1 : ℝ)) = 0 :=
    iteratedFDeriv_const_of_ne two_ne_zero 1
  have h2 : laplacian β (fun _ => (1 : ℝ)) x = 0 := by
    unfold laplacian
    split_ifs with h
    · simp
    · rfl
  simp [scalV, h, h2]

omit [T2Space M] in
theorem intDiv_sub (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) : intDiv β f - intDiv β g = intDiv β fun x => f x - g x := by
  have h := integralTopForm_add_smul_of_compactSpace (complexManifoldOrientation E M)
    (β.wedgePow (finrank ℂ E)).isSmoothForm (hf.sub hg) hg
  simp only [Pi.sub_apply, sub_add_cancel] at h
  unfold intDiv intPow
  rw [h]; ring

omit [T2Space M] in
/-- The integral of a continuous nonnegative function that is positive somewhere is positive. -/
theorem intPow_pos (hn : 0 < finrank ℂ E) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E) {f : M → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) {x₀ : M}
    (hx₀ : 0 < f x₀) : 0 < intPow β f := by
  have : NeZero (2 * finrank ℂ E) := ⟨by omega⟩
  have hnR : finrank ℝ E = 2 * finrank ℂ E := finrank_real_of_complex E
  have hw : ∀ x (b : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      b.orientation = (complexManifoldOrientation E M).orientationAt x →
        0 < (β.wedgePow (finrank ℂ E)).val x b := fun x b hb => by
    have ho := hβ.tames.volumeOrientation_eq_complexManifoldOrientation (n := finrank ℂ E) rfl
    rw [finCongr_refl, Manifold.Orientation.reindex_refl] at ho
    rw [← ho] at hb
    have h := (hβ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
    rw [SmoothTwoForm.volumeForm_apply, _root_.smul_apply, smul_eq_mul] at h
    rw [SmoothForm.wedgePow_apply]
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h
  let bE : Module.Basis (Fin (2 * finrank ℂ E)) ℝ E := Module.finBasisOfFinrankEq ℝ E hnR
  let b₀ : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x₀) :=
    bE.adjustToOrientation ((complexManifoldOrientation E M).orientationAt x₀)
  have hb₀ : b₀.orientation = (complexManifoldOrientation E M).orientationAt x₀ :=
    bE.orientation_adjustToOrientation _
  refine integralTopForm_pos _
    (((β.wedgePow (finrank ℂ E)).isSmoothForm.of_le bot_le).fun_smul_of_continuous hf)
    (isClosed_tsupport _).isCompact (fun x b hb => ?_) ⟨x₀, b₀, hb₀, ?_⟩
  · rw [_root_.smul_apply, smul_eq_mul]
    exact mul_nonneg (h0 x) (hw x b hb).le
  · rw [_root_.smul_apply, smul_eq_mul]
    exact mul_pos hx₀ (hw x₀ b₀ hb₀)

variable (D) in
omit [T2Space M] [CompactSpace M] in
theorem isPosWeight_one' : D.IsPosWeight fun _ => 1 :=
  ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩, fun _ _ => one_pos⟩

/-- The first variation gives a primitive of `u̇ ↦ ∫ u̇ f(m_u) ω_u^{[n]}` for every weight `f` that is
continuous everywhere. -/
theorem hasDerivWithinAt_weight (hV : FirstVariation D) {f : (Fin r → ℝ) → ℝ}
    (hf : D.IsWeight f) (hfc : Continuous f) {u w : D.Pot} (γ : D.SmoothPath u w) {g : M → ℝ}
    (hg : Continuous g) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ x, deriv (fun s => γ.toFun s x) t = g x) :
    HasDerivWithinAt (fun s => D.mabuchi (fun _ => 1) f (γ.toFun s) -
        D.mabuchi (fun _ => 1) (fun _ => 0) (γ.toFun s))
      (intDiv (D.form (γ.toFun t)) fun x => g x * f (D.mom (γ.toFun t) x)) (Set.Icc 0 1) t := by
  have h0 : D.IsWeight fun _ => (0 : ℝ) :=
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩
  have h1 := (hV _ f (isPosWeight_one' D) hf u w γ t ht).sub
    (hV _ (fun _ => 0) (isPosWeight_one' D) h0 u w γ t ht)
  have hs : Continuous (scal (D.form (γ.toFun t))) := continuous_scal' (γ.mem t ht).1
  have hm : Continuous fun x => f (D.mom (γ.toFun t) x) := hfc.comp (continuous_mom _)
  simp only [scalPot, scalV_one, hd] at h1
  refine h1.congr_deriv ((intDiv_sub (D.form (γ.toFun t))
    (f := fun x => g x * (f (D.mom (γ.toFun t) x) - scal (D.form (γ.toFun t)) x))
    (g := fun x => g x * (0 - scal (D.form (γ.toFun t)) x))
    (hg.mul (hm.sub hs)) (hg.mul (continuous_const.sub hs))).trans
      (congrArg _ (funext fun x => ?_)))
  ring

/-- The first variation forces the moment map of every potential into the polytope. The integral of a
weight that vanishes near the polytope does not change along `t u`, since the variation of the energy in
the direction of the constants does not depend on the path. -/
theorem mom_mem_polytope (hV : FirstVariation D) (u : D.Pot) (x : M) :
    D.mom u.1 x ∈ D.polytope := by
  by_contra hx
  have hne : D.polytope.Nonempty := ⟨_, mom_zero_mem x⟩
  set y₀ := D.mom u.1 x
  set d := Metric.infDist y₀ D.polytope
  have hd : 0 < d := (isCompact_polytope.isClosed.notMem_iff_infDist_pos hne).1 hx
  let f : (Fin r → ℝ) → ℝ := fun y => max 0 (d / 2 - dist y y₀)
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ y ∈ Metric.thickening (d / 2) D.polytope, f y = 0 := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
    have h1 : d ≤ dist y₀ z := Metric.infDist_le_dist_of_mem hz
    have h2 := dist_triangle y₀ y z
    rw [dist_comm y₀ y] at h2
    exact max_eq_left (by linarith)
  have hsub : D.polytope ⊆ Metric.thickening (d / 2) D.polytope :=
    Metric.self_subset_thickening (half_pos hd) _
  have hf : D.IsWeight f := ⟨_, Metric.isOpen_thickening, hsub, contDiffOn_const.congr hf0⟩
  let K : SmoothFun E M → ℝ := fun w =>
    D.mabuchi (fun _ => 1) f w - D.mabuchi (fun _ => 1) (fun _ => 0) w
  let I : ℝ → ℝ := fun t => intDiv (D.form (t • u.1)) fun x => 1 * f (D.mom (t • u.1) x)
  -- along the constants the primitive grows with the constant slope `I t`
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, K (t • u.1 + ContMDiffMap.const 1) -
      K (t • u.1 + ContMDiffMap.const 0) = I t := fun t ht => by
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s =>
        K (t • u.1 + ContMDiffMap.const s) - s * I t) 0 (Set.Icc 0 1) s := fun s hs => by
      have h2 := hasDerivWithinAt_weight hV hf hfc (constPath u ht) (g := fun _ => 1)
        continuous_const hs fun x => by
          have h3 : HasDerivAt (fun s : ℝ => t * u.1 x + s) 1 s := (hasDerivAt_id s).const_add _
          exact h3.deriv
      have h4 : (intDiv (D.form ((constPath u ht).toFun s)) fun x =>
          1 * f (D.mom ((constPath u ht).toFun s) x)) = I t := by
        change (intDiv (D.form (t • u.1 + ContMDiffMap.const s)) fun x =>
          1 * f (D.mom (t • u.1 + ContMDiffMap.const s) x)) = I t
        rw [form_add_const, mom_add_const]
      rw [h4] at h2
      exact (h2.sub ((hasDerivWithinAt_id s _).mul_const (I t))).congr_deriv (by ring)
    have h2 := constant_of_derivWithin_zero (fun s hs => (h1 s hs).differentiableWithinAt)
      (fun s hs => (h1 s (Set.Ico_subset_Icc_self hs)).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) s (Set.Ico_subset_Icc_self hs))) 1
      (Set.right_mem_Icc.2 zero_le_one)
    simp only [one_mul, zero_mul, sub_zero] at h2
    linarith
  -- along `t u + a` the slope does not depend on `a`
  have hB : K ((1 : ℝ) • u.1 + ContMDiffMap.const 1) - K ((1 : ℝ) • u.1 + ContMDiffMap.const 0) =
      K ((0 : ℝ) • u.1 + ContMDiffMap.const 1) - K ((0 : ℝ) • u.1 + ContMDiffMap.const 0) := by
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s =>
        K (s • u.1 + ContMDiffMap.const 1) - K (s • u.1 + ContMDiffMap.const 0)) 0
          (Set.Icc 0 1) s := fun s hs => by
      have h2 : ∀ a : ℝ, HasDerivWithinAt (fun s => K (s • u.1 + ContMDiffMap.const a))
          (intDiv (D.form (s • u.1)) fun x => u.1 x * f (D.mom (s • u.1) x))
            (Set.Icc 0 1) s := fun a => by
        have h3 := hasDerivWithinAt_weight hV hf hfc (segPath u a) (g := u.1)
          u.1.contMDiff.continuous hs fun x => by
            have h3 : HasDerivAt (fun s : ℝ => s * u.1 x + a) (u.1 x) s := by
              simpa using ((hasDerivAt_id s).mul_const (u.1 x)).add_const a
            exact h3.deriv
        have h4 : (intDiv (D.form ((segPath u a).toFun s)) fun x =>
            u.1 x * f (D.mom ((segPath u a).toFun s) x)) =
              intDiv (D.form (s • u.1)) fun x => u.1 x * f (D.mom (s • u.1) x) := by
          change (intDiv (D.form (s • u.1 + ContMDiffMap.const a)) fun x =>
            u.1 x * f (D.mom (s • u.1 + ContMDiffMap.const a) x)) = _
          rw [form_add_const, mom_add_const]
        rw [h4] at h3
        exact h3
      exact ((h2 1).sub (h2 0)).congr_deriv (sub_self _)
    exact constant_of_derivWithin_zero (fun s hs => (h1 s hs).differentiableWithinAt)
      (fun s hs => (h1 s (Set.Ico_subset_Icc_self hs)).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) s (Set.Ico_subset_Icc_self hs))) 1
      (Set.right_mem_Icc.2 zero_le_one)
  rw [hA 1 (Set.right_mem_Icc.2 zero_le_one), hA 0 (Set.left_mem_Icc.2 zero_le_one)] at hB
  have h0 : I 0 = 0 := by
    simp only [I, zero_smul]
    have h1 : (fun x => 1 * f (D.mom 0 x)) = fun _ : M => (0 : ℝ) * 0 := funext fun x => by
      rw [hf0 _ (hsub (mom_zero_mem x))]; ring
    rw [h1, intDiv, intPow]
    have h2 := integralTopForm_mul_smul (complexManifoldOrientation E M) 0 (fun _ : M => (0 : ℝ))
      (D.ω₀.wedgePow (finrank ℂ E)).val
    have h3 : D.form 0 = D.ω₀ := by simp [form, addDdc, ddc]
    rw [h3, h2, zero_mul, mul_zero]
  rw [h0] at hB
  have h1 : 0 < I 1 := by
    simp only [I, one_smul, one_mul]
    refine mul_pos (by positivity) (intPow_pos D.dim_pos u.kahler
      (hfc.comp (continuous_mom _)) (fun x => le_max_left _ _) (x₀ := x) ?_)
    change 0 < max 0 (d / 2 - dist y₀ y₀)
    rw [dist_self, sub_zero]
    exact lt_max_of_lt_right (half_pos hd)
  exact h1.ne' hB

end KahlerTorus

/-! ### Integrals of families of functions -/

section Integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

theorem intPow_smul_const (β : SmoothTwoForm 𝓘(ℝ, F) N) (c : ℝ) (f : N → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

/-- A function that vanishes off a null set has integral zero. -/
theorem intPow_eq_zero_of_null [CompactSpace N] [MeasurableSpace F] [BorelSpace F]
    (β : SmoothTwoForm 𝓘(ℝ, F) N) {Z : Set N} (hZ : IsNullSet 𝓘(ℝ, F) Z) {f : N → ℝ}
    (hf : ∀ x ∉ Z, f x = 0) : intPow β f = 0 := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  unfold intPow
  by_cases hi : IntegrableTopForm (I := 𝓘(ℝ, F)) fun x => f x • (β.wedgePow (finrank ℂ F)).val x
  swap
  · exact integralTopForm_eq_zero_of_not_integrable _ _ hi
  obtain ⟨l, hl⟩ := (complexManifoldOrientation F N).exists_lift
  let b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F :=
    Module.finBasisOfFinrankEq ℝ F (finrank_real_of_complex F)
  obtain ⟨m, α, s, hsm, hsub, -, -, hform⟩ := exists_chart_partition_integralTopForm l b
  rw [← hl, hform _ hi, Finset.sum_eq_zero, mul_zero]
  intro i _
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ᵐ y ∂b.addHaar, y ∉ extChartAt 𝓘(ℝ, F) (α i) '' (Z ∩ (extChartAt 𝓘(ℝ, F) (α i)).source) :=
    measure_eq_zero_iff_ae_notMem.1 (hZ.chartwise (α i) b.addHaar)
  refine (ae_restrict_iff' ((hsm i).image_extChartAt (α i) (hsub i))).2 ?_
  filter_upwards [h0] with y hy hys
  obtain ⟨x, hx, rfl⟩ := hys
  have hxZ : x ∉ Z := fun h => hy ⟨x, ⟨h, hsub i hx⟩, rfl⟩
  rw [RoughForm.signedInChartAt_fun_smul, (extChartAt 𝓘(ℝ, F) (α i)).left_inv (hsub i hx), hf x hxZ,
    zero_mul]
  rfl

/-- Dominated convergence for the integrals against the top power of a form. -/
theorem tendsto_intPow [CompactSpace N] [MeasurableSpace F] [BorelSpace F]
    (β : SmoothTwoForm 𝓘(ℝ, F) N) {f : ℕ → N → ℝ} {g : N → ℝ} (hf : ∀ j, Continuous (f j))
    (hg : Continuous g) {C : ℝ} (hb : ∀ j x, |f j x| ≤ C) {Z : Set N} (hZ : IsNullSet 𝓘(ℝ, F) Z)
    (hlim : ∀ x ∉ Z, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Tendsto (fun j => intPow β (f j)) atTop (𝓝 (intPow β g)) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  obtain ⟨l, hl⟩ := (complexManifoldOrientation F N).exists_lift
  let b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F :=
    Module.finBasisOfFinrankEq ℝ F (finrank_real_of_complex F)
  obtain ⟨m, α, s, hsm, hsub, -, -, hform⟩ := exists_chart_partition_integralTopForm l b
  let φ : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) := (β.wedgePow (finrank ℂ F)).val
  have hφ : IsSmoothForm 𝓘(ℝ, F) ∞ φ := (β.wedgePow _).isSmoothForm
  have hi : ∀ {h : N → ℝ}, Continuous h → IntegrableTopForm (I := 𝓘(ℝ, F)) fun x => h x • φ x :=
    fun hh => (hφ.fun_smul_of_continuous hh).integrableTopForm (isClosed_tsupport _).isCompact b
  let σ : Fin m → F → ℝ := fun i => φ.signedInChartAt b (α i) fun x => l.signAt (α i) x
  have hσ : ∀ i, Integrable (σ i) b.addHaar := fun i =>
    signed_coefficient_integrable l (hφ.integrableTopForm (isClosed_tsupport _).isCompact b) b _
  have hval : ∀ {h : N → ℝ}, Continuous h → intPow β h =
      (Orientation.signBasis l.modelOrientation b : ℝ) * ∑ i,
        ∫ y in extChartAt 𝓘(ℝ, F) (α i) '' s i,
          h ((extChartAt 𝓘(ℝ, F) (α i)).symm y) * σ i y ∂b.addHaar := fun {h} hh => by
    unfold intPow
    rw [← hl, hform _ (hi hh)]
    simp only [RoughForm.signedInChartAt_fun_smul]
    rfl
  simp only [hval (hf _), hval hg]
  refine (tendsto_finsetSum _ fun i _ => ?_).const_mul _
  refine tendsto_integral_of_dominated_convergence (fun y => C * |σ i y|) (fun j => ?_)
    ((hσ i).abs.const_mul C).integrableOn (fun j => ?_) ?_
  · have h1 := signed_coefficient_integrable l (hi (hf j)) b (α i)
    have h2 : (RoughForm.signedInChartAt (I := 𝓘(ℝ, F)) (fun x => f j x • φ x) b (α i)
        fun x => l.signAt (α i) x) = fun y => f j ((extChartAt 𝓘(ℝ, F) (α i)).symm y) * σ i y :=
      funext fun y => RoughForm.signedInChartAt_fun_smul _ _ _ _ _ _
    rw [h2] at h1
    exact h1.integrableOn.aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb j _) (abs_nonneg _)
  · have h0 : ∀ᵐ y ∂b.addHaar,
        y ∉ extChartAt 𝓘(ℝ, F) (α i) '' (Z ∩ (extChartAt 𝓘(ℝ, F) (α i)).source) :=
      measure_eq_zero_iff_ae_notMem.1 (hZ.chartwise (α i) b.addHaar)
    refine (ae_restrict_iff' ((hsm i).image_extChartAt (α i) (hsub i))).2 ?_
    filter_upwards [h0] with y hy hys
    obtain ⟨x, hx, rfl⟩ := hys
    have hxZ : x ∉ Z := fun h => hy ⟨x, ⟨h, hsub i hx⟩, rfl⟩
    rw [(extChartAt 𝓘(ℝ, F) (α i)).left_inv (hsub i hx)]
    exact (hlim x hxZ).mul_const _

theorem isNullSet_empty' [MeasurableSpace F] [BorelSpace F] :
    IsNullSet 𝓘(ℝ, F) (∅ : Set N) := by
  rw [isNullSet_iff]
  intro x μ _
  simp

/-- The integrals of a jointly continuous family of functions against a fixed form depend
continuously on the parameter. -/
theorem continuous_intPow_param [CompactSpace N] (β : SmoothTwoForm 𝓘(ℝ, F) N)
    {h : ℝ → N → ℝ} (hh : Continuous fun p : ℝ × N => h p.1 p.2) :
    Continuous fun s => intPow β (h s) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  refine continuous_iff_seqContinuous.2 fun x a hx => ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto x hx).exists_norm_le
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := N))).exists_bound_of_continuousOn hh.continuousOn
  refine tendsto_intPow β (C := C) (fun j => hh.comp (Continuous.prodMk_right (x j)))
    (hh.comp (Continuous.prodMk_right a)) (fun j y => ?_) isNullSet_empty' fun y _ => ?_
  · refine hC (x j, y) ⟨?_, trivial⟩
    exact abs_le.1 (hR _ ⟨j, rfl⟩)
  · exact ((hh.comp (Continuous.prodMk_left y)).tendsto a).comp hx

/-- Two top forms on a vector space are proportional. -/
theorem top_form_eq_smul {k : ℕ} (A B : F [⋀^Fin k]→L[ℝ] ℝ) (b : Module.Basis (Fin k) ℝ F)
    (hB : B b ≠ 0) : A = (A b / B b) • B := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective (b.ext_alternating fun v hv => ?_)
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin k), ∀ i, e i = v i :=
    ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv), fun i => rfl⟩
  have h2 : (fun i => b (v i)) = b ∘ e := funext fun i => by rw [Function.comp_apply, he]
  rw [h2, AlternatingMap.map_perm, AlternatingMap.map_perm]
  congr 1
  exact ((div_mul_cancel₀ (A b) hB).symm : A b = A b / B b * B b)

/-- The top power of a Kähler form does not vanish on a basis. -/
theorem wedgePow_basis_ne_zero {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N)
    (b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F) :
    ((β.wedgePow (finrank ℂ F)).val x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b ≠ 0 := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have hnR : finrank ℝ F = 2 * finrank ℂ F := finrank_real_of_complex F
  have h0 : ((β.wedgePow (finrank ℂ F)).val x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) ≠ 0 := by
    have h := hβ.isNondegenerate.volumeForm_apply_ne_zero hnR x
    intro h0
    apply h
    rw [SmoothTwoForm.volumeForm_apply]
    rw [SmoothForm.wedgePow_apply] at h0
    exact (congrArg _ h0).trans (smul_zero _)
  exact (ContinuousAlternatingMap.map_basis_ne_zero_iff _ b).2 h0

theorem inChartAt_basis_ne_zero {k : ℕ} (φ : RoughForm 𝓘(ℝ, F) N ℝ k) {α x : N}
    (hx : x ∈ (extChartAt 𝓘(ℝ, F) α).source) (b : Module.Basis (Fin k) ℝ F)
    (h : (φ x : F [⋀^Fin k]→L[ℝ] ℝ) ≠ 0) :
    φ.inChartAt α (extChartAt 𝓘(ℝ, F) α x) b ≠ 0 := by
  refine (ContinuousAlternatingMap.map_basis_ne_zero_iff _ b).2 fun h0 => h ?_
  have h1 : (0 : RoughForm 𝓘(ℝ, F) N ℝ k).inChartAt α (extChartAt 𝓘(ℝ, F) α x) = 0 :=
    congrFun (RoughForm.inChartAt_zero (I := 𝓘(ℝ, F)) (F := ℝ) (k := k) α) _
  exact (RoughForm.inChartAt_chart_eq_iff hx).1 (h0.trans h1.symm)

/-- The integral of a jointly continuous family of functions against a jointly continuous family of top
forms depends continuously on the parameter. -/
theorem continuous_integralTopForm_family [CompactSpace N] {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) {Θ : ℝ → RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F)}
    (hΘ : ∀ p : ℝ × N, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (𝓘(ℝ, F).prod 𝓘(ℝ, F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ)) 0
      (fun q : ℝ × N => Bundle.TotalSpace.mk' (F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ)
        (E := fun y : N => TangentSpace 𝓘(ℝ, F) y [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] Bundle.Trivial N ℝ y)
        q.2 (Θ q.1 q.2)) p)
    {g : ℝ → N → ℝ} (hg : Continuous fun p : ℝ × N => g p.1 p.2) :
    Continuous fun s => integralTopForm (complexManifoldOrientation F N) fun x => g s x • Θ s x := by
  have hnR : finrank ℝ F = 2 * finrank ℂ F := finrank_real_of_complex F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  let b : Module.Basis (Fin (2 * finrank ℂ F)) ℝ F := Module.finBasisOfFinrankEq ℝ F hnR
  let τ : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) := (β.wedgePow (finrank ℂ F)).val
  have hτ : IsSmoothForm 𝓘(ℝ, F) ∞ τ := (β.wedgePow _).isSmoothForm
  let ρ : ℝ → N → ℝ := fun s x => (Θ s x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b /
    (τ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b
  have hprop : ∀ s x, (Θ s x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) =
      ρ s x • (τ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) := fun s x =>
    top_form_eq_smul _ _ b (wedgePow_basis_ne_zero hβ x b)
  have hρ : Continuous fun p : ℝ × N => ρ p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    let e := extChartAt 𝓘(ℝ, F) p.2
    have hne : ∀ x ∈ e.source, τ.inChartAt p.2 (e x) b ≠ 0 := fun x hx =>
      inChartAt_basis_ne_zero τ hx b fun h0 => wedgePow_basis_ne_zero hβ x b (by
        change (τ x : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b = 0
        rw [h0]; rfl)
    have hrat : (fun q : ℝ × N => ρ q.1 q.2) =ᶠ[𝓝 p] fun q =>
        (Θ q.1).inChartAt p.2 (e q.2) b / τ.inChartAt p.2 (e q.2) b := by
      have h1 : ∀ᶠ q : ℝ × N in 𝓝 p, q.2 ∈ e.source :=
        continuous_snd.continuousAt.eventually_mem (extChartAt_source_mem_nhds p.2)
      filter_upwards [h1] with q hq
      rw [eq_div_iff (hne _ hq), RoughForm.inChartAt_apply, RoughForm.inChartAt_apply,
        e.left_inv hq]
      exact (DFunLike.congr_fun (hprop q.1 q.2) _).symm
    refine ContinuousAt.congr ?_ hrat.symm
    have hchart : ContinuousAt (fun q : ℝ × N => e q.2) p :=
      (continuousAt_extChartAt p.2).comp continuous_snd.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × N => (Θ q.1).inChartAt p.2 (e q.2)) p := by
      have h3 := ((hΘ (p.1, p.2)).contMDiffAt_inChartAt_family (n := 0)).continuousAt
      exact ContinuousAt.comp (f := fun q : ℝ × N => (e q.2, q.1)) (x := p) h3
        (hchart.prodMk continuous_fst.continuousAt)
    have h4 : ContinuousAt (fun q : ℝ × N => τ.inChartAt p.2 (e q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × N => e q.2) (x := p)
        ((hτ.continuousOn_inChartAt p.2).continuousAt
          ((isOpen_extChartAt_target p.2).mem_nhds (mem_extChartAt_target p.2))) hchart
    have hev : Continuous fun A : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ => A b :=
      continuous_eval_const (b : Fin (2 * finrank ℂ F) → F)
    exact (hev.continuousAt.comp h2).div (hev.continuousAt.comp h4)
      (hne _ (mem_extChartAt_source p.2))
  have hval : ∀ s, (integralTopForm (complexManifoldOrientation F N) fun x => g s x • Θ s x) =
      intPow β fun x => g s x * ρ s x := fun s => by
    unfold intPow
    refine congrArg _ (funext fun x => ?_)
    exact (congrArg (g s x • ·) (hprop s x)).trans (smul_smul _ _ _)
  simp only [hval]
  exact continuous_intPow_param β (hg.mul hρ)

end Integral

/-! ### The central fibre is a null set -/

namespace SncModel

variable (𝒴 : SncModel E M)

omit [T2Space M] [CompactSpace M] in
theorem isClosed_central : IsClosed {y | 𝒴.Central y} :=
  isClosed_singleton.preimage 𝒴.base_continuous

omit [T2Space M] [CompactSpace M] in
/-- In the chart at a central point the central fibre lies in a null set. -/
theorem measure_central_chart [MeasurableSpace (E × ℂ)] [BorelSpace (E × ℂ)]
    (μ : Measure (E × ℂ)) [μ.IsAddHaarMeasure] {y : 𝒴.Y} (hy : 𝒴.Central y) :
    μ (𝒴.chart y '' ({p | 𝒴.Central p} ∩ (𝒴.chart y).source)) = 0 := by
  have h1 : 𝒴.chart y '' ({p | 𝒴.Central p} ∩ (𝒴.chart y).source) ⊆
      ⋃ i : {i | y ∈ 𝒴.comp i}, (fun v => v - 𝒴.chart y y) ⁻¹'
        (LinearMap.ker ((𝒴.eqn y i : E × ℂ →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ) :
          Set (E × ℂ)) := by
    rintro _ ⟨p, ⟨hp, hps⟩, rfl⟩
    have h2 := (𝒴.central_iff hy hps).1 hp
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h2
    have h3 : 𝒴.localEqn_push y i p = 0 := by
      by_contra hne
      exact pow_ne_zero _ hne hi
    have hyi : y ∈ 𝒴.comp i := by
      by_contra hn
      simp [localEqn_push, hn] at h3
    refine Set.mem_iUnion.2 ⟨⟨i, hyi⟩, ?_⟩
    simpa [localEqn_push, hyi] using h3
  refine measure_mono_null h1 (measure_iUnion_null fun i => ?_)
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  refine Measure.addHaar_submodule μ _ fun htop => ?_
  have h4 := (𝒴.independent y hy).ne_zero i
  refine h4 (ContinuousLinearMap.ext fun v => ?_)
  have h5 : v ∈ LinearMap.ker ((𝒴.eqn y i : E × ℂ →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ) := by
    rw [htop]; trivial
  exact h5

omit [T2Space M] [CompactSpace M] in
theorem isNullSet_central [MeasurableSpace (E × ℂ)] [BorelSpace (E × ℂ)] :
    IsNullSet 𝓘(ℝ, E × ℂ) {y | 𝒴.Central y} := by
  rw [isNullSet_iff]
  intro x μ _
  obtain ⟨t, ht⟩ := 𝒴.isClosed_central.isCompact.elim_nhds_subcover
    (fun y => (𝒴.chart y).source) fun y _ => (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2
  let e := extChartAt 𝓘(ℝ, E × ℂ) x
  have h1 : e '' ({y | 𝒴.Central y} ∩ e.source) ⊆ ⋃ y ∈ t,
      (e ∘ (𝒴.chart y).symm) '' (𝒴.chart y '' ({p | 𝒴.Central p} ∩ (𝒴.chart y).source) ∩
        ((𝒴.chart y).target ∩ (𝒴.chart y).symm ⁻¹' e.source)) := by
    rintro _ ⟨p, ⟨hp, hps⟩, rfl⟩
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (ht.2 hp)
    refine Set.mem_iUnion₂.2 ⟨y, hyt, 𝒴.chart y p, ⟨⟨p, ⟨hp, hy⟩, rfl⟩,
      (𝒴.chart y).map_source hy, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (𝒴.chart y).left_inv hy]; exact hps
    · rw [Function.comp_apply, (𝒴.chart y).left_inv hy]
  refine measure_mono_null h1 ((measure_biUnion_null_iff t.countable_toSet).2 fun y hyt => ?_)
  have hy : 𝒴.Central y := ht.1 y hyt
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (fun v hv => ?_)
    (measure_mono_null Set.inter_subset_left (𝒴.measure_central_chart μ hy))
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.chart y).symm v :=
    contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv.2.1
  have h3 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (extChartAt 𝓘(ℂ, E × ℂ) x)
      ((𝒴.chart y).symm v) := contMDiffAt_extChartAt' (by simpa [e] using hv.2.2)
  exact (((h3.comp v h2).contDiffAt.differentiableAt (by simp)).restrictScalars ℝ).differentiableWithinAt

end SncModel

/-! ### The trace of the round form -/

section Trace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- The square of the norm of a linear form with respect to a quadratic form is a maximum over the unit
sphere. -/
theorem sSup_norm_sq_eq [Nontrivial F] [FiniteDimensional ℂ F] {Q : F → ℝ} (hQc : Continuous Q)
    (hQ : ∀ (c : ℝ) v, Q (c • v) = c ^ 2 * Q v) (hpos : ∀ v, v ≠ 0 → 0 < Q v) (L : F →L[ℂ] ℂ) :
    sSup {a : ℝ | ∃ w, Q w ≤ 1 ∧ a = ‖L w‖ ^ 2} =
      sSup ((fun v => ‖L v‖ ^ 2 / Q v) '' Metric.sphere (0 : F) 1) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have hne : ∀ v ∈ Metric.sphere (0 : F) 1, v ≠ 0 := fun v hv h => by simp [h] at hv
  have hc : ContinuousOn (fun v => ‖L v‖ ^ 2 / Q v) (Metric.sphere (0 : F) 1) :=
    ((L.continuous.norm.pow 2).continuousOn).div hQc.continuousOn fun v hv => (hpos v (hne v hv)).ne'
  have hbdd := ((isCompact_sphere (0 : F) 1).image_of_continuousOn hc).bddAbove
  have hnn : ((fun v => ‖L v‖ ^ 2 / Q v) '' Metric.sphere (0 : F) 1).Nonempty :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).image _
  have hsc : ∀ (c : ℝ) v, ‖L (c • v)‖ ^ 2 = c ^ 2 * ‖L v‖ ^ 2 := fun c v => by
    have h : L (c • v) = c • L v := (L.restrictScalars ℝ).map_smul c v
    rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hle : ∀ a ∈ {a : ℝ | ∃ w, Q w ≤ 1 ∧ a = ‖L w‖ ^ 2},
      a ≤ sSup ((fun v => ‖L v‖ ^ 2 / Q v) '' Metric.sphere (0 : F) 1) := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases h0 : w = 0
    · obtain ⟨v, hv⟩ : (Metric.sphere (0 : F) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
      refine le_trans ?_ (le_csSup hbdd ⟨v, hv, rfl⟩)
      rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]
      exact div_nonneg (sq_nonneg _) (hpos v (hne v hv)).le
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hv : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : F) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      refine le_trans ?_ (le_csSup hbdd ⟨_, hv, rfl⟩)
      change _ ≤ ‖L (‖w‖⁻¹ • w)‖ ^ 2 / Q (‖w‖⁻¹ • w)
      rw [hsc, hQ, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hn)), le_div_iff₀ (hpos w h0)]
      exact mul_le_of_le_one_right (sq_nonneg _) hw
  refine le_antisymm (csSup_le ⟨_, 0, ?_, rfl⟩ hle) (csSup_le hnn ?_)
  · have h := hQ 0 0
    rw [zero_smul] at h
    rw [h]; simp
  · rintro _ ⟨v, hv, rfl⟩
    have hq := hpos v (hne v hv)
    refine le_csSup ⟨_, hle⟩ ⟨(Real.sqrt (Q v))⁻¹ • v, ?_, ?_⟩
    · rw [hQ, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
    · change ‖L v‖ ^ 2 / Q v = _
      rw [hsc, inv_pow, Real.sq_sqrt hq.le, div_eq_inv_mul]

/-- The complex differential of a function as a linear form on the model space. -/
def cderiv (f : N → ℂ) (x : N) : F →L[ℂ] ℂ := mfderiv 𝓘(ℂ, F) 𝓘(ℂ, ℂ) f x

variable [IsManifold 𝓘(ℂ, F) ∞ N]

theorem eval₂_real_smul (β : SmoothTwoForm 𝓘(ℝ, F) N) (x : N) (c : ℝ) (w : F) :
    β.eval₂ x (c • w : F) (Complex.I • (c • w) : F) = c ^ 2 * β.eval₂ x w (Complex.I • w : F) := by
  have h1 : Complex.I • (c • w) = c • (Complex.I • w) := smul_comm _ _ _
  rw [h1]
  refine (SmoothBundleForm.eval₂_smul_left β x c _ _).trans ?_
  refine (congrArg (c • ·) (SmoothBundleForm.eval₂_smul_right β x c _ _)).trans ?_
  change c * (c * _) = _
  ring

/-- The square of the norm of the differential of a holomorphic function is continuous. -/
theorem continuousAt_norm_sq_mfderiv [Nontrivial F] [FiniteDimensional ℂ F]
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) {f : N → ℂ} {x₀ : N}
    (hf : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ f x₀) :
    ContinuousAt (fun x => sSup {a : ℝ | ∃ w : F, β.eval₂ x w (Complex.I • w : F) ≤ 1 ∧
      a = ‖cderiv f x w‖ ^ 2}) x₀ := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  let e := extChartAt 𝓘(ℂ, F) x₀
  let f' : F → ℂ := f ∘ e.symm
  -- the set where everything is regular
  have hfe : ContDiffAt ℂ ∞ f' (e x₀) := by
    have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ e.symm (e x₀) :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    exact (ContMDiffAt.comp (e x₀) (by rw [extChartAt_to_inv]; exact hf) h1).contDiffAt
  obtain ⟨U, hU, hfU⟩ := hfe.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem
    (by simpa using hU : U ∈ 𝓝 (e x₀))
    ((isOpen_extChartAt_target (I := 𝓘(ℂ, F)) x₀).mem_nhds (mem_extChartAt_target x₀)))
  have hfV : ContDiffOn ℂ 1 f' V := hfU.mono fun z hz => (hVU hz).1
  let B : F → F [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt (I := 𝓘(ℝ, F)) (F := ℝ) (k := 2) β.val x₀
  have hB : ContinuousOn B V :=
    ((β.isSmoothForm.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).continuousOn_inChartAt x₀).mono
      fun z hz => (hVU hz).2
  have hL : ContinuousOn (fderiv ℂ f') V := hfV.continuousOn_fderiv_of_isOpen hVo le_rfl
  -- the formula in the chart
  have hkey : ∀ z ∈ V, sSup {a : ℝ | ∃ w : F, β.eval₂ (e.symm z) w (Complex.I • w : F) ≤ 1 ∧
      a = ‖cderiv f (e.symm z) w‖ ^ 2} =
        sSup ((fun v => ‖fderiv ℂ f' z v‖ ^ 2 / B z ![v, Complex.I • v]) ''
          Metric.sphere (0 : F) 1) ∧ ∀ v, v ≠ 0 → 0 < B z ![v, Complex.I • v] := fun z hz => by
    have hzt : z ∈ e.target := (hVU hz).2
    let A : F → F := fun v => (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm (Set.range 𝓘(ℂ, F)) z v : F)
    have hinv : (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm (Set.range 𝓘(ℂ, F)) z).IsInvertible :=
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, F)) hzt
    have hAs : Function.Surjective A := hinv.surjective
    have hAi : ∀ v, v ≠ 0 → A v ≠ 0 := fun v hv h0 =>
      hv ((injective_iff_map_eq_zero _).1 hinv.injective v h0)
    have hAI : ∀ v, A (Complex.I • v) = Complex.I • A v := fun v =>
      map_smul (mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm (Set.range 𝓘(ℂ, F)) z) Complex.I v
    have hd : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm z :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, F)) (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ, F)) x₀).mem_nhds hzt)).mdifferentiableAt (by simp)
    have hAR : ∀ v, (mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm
        (Set.range 𝓘(ℝ, F)) z v : F) = A v := fun v => by
      simp only [A]
      rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ,
        mfderivWithin_univ]
      exact hd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v
    have hBA : ∀ v, B z ![v, Complex.I • v] = β.eval₂ (e.symm z) (A v) (Complex.I • A v : F) :=
      fun v => by
        refine (RoughForm.inChartAt_apply _ _ _ _).trans (Eq.trans ?_
          (SmoothBundleForm.eval₂_apply β _ _ _).symm)
        refine congrArg _ (funext fun i => ?_)
        fin_cases i
        · exact hAR v
        · exact (hAR _).trans (hAI v)
    have hfd : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) f (e.symm z) := by
      have h1 : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) f' (e (e.symm z)) := by
        rw [e.right_inv hzt]
        exact ((hfV.contDiffAt (hVo.mem_nhds hz)).differentiableAt one_ne_zero).mdifferentiableAt
      have h2 := h1.comp (e.symm z) (mdifferentiableAt_extChartAt (I := 𝓘(ℂ, F))
        (by simpa [e] using e.map_target hzt))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ, F)) x₀).mem_nhds (e.map_target hzt)]
        with y hy
      simp only [f', Function.comp_apply]
      rw [e.left_inv hy]
    have hLA : ∀ v, fderiv ℂ f' z v = cderiv f (e.symm z) (A v) := fun v => by
      have h1 := mfderiv_comp_apply z hfd hd v
      have h2 : A v = mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) e.symm z v := by
        simp only [A]
        rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
      exact (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℂ) (f := f') (x := z)) v).symm.trans
        (h1.trans (congrArg (cderiv (F := F) f (e.symm z)) h2.symm))
    have hBp : ∀ v, v ≠ 0 → 0 < B z ![v, Complex.I • v] := fun v hv => by
      rw [hBA]
      exact kahler_pos_push hβ _ (hAi v hv)
    refine ⟨?_, hBp⟩
    rw [← sSup_norm_sq_eq (Q := fun v => B z ![v, Complex.I • v])]
    · congr 1
      ext a
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨v, rfl⟩ := hAs w
        exact ⟨v, by rw [hBA]; exact hw, by rw [hLA]⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨A v, by rw [← hBA]; exact hv, by rw [hLA]⟩
    · exact (B z).cont.comp (by fun_prop)
    · intro c v
      have h1 : A (c • v) = c • A v := by
        refine (hAR _).symm.trans (Eq.trans ?_ (congrArg (c • ·) (hAR v)))
        exact map_smul (mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm
          (Set.range 𝓘(ℝ, F)) z) c v
      simp only [hBA]
      rw [h1]
      exact eval₂_real_smul β _ c _
    · exact hBp
  -- the maximum over the sphere is continuous
  have hcont : Continuous fun z : V => sSup ((fun v => ‖fderiv ℂ f' z v‖ ^ 2 /
      B z ![v, Complex.I • v]) '' Metric.sphere (0 : F) 1) := by
    let g : V → Metric.sphere (0 : F) 1 → ℝ := fun z v =>
      ‖fderiv ℂ f' z (v : F)‖ ^ 2 / B z ![(v : F), Complex.I • (v : F)]
    have h1 : Continuous fun p : V × Metric.sphere (0 : F) 1 => g p.1 p.2 := by
      have h2 : Continuous fun p : V × Metric.sphere (0 : F) 1 => fderiv ℂ f' p.1 (p.2 : F) :=
        ((continuousOn_iff_continuous_domRestrict.1 hL).comp continuous_fst).clm_apply
          (continuous_subtypeVal.comp continuous_snd)
      have h3 : Continuous fun p : V × Metric.sphere (0 : F) 1 =>
          B p.1 ![(p.2 : F), Complex.I • (p.2 : F)] := by
        have h4 : Continuous fun p : V × Metric.sphere (0 : F) 1 => B p.1 :=
          (continuousOn_iff_continuous_domRestrict.1 hB).comp continuous_fst
        have h5 : Continuous fun p : V × Metric.sphere (0 : F) 1 =>
            (![(p.2 : F), Complex.I • (p.2 : F)] : Fin 2 → F) := by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact continuous_subtypeVal.comp continuous_snd
          · exact (continuous_subtypeVal.comp continuous_snd).const_smul Complex.I
        exact h4.eval h5
      refine (h2.norm.pow 2).div h3 fun p => ((hkey p.1 p.1.2).2 _ fun h0 => ?_).ne'
      have h6 : ‖(p.2 : F)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
      rw [h0, norm_zero] at h6
      exact zero_ne_one h6
    have h2 := (isCompact_univ (X := Metric.sphere (0 : F) 1)).continuous_sSup (f := g) h1
    refine h2.congr fun z => ?_
    congr 1
    ext a
    simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, g]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h⟩⟩
  have h1 : ContinuousAt (fun x => sSup ((fun v => ‖fderiv ℂ f' (e x) v‖ ^ 2 /
      B (e x) ![v, Complex.I • v]) '' Metric.sphere (0 : F) 1)) x₀ := by
    have h2 : ContinuousOn (fun z => sSup ((fun v => ‖fderiv ℂ f' z v‖ ^ 2 /
        B z ![v, Complex.I • v]) '' Metric.sphere (0 : F) 1)) V :=
      continuousOn_iff_continuous_domRestrict.2 hcont
    exact ContinuousAt.comp (f := e) (x := x₀) (h2.continuousAt (hVo.mem_nhds hxV))
      (continuousAt_extChartAt x₀)
  refine h1.congr ?_
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℂ, F)) x₀).eventually_mem (hVo.mem_nhds hxV),
    extChartAt_source_mem_nhds (I := 𝓘(ℂ, F)) x₀] with x hx hxs
  rw [← (hkey _ hx).1, e.left_inv hxs]

end Trace

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
theorem isOpen_base_ne : IsOpen {y | 𝒳.base y ≠ OnePoint.infty} :=
  (isClosed_singleton.preimage 𝒳.base_continuous).isOpen_compl

omit [T2Space M] [CompactSpace M] in
theorem contMDiffAt_tau {y : 𝒳.Y} (hy : 𝒳.base y ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun y => coordZero (𝒳.base y)) y :=
  𝒳.base_holomorphic.contMDiffAt (𝒳.isOpen_base_ne.mem_nhds hy)

omit [T2Space M] [CompactSpace M] in
theorem continuousAt_baseTrace {y : 𝒳.Y} (hy : 𝒳.base y ≠ OnePoint.infty) :
    ContinuousAt 𝒳.baseTrace y := by
  have : Nontrivial (E × ℂ) := inferInstance
  have h1 := (𝒳.contMDiffAt_tau hy).continuousAt
  have h2 := continuousAt_norm_sq_mfderiv 𝒳.kahler (𝒳.contMDiffAt_tau hy)
  exact (continuousAt_const.div ((continuousAt_const.add (h1.norm.pow 2)).pow 2)
    (by positivity : (0 : ℝ) < (1 + ‖coordZero (𝒳.base y)‖ ^ 2) ^ 2).ne').mul h2

omit [T2Space M] [CompactSpace M] in
theorem base_point_ne {l : ℂ} (hl : l ≠ 0) (x : M) : 𝒳.base (𝒳.point x l) ≠ OnePoint.infty := by
  rw [𝒳.base_point, ite_eq_right hl]
  exact OnePoint.coe_ne_infty _

omit [T2Space M] [CompactSpace M] in
theorem coordZero_point {l : ℂ} (hl : l ≠ 0) (x : M) :
    coordZero (𝒳.base (𝒳.point x l)) = l⁻¹ := by
  rw [𝒳.base_point, ite_eq_right hl]
  rfl

omit [T2Space M] [CompactSpace M] in
theorem baseDeriv_ne_zero {l : ℂ} (hl : l ≠ 0) (x : M) :
    ∃ w : E × ℂ, 𝒳.baseDeriv (𝒳.point x l) w ≠ 0 := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ fun l => 𝒳.point x l :=
    𝒳.point_holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 := mfderiv_comp_apply l
    ((𝒳.contMDiffAt_tau (𝒳.base_point_ne hl x)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (x := l) (by simp)) (1 : ℂ)
  have h2 : ((fun y => coordZero (𝒳.base y)) ∘ fun l => 𝒳.point x l) =ᶠ[𝓝 l] fun l => l⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hl] with l' hl'
    exact 𝒳.coordZero_point hl' x
  have h3 : (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ((fun y => coordZero (𝒳.base y)) ∘ fun l => 𝒳.point x l) l
      (1 : ℂ) : ℂ) = -(l ^ 2)⁻¹ := by
    rw [h2.mfderiv_eq]
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℂ) (f := fun l : ℂ => l⁻¹) (x := l))
      (1 : ℂ)).trans (hasDerivAt_inv hl).deriv
  refine ⟨mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) (fun l => 𝒳.point x l) l (1 : ℂ), fun h0 => ?_⟩
  have h4 : -(l ^ 2)⁻¹ = (0 : ℂ) := h3.symm.trans (h1.trans h0)
  exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hl)) h4

omit [T2Space M] [CompactSpace M] in
theorem baseTrace_pos {l : ℂ} (hl : l ≠ 0) (x : M) : 0 < 𝒳.baseTrace (𝒳.point x l) := by
  have : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
  have : ProperSpace (E × ℂ) := FiniteDimensional.proper ℝ (E × ℂ)
  set y := 𝒳.point x l
  let Q : E × ℂ → ℝ := fun w => 𝒳.Ω.eval₂ y w (Complex.I • w : E × ℂ)
  have hQs : ∀ (c : ℝ) w, Q (c • w) = c ^ 2 * Q w := fun c w => eval₂_real_smul 𝒳.Ω y c w
  have hQp : ∀ w, w ≠ 0 → 0 < Q w := fun w hw => kahler_pos_push 𝒳.kahler y hw
  have hQc : Continuous Q := by
    have h : Q = fun w : E × ℂ => (𝒳.Ω.val y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) ![w, Complex.I • w] :=
      funext fun w => SmoothBundleForm.eval₂_apply 𝒳.Ω y _ _
    rw [h]
    exact ((𝒳.Ω.val y : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ).cont).comp (by fun_prop)
  obtain ⟨w, hw⟩ := 𝒳.baseDeriv_ne_zero hl x
  have hw0 : w ≠ 0 := fun h => hw (by rw [h, map_zero])
  refine mul_pos (by positivity) ?_
  have hne : ∀ v ∈ Metric.sphere (0 : E × ℂ) 1, v ≠ 0 := fun v hv h => by simp [h] at hv
  have hc : ContinuousOn (fun v => ‖𝒳.baseDeriv y v‖ ^ 2 / Q v) (Metric.sphere (0 : E × ℂ) 1) :=
    (((𝒳.baseDeriv y).continuous.norm.pow 2).continuousOn).div hQc.continuousOn
      fun v hv => (hQp v (hne v hv)).ne'
  have hbdd := ((isCompact_sphere (0 : E × ℂ) 1).image_of_continuousOn hc).bddAbove
  have h1 := sSup_norm_sq_eq hQc hQs hQp (𝒳.baseDeriv y)
  refine lt_of_lt_of_eq ?_ h1.symm
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hv : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E × ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  refine lt_of_lt_of_le ?_ (le_csSup hbdd ⟨_, hv, rfl⟩)
  refine div_pos (pow_pos (norm_pos_iff.2 fun h0 => hw ?_) 2) (hQp _ (hne _ hv))
  have h2 : 𝒳.baseDeriv y (‖w‖⁻¹ • w) = ‖w‖⁻¹ • 𝒳.baseDeriv y w :=
    ((𝒳.baseDeriv y).restrictScalars ℝ).map_smul _ _
  rw [h2] at h0
  exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero hn)

omit [T2Space M] [CompactSpace M] in
/-- The logarithm of the trace is continuous along the smooth ray. -/
theorem continuous_log_baseTrace : Continuous fun p : ℝ × M =>
    Real.log (𝒳.baseTrace (𝒳.point p.2 (Real.exp p.1 : ℂ))) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h0 : (Real.exp p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ContinuousAt.log ?_ (𝒳.baseTrace_pos h0 p.2).ne'
  exact ContinuousAt.comp (f := fun p : ℝ × M => 𝒳.point p.2 (Real.exp p.1 : ℂ)) (x := p)
    (𝒳.continuousAt_baseTrace (𝒳.base_point_ne h0 p.2)) 𝒳.contMDiff_point_exp.continuous.continuousAt

omit [T2Space M] [CompactSpace M] in
theorem baseTrace_bounds' : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ x : M,
    0 < 𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)) ∧ 𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)) ≤ C := by
  let K : Set 𝒳.Y := 𝒳.base ⁻¹' ((fun z : ℂ => (z : OnePoint ℂ)) '' Metric.closedBall 0 1)
  have hK : IsCompact K := (((isCompact_closedBall (0 : ℂ) 1).image
    OnePoint.continuous_coe).isClosed.preimage 𝒳.base_continuous).isCompact
  have hcont : ContinuousOn 𝒳.baseTrace K := fun y hy => by
    obtain ⟨z, -, hz⟩ := hy
    exact (𝒳.continuousAt_baseTrace (by rw [← hz]; exact OnePoint.coe_ne_infty z)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs x => ?_⟩
  have h0 : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ⟨𝒳.baseTrace_pos h0 x, (le_abs_self _).trans (hC _ ⟨(Real.exp s : ℂ)⁻¹, ?_, ?_⟩)⟩
  · rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos s)]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp hs)
  · rw [𝒳.base_point, ite_eq_right h0]

end Test

/-! ### Continuity of the modified energy -/

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
theorem slice_val (l : ℂ) (x : M) :
    ((D.form (𝒳.slice l)).val x : E [⋀^Fin 2]→L[ℝ] ℝ) =
      (𝒳.Ω.val (𝒳.point x l) : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) x) := by
  ext v
  have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  have h := 𝒳.form_slice l x (v 0) (v 1)
  refine Eq.trans ?_ (((SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans h).trans
    ((SmoothBundleForm.eval₂_apply 𝒳.Ω _ _ _).trans ?_))
  · exact congrArg _ hv
  · refine congrArg (𝒳.Ω.val (𝒳.point x l)) (funext fun i => ?_)
    fin_cases i <;> rfl

omit [T2Space M] [CompactSpace M] in
/-- The powers of the forms along the smooth ray are pullbacks of one form. -/
theorem wedgePow_slice (l : ℂ) (k : ℕ) (x : M) :
    ((D.form (𝒳.slice l)).wedgePow k).val x =
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x l) (𝒳.Ω.wedgePow k).val x := by
  have h1 : ((D.form (𝒳.slice l)).wedgePow k).val x =
      ContinuousAlternatingMap.wedgePow
        ((D.form (𝒳.slice l)).val x : E [⋀^Fin 2]→L[ℝ] ℝ) k := SmoothForm.wedgePow_apply _ _ _
  have h2 : ((𝒳.Ω.wedgePow k).val (𝒳.point x l) : (E × ℂ) [⋀^Fin (2 * k)]→L[ℝ] ℝ) =
      ContinuousAlternatingMap.wedgePow
        (𝒳.Ω.val (𝒳.point x l) : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) k := SmoothForm.wedgePow_apply _ _ _
  rw [h1, slice_val, ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, ← h2]
  ext v
  exact (mpullback_apply (fun x => 𝒳.point x l) (𝒳.Ω.wedgePow k).val x v).symm

omit [T2Space M] in
/-- Integrals of continuous families along the smooth ray are continuous. -/
theorem continuous_intDiv_slice {g : ℝ → M → ℝ}
    (hg : Continuous fun p : ℝ × M => g p.1 p.2) :
    Continuous fun s : ℝ => intDiv (D.form (𝒳.slice (Real.exp s : ℂ))) (g s) := by
  refine continuous_const.mul ?_
  refine continuous_integralTopForm_family D.kahler (Θ := fun s =>
    ((D.form (𝒳.slice (Real.exp s : ℂ))).wedgePow (finrank ℂ E)).val) (fun p => ?_) hg
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)) 0
      (fun q : ℝ × M => Bundle.TotalSpace.mk' (E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
        (E := fun y : M => TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] Bundle.Trivial M ℝ y)
        q.2 (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x (Real.exp q.1 : ℂ))
          (𝒳.Ω.wedgePow (finrank ℂ E)).val q.2)) p := by
    refine ContMDiffAt.mpullback_form_family (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (n := 1)
      (f := fun (q : ℝ × M) x => 𝒳.point x (Real.exp q.1 : ℂ)) (g := Prod.snd) (p₀ := p)
      (((𝒳.Ω.wedgePow (finrank ℂ E)).isSmoothForm.of_le (by simp)).contMDiff _) ?_
      contMDiffAt_snd (by simp)
    have h2 : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℂ) ∞
        fun q : (ℝ × M) × M => 𝒳.point q.2 (Real.exp q.1.1 : ℂ) :=
      𝒳.contMDiff_point_exp.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
    exact (h2.of_le (by simp)) _
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact congrArg (Bundle.TotalSpace.mk' (E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ)
    (E := fun y : M => TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] Bundle.Trivial M ℝ y)
    q.2) (𝒳.wedgePow_slice _ _ q.2)

theorem mom_point_mem (hV : FirstVariation D) (l : ℂ) (x : M) :
    (fun i => 𝒳.mom i (𝒳.point x l)) ∈ D.polytope := by
  have h := KahlerTorus.mom_mem_polytope hV (𝒳.slicePot l) x
  have h1 : D.mom (𝒳.slice l) x = fun i => 𝒳.mom i (𝒳.point x l) :=
    funext fun i => 𝒳.mom_slice l x i
  rwa [show (𝒳.slicePot l).1 = 𝒳.slice l from rfl, h1] at h

theorem mom_mem (hV : FirstVariation D) (y : 𝒳.Y) : (fun i => 𝒳.mom i y) ∈ D.polytope := by
  have hc : IsClosed {y | (fun i => 𝒳.mom i y) ∈ D.polytope} :=
    KahlerTorus.isCompact_polytope.isClosed.preimage
      (continuous_pi fun i => (𝒳.mom i).contMDiff.continuous)
  have h : Set.univ ⊆ {y | (fun i => 𝒳.mom i y) ∈ D.polytope} := by
    rw [← 𝒳.dense_not_central_push.closure_eq]
    refine closure_minimal (fun y hy => ?_) hc
    obtain ⟨x, l, rfl⟩ := 𝒳.eq_point hy
    exact 𝒳.mom_point_mem hV l x
  exact h trivial

/-- A weight of the moment map is continuous on the total space. -/
theorem continuous_weight (hV : FirstVariation D) {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    Continuous fun y => v fun i => 𝒳.mom i y := by
  obtain ⟨O, -, hsub, hvO⟩ := hv
  exact hvO.continuousOn.comp_continuous
    (continuous_pi fun i => (𝒳.mom i).contMDiff.continuous) fun y => hsub (𝒳.mom_mem hV y)

theorem continuous_mabuchi (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    Continuous fun s => D.mabuchi v q (P s).1 := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  let γ : D.SmoothPath (P (s₀ - 1)) (P (s₀ + 1)) :=
    { toFun := fun t => (P (s₀ - 1 + 2 * t)).1
      smooth := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
            fun p : ℝ × M => (s₀ - 1 + 2 * p.1, p.2) :=
          (contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd
        exact (𝒳.contMDiff_ray.comp h1).congr fun p => hP _ _
      mem := fun t _ => ⟨(P _).kahler, (P _).invariant⟩
      source := by simp
      target := by congr 2; ring }
  have h1 := (hV v q hv hq _ _ γ (1 / 2) ⟨by norm_num, by norm_num⟩).continuousWithinAt
  have h2 : ContinuousAt (fun t : ℝ => D.mabuchi v q (P (s₀ - 1 + 2 * t)).1) (1 / 2) :=
    h1.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have h3 : ContinuousAt (fun s : ℝ => (s - (s₀ - 1)) / 2) s₀ := by fun_prop
  have h4 : (s₀ - (s₀ - 1)) / 2 = 1 / 2 := by ring
  have h5 := ContinuousAt.comp (f := fun s : ℝ => (s - (s₀ - 1)) / 2) (x := s₀)
    (by rw [h4]; exact h2) h3
  refine h5.congr (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  congr 3
  ring

theorem continuous_modifiedMabuchi' (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) :
    Continuous (𝒳.modifiedMabuchi v q P) := by
  have h1 : 𝒳.modifiedMabuchi v q P = fun s => (2 * Real.pi)⁻¹ * D.mabuchi v q (P s).1 -
      intDiv (D.form (𝒳.slice (Real.exp s : ℂ))) fun x =>
        Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ))) *
          v fun i => 𝒳.mom i (𝒳.point x (Real.exp s : ℂ)) := funext fun s => by
    unfold modifiedMabuchi
    simp only [hP.mom_eq]
    rw [hP.val_eq]
  rw [h1]
  refine (continuous_const.mul (𝒳.continuous_mabuchi hV hv hq hP)).sub
    (𝒳.continuous_intDiv_slice (𝒳.continuous_log_baseTrace.mul ?_))
  exact (𝒳.continuous_weight hV hv.1).comp 𝒳.contMDiff_point_exp.continuous

end Test

/-! ### The slope of the modified energy -/

section Round

/-- The round form has area `4π`. -/
theorem integral_round : ∫ l : ℂ, (4 : ℝ) / (1 + ‖l‖ ^ 2) ^ 2 = 4 * Real.pi := by
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => (4 : ℝ) / (1 + y ^ 2) ^ 2)
  have h2 : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 : ℝ) / (1 + y ^ 2))
      (y ^ (finrank ℝ ℂ - 1) • ((4 : ℝ) / (1 + y ^ 2) ^ 2)) y := fun y _ => by
    have h0 : (1 + y ^ 2) ≠ 0 := by positivity
    have h3 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    refine ((hasDerivAt_const y (-(2 : ℝ))).div h3 h0).congr_deriv ?_
    rw [Complex.finrank_real_complex, smul_eq_mul]
    field_simp
    ring
  have ht : Tendsto (fun y : ℝ => -(2 : ℝ) / (1 + y ^ 2)) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h4 := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y hy => by
    have : (0 : ℝ) < y := hy
    rw [smul_eq_mul]; positivity) ht
  rw [h1, h2, h4, Complex.finrank_real_complex]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem integrable_round : Integrable fun l : ℂ => (4 : ℝ) / (1 + ‖l‖ ^ 2) ^ 2 := by
  by_contra h
  have h1 := integral_round
  rw [integral_undef h] at h1
  exact absurd h1.symm (by positivity)

theorem continuousAt_coordInfty {p : OnePoint ℂ} (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContinuousAt coordInfty p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_inv₀ fun h => hp (by rw [h])

end Round

section Laplacian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]

omit [T2Space N] in
open Bundle in
theorem continuous_laplacian {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    {f : N → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 2 f) : Continuous (laplacian β f) := by
  let _ : Bundle.RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    ⟨hβ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h : laplacian β f = fun x => 0 - TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, F) f x :=
    funext fun x => by unfold laplacian; rw [dite_eq_left hβ]
  rw [h]
  exact continuous_const.sub (TauCeti.Manifold.continuous_laplaceBeltrami hf)

end Laplacian

namespace Test

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
theorem lift_zero (y : 𝒳.Y) : 𝒳.lift 0 0 y = y := by
  have hc : Continuous fun y => 𝒳.lift 0 0 y :=
    𝒳.lift_holomorphic.continuous.comp (f := fun y => (((0 : Fin r → ℂ), (0 : ℂ)), y))
      (continuous_const.prodMk continuous_id)
  refine congrFun (Continuous.ext_on 𝒳.dense_not_central_push hc continuous_id fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := 𝒳.eq_point hy
  simp [𝒳.lift_point, D.T.act_zero]

omit [T2Space M] [CompactSpace M] in
theorem field_holomorphic (i : Fin r) : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ).tangent ∞
    fun y => (⟨y, 𝒳.field i y⟩ : TangentBundle 𝓘(ℂ, E × ℂ) 𝒳.Y) := by
  refine contMDiff_flow_field (A := fun s y => 𝒳.lift (Pi.single i s) 0 y) ?_
    (fun y => by rw [Pi.single_zero]; exact 𝒳.lift_zero y) fun y => rfl
  have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞ fun s : ℂ => (Pi.single i s : Fin r → ℂ) :=
    ((ContinuousLinearMap.single ℂ (fun _ : Fin r => ℂ) i).contDiff).contMDiff
  exact 𝒳.lift_holomorphic.comp (((h1.comp contMDiff_fst).prodMk contMDiff_const).prodMk contMDiff_snd)

/-- A weight of the moment map as a smooth function on the total space. -/
theorem contMDiff_weight (hV : FirstVariation D) {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ fun y => v fun i => 𝒳.mom i y := by
  obtain ⟨O, hO, hsub, hvO⟩ := hv
  have hm : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, Fin r → ℝ) ∞ fun y i => 𝒳.mom i y :=
    contMDiff_pi_module_iff.mpr fun i => (𝒳.mom i).contMDiff
  exact fun y => ((hvO.contDiffAt (hO.mem_nhds (hsub (𝒳.mom_mem hV y)))).contMDiffAt).comp y (hm y)

/-- The weighted scalar curvature of the total space is continuous. -/
theorem continuous_scalV (hV : FirstVariation D) {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    Continuous (scalV 𝒳.Ω 𝒳.field (fun y i => 𝒳.mom i y) v) := by
  have hs := 𝒳.contMDiff_weight hV hv
  obtain ⟨O, hO, hsub, hvO⟩ := hv
  have hmom : Continuous fun y i => 𝒳.mom i y :=
    continuous_pi fun i => (𝒳.mom i).contMDiff.continuous
  have h2 : ∀ i j, Continuous fun y =>
      iteratedFDeriv ℝ 2 v (fun i => 𝒳.mom i y) ![Pi.single i 1, Pi.single j 1] := fun i j => by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have h3 : ContinuousAt (iteratedFDeriv ℝ 2 v) (fun i => 𝒳.mom i y) :=
      ((hvO.contDiffAt (hO.mem_nhds (hsub (𝒳.mom_mem hV y)))).iteratedFDeriv_right (m := 0) (i := 2)
        (by simp)).continuousAt
    have h4 : ContinuousAt (fun y => iteratedFDeriv ℝ 2 v fun i => 𝒳.mom i y) y :=
      ContinuousAt.comp (f := fun y i => 𝒳.mom i y) h3 hmom.continuousAt
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin r → ℝ) ℝ
      ![Pi.single i 1, Pi.single j 1]).continuous.continuousAt).comp h4
  have h5 : ∀ i j, Continuous fun y =>
      𝒳.Ω.eval₂ y (𝒳.field i y) (Complex.I • 𝒳.field j y : E × ℂ) := fun i j => by
    have h6 : (fun y => 𝒳.Ω.eval₂ y (𝒳.field i y) (Complex.I • 𝒳.field j y : E × ℂ)) =
        fun y => -mvfderiv 𝓘(ℝ, E × ℂ) (𝒳.mom i) y (Complex.I • 𝒳.field j y : E × ℂ) :=
      funext fun y => by rw [𝒳.moment i y]; ring
    rw [h6]
    exact (mdifferentiable_dc_field (𝒳.field_holomorphic j) (𝒳.mom i)).continuous.neg
  refine ((hs.continuous.mul (KahlerTorus.continuous_scal' 𝒳.kahler)).add
    (continuous_const.mul (continuous_laplacian 𝒳.kahler (hs.of_le (by simp))))).add ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h2 i j).mul (h5 i j)

end Test

section Pluriharmonic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- A function that is smooth near a point agrees there with a smooth function on the manifold. -/
theorem exists_smoothFun_eq [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N] {f : N → ℝ}
    {x : N} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f y) :
    ∃ G : SmoothFun F N, f =ᶠ[𝓝 x] G := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  obtain ⟨t, ht, htc, htf⟩ := exists_mem_nhds_isClosed_subset hf
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, F)
    (isClosed_singleton (x := x)) (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 ht))
  refine ⟨⟨fun y => χ y * f y, fun y => ?_⟩, ?_⟩
  · by_cases hy : y ∈ t
    · exact (χ.contMDiff y).mul (htf hy)
    · have h1 : (fun y => χ y * f y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [htc.isOpen_compl.mem_nhds hy] with z hz
        rw [hχ0 z hz, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h1
  · rw [nhdsSet_singleton] at hχ1
    filter_upwards [hχ1] with y hy
    change f y = χ y * f y
    rw [hy, one_mul]

/-- Near `x` the function is smooth, and `dd^c` of it is zero at `x`. -/
def IsPluriharmonicAt (f : N → ℝ) (x : N) : Prop :=
  ∃ L : SmoothFun F N, f =ᶠ[𝓝 x] L ∧ ∀ a b : F, (ddc L).eval₂ x a b = 0

theorem ddc_add_eval (u w : SmoothFun F N) (x : N) (a b : F) :
    (ddc (u + w)).eval₂ x a b = (ddc u).eval₂ x a b + (ddc w).eval₂ x a b := by
  have h : ddc (u + w) = ddc u + ddc w := by simp only [ddc, map_add, smul_add]
  rw [h]
  exact SmoothBundleForm.eval₂_add _ _ x a b

theorem ddc_smul_eval (c : ℝ) (u : SmoothFun F N) (x : N) (a b : F) :
    (ddc (c • u)).eval₂ x a b = c * (ddc u).eval₂ x a b := by
  have h : ddc (c • u) = c • ddc u := by simp only [ddc, map_smul]; rw [smul_comm]
  rw [h]
  exact SmoothForm.eval₂_smul c (ddc u) x a b

theorem ddc_zero_eval (x : N) (a b : F) : (ddc (0 : SmoothFun F N)).eval₂ x a b = 0 := by
  have h := ddc_smul_eval 0 (0 : SmoothFun F N) x a b
  rwa [zero_smul, zero_mul] at h

theorem IsPluriharmonicAt.sum {ι : Type*} (s : Finset ι) {f : ι → N → ℝ} {x : N}
    (h : ∀ i, IsPluriharmonicAt (F := F) (f i) x) (d : ι → ℝ) :
    IsPluriharmonicAt (F := F) (fun y => ∑ i ∈ s, d i * f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, Eventually.of_forall fun y => by simp, fun a b => ddc_zero_eval x a b⟩
  | insert i s hi ih =>
    obtain ⟨L, hL, hL0⟩ := ih
    obtain ⟨K, hK, hK0⟩ := h i
    refine ⟨d i • K + L, ?_, fun a b => ?_⟩
    · filter_upwards [hL, hK] with y h1 h2
      rw [Finset.sum_insert hi, h1, h2]
      rfl
    · rw [ddc_add_eval, ddc_smul_eval, hK0, hL0, mul_zero, add_zero]

/-- The real part of a holomorphic function is pluriharmonic. -/
theorem isPluriharmonicAt_re [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N] {W : N → ℂ}
    {x : N} (hW : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ W y) :
    IsPluriharmonicAt (F := F) (fun y => (W y).re) x := by
  have hWR : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ W y := by
    filter_upwards [hW] with y hy
    simpa only [modelWithCornersSelf_restrictScalars] using hy.restrictScalars ℝ
  obtain ⟨L, hL⟩ := exists_smoothFun_eq (f := fun y => (W y).re) (x := x) (by
    filter_upwards [hWR] with y hy
    exact (Complex.reCLM.contDiff.contMDiff.contMDiffAt).comp y hy)
  obtain ⟨K, hK⟩ := exists_smoothFun_eq (f := fun y => (W y).im) (x := x) (by
    filter_upwards [hWR] with y hy
    exact (Complex.imCLM.contDiff.contMDiff.contMDiffAt).comp y hy)
  refine ⟨L, hL, fun a b => ?_⟩
  -- near `x` the form `-dL ∘ J / 2` is `dK / 2`
  let β : SmoothForm 𝓘(ℝ, F) N ℝ 1 := mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction ((2⁻¹ : ℝ) • K))
  have h1 : ∀ᶠ y in 𝓝 x, (realHalfDC F L).val y = β.val y := by
    filter_upwards [hL.eventuallyEq_nhds, hK.eventuallyEq_nhds, hW, hWR] with y hLy hKy hWy hWRy
    ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) W y := hWRy.mdifferentiableAt (by simp)
    let dW : F → ℂ := fun w => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) W y w
    let v₀ : F := v 0
    have hre : ∀ w : F, (mvfderiv 𝓘(ℝ, F) L y w : ℝ) = (dW w).re := fun w => by
      have h2 := Complex.reCLM.mvfderiv_comp_apply hd w
      refine Eq.trans ?_ h2
      exact DFunLike.congr_fun (hLy.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℝ))).symm w
    have him : ∀ w : F, (mvfderiv 𝓘(ℝ, F) K y w : ℝ) = (dW w).im := fun w => by
      have h2 := Complex.imCLM.mvfderiv_comp_apply hd w
      refine Eq.trans ?_ h2
      exact DFunLike.congr_fun (hKy.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℝ))).symm w
    have hI : dW (Complex.I • v₀) = Complex.I * dW v₀ :=
      MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ (hWy.mdifferentiableAt (by simp)) _ _
    have hβ : β.val y ![v 0] = 2⁻¹ * (mvfderiv 𝓘(ℝ, F) K y v₀ : ℝ) := by
      refine (mextDerivₗ_zero_apply _ y (v 0)).trans ?_
      have h5 : (fun z => (SmoothForm.ofFunction ((2⁻¹ : ℝ) • K)).val z 0) =
          (2⁻¹ : ℝ) • (K : N → ℝ) := SmoothForm.ofFunction_apply_zero _
      rw [h5, _root_.mvfderiv_const_smul]
      rfl
    have hJ : (SmoothAlmostComplexStructure.ofComplexManifold F N y (v 0) : F) = Complex.I • v₀ :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) y (v 0)
    rw [hv, realHalfDC_apply]
    refine Eq.trans ?_ hβ.symm
    refine (congrArg (fun w : F => -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, F) L y w) hJ).trans ?_
    refine (congrArg (-(2⁻¹ : ℝ) * ·) (hre _)).trans
      (Eq.trans ?_ (congrArg ((2⁻¹ : ℝ) * ·) (him v₀)).symm)
    simp only [hI]
    simp
  have h3 : (realIDelDelBar F L).val x = 0 := by
    rw [coe_realIDelDelBar, mextDeriv_congr_of_eventuallyEq h1]
    have h4 := (SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_mextDerivₗ (I := 𝓘(ℝ, F))
      (SmoothForm.ofFunction ((2⁻¹ : ℝ) • K)))
    exact congrFun h4 x
  rw [ddc_eval]
  refine mul_eq_zero_of_right _ ((SmoothBundleForm.eval₂_apply _ _ _ _).trans ?_)
  rw [h3]
  rfl

/-- The logarithm of the absolute value of a holomorphic function without zeros is pluriharmonic. -/
theorem isPluriharmonicAt_log_norm [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N]
    {u : N → ℂ} {x : N} (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ u y) (h0 : u x ≠ 0) :
    IsPluriharmonicAt (F := F) (fun y => Real.log ‖u y‖) x := by
  let W : N → ℂ := fun y => Complex.log (u y * (u x)⁻¹) + (Real.log ‖u x‖ : ℂ)
  have hc : ContinuousAt u x := hu.self_of_nhds.continuousAt
  have hslit : ∀ᶠ y in 𝓝 x, u y * (u x)⁻¹ ∈ Complex.slitPlane := by
    refine (hc.mul_const (u x)⁻¹).eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [mul_inv_cancel₀ h0]
    exact Complex.one_mem_slitPlane
  have hne : ∀ᶠ y in 𝓝 x, u y ≠ 0 := hc.eventually_ne h0
  have hW : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ W y := by
    filter_upwards [hu, hslit] with y h1 h2
    have h3 : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.log (z * (u x)⁻¹) + (Real.log ‖u x‖ : ℂ)) (u y) :=
      (ContDiffAt.comp (u y) (Complex.contDiffAt_log h2)
        (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
    exact h3.contMDiffAt.comp y h1
  obtain ⟨L, hL, hL0⟩ := isPluriharmonicAt_re hW
  refine ⟨L, ?_, hL0⟩
  filter_upwards [hL, hne] with y h1 h2
  rw [← h1]
  simp only [W, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_mul, norm_inv]
  rw [Real.log_mul (norm_ne_zero_iff.2 h2) (inv_ne_zero (norm_ne_zero_iff.2 h0)), Real.log_inv]
  ring

end Pluriharmonic

namespace SncModel

variable (𝒴 : SncModel E M)

omit [T2Space M] [CompactSpace M] in
theorem logDiv_eq (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn_push y i p‖ := by
  unfold logDiv
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn_push, h]

omit [T2Space M] [CompactSpace M] in
theorem eventually_holomorphic (a : 𝒴.Y) (i : 𝒴.ι) {y : 𝒴.Y} (hy : y ∈ (𝒴.chart a).source) :
    ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn_push a i) p := by
  filter_upwards [(𝒴.chart a).open_source.mem_nhds hy] with p hp using 𝒴.localEqn_contMDiffAt a i hp

omit [T2Space M] [CompactSpace M] in
/-- A holomorphic function that vanishes on a component is divisible by each local equation of it. -/
theorem exists_quotient {a y : 𝒴.Y} (ha : 𝒴.Central a) (hya : y ∈ (𝒴.chart a).source) {i : 𝒴.ι}
    (hy : y ∈ 𝒴.comp i) {f : 𝒴.Y → ℂ} (hf : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ f p)
    (h0 : ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → f p = 0) :
    ∃ g : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ g p) ∧
      ∀ᶠ p in 𝓝 y, f p = g p * 𝒴.localEqn_push a i p := by
  obtain ⟨hai, hy0⟩ := (𝒴.mem_comp_iff a ha i y hya).1 hy
  let e := 𝒴.chart a
  let l : E × ℂ →L[ℂ] ℂ := 𝒴.eqn a i
  have hl : ∀ p, 𝒴.localEqn_push a i p = l (e p - e y) := fun p => by
    have h1 : l (e p - e a) = l (e p - e y) + l (e y - e a) := by
      rw [← map_add]; congr 1; abel
    have h2 : 𝒴.localEqn_push a i p = l (e p - e a) := by simp [localEqn_push, hai, l, e]
    rw [h2, h1, show l (e y - e a) = 0 from hy0, add_zero]
  obtain ⟨w, hw⟩ := 𝒴.exists_dir ha fun _ => 1
  -- the function in the chart centred at `y`
  let κ : E × ℂ → 𝒴.Y := fun v => e.symm (e y + v)
  have hyt : e y ∈ e.target := e.map_source hya
  have hκt : ∀ᶠ v in 𝓝 (0 : E × ℂ), e y + v ∈ e.target := by
    have h : ContinuousAt (fun v : E × ℂ => e y + v) 0 := by fun_prop
    exact h.eventually_mem (by simpa using e.open_target.mem_nhds hyt)
  have hκs : ∀ v, e y + v ∈ e.target → ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ κ v := fun v hv =>
    ContMDiffAt.comp v (contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem a).1 hv)
      (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  have hκ0 : κ 0 = y := by simp only [κ, add_zero]; exact e.left_inv hya
  have hκc : Tendsto κ (𝓝 0) (𝓝 y) := by
    have h := (hκs 0 (by simpa using hyt)).continuousAt.tendsto
    rwa [hκ0] at h
  have hP : ∀ᶠ v in 𝓝 (0 : E × ℂ), DifferentiableAt ℂ (f ∘ κ) v := by
    filter_upwards [hκt, hκc.eventually hf] with v h1 h2
    exact (h2.comp v (hκs v h1)).contDiffAt.differentiableAt (by simp)
  have hPa : AnalyticAt ℂ (f ∘ κ) 0 := DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {v | DifferentiableAt ℂ (f ∘ κ) v}) (fun v hv => hv.differentiableWithinAt) hP
  have hzero : ∀ᶠ v in 𝓝 (0 : E × ℂ), l v = 0 → (f ∘ κ) v = 0 := by
    filter_upwards [hκt, hκc.eventually h0] with v h1 h2 h3
    refine h2 ?_
    have h4 : κ v ∈ e.source := e.map_target h1
    rw [← 𝒴.localEqn_eq_zero_iff ha i h4, hl]
    have h5 : e (κ v) = e y + v := e.right_inv h1
    rw [h5, add_sub_cancel_left, h3]
  obtain ⟨g, hg, hfac⟩ := exists_division (hw i hai) (map_zero l) hPa hzero
  have hes : ∀ p ∈ e.source, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun p => e p - e y) p :=
    fun p hp => ContMDiffAt.comp p (g := fun v : E × ℂ => v - e y)
      (contDiff_id.sub contDiff_const).contDiffAt.contMDiffAt
      (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem a).1 hp)
  have hec : Tendsto (fun p => e p - e y) (𝓝 y) (𝓝 0) := by
    have h := (hes y hya).continuousAt.tendsto
    rwa [sub_self] at h
  have hsrc := e.open_source.mem_nhds hya
  refine ⟨fun p => g (e p - e y), ?_, ?_⟩
  · filter_upwards [hsrc, hec.eventually hg.eventually_analyticAt] with p h1 h2
    exact ContMDiffAt.comp p h2.contDiffAt.contMDiffAt (hes p h1)
  · filter_upwards [hsrc, hec.eventually hfac] with p h1 h2
    have h3 : (f ∘ κ) (e p - e y) = f p := by
      simp only [κ, Function.comp_apply, add_sub_cancel]
      rw [e.left_inv h1]
    rw [← h3, h2, hl]

omit [T2Space M] [CompactSpace M] in
/-- Two local equations of a component differ by a holomorphic function without zeros. -/
theorem exists_unit {a y : 𝒴.Y} (ha : 𝒴.Central a) (hy : 𝒴.Central y)
    (hya : y ∈ (𝒴.chart a).source) (i : 𝒴.ι) :
    ∃ u : 𝒴.Y → ℂ, (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ u p) ∧ u y ≠ 0 ∧
      ∀ᶠ p in 𝓝 y, 𝒴.localEqn_push a i p = u p * 𝒴.localEqn_push y i p := by
  have hyy := (𝒴.chart_mem y).2
  by_cases hyi : y ∈ 𝒴.comp i
  swap
  · refine ⟨𝒴.localEqn_push a i, 𝒴.eventually_holomorphic a i hya, fun h =>
      hyi ((𝒴.localEqn_eq_zero_iff ha i hya).1 h), Eventually.of_forall fun p => ?_⟩
    have h1 : 𝒴.localEqn_push y i p = 1 := by simp [localEqn_push, hyi]
    rw [h1, mul_one]
  have hz : ∀ {b : 𝒴.Y}, 𝒴.Central b → y ∈ (𝒴.chart b).source →
      ∀ᶠ p in 𝓝 y, p ∈ 𝒴.comp i → 𝒴.localEqn_push b i p = 0 := fun {b} hb hyb => by
    filter_upwards [(𝒴.chart b).open_source.mem_nhds hyb] with p hp hpi
    exact (𝒴.localEqn_eq_zero_iff hb i hp).2 hpi
  obtain ⟨u, hu, huf⟩ := 𝒴.exists_quotient hy hyy hyi (𝒴.eventually_holomorphic a i hya) (hz ha hya)
  obtain ⟨w, hw, hwf⟩ := 𝒴.exists_quotient ha hya hyi (𝒴.eventually_holomorphic y i hyy) (hz hy hyy)
  refine ⟨u, hu, fun h0 => ?_, huf⟩
  -- off the component the product of the two quotients is one
  have h1 : ∀ᶠ p in 𝓝[{p | ¬𝒴.Central p}] y, w p * u p = 1 := by
    filter_upwards [nhdsWithin_le_nhds huf, nhdsWithin_le_nhds hwf, self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((𝒴.chart y).open_source.mem_nhds hyy)] with p h2 h3 h4 h5
    have h6 : 𝒴.localEqn_push y i p ≠ 0 := fun h => h4 (𝒴.comp_subset i p
      ((𝒴.localEqn_eq_zero_iff hy i h5).1 h))
    rw [h2, ← mul_assoc] at h3
    exact mul_right_cancel₀ h6 (by rw [one_mul]; exact h3.symm)
  have : (𝓝[{p | ¬𝒴.Central p}] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (𝒴.dense_not_central_push y)
  have h2 : Tendsto (fun p => w p * u p) (𝓝[{p | ¬𝒴.Central p}] y) (𝓝 (w y * u y)) :=
    ((hw.self_of_nhds.continuousAt.mul hu.self_of_nhds.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (h1.mono fun p hp => hp.symm))
  rw [h0, mul_zero] at h3
  exact zero_ne_one h3

omit [T2Space M] [CompactSpace M] in
theorem logDiv_change (d : 𝒴.ι → ℝ) {a y : 𝒴.Y} (ha : 𝒴.Central a) (hy : 𝒴.Central y)
    (hya : y ∈ (𝒴.chart a).source) :
    ∃ h : 𝒴.Y → ℝ, IsPluriharmonicAt (F := E × ℂ) h y ∧
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → 𝒴.logDiv d a p = h p + 𝒴.logDiv d y p := by
  choose u hu hu0 huf using 𝒴.exists_unit ha hy hya
  refine ⟨fun p => ∑ i, d i * Real.log ‖u i p‖, IsPluriharmonicAt.sum _
    (fun i => isPluriharmonicAt_log_norm (hu i) (hu0 i)) d, ?_⟩
  have hne : ∀ᶠ p in 𝓝 y, ∀ i, u i p ≠ 0 :=
    eventually_all.2 fun i => (hu i).self_of_nhds.continuousAt.eventually_ne (hu0 i)
  filter_upwards [eventually_all.2 huf, hne,
    (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2] with p h1 h2 h3 h4
  rw [logDiv_eq, logDiv_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 : 𝒴.localEqn_push y i p ≠ 0 := fun h => h4 (𝒴.comp_subset i p
    ((𝒴.localEqn_eq_zero_iff hy i h3).1 h))
  rw [h1 i, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (h2 i)) (norm_ne_zero_iff.2 h5), mul_add]

omit [T2Space M] [CompactSpace M] in
theorem logDiv_pluriharmonic (d : 𝒴.ι → ℝ) {a y : 𝒴.Y} (ha : 𝒴.Central a)
    (hy : ¬𝒴.Central y) (hya : y ∈ (𝒴.chart a).source) :
    IsPluriharmonicAt (F := E × ℂ) (𝒴.logDiv d a) y := by
  have h1 : 𝒴.logDiv d a = fun p => ∑ i, d i * Real.log ‖𝒴.localEqn_push a i p‖ :=
    funext fun p => 𝒴.logDiv_eq d a p
  rw [h1]
  exact IsPluriharmonicAt.sum _ (fun i => isPluriharmonicAt_log_norm
    (𝒴.eventually_holomorphic a i hya) fun h => hy (𝒴.comp_subset i y
      ((𝒴.localEqn_eq_zero_iff ha i hya).1 h))) d

omit [T2Space M] [CompactSpace M] in
/-- Continuous functions that agree off the central fibre near a point agree near the point. -/
theorem eventuallyEq_of_not_central {f g : 𝒴.Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    {y : 𝒴.Y} (h : ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → f p = g p) : f =ᶠ[𝓝 y] g := by
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.1 h
  filter_upwards [hUo.mem_nhds hyU] with p hp
  have h1 : p ∈ closure (U ∩ {p | ¬𝒴.Central p}) :=
    𝒴.dense_not_central_push.open_subset_closure_inter hUo hp
  exact (closure_minimal (fun q (hq : q ∈ U ∩ {p | ¬𝒴.Central p}) => hU hq.1 hq.2) (isClosed_eq hf hg)) h1

omit [T2Space M] [CompactSpace M] in
/-- A function with the logarithmic singularity of the divisor. -/
theorem exists_log_potential (d : 𝒴.ι → ℝ) : ∃ g : 𝒴.Y → ℝ,
    (∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G) ∧
    ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p := by
  classical
  have : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
  obtain ⟨t, ht, htK⟩ := 𝒴.isClosed_central.isCompact.elim_nhds_subcover
    (fun y => (𝒴.chart y).source) fun y _ => (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2
  let U : Option t → Set 𝒴.Y := fun o => o.elim {y | ¬𝒴.Central y} fun a => (𝒴.chart a).source
  have hUo : ∀ o, IsOpen (U o) := fun o => by
    cases o with
    | none => exact 𝒴.isClosed_central.isOpen_compl
    | some a => exact (𝒴.chart a).open_source
  have hUc : Set.univ ⊆ ⋃ o, U o := fun y _ => by
    by_cases hy : 𝒴.Central y
    · obtain ⟨a, hat, hya⟩ := Set.mem_iUnion₂.1 (htK hy)
      exact Set.mem_iUnion.2 ⟨some ⟨a, hat⟩, hya⟩
    · exact Set.mem_iUnion.2 ⟨none, hy⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E × ℂ) isClosed_univ U hUo hUc
  have hχ0 : ∀ o y, y ∉ U o → (χ o : 𝒴.Y → ℝ) =ᶠ[𝓝 y] fun _ => 0 := fun o y hy =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχ o h)
  have hsum : ∀ y, 𝒴.Central y → ∀ᶠ p in 𝓝 y, ∑ a : t, χ (some a) p = 1 := fun y hy => by
    filter_upwards [hχ0 none y fun h => h hy] with p hp
    have h1 := χ.sum_eq_one (Set.mem_univ p)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option, hp, zero_add] at h1
    exact h1
  let g : 𝒴.Y → ℝ := fun p => -∑ a : t, χ (some a) p * 𝒴.logDiv d a p
  refine ⟨g, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : ∀ a : t, ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
        (fun p => χ (some a) p * 𝒴.logDiv d a p) =ᶠ[𝓝 y] G := fun a => by
      by_cases hya : y ∈ (𝒴.chart a).source
      · obtain ⟨L, hL, -⟩ := 𝒴.logDiv_pluriharmonic d (ht a a.2) hy hya
        refine ⟨χ (some a) * L, ?_⟩
        filter_upwards [hL] with p hp
        rw [hp]; rfl
      · refine ⟨0, ?_⟩
        filter_upwards [hχ0 (some a) y hya] with p hp
        rw [hp, zero_mul]; rfl
    choose G hG using h1
    refine ⟨-∑ a, G a, ?_⟩
    filter_upwards [eventually_all.2 hG] with p hp
    simp only [g, hp]
    simp
  · have h1 : ∀ a : t, ∃ G : SmoothFun (E × ℂ) 𝒴.Y, ∀ᶠ p in 𝓝 y, ¬𝒴.Central p →
        χ (some a) p * 𝒴.logDiv d a p = G p + χ (some a) p * 𝒴.logDiv d y p := fun a => by
      by_cases hya : y ∈ (𝒴.chart a).source
      · obtain ⟨h, ⟨L, hL, -⟩, hh⟩ := 𝒴.logDiv_change d (ht a a.2) hy hya
        refine ⟨χ (some a) * L, ?_⟩
        filter_upwards [hL, hh] with p h2 h3 h4
        rw [h3 h4, h2, mul_add]; rfl
      · refine ⟨0, ?_⟩
        filter_upwards [hχ0 (some a) y hya] with p hp _
        rw [hp, zero_mul, zero_mul, add_zero]; rfl
    choose G hG using h1
    refine ⟨-∑ a, G a, ?_⟩
    filter_upwards [eventually_all.2 hG, hsum y hy] with p h2 h3 h4
    have h5 : ∑ a : t, χ (some a) p * 𝒴.logDiv d a p =
        ∑ a : t, G a p + (∑ a : t, χ (some a) p) * 𝒴.logDiv d y p := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => h2 a h4
    simp only [g, h5, h3]
    simp
    ring

omit [T2Space M] [CompactSpace M] in
theorem exists_isDivisorForm' (d : 𝒴.ι → ℝ) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y, 𝒴.IsDivisorForm θ d := by
  obtain ⟨g, hg1, hg2⟩ := 𝒴.exists_log_potential d
  have hG : ∀ y, ∃ G : SmoothFun (E × ℂ) 𝒴.Y, (¬𝒴.Central y → g =ᶠ[𝓝 y] G) ∧
      (𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p) := fun y => by
    by_cases hy : 𝒴.Central y
    · obtain ⟨G, hG⟩ := hg2 y hy
      exact ⟨G, fun h => absurd hy h, fun _ => hG⟩
    · obtain ⟨G, hG⟩ := hg1 y hy
      exact ⟨G, fun _ => hG, fun h => absurd h hy⟩
  choose G hGn hGc using hG
  have hopen : ∀ {y}, ¬𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p := fun {y} hy =>
    𝒴.isClosed_central.isOpen_compl.mem_nhds hy
  -- the local forms agree
  have key : ∀ y₀, ∀ᶠ p in 𝓝 y₀, ∀ a b : E × ℂ,
      (ddc (G p)).eval₂ p a b = (ddc (G y₀)).eval₂ p a b := fun y₀ => by
    have hsub : ∀ {p : 𝒴.Y} {L : SmoothFun (E × ℂ) 𝒴.Y},
        (∀ a b : E × ℂ, (ddc L).eval₂ p a b = 0) → (G p : 𝒴.Y → ℝ) =ᶠ[𝓝 p] (G y₀ + (-1 : ℝ) • L :
          SmoothFun (E × ℂ) 𝒴.Y) → ∀ a b : E × ℂ, (ddc (G p)).eval₂ p a b =
            (ddc (G y₀)).eval₂ p a b := fun {p L} hL0 h a b => by
      rw [ddc_congr h, ddc_add_eval, ddc_smul_eval, hL0, mul_zero, add_zero]
    by_cases hy : 𝒴.Central y₀
    · filter_upwards [(hGc y₀ hy).eventually_nhds,
        (𝒴.chart y₀).open_source.mem_nhds (𝒴.chart_mem y₀).2] with p h1 h2
      by_cases hp : 𝒴.Central p
      · obtain ⟨h, ⟨L, hL, hL0⟩, hh⟩ := 𝒴.logDiv_change d hy hp h2
        refine hsub hL0 (𝒴.eventuallyEq_of_not_central (G p).contMDiff.continuous
          (G y₀ + (-1 : ℝ) • L).contMDiff.continuous ?_)
        filter_upwards [h1, hGc p hp, hL, hh] with q h3 h4 h5 h6 h7
        have h8 := h4 h7
        rw [h3 h7, h6 h7, h5] at h8
        change G p q = G y₀ q + (-1 : ℝ) * L q
        linarith
      · obtain ⟨L, hL, hL0⟩ := 𝒴.logDiv_pluriharmonic d hy hp h2
        refine hsub hL0 ?_
        filter_upwards [h1, hGn p hp, hL, hopen hp] with q h3 h4 h5 h6
        have h8 := h3 h6
        rw [h4, h5] at h8
        change G p q = G y₀ q + (-1 : ℝ) * L q
        linarith
    · filter_upwards [(hGn y₀ hy).eventuallyEq_nhds, hopen hy] with p h1 h2 a b
      exact ddc_congr ((hGn p h2).symm.trans h1) a b
  let Θ : RoughForm 𝓘(ℝ, E × ℂ) 𝒴.Y ℝ 2 := fun y => (ddc (G y)).val y
  have hΘ : ∀ y₀, ∀ᶠ p in 𝓝 y₀, Θ p = (ddc (G y₀)).val p := fun y₀ => by
    filter_upwards [key y₀] with p hp
    exact SmoothBundleForm.apply_eq_of_eval₂_eq hp
  have hsm : IsSmoothForm 𝓘(ℝ, E × ℂ) ∞ Θ := by
    rw [isSmoothForm_def]
    intro y₀
    refine ((ddc (G y₀)).isSmoothForm.contMDiff y₀).congr_of_eventuallyEq ?_
    filter_upwards [hΘ y₀] with p hp
    rw [hp]
  refine ⟨⟨Θ, hsm.mem_smoothBundleForms⟩, g, fun y hy => ⟨G y, hGn y hy, fun a b => ?_⟩,
    fun y hy => ⟨G y, hGc y hy⟩⟩
  exact (SmoothBundleForm.eval₂_apply _ _ _ _).trans
    (SmoothBundleForm.eval₂_apply (ddc (G y)) y a b).symm

end SncModel

end WeightedYTD
