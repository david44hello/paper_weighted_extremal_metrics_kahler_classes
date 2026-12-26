/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
import all WeightedYTD.Derived.GeoEnergy
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.Wedge
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# The Aubin functional is nonnegative

The function `t ↦ ∫ u (ω + t dd^c u)^n` is decreasing on `[0, 1]`, because its derivative is
`-n ∫ du ∧ d^c u ∧ (ω + t dd^c u)^(n-1)`. So `E(u) ≤ V⁻¹ ∫ u ω^n`, that is `J(u) ≥ 0`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

namespace WeakRayLimit

/-! ### The form `du ∧ d^c u` -/

/-- The semipositive form `du ∧ d^c u`. -/
private def gradSq (f : SmoothFun E M) : SmoothTwoForm 𝓘(ℝ, E) M :=
  SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)) (realHalfDC E f)

omit [FiniteDimensional ℂ E] in
private theorem wedge_self_one (b : SmoothForm 𝓘(ℝ, E) M ℝ 1) : SmoothForm.wedge b b = 0 :=
  Subtype.ext (by
    rw [SmoothForm.coe_wedge]
    exact RoughForm.wedge_self_of_odd (by decide) _)

omit [FiniteDimensional ℂ E] in
private theorem wedge_wedge_eq_zero {k l m : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l)
    (γ : SmoothForm 𝓘(ℝ, E) M ℝ m) (h : SmoothForm.wedge β γ = 0) :
    SmoothForm.wedge (SmoothForm.wedge α β) γ = 0 := by
  ext x v
  rw [SmoothForm.wedge_assoc_apply, h, map_zero]
  rfl

omit [FiniteDimensional ℂ E] in
private theorem gradSq_wedge_self (f : SmoothFun E M) : SmoothForm.wedge (gradSq f) (gradSq f) = 0 := by
  have h1 : SmoothForm.wedge (gradSq f) (realHalfDC E f) = 0 :=
    wedge_wedge_eq_zero _ _ _ (wedge_self_one _)
  have h2 : SmoothForm.wedge (realHalfDC E f) (gradSq f) = 0 := by
    ext x v
    rw [SmoothForm.wedge_comm, h1]
    exact smul_zero _
  exact wedge_wedge_eq_zero _ _ _ h2

omit [FiniteDimensional ℂ E] in
private theorem wedge_gradSq_gradSq {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (f : SmoothFun E M) :
    SmoothForm.wedge (SmoothForm.wedge α (gradSq f)) (gradSq f) = 0 :=
  wedge_wedge_eq_zero _ _ _ (gradSq_wedge_self f)

omit [FiniteDimensional ℂ E] in
/-- The powers of `β + s du ∧ d^c u` are linear in `s`. -/
private theorem wedgePow_add_smul_gradSq (β : SmoothTwoForm 𝓘(ℝ, E) M) (f : SmoothFun E M) (s : ℝ) (m : ℕ) :
    (β + s • gradSq f).wedgePow (m + 1) = β.wedgePow (m + 1) +
      ((m + 1 : ℝ) * s) • (SmoothForm.wedge (β.wedgePow m) (gradSq f) :
        SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1))) := by
  induction m with
  | zero =>
    have h : (((0 : ℕ) : ℝ) + 1) * s = s := by simp
    rw [h, SmoothForm.wedgePow_succ, SmoothForm.wedgePow_succ, SmoothForm.wedgePow_zero_eq _ β]
    exact (map_add (SmoothForm.wedge (β.wedgePow 0)) β (s • gradSq f)).trans
      (congrArg _ (map_smul (SmoothForm.wedge (β.wedgePow 0)) s (gradSq f)))
  | succ m ih =>
    have h1 : SmoothForm.wedge ((β + s • gradSq f).wedgePow (m + 1)) (β + s • gradSq f) =
        SmoothForm.wedge ((β + s • gradSq f).wedgePow (m + 1)) β +
          s • SmoothForm.wedge ((β + s • gradSq f).wedgePow (m + 1)) (gradSq f) := by
      rw [map_add, map_smul]
    have h2 : ∀ τ : SmoothTwoForm 𝓘(ℝ, E) M, SmoothForm.wedge ((β + s • gradSq f).wedgePow (m + 1)) τ =
        SmoothForm.wedge (β.wedgePow (m + 1)) τ + ((m + 1 : ℝ) * s) •
          SmoothForm.wedge (SmoothForm.wedge (β.wedgePow m) (gradSq f)) τ := fun τ => by
      rw [ih]
      exact (LinearMap.map_add₂ _ _ _ _).trans (congrArg _ (LinearMap.map_smul₂ _ _ _ _))
    have h3 : SmoothForm.wedge (SmoothForm.wedge (β.wedgePow m) (gradSq f)) β =
        SmoothForm.wedge (β.wedgePow (m + 1)) (gradSq f) := by
      rw [SmoothForm.wedgePow_succ]
      exact GeoEnergy.wedge_right_comm _ _ _
    have h4 : SmoothForm.wedge ((β + s • gradSq f).wedgePow (m + 1)) (β + s • gradSq f) =
        SmoothForm.wedge (β.wedgePow (m + 1)) β + (((m + 1 : ℕ) + 1 : ℝ) * s) •
          SmoothForm.wedge (β.wedgePow (m + 1)) (gradSq f) := by
      rw [h1, h2, h2, h3, wedge_gradSq_gradSq, smul_zero, add_zero, add_assoc, ← add_smul]
      congr 2
      push_cast
      ring
    refine (SmoothForm.wedgePow_succ _ _).trans (h4.trans ?_)
    rw [SmoothForm.wedgePow_succ β (m + 1)]

omit [FiniteDimensional ℂ E] in
private theorem gradSq_nonneg (f : SmoothFun E M) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ (gradSq f).eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  let w : TangentSpace 𝓘(ℝ, E) x := SmoothAlmostComplexStructure.ofComplexManifold E M x v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold E M x w = -v := by
    let v' : E := v
    let w' : E := Complex.I • v'
    have h1 : w = w' := SmoothAlmostComplexStructure.ofComplexManifold_apply x v'
    rw [h1]
    refine (SmoothAlmostComplexStructure.ofComplexManifold_apply x w').trans ?_
    change Complex.I • Complex.I • v' = -v'
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  change 0 ≤ (gradSq f).eval₂ x v w
  rw [SmoothBundleForm.eval₂_apply, gradSq, SmoothForm.wedge_apply_one_one, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction, mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, realHalfDC_apply, realHalfDC_apply, hJ, map_neg]
  simp only [Matrix.cons_val_zero]
  change 0 ≤ mvfderiv 𝓘(ℝ, E) f x v * (-(2⁻¹ : ℝ) * -mvfderiv 𝓘(ℝ, E) f x v) -
    mvfderiv 𝓘(ℝ, E) f x w * (-(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) f x w)
  nlinarith [sq_nonneg (mvfderiv 𝓘(ℝ, E) f x v), sq_nonneg (mvfderiv 𝓘(ℝ, E) f x w)]

omit [FiniteDimensional ℂ E] in
private theorem tames_add_gradSq {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M)) (f : SmoothFun E M) {s : ℝ}
    (hs : 0 ≤ s) : (β + s • gradSq f).Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  SmoothTwoForm.tames_iff.2 fun x v hv => by
    have h1 := SmoothTwoForm.tames_iff.1 hβ x v hv
    have h2 : (s • gradSq f).eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
        s * (gradSq f).eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
      (SmoothForm.eval₂_smul _ _ x v _).trans (smul_eq_mul _ _)
    rw [SmoothBundleForm.eval₂_add, h2]
    exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hs (gradSq_nonneg f x v))

/-- The top power of a taming form is nonnegative on positively oriented bases. -/
private theorem wedgePow_nonneg_of_tames {n : ℕ} (hn : finrank ℂ E = n) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M)
    (b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : b.orientation = ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hn))).orientationAt x) : 0 ≤ (β.wedgePow n).val x b := by
  subst hn
  have hnR : finrank ℝ E = 2 * finrank ℂ E := finrank_real_of_complex E
  have ho := hβ.volumeOrientation_eq_complexManifoldOrientation (n := finrank ℂ E) rfl
  rw [← ho] at hb
  have h := (hβ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
  rw [SmoothTwoForm.volumeForm_apply, _root_.smul_apply, smul_eq_mul] at h
  rw [SmoothForm.wedgePow_apply]
  exact ((mul_pos_iff_of_pos_left (by positivity)).mp h).le

/-- The form `β^m ∧ du ∧ d^c u` is nonnegative on positively oriented bases. -/
private theorem wedge_gradSq_nonneg {m : ℕ} (hm : finrank ℂ E = m + 1) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M)) (f : SmoothFun E M) (x : M)
    (b : Module.Basis (Fin (2 * (m + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : b.orientation = ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hm))).orientationAt x) :
    0 ≤ (SmoothForm.wedge (β.wedgePow m) (gradSq f) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1))).val x b := by
  set A : ℝ := (β.wedgePow (m + 1)).val x b
  set B : ℝ := (SmoothForm.wedge (β.wedgePow m) (gradSq f) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1))).val x b
  have key : ∀ s : ℝ, 0 ≤ s → 0 ≤ A + ((m + 1 : ℝ) * s) * B := fun s hs => by
    have h1 := wedgePow_nonneg_of_tames hm (tames_add_gradSq hβ f hs) x b hb
    rw [wedgePow_add_smul_gradSq] at h1
    exact h1
  by_contra hB
  rw [not_le] at hB
  have hA : 0 ≤ A := by simpa using key 0 le_rfl
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  have h2 := key ((A + 1) / ((m + 1) * -B)) (div_nonneg (by linarith) (mul_pos hm0 (neg_pos.2 hB)).le)
  have h3 : ((m + 1 : ℝ) * ((A + 1) / ((m + 1) * -B))) * B = -(A + 1) := by
    have hB' : B ≠ 0 := hB.ne
    field_simp
  rw [h3] at h2
  linarith

omit [FiniteDimensional ℂ E] in
private theorem funSMulₗ_wedge_right {k l : ℕ} (f : SmoothFun E M)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l) :
    SmoothForm.funSMulₗ f (SmoothForm.wedge α β) =
      SmoothForm.wedge α (SmoothForm.funSMulₗ f β) := by
  ext x v
  rw [SmoothForm.coe_funSMulₗ, _root_.smul_apply, SmoothForm.coe_wedge, SmoothForm.coe_wedge,
    RoughForm.wedge_apply, RoughForm.wedge_apply, SmoothForm.coe_funSMulₗ]
  simp only [_root_.smul_apply, mul_smul_comm, smul_comm (Equiv.Perm.sign _) (f x)]
  rw [← Finset.smul_sum, smul_comm (f x)]

variable [CompactSpace M] [T2Space M]

/-- `∫ u dd^c u ∧ β^m = -π⁻¹ ∫ du ∧ d^c u ∧ β^m` is not positive. -/
private theorem pair_wedge_ddc_nonpos {m : ℕ} (hm : finrank ℂ E = m + 1) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E) (f : SmoothFun E M) :
    GeoEnergy.pair hm f (SmoothForm.wedge (β.wedgePow m) (ddc f)) ≤ 0 := by
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
  let A : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) := SmoothForm.wedge (β.wedgePow m) (gradSq f)
  let B : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
    SmoothForm.wedge (β.wedgePow m) (SmoothForm.funSMulₗ f (realIDelDelBar E f))
  have hc : (β.wedgePow m).IsClosed := by
    rw [← SmoothTwoForm.wedgeProd_const]
    exact SmoothTwoForm.wedgeProd_isClosed fun _ => hβ.isClosed
  have hex : A + B ∈ exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
    have h1 : A + B = SmoothForm.wedge (β.wedgePow m)
        (mextDerivₗ 𝓘(ℝ, E) 1 (SmoothForm.funSMulₗ f (realHalfDC E f))) := by
      rw [funSMul_realHalfDC_mextDeriv]
      exact (map_add (SmoothForm.wedge (β.wedgePow m)) (gradSq f) _).symm
    rw [h1]
    exact SmoothForm.wedge_mem_exactForms_of_right_mem
      ((mem_closedForms 𝓘(ℝ, E) _).mpr ((β.wedgePow m).isClosed_def.mp hc))
      (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩)
  have h2 : SmoothForm.integralTopFormₗ o A + SmoothForm.integralTopFormₗ o B = 0 := by
    rw [← map_add, SmoothForm.integralTopFormₗ_apply]
    exact integralTopForm_eq_zero_of_mem_exactForms o hex
  have h3 : 0 ≤ SmoothForm.integralTopFormₗ o A := by
    rw [SmoothForm.integralTopFormₗ_apply]
    exact integralTopForm_nonneg o fun x b hb => wedge_gradSq_nonneg hm hβ.tames f x b hb
  have h4 : GeoEnergy.pair hm f (SmoothForm.wedge (β.wedgePow m) (ddc f)) =
      Real.pi⁻¹ * SmoothForm.integralTopFormₗ o B := by
    have h5 : SmoothForm.wedge (β.wedgePow m) (ddc f) =
        Real.pi⁻¹ • SmoothForm.wedge (β.wedgePow m) (realIDelDelBar E f) := by
      rw [ddc, map_smul]
    rw [h5]
    refine (map_smul (GeoEnergy.pair hm f) _ _).trans (congrArg (Real.pi⁻¹ * ·) ?_)
    rw [GeoEnergy.pair, LinearMap.comp_apply]
    exact congrArg _ (funSMulₗ_wedge_right f _ _)
  rw [h4]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 Real.pi_pos).le (by linarith)

end WeakRayLimit

variable [CompactSpace M] [T2Space M]

/-- The Aubin functional is nonnegative on Kähler potentials. -/
theorem KahlerTorus.aubinJ_nonneg (w : D.Pot) : 0 ≤ D.aubinJ w.1 := by
  have := D.connected
  obtain ⟨m, hm⟩ : ∃ m, finrank ℂ E = m + 1 := ⟨finrank ℂ E - 1, by have := D.dim_pos; omega⟩
  let g : ℝ → ℝ := fun t => GeoEnergy.pair hm w.1 ((D.ω₀ + t • ddc w.1).wedgePow (m + 1))
  have hd := fun t => GeoEnergy.hasDerivAt_wedgePow D.ω₀ (ddc w.1) t m (GeoEnergy.pair hm w.1)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hV : 0 < D.vol := by
    have h := D.kahler.mongeAmpereVolume_pos (n := finrank ℂ E) rfl D.dim_pos
    rw [finCongr_refl, Manifold.Orientation.reindex_refl] at h
    simpa only [KahlerTorus.vol, intPow, one_smul] using h
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hgc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hk : (D.ω₀ + t • ddc w.1).IsKahlerForm E := by
      have h1 : D.ω₀ + t • ddc w.1 = (1 - t) • D.ω₀ + t • addDdc D.ω₀ w.1 := by
        rw [addDdc]
        module
      rw [h1]
      exact SmoothTwoForm.IsKahler.convex_combination (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
        D.kahler w.kahler
    rw [show deriv g t = _ from (hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (WeakRayLimit.pair_wedge_ddc_nonpos hm hk w.1)
  have hE : D.energy w.1 = D.vol⁻¹ * ∫ t in (0 : ℝ)..1, g t := by
    rw [KahlerTorus.energy, ← intervalIntegral.integral_const_mul]
    simp only [GeoEnergy.form_smul, GeoEnergy.intPow_eq_pair hm, g]
  have h0 : intPow D.ω₀ w.1 = g 0 := by
    simp only [g, zero_smul, add_zero, GeoEnergy.intPow_eq_pair hm]
  have hint : ∫ t in (0 : ℝ)..1, g t ≤ g 0 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one (hgc.intervalIntegrable 0 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => g 0) MeasureTheory.volume 0 1) fun t ht => hanti (Set.left_mem_Icc.2 zero_le_one) ht ht.1
    simpa using h1
  rw [KahlerTorus.aubinJ, hE, h0, ← mul_sub]
  exact mul_nonneg (inv_pos.2 hV).le (sub_nonneg.2 hint)

end WeightedYTD
