/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Integrals under the complex torus, and a bound for the energy

The small facts on integrals are copied from `Defs.Metric` and `Proofs.Constants`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

namespace GeoChange

open KahlerTorus

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem ddc_const (c : ℝ) : ddc (ContMDiffMap.const c : SmoothFun E M) = 0 := by
  rw [ddc, realIDelDelBar_const, smul_zero]

omit [T2Space M] [CompactSpace M] in
private theorem form_add_const (u : SmoothFun E M) (c : ℝ) :
    D.form (u + ContMDiffMap.const c) = D.form u := by
  have h : ddc (u + ContMDiffMap.const c) = ddc u + ddc (ContMDiffMap.const c) := by
    simp only [ddc, map_add, smul_add]
  rw [form, form, addDdc, addDdc, h, ddc_const, add_zero]

omit [T2Space M] [CompactSpace M] in
private theorem form_zero : D.form 0 = D.ω₀ := by
  simp [form, addDdc, ddc]

omit [T2Space M] [CompactSpace M] in
private theorem form_eq_perturbedForm (u : SmoothFun E M) :
    D.form u = D.ω₀.perturbedForm ((Real.pi)⁻¹ • u) := by
  rw [form, addDdc, ddc, SmoothTwoForm.perturbedForm_def, map_smul]

omit [T2Space M] [CompactSpace M] in
private theorem intPow_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

omit [T2Space M] in
private theorem intPow_add (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) : intPow β (fun x => f x + g x) = intPow β f + intPow β g :=
  integralTopForm_add_smul_of_compactSpace _ (β.wedgePow _).isSmoothForm hf hg

omit [T2Space M] in
private theorem intPow_add_const (β : SmoothTwoForm 𝓘(ℝ, E) M) {f : M → ℝ} (hf : Continuous f)
    (c : ℝ) : intPow β (fun x => f x + c) = intPow β f + c * intPow β fun _ => 1 := by
  rw [intPow_add β hf continuous_const, ← intPow_const_mul]
  simp only [mul_one]

omit [T2Space M] in
private theorem vol_pos [ConnectedSpace M] (hn : 0 < finrank ℂ E) : 0 < D.vol := by
  have h := D.kahler.mongeAmpereVolume_pos (n := finrank ℂ E) rfl hn
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at h
  simpa only [vol, intPow, one_smul] using h

private theorem intPow_form_one (hn : 0 < finrank ℂ E) (u : SmoothFun E M) :
    (intPow (D.form u) fun _ => 1) = D.vol := by
  have h := integralTopForm_perturbedForm_wedgePow_eq (n := finrank ℂ E) rfl hn D.kahler
    ((Real.pi)⁻¹ • u)
  rw [finCongr_refl, Manifold.Orientation.reindex_refl, ← form_eq_perturbedForm] at h
  simpa only [vol, intPow, one_smul] using h

omit [T2Space M] [CompactSpace M] in
/-- The top power of a Kähler form is nonnegative on positively oriented bases. -/
private theorem wedgePow_nonneg {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) (x : M)
    (b : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : b.orientation = (complexManifoldOrientation E M).orientationAt x) :
    0 ≤ (β.wedgePow (finrank ℂ E)).val x b := by
  have hnR : finrank ℝ E = 2 * finrank ℂ E := finrank_real_of_complex E
  have ho := hβ.tames.volumeOrientation_eq_complexManifoldOrientation (n := finrank ℂ E) rfl
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at ho
  rw [← ho] at hb
  have h := (hβ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
  rw [SmoothTwoForm.volumeForm_apply, _root_.smul_apply, smul_eq_mul] at h
  rw [SmoothForm.wedgePow_apply]
  exact ((mul_pos_iff_of_pos_left (by positivity)).mp h).le

/-- The integral of a nonnegative function against the top power of a Kähler form is nonnegative. -/
private theorem intPow_nonneg (hn : 0 < finrank ℂ E) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsKahlerForm E) {f : M → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ intPow β f := by
  have : NeZero (2 * finrank ℂ E) := ⟨by omega⟩
  refine integralTopForm_nonneg _ fun x c hc => ?_
  rw [_root_.smul_apply, smul_eq_mul]
  exact mul_nonneg (hf x) (wedgePow_nonneg hβ x c hc)

/-- The energy is bounded by the supremum norm. -/
theorem abs_energy_le (u : D.Pot) {K : ℝ} (hK : ∀ x, |u.1 x| ≤ K) : |D.energy u.1| ≤ K := by
  have := D.connected
  have hn := D.dim_pos
  have hV : 0 < D.vol := vol_pos hn
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖D.vol⁻¹ * intPow (D.form (t • u.1)) u.1‖ ≤ K := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hβ : (D.form (t • u.1)).IsKahlerForm E := by
      have h1 : D.form (t • u.1) = (1 - t) • D.ω₀ + t • D.form u.1 := by
        simp only [form, addDdc, ddc, map_smul]
        module
      rw [h1]
      exact SmoothTwoForm.IsKahler.convex_combination (sub_nonneg.mpr ht.2) ht.1.le
        (sub_add_cancel 1 t) D.kahler u.kahler
    have hc := u.1.contMDiff.continuous
    have h1 := intPow_nonneg hn hβ (f := fun x => u.1 x + K) fun x => by
      linarith [neg_abs_le (u.1 x), hK x]
    have h2 := intPow_nonneg hn hβ (f := fun x => -1 * u.1 x + K) fun x => by
      linarith [le_abs_self (u.1 x), hK x]
    rw [intPow_add_const _ hc, intPow_form_one hn] at h1
    rw [intPow_add_const (f := fun x => -1 * u.1 x) _ (continuous_const.mul hc), intPow_const_mul, intPow_form_one hn] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hV), inv_mul_le_iff₀ hV, abs_le]
    constructor <;> linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa [KahlerTorus.energy] using h

/-! ### Change of variables -/

/-- An element of the complex torus as a biholomorphic map. -/
private def diffeo (T : TorusAction E M r) (z : Fin r → ℂ) : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M where
  toFun := T.act z
  invFun := T.act (-z)
  left_inv x := by rw [← T.act_add, neg_add_cancel, T.act_zero]
  right_inv x := by rw [← T.act_add, add_neg_cancel, T.act_zero]
  contMDiff_toFun := T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

/-- The complex torus preserves integrals. -/
theorem intPow_act (T : TorusAction E M r) (z : Fin r → ℂ) {β β' : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : ∀ x (y w : E), β'.eval₂ x y w = β.eval₂ (T.act z x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x w))
    (f : M → ℝ) : intPow β' (fun x => f (T.act z x)) = intPow β f := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := diffeo T z
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g := (g.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  have h1 : β' = SmoothForm.mpullback g hg β := by
    refine SmoothBundleForm.ext_eval₂ fun x v w => ?_
    rw [SmoothForm.eval₂_mpullback]
    exact h x v w
  have h2 : (fun x => f (T.act z x) • (β'.wedgePow (finrank ℂ E)).val x) =
      TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) g fun x => f x • (β.wedgePow (finrank ℂ E)).val x := by
    rw [TauCeti.mpullback_fun_smul, h1, ← SmoothForm.mpullback_wedgePow, SmoothForm.coe_mpullback]
    rfl
  unfold intPow
  rw [h2]
  refine g.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    (fun x => g.isOrientationPreservingAt_complexManifoldOrientation ∞ x) ?_
  exact (Set.subset_univ _).trans_eq g.surjective.range_eq.symm

/-! ### Pullback of `dd^c` -/

omit [T2Space M] [CompactSpace M] in
/-- Pullback along a holomorphic map commutes with `i ∂∂bar`. The proof is the one of
`mpullback_realIDelDelBar` in PaperLib. -/
private theorem realIDelDelBar_comp {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (φ : SmoothFun E' N) :
    SmoothForm.mpullback f hfR (realIDelDelBar E' φ) = realIDelDelBar E (φ.comp ⟨f, hfR⟩) := by
  have h1 : SmoothForm.mpullback f hfR (realHalfDC E' φ) = realHalfDC E (φ.comp ⟨f, hfR⟩) := by
    ext x v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
    have h2 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := funext fun i => by fin_cases i; rfl
    rw [h2, realHalfDC_apply,
      ← (hf.mdifferentiableAt (by simp)).mfderiv_ofComplexManifold_apply (v 0)]
    congr 1
    exact (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) _).symm
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1, h1, realIDelDelBar_def]

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem ddc_eval₂ (f : SmoothFun E M) (x : M) (y w : E) :
    (ddc f).eval₂ x y w = Real.pi⁻¹ * (realIDelDelBar E f).eval₂ x y w :=
  SmoothForm.eval₂_smul _ _ _ _ _

omit [T2Space M] [CompactSpace M] in
/-- The form `dd^c` of a function composed with an element of the complex torus. -/
theorem ddc_comp_act (T : TorusAction E M r) (z : Fin r → ℂ) {f f' : SmoothFun E M}
    (h : ∀ x, f' x = f (T.act z x)) (x : M) (y w : E) :
    (ddc f').eval₂ x y w = (ddc f).eval₂ (T.act z x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x w) := by
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (T.act z) :=
    T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (T.act z) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have h1 : f' = f.comp ⟨T.act z, hgR⟩ := ContMDiffMap.ext h
  have h2 : (realIDelDelBar E f').eval₂ x y w = (realIDelDelBar E f).eval₂ (T.act z x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x w) := by
    rw [h1, ← realIDelDelBar_comp hg hgR f]
    exact SmoothForm.eval₂_mpullback _ _ _ _ _ _
  exact (ddc_eval₂ _ _ _ _).trans ((congrArg (Real.pi⁻¹ * ·) h2).trans (ddc_eval₂ _ _ _ _).symm)

end GeoChange

end WeightedYTD
