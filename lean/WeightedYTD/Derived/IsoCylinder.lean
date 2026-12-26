/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.IsoForms
public import WeightedYTD.Defs.Space
import Mathlib.Analysis.Convex.Deriv
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Smooth subgeodesics are convex in time

So the family in the definition of the envelope is bounded above. It is not empty, since a constant below both
ends is a subgeodesic.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

namespace KahlerTorus

/-- `dd^c` of a function of the real part on `ℂ`: the value on `(1, i)` is `f'' / (2π)`. -/
private theorem ddc_re {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : SmoothFun ℂ ℂ) (hk : ∀ z, k z = f z.re)
    (z : ℂ) : (ddc k).eval₂ z (1 : ℂ) (Complex.I : ℂ) = (2 * Real.pi)⁻¹ * deriv (deriv f) z.re := by
  have hkf : inChartIso k z = f ∘ Complex.reCLM := by
    funext w
    simp only [inChartIso, extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id]
    exact hk w
  have hd1 : fderiv ℝ (f ∘ Complex.reCLM) = fun w => deriv f w.re • Complex.reCLM := by
    funext w
    have h1 : HasDerivAt f (deriv f w.re) (Complex.reCLM w) :=
      (hf.differentiable (by simp) _).hasDerivAt
    exact (h1.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt).fderiv
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hd2 : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ (f ∘ Complex.reCLM)) z a b =
      deriv (deriv f) z.re * a.re * b.re := fun a b => by
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) z.re) (Complex.reCLM z) :=
      (hf'.differentiable (by simp) _).hasDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => deriv f w.re • Complex.reCLM) _ z :=
      (h1.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).smul_const Complex.reCLM
    rw [hd1, h2.fderiv]
    simp
  have h4 := realIDelDelBar_inChartAt_iso k z (z := z) (by simp) 1 Complex.I
  rw [hkf, hd2, hd2] at h4
  have h5 : RoughForm.inChartAt (realIDelDelBar ℂ k).val z z = (realIDelDelBar ℂ k).val z := by
    have h6 := RoughForm.inChartAt_extChartAt_self (I := 𝓘(ℝ, ℂ)) (F := ℝ) (realIDelDelBar ℂ k).val z
    simpa using h6
  rw [h5] at h4
  have h7 : (ddc k).eval₂ z (1 : ℂ) (Complex.I : ℂ) =
      Real.pi⁻¹ * (realIDelDelBar ℂ k).eval₂ z (1 : ℂ) (Complex.I : ℂ) :=
    (SmoothForm.eval₂_smul _ _ z _ _).trans (smul_eq_mul _ _)
  refine h7.trans ((congrArg (Real.pi⁻¹ * ·)
    ((SmoothBundleForm.eval₂_apply _ _ _ _).trans h4)).trans ?_)
  have hpi := Real.pi_ne_zero
  simp
  field_simp

/-- The line `z ↦ (z, x)`. -/
private def lineMap (x : M) (z : ℂ) : Cylinder M := (z, x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem contMDiff_lineMap (x : M) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × E) ∞ (lineMap x) := by
  rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
  exact contMDiff_id.prodMk contMDiff_const

/-- A smooth subgeodesic is convex in time. -/
theorem IsSmoothSubgeodesic.convexOn_iso {φ : ℝ → M → ℝ} (h : D.IsSmoothSubgeodesic φ) (x : M) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun t => φ t x := by
  obtain ⟨Φ, hΦ, hpos⟩ := h
  have hι := contMDiff_lineMap (E := E) x
  have hιR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) ∞ (lineMap x) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hι.restrictScalars ℝ
  let k : SmoothFun ℂ ℂ := Φ.comp ⟨lineMap x, hιR⟩
  have hk : ∀ z, k z = φ z.re x := fun z => hΦ (lineMap x z)
  have hf : ContDiff ℝ ∞ fun t => φ t x := by
    have h1 : ContDiff ℝ ∞ (k ∘ Complex.ofRealCLM) :=
      (contMDiff_iff_contDiff.1 k.contMDiff).comp Complex.ofRealCLM.contDiff
    have h2 : (fun t => φ t x) = k ∘ Complex.ofRealCLM := funext fun t => (hk (t : ℂ)).symm
    rw [h2]
    exact h1
  have hf' : ContDiff ℝ ∞ (deriv fun t => φ t x) := (contDiff_infty_iff_deriv.1 hf).2
  refine convexOn_of_deriv2_nonneg' (convex_Icc 0 1) (hf.differentiable (by simp)).differentiableOn
    (hf'.differentiable (by simp)).differentiableOn fun t ht => ?_
  change 0 ≤ deriv (deriv fun t => φ t x) t
  let β := SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀
  let v : ℂ × E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) (lineMap x) (t : ℂ) (1 : ℂ)
  have hv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) (lineMap x) (t : ℂ) (Complex.I : ℂ) : ℂ × E) =
      Complex.I • v := by
    have h1 := MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
      ((contMDiff_lineMap (E := E) x).mdifferentiableAt (x := (t : ℂ)) (by simp)) Complex.I (1 : ℂ)
    rw [smul_eq_mul, mul_one] at h1
    exact h1
  have h1 := hpos (lineMap x (t : ℂ)) (by exact ht) v
  have h2 : (β + ddc Φ).eval₂ (lineMap x (t : ℂ)) v (Complex.I • v : ℂ × E) =
      β.eval₂ (lineMap x (t : ℂ)) v (Complex.I • v : ℂ × E) +
        (ddc Φ).eval₂ (lineMap x (t : ℂ)) v (Complex.I • v : ℂ × E) :=
    SmoothBundleForm.eval₂_add _ _ _ _ _
  have h3 : β.eval₂ (lineMap x (t : ℂ)) v (Complex.I • v : ℂ × E) = 0 := by
    have h4 : (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) (lineMap x (t : ℂ)) v : E) =
        0 := by
      have h5 := mfderiv_comp_apply (t : ℂ)
        ((Cylinder.contMDiff_snd (E := E) (M := M)).mdifferentiableAt (x := lineMap x (t : ℂ)) (by simp))
        (hιR.mdifferentiableAt (by simp)) (1 : ℂ)
      refine h5.symm.trans ?_
      have h6 : (Cylinder.snd : Cylinder M → M) ∘ lineMap x = fun _ => x := rfl
      rw [h6, mfderiv_const]
      rfl
    refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
    refine (congrArg (fun s : E => D.ω₀.eval₂ x s (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E)
      (Cylinder.snd : Cylinder M → M) (lineMap x (t : ℂ)) (Complex.I • v : ℂ × E))) h4).trans ?_
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  have h7 : (ddc Φ).eval₂ (lineMap x (t : ℂ)) v (Complex.I • v : ℂ × E) =
      (ddc k).eval₂ (t : ℂ) (1 : ℂ) (Complex.I : ℂ) := by
    have h8 := mpullback_ddc_iso hι hιR Φ
    refine Eq.trans ?_ (congrArg (fun γ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ =>
      γ.eval₂ (t : ℂ) (1 : ℂ) (Complex.I : ℂ)) h8)
    refine Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
    exact congrArg (fun s : ℂ × E => (ddc Φ).eval₂ (lineMap x (t : ℂ)) v s) hv.symm
  rw [ddc_re hf k hk, Complex.ofReal_re] at h7
  have h9 : 0 ≤ (2 * Real.pi)⁻¹ * deriv (deriv fun t => φ t x) t := by
    rw [← h7]
    have h10 := h1.trans_eq h2
    rwa [h3, zero_add] at h10
  exact nonneg_of_mul_nonneg_right h9 (by positivity)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The derivative of the projection to `M`. -/
private theorem mfderiv_snd_apply (p : Cylinder M) (y : ℂ × E) :
    (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p y : E) = y.2 := by
  have h1 : mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p =
      ContinuousLinearMap.snd ℝ ℂ E := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact mfderiv_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) (M := ℂ) (M' := M)
  exact DFunLike.congr_fun h1 y

/-- The reference form is nonnegative on `(y, J y)`. -/
private theorem ω₀_nonneg (x : M) (y : E) : 0 ≤ D.ω₀.eval₂ x y (Complex.I • y : E) := by
  by_cases hy : y = 0
  · subst hy
    exact (SmoothBundleForm.eval₂_zero_left _ _ _).ge
  · have h3 := SmoothTwoForm.tames_iff.1 D.kahler.tames x y hy
    refine (h3.trans_eq (congrArg (fun s : E => D.ω₀.eval₂ x y s) ?_)).le
    exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x y

/-- A constant family is a subgeodesic. -/
theorem isSmoothSubgeodesic_const_iso (c : ℝ) : D.IsSmoothSubgeodesic fun _ _ => c := by
  refine ⟨ContMDiffMap.const c, fun _ => rfl, fun p _ y => ?_⟩
  have h1 : ddc (ContMDiffMap.const c : SmoothFun (ℂ × E) (Cylinder M)) = 0 := by
    rw [ddc, realIDelDelBar_const, smul_zero]
  rw [h1, add_zero]
  refine le_of_le_of_eq (ω₀_nonneg (D := D) p.2 y.2) ?_
  refine Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
  exact (congrArg₂ (fun s t : E => D.ω₀.eval₂ p.2 s t) (mfderiv_snd_apply p y)
    (mfderiv_snd_apply p (Complex.I • y))).symm

/-- The family in the definition of the envelope is bounded above. -/
theorem bddAbove_envelope_iso (u w : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    BddAbove {c | ∃ φ : ℝ → M → ℝ, D.IsSmoothSubgeodesic φ ∧ (∀ y, φ 0 y ≤ u.1 y) ∧
      (∀ y, φ 1 y ≤ w.1 y) ∧ c = φ t x} := by
  refine ⟨(1 - t) * u.1 x + t * w.1 x, ?_⟩
  rintro _ ⟨φ, hφ, h0, h1, rfl⟩
  have h2 := (hφ.convexOn_iso x).2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h2
  exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left (h0 x) (sub_nonneg.2 ht.2))
    (mul_le_mul_of_nonneg_left (h1 x) ht.1))

variable [CompactSpace M]

/-- The family in the definition of the envelope is not empty. -/
theorem nonempty_envelope_iso (u w : D.Pot) (t : ℝ) (x : M) :
    {c | ∃ φ : ℝ → M → ℝ, D.IsSmoothSubgeodesic φ ∧ (∀ y, φ 0 y ≤ u.1 y) ∧
      (∀ y, φ 1 y ≤ w.1 y) ∧ c = φ t x}.Nonempty := by
  obtain ⟨a, ha⟩ := (isCompact_range u.1.contMDiff.continuous).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range w.1.contMDiff.continuous).bddBelow
  exact ⟨min a b, fun _ _ => min a b, isSmoothSubgeodesic_const_iso _,
    fun y => (min_le_left _ _).trans (ha ⟨y, rfl⟩), fun y => (min_le_right _ _).trans (hb ⟨y, rfl⟩), rfl⟩

end KahlerTorus

end WeightedYTD
