/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Rays
public import WeightedYTD.Proofs.Compatible
import WeightedYTD.Proofs.SliceGeometry
import WeightedYTD.Proofs.Constants
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The normalized ray of a test configuration

The weak geodesic ray of energy zero is the compatible ray minus the linear function `s ↦ s e`, where `e` is
the slope of the energy. So its non-Archimedean potential is the model function of the divisor minus `e`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-! ### `dd^c` on the plane and pullback by holomorphic maps -/

/-- The form `i ∂∂bar φ` on the plane in terms of the second derivative of `φ`. -/
private theorem realIDelDelBar_plane (φ : SmoothFun ℂ ℂ) (z v w : ℂ) :
    (realIDelDelBar ℂ φ).eval₂ z v w =
      2⁻¹ * (fderiv ℝ (fderiv ℝ φ) z w (Complex.I * v) -
        fderiv ℝ (fderiv ℝ φ) z v (Complex.I * w)) := by
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC ℂ φ).val
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 (realHalfDC ℂ φ).isSmoothForm).differentiable (by simp)
  have hφ : ContDiff ℝ ∞ φ := φ.contMDiff.contDiff
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hΘ : ∀ y u : ℂ, Θ y (fun _ => u) = -(2⁻¹ : ℝ) * fderiv ℝ φ y (Complex.I * u) := fun y u => by
    have hv : (fun _ : Fin 1 => (u : TangentSpace 𝓘(ℝ, ℂ) y)) = ![u] := by
      ext i; fin_cases i; rfl
    change (realHalfDC ℂ φ).val y (fun _ => u) = _
    rw [hv]
    refine (realHalfDC_apply φ y u).trans ?_
    rw [mvfderiv_eq_fderiv]
    exact congrArg (fun q : ℂ => -(2⁻¹ : ℝ) * fderiv ℝ φ y q)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) y u)
  have hder : ∀ u a : ℂ, fderiv ℝ (fun y => Θ y fun _ => u) z a =
      -(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ φ) z a (Complex.I * u) := fun u a => by
    have h1 := (((hd z).hasFDerivAt).clm_apply (hasFDerivAt_const (Complex.I * u) z)).const_mul
      (-(2⁻¹ : ℝ))
    simp only [hΘ]
    rw [h1.fderiv]
    simp
  have h2 : extDeriv Θ z ![v, w] = _ := extDeriv_apply_pair_of_differentiableAt (hdΘ z) v w
  rw [hder, hder] at h2
  refine (SmoothBundleForm.eval₂_apply _ z v w).trans ?_
  rw [coe_realIDelDelBar]
  refine ((congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ => A ![v, w])
    (mextDeriv_eq_extDeriv (realHalfDC ℂ φ).val z)).trans h2).trans ?_
  ring

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem eval_ddc {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] (u : SmoothFun E' N) (x : N)
    (v w : E') : (ddc u).eval₂ x v w = Real.pi⁻¹ * (realIDelDelBar E' u).eval₂ x v w :=
  (SmoothForm.eval₂_smul _ _ x v w).trans (smul_eq_mul _ _)

/-- The form `dd^c` of a function of the real part. -/
private theorem ddc_re {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (φ : SmoothFun ℂ ℂ)
    (h : ∀ z, φ z = f z.re) (z v w : ℂ) :
    (ddc φ).eval₂ z v w =
      Real.pi⁻¹ * (2⁻¹ * (deriv (deriv f) z.re * (v.re * w.im - w.re * v.im))) := by
  have hfun : (φ : ℂ → ℝ) = fun z => f z.re := funext h
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp)
  have h1 : fderiv ℝ φ = fun z : ℂ => deriv f z.re • Complex.reCLM := funext fun y => by
    rw [hfun]
    exact ((hf1 y.re).hasDerivAt.comp_hasFDerivAt y Complex.reCLM.hasFDerivAt).fderiv
  have h2 : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ φ) z a b = deriv (deriv f) z.re * a.re * b.re :=
    fun a b => by
      have h3 : HasFDerivAt (fun z : ℂ => deriv f z.re • Complex.reCLM)
          ((deriv (deriv f) z.re • Complex.reCLM).smulRight Complex.reCLM) z :=
        ((hf2 z.re).hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).smul_const _
      rw [h1, h3.fderiv]
      simp
  rw [eval_ddc, realIDelDelBar_plane, h2, h2]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- Pullback along a holomorphic map commutes with `i ∂∂bar`. The proof is the one of
`mpullback_realIDelDelBar` in PaperLib. -/
private theorem realIDelDelBar_comp {E₁ N₁ E₂ N₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [TopologicalSpace N₁] [ChartedSpace E₁ N₁] [IsManifold 𝓘(ℂ, E₁) ∞ N₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [TopologicalSpace N₂] [ChartedSpace E₂ N₂] [IsManifold 𝓘(ℂ, E₂) ∞ N₂] {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ∞ f) (hfR : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (φ : SmoothFun E₂ N₂) :
    SmoothForm.mpullback f hfR (realIDelDelBar E₂ φ) = realIDelDelBar E₁ (φ.comp ⟨f, hfR⟩) := by
  have h1 : SmoothForm.mpullback f hfR (realHalfDC E₂ φ) = realHalfDC E₁ (φ.comp ⟨f, hfR⟩) := by
    ext x v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
    have h2 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x (![v 0] i)) =
        ![mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x (v 0)] := funext fun i => by fin_cases i; rfl
    rw [h2, realHalfDC_apply,
      ← (hf.mdifferentiableAt (by simp)).mfderiv_ofComplexManifold_apply (v 0)]
    congr 1
    exact (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) _).symm
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1, h1, realIDelDelBar_def]

/-- Pullback along a holomorphic map commutes with `dd^c`. -/
private theorem ddc_comp {E₁ N₁ E₂ N₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [TopologicalSpace N₁] [ChartedSpace E₁ N₁] [IsManifold 𝓘(ℂ, E₁) ∞ N₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [TopologicalSpace N₂] [ChartedSpace E₂ N₂] [IsManifold 𝓘(ℂ, E₂) ∞ N₂] {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ∞ f) (hfR : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (φ : SmoothFun E₂ N₂) (x : N₁) (v w : E₁) :
    (ddc (φ.comp ⟨f, hfR⟩)).eval₂ x v w =
      (ddc φ).eval₂ (f x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x v)
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x w) := by
  refine (eval_ddc _ x v w).trans ((congrArg (Real.pi⁻¹ * ·) ?_).trans (eval_ddc φ (f x) _ _).symm)
  rw [← realIDelDelBar_comp hf hfR φ]
  exact SmoothForm.eval₂_mpullback f hfR (realIDelDelBar E₂ φ) x v w

/-! ### The cylinder -/

section Cylinder

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem contMDiff_cylFst :
    ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, ℂ) ∞ (fun p : Cylinder M => p.1) := by
  rw [modelWithCornersSelf_prod]
  exact _root_.contMDiff_fst (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, E)) (M := ℂ) (N := M)

private theorem contMDiff_cylFst_real :
    ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ) ∞ (fun p : Cylinder M => p.1) := by
  rw [modelWithCornersSelf_prod]
  exact _root_.contMDiff_fst (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) (M := ℂ) (N := M)

private theorem contMDiff_cylSnd :
    ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) ∞ (Cylinder.snd : Cylinder M → M) := by
  rw [modelWithCornersSelf_prod]
  exact _root_.contMDiff_snd (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, E)) (M := ℂ) (N := M)

/-- The horizontal slice of the cylinder at a point of `M`. -/
private def slice (x : M) (z : ℂ) : Cylinder M := (z, x)

private theorem contMDiff_slice (x : M) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × E) ∞ (slice x) := by
  rw [modelWithCornersSelf_prod]
  exact (contMDiff_id (I := 𝓘(ℂ, ℂ)) (M := ℂ)).prodMk (contMDiff_const (I' := 𝓘(ℂ, E)) (c := x))

private theorem contMDiff_slice_real (x : M) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) ∞ (slice x) := by
  rw [modelWithCornersSelf_prod]
  exact (contMDiff_id (I := 𝓘(ℝ, ℂ)) (M := ℂ)).prodMk (contMDiff_const (I' := 𝓘(ℝ, E)) (c := x))

end Cylinder

/-! ### Smooth subgeodesics -/

namespace KahlerTorus

omit [T2Space M] [CompactSpace M] in
/-- A linear function of the time can be added to a smooth subgeodesic. -/
private theorem IsSmoothSubgeodesic.add_linear {φ : ℝ → M → ℝ} (h : D.IsSmoothSubgeodesic φ) (c : ℝ) :
    D.IsSmoothSubgeodesic fun t x => φ t x + t * c := by
  obtain ⟨Φ, hΦ, hpos⟩ := h
  have hf : ContDiff ℝ ∞ fun t : ℝ => t * c := contDiff_id.mul contDiff_const
  let A : SmoothFun ℂ ℂ := ⟨fun z => z.re * c, (hf.comp Complex.reCLM.contDiff).contMDiff⟩
  have hA : ∀ z v w : ℂ, (ddc A).eval₂ z v w = 0 := fun z v w => by
    have h2 : deriv (deriv fun t : ℝ => t * c) z.re = 0 := by
      have h3 : (deriv fun t : ℝ => t * c) = fun _ => c := funext fun t => by simp
      rw [h3, deriv_const]
    rw [ddc_re hf A (fun _ => rfl) z v w, h2]
    simp
  refine ⟨Φ + A.comp ⟨fun p : Cylinder M => p.1, contMDiff_cylFst_real⟩, fun p => ?_,
    fun p hp y => ?_⟩
  · change Φ p + p.1.re * c = _
    rw [hΦ]
  · have h1 := hpos p hp y
    have h2 : ddc (Φ + A.comp ⟨fun p : Cylinder M => p.1, contMDiff_cylFst_real⟩) =
        ddc Φ + ddc (A.comp ⟨fun p : Cylinder M => p.1, contMDiff_cylFst_real (E := E)⟩) := by
      simp only [ddc, map_add, smul_add]
    have h3 := ddc_comp contMDiff_cylFst (contMDiff_cylFst_real (E := E) (M := M)) A p y
      (Complex.I • y : ℂ × E)
    have h4 := h3.trans (hA _ _ _)
    rw [h2, ← add_assoc]
    refine h1.trans (le_of_eq ?_)
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_add _ _ p y (Complex.I • y : ℂ × E)).symm
    exact ((congrArg (SmoothBundleForm.eval₂ (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd
      D.ω₀ + ddc Φ) p y (Complex.I • y : ℂ × E) + ·) h4).trans (add_zero _)).symm

omit [T2Space M] [CompactSpace M] in
/-- A constant function is a smooth subgeodesic. -/
private theorem isSmoothSubgeodesic_const (c : ℝ) : D.IsSmoothSubgeodesic fun _ _ => c := by
  refine ⟨ContMDiffMap.const c, fun _ => rfl, fun p _ y => ?_⟩
  have h1 : ddc (ContMDiffMap.const c : SmoothFun (ℂ × E) (Cylinder M)) = 0 := by
    rw [ddc, realIDelDelBar_const, smul_zero]
  have h2 := SmoothForm.eval₂_mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ p y
    (Complex.I • y : ℂ × E)
  have h3 : mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p (Complex.I • y : ℂ × E) =
      (Complex.I • (id (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p y) : E)) :=
    MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
      (contMDiff_cylSnd.mdifferentiableAt (by simp)) Complex.I y
  rw [h1, add_zero]
  refine le_of_le_of_eq ?_ h2.symm
  rw [h3]
  let v : E := mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p y
  have h4 := SmoothTwoForm.Tames.eval₂_nonneg D.kahler.tames (Cylinder.snd p) v
  exact h4.trans_eq (congrArg (fun w : E => D.ω₀.eval₂ (Cylinder.snd p) v w)
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) (Cylinder.snd p) v))

omit [T2Space M] [CompactSpace M] in
/-- A smooth subgeodesic is convex in the time. -/
private theorem IsSmoothSubgeodesic.convexOn {φ : ℝ → M → ℝ} (h : D.IsSmoothSubgeodesic φ) (x : M) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun t => φ t x := by
  obtain ⟨Φ, hΦ, hpos⟩ := h
  let ψ : SmoothFun ℂ ℂ := Φ.comp ⟨slice x, contMDiff_slice_real x⟩
  have hψ : ∀ z : ℂ, ψ z = φ z.re x := fun z => hΦ (slice x z)
  have hf : ContDiff ℝ ∞ fun t : ℝ => φ t x := by
    have h1 : (fun t : ℝ => φ t x) = ψ ∘ Complex.ofRealCLM := funext fun t => by
      simp [hψ]
    rw [h1]
    exact ψ.contMDiff.contDiff.comp Complex.ofRealCLM.contDiff
  have hf2 : ContDiff ℝ ∞ (deriv fun t : ℝ => φ t x) := (contDiff_infty_iff_deriv.1 hf).2
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (deriv fun t : ℝ => φ t x) t := fun t ht => by
    let y : ℂ × E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) (slice x) (t : ℂ) (1 : ℂ)
    have hI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) (slice x) (t : ℂ) (Complex.I : ℂ) = Complex.I • y := by
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) (slice x) (t : ℂ) (Complex.I • (1 : ℂ) : ℂ) =
          Complex.I • y :=
        MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
          ((contMDiff_slice x).mdifferentiableAt (by simp)) Complex.I 1
      rwa [smul_eq_mul, mul_one] at h1
    have hy : mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) (slice x t) y = 0 := by
      have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ × E)) (I'' := 𝓘(ℝ, E)) (t : ℂ)
        (Cylinder.contMDiff_snd.mdifferentiableAt (by simp) :
          MDifferentiableAt 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) (slice x t))
        ((contMDiff_slice_real x).mdifferentiableAt (by simp)) (1 : ℂ)
      have h2 : (Cylinder.snd : Cylinder M → M) ∘ slice x = fun _ => x := rfl
      rw [h2, mfderiv_const] at h1
      exact h1.symm
    have h1 := hpos (slice x t) (by simpa [slice] using ht) y
    have h2 := SmoothForm.eval₂_mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ (slice x t) y
      (Complex.I • y : ℂ × E)
    rw [hy, SmoothBundleForm.eval₂_zero_left] at h2
    have h3 : 0 ≤ (ddc Φ).eval₂ (slice x t) y (Complex.I • y : ℂ × E) := by
      refine h1.trans (le_of_eq ?_)
      refine (SmoothBundleForm.eval₂_add _ _ (slice x t) y (Complex.I • y : ℂ × E)).trans ?_
      exact (congrArg (· + (ddc Φ).eval₂ (slice x t) y (Complex.I • y : ℂ × E)) h2).trans (zero_add _)
    have h4 := ddc_comp (contMDiff_slice x) (contMDiff_slice_real x) Φ (t : ℂ) 1 Complex.I
    rw [hI] at h4
    have h5 := ddc_re hf ψ hψ (t : ℂ) 1 Complex.I
    have h6 : 0 ≤ Real.pi⁻¹ * (2⁻¹ * deriv (deriv fun t : ℝ => φ t x) t) := by
      have h7 := h3.trans_eq (h4.symm.trans h5)
      simpa using h7
    have h8 : 0 < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
    have h9 := nonneg_of_mul_nonneg_right h6 h8
    linarith
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn (hf2.differentiable (by simp)).differentiableOn
    fun t ht => ?_
  exact hnn t (interior_subset ht)

/-! ### The envelope -/

omit [T2Space M] in
private theorem envelope_nonempty (u w : D.Pot) (t : ℝ) (x : M) :
    {c | ∃ φ : ℝ → M → ℝ, D.IsSmoothSubgeodesic φ ∧ (∀ y, φ 0 y ≤ u.1 y) ∧ (∀ y, φ 1 y ≤ w.1 y) ∧
      c = φ t x}.Nonempty := by
  obtain ⟨a, ha⟩ := (isCompact_range u.1.contMDiff.continuous).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range w.1.contMDiff.continuous).bddBelow
  exact ⟨min a b, fun _ _ => min a b, isSmoothSubgeodesic_const _,
    fun y => (min_le_left a b).trans (ha ⟨y, rfl⟩), fun y => (min_le_right a b).trans (hb ⟨y, rfl⟩), rfl⟩

omit [T2Space M] [CompactSpace M] in
private theorem envelope_bddAbove (u w : D.Pot) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    BddAbove {c | ∃ φ : ℝ → M → ℝ, D.IsSmoothSubgeodesic φ ∧ (∀ y, φ 0 y ≤ u.1 y) ∧
      (∀ y, φ 1 y ≤ w.1 y) ∧ c = φ t x} := by
  refine ⟨(1 - t) * u.1 x + t * w.1 x, ?_⟩
  rintro c ⟨φ, hφ, h0, h1, rfl⟩
  have h2 := (hφ.convexOn x).2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h2
  exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left (h0 x) (sub_nonneg.2 ht.2))
    (mul_le_mul_of_nonneg_left (h1 x) ht.1))

/-- A constant at the end of the segment adds a linear function of the time to the envelope. -/
private theorem envelope_add_linear {u w w' : D.Pot} {c : ℝ} (h : ∀ x, w'.1 x = w.1 x + c) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : M) : D.envelope u w' t x = D.envelope u w t x + t * c := by
  have h1 := (OrderIso.addRight (t * c)).map_csSup' (envelope_nonempty u w t x)
    (envelope_bddAbove u w ht x)
  refine Eq.trans ?_ h1.symm
  unfold envelope
  congr 1
  ext a
  constructor
  · rintro ⟨φ, hφ, h2, h3, rfl⟩
    refine ⟨φ t x + t * -c, ⟨fun t x => φ t x + t * -c, hφ.add_linear (-c), fun y => ?_, fun y => ?_,
      rfl⟩, ?_⟩
    · simpa using h2 y
    · have h4 := h3 y
      rw [h y] at h4
      simp only [one_mul]
      linarith
    · simp
  · rintro ⟨-, ⟨φ, hφ, h2, h3, rfl⟩, rfl⟩
    refine ⟨fun t x => φ t x + t * c, hφ.add_linear c, fun y => ?_, fun y => ?_, by simp⟩
    · simpa using h2 y
    · simpa [h y] using h3 y

/-! ### Addition of a constant on the completion -/

omit [T2Space M] [CompactSpace M] in
private theorem form_add_const (u : SmoothFun E M) (c : ℝ) :
    D.form (u + ContMDiffMap.const c) = D.form u := by
  have h1 : ddc (ContMDiffMap.const c : SmoothFun E M) = 0 := by
    rw [ddc, realIDelDelBar_const, smul_zero]
  have h : ddc (u + ContMDiffMap.const c) = ddc u + ddc (ContMDiffMap.const c) := by
    simp only [ddc, map_add, smul_add]
  rw [form, form, addDdc, addDdc, h, h1, add_zero]

/-- Addition of a constant to a potential. -/
private def shiftPot (c : ℝ) (u : D.Pot) : D.Pot where
  val := u.1 + ContMDiffMap.const c
  kahler := by
    have h := form_add_const (D := D) u.1 c
    rw [form, form] at h
    rw [h]
    exact u.kahler
  invariant a x := congrArg (· + c) (u.invariant a x)

omit [T2Space M] [CompactSpace M] in
private theorem shiftPot_apply (c : ℝ) (u : D.Pot) (x : M) : (shiftPot c u).1 x = u.1 x + c := rfl

omit [T2Space M] [CompactSpace M] in
private theorem eq_shiftPot {c : ℝ} {u w : D.Pot} (h : ∀ x, u.1 x = w.1 x + c) : u = shiftPot c w :=
  Pot.ext (ContMDiffMap.ext h)

omit [T2Space M] [CompactSpace M] in
private theorem shiftPot_neg (c : ℝ) (u : D.Pot) : shiftPot (-c) (shiftPot c u) = u :=
  (eq_shiftPot fun x => by rw [shiftPot_apply]; ring).symm

/-- Addition of a constant to a path. -/
private def shiftPath (c : ℝ) {u w : D.Pot} (γ : D.SmoothPath u w) :
    D.SmoothPath (shiftPot c u) (shiftPot c w) where
  toFun t := γ.toFun t + ContMDiffMap.const c
  smooth := γ.smooth.add contMDiff_const
  mem t ht := ⟨by rw [form_add_const]; exact (γ.mem t ht).1, fun a x =>
    congrArg (· + c) ((γ.mem t ht).2 a x)⟩
  source := by rw [γ.source]; rfl
  target := by rw [γ.target]; rfl

omit [T2Space M] [CompactSpace M] in
private theorem length_shiftPath (c : ℝ) {u w : D.Pot} (γ : D.SmoothPath u w) :
    (shiftPath c γ).length = γ.length := by
  unfold SmoothPath.length
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : D.form ((shiftPath c γ).toFun t) = D.form (γ.toFun t) := form_add_const _ c
  have h2 : ∀ x, deriv (fun s => (shiftPath c γ).toFun s x) t = deriv (fun s => γ.toFun s x) t :=
    fun x => deriv_add_const (f := fun s => γ.toFun s x) c
  simp only [h1, h2]

omit [T2Space M] [CompactSpace M] in
private theorem isPathLength_shift (c : ℝ) {u w : D.Pot} {L : ℝ} (h : D.IsPathLength u w L) :
    D.IsPathLength (shiftPot c u) (shiftPot c w) L := by
  induction h with
  | refl => exact .refl _
  | step γ _ ih =>
    rw [← length_shiftPath c γ]
    exact .step (shiftPath c γ) ih

private theorem isometry_shiftPot (c : ℝ) : Isometry (shiftPot (D := D) c) := by
  refine Isometry.of_dist_eq fun u w => ?_
  rw [dist_eq_d1, dist_eq_d1, d1, d1]
  congr 1
  ext L
  refine ⟨fun h => ?_, isPathLength_shift c⟩
  have h1 := isPathLength_shift (-c) h
  rwa [shiftPot_neg, shiftPot_neg] at h1

/-- Addition of a constant on `𝓔^{1,T}`. -/
private def shiftFin (c : ℝ) : D.FinPot → D.FinPot := UniformSpace.Completion.map (shiftPot c)

private theorem isometry_shiftFin (c : ℝ) : Isometry (shiftFin (D := D) c) :=
  (isometry_shiftPot c).completion_map

private theorem shiftFin_toFin (c : ℝ) (u : D.Pot) : shiftFin c (D.toFin u) = D.toFin (shiftPot c u) :=
  UniformSpace.Completion.map_coe (isometry_shiftPot c).uniformContinuous u

private theorem shiftFin_zero (x : D.FinPot) : shiftFin 0 x = x := by
  have h : shiftPot (D := D) 0 = id := funext fun u =>
    (eq_shiftPot (u := u) (w := u) fun x => (add_zero _).symm).symm
  rw [shiftFin, h, UniformSpace.Completion.map_id]
  rfl

private theorem energyFin_shiftFin (hG : DarvasBermanLu D) (c : ℝ) (x : D.FinPot) :
    D.energyFin (shiftFin c x) = D.energyFin x + c := by
  have := D.connected
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_energyFin.comp (isometry_shiftFin c).continuous)
      (continuous_energyFin.add continuous_const)
  | ih u =>
    change D.energyFin (shiftFin c (D.toFin u)) = D.energyFin (D.toFin u) + c
    rw [shiftFin_toFin, energyFin_toFin hG, energyFin_toFin hG]
    exact energy_add_const D.dim_pos u _ c (shiftPot_apply c u)

/-- The energy is `1`-Lipschitz on `𝓔^{1,T}`. -/
private theorem abs_energyFin_sub_le (hG : DarvasBermanLu D) (x y : D.FinPot) :
    |D.energyFin x - D.energyFin y| ≤ dist x y := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (((continuous_energyFin.comp continuous_fst).sub
      (continuous_energyFin.comp continuous_snd)).abs) (continuous_fst.dist continuous_snd)
  | ih u w =>
    change |D.energyFin (D.toFin u) - D.energyFin (D.toFin w)| ≤ dist (D.toFin u) (D.toFin w)
    rw [energyFin_toFin hG, energyFin_toFin hG]
    exact (hG.energy_lipschitz u w).trans_eq (UniformSpace.Completion.dist_eq u w).symm

private theorem Represents.shift {x : D.FinPot} {f : M → ℝ} (h : D.Represents x f) (c : ℝ) :
    D.Represents (shiftFin c x) fun y => f y + c := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨fun j => shiftPot c (u j), fun y i j hij => add_le_add_left (h1 y hij) c,
    fun y => (h2 y).add_const c, ?_⟩
  simp only [← shiftFin_toFin]
  exact ((isometry_shiftFin c).continuous.tendsto x).comp h3

/-- Addition of a linear function of the time to a weak geodesic segment. -/
private theorem IsWeakSegment.shift {γ : ℝ → D.FinPot} (h : D.IsWeakSegment γ) (c : ℝ) :
    D.IsWeakSegment fun t => shiftFin (t * c) (γ t) := by
  obtain ⟨u, w, σ, h1, h2⟩ := h
  refine ⟨u, fun j => shiftPot c (w j), fun j t => shiftFin (t * c) (σ j t), fun j t ht => ?_,
    fun t ht => ((isometry_shiftFin (t * c)).continuous.tendsto _).comp (h2 t ht)⟩
  have h3 : D.envelope (u j) (shiftPot c (w j)) t = fun y => D.envelope (u j) (w j) t y + t * c :=
    funext fun y => envelope_add_linear (shiftPot_apply c (w j)) ht y
  rw [h3]
  exact (h1 j t ht).shift (t * c)

end KahlerTorus

/-! ### The value at a divisorial point -/

/-- Addition of a real number on the extended real line. -/
private def addIso (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, fun h => add_le_add_left h _⟩
    have h1 := EReal.sub_le_sub h (le_refl (c : EReal))
    simpa [EReal.add_sub_cancel_right] using h1

private theorem addIso_apply (c : ℝ) (a : EReal) : addIso c a = a + (c : EReal) := rfl

private theorem KahlerTorus.RepresentsE.shift {x : D.FinPot} {f : M → EReal} (h : D.RepresentsE x f) (c : ℝ) :
    D.RepresentsE (shiftFin c x) fun y => f y + (c : EReal) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨fun j => shiftPot c (u j), fun y i j hij => add_le_add_left (h1 y hij) c, fun y => ?_, ?_⟩
  · exact ((addIso c).continuous.tendsto _).comp (h2 y)
  · simp only [← shiftFin_toFin]
    exact ((isometry_shiftFin c).continuous.tendsto x).comp h3

private theorem add_div_shift (a : EReal) {s : ℝ} (hs : 0 < s) (e : ℝ) :
    (a + ((-(s * e) : ℝ) : EReal)) / (s : EReal) = a / (s : EReal) + ((-e : ℝ) : EReal) := by
  rw [EReal.add_div_of_nonneg_right (EReal.coe_nonneg.2 hs.le), ← EReal.coe_div]
  congr 2
  field_simp

omit [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] in
/-- Near the central fibre `log |l|` is positive. -/
private theorem eventually_log_pos (𝒴 : SncModel E M) {q : 𝒴.Y} (hq : 𝒴.Central q) :
    ∀ᶠ y in 𝓝[{y | ¬𝒴.Central y}] q, 0 < Real.log ‖coordInfty (𝒴.base y)‖ := by
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℂ) : OnePoint ℂ), p ≠ ((0 : ℂ) : OnePoint ℂ) →
      0 < Real.log ‖coordInfty p‖ := by
    rw [OnePoint.nhds_coe_eq, eventually_map]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz hz0
    have hz1 : z ≠ 0 := fun h => hz0 (by rw [h])
    change 0 < Real.log ‖z⁻¹‖
    rw [norm_inv]
    exact Real.log_pos ((one_lt_inv₀ (norm_pos_iff.2 hz1)).2 (by simpa using hz))
  have h2 : Tendsto 𝒴.base (𝓝 q) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    have h3 := 𝒴.base_continuous.tendsto q
    rwa [show 𝒴.base q = ((0 : ℂ) : OnePoint ℂ) from hq] at h3
  filter_upwards [(h2.eventually h1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
  exact hy hy'

omit [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] in
/-- Subtraction of `e log |l|` shifts the value at a divisorial point by `e`. -/
private theorem value_shift (v : DivPoint E M) (g : M → ℂ → EReal) (e : ℝ) :
    (v.value fun x l => g x l + ((-(Real.log ‖l‖ * e) : ℝ) : EReal)) =
      v.value g + ((-e : ℝ) : EReal) := by
  rw [← addIso_apply]
  unfold DivPoint.value
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun O => iInf_congr fun _ => iInf_congr fun _ => iSup_congr fun q =>
    iSup_congr fun hq => ?_
  rw [OrderIso.limsup_apply]
  refine limsup_congr ?_
  filter_upwards [eventually_log_pos v.Z (v.Z.comp_subset v.i q hq.2.1)] with y hy
  rw [addIso_apply]
  exact add_div_shift _ hy e

/-- Subtraction of a linear function of the time from a ray. The new ray is a weak geodesic ray, its energy
and its non-Archimedean potential are shifted by the slope. -/
theorem exists_shift (hG : DarvasBermanLu D) {W : ℝ → D.FinPot} (hW : D.IsFreeRay W) (e : ℝ) :
    ∃ U : ℝ → D.FinPot, D.IsFreeRay U ∧ (∀ s, 0 ≤ s → D.energyFin (U s) = D.energyFin (W s) - s * e) ∧
      (∀ s, 0 ≤ s → ∀ w u : D.Pot, (∀ x, u.1 x = w.1 x - s * e) →
        dist (U s) (D.toFin u) = dist (W s) (D.toFin w)) ∧
      ∀ ψ φ : D.NAFin, D.IsNAOf W ψ → (∀ v, φ.toFun v = ψ.toFun v - e) → D.IsNAOf U φ := by
  obtain ⟨⟨o, ho, ho'⟩, hseg⟩ := hW
  refine ⟨fun s => shiftFin (-(s * e)) (W s), ⟨⟨o, ho, ?_⟩, fun S hS => ?_⟩, fun s _ => ?_,
    fun s _ w u hu => ?_, ?_⟩
  · simp only [zero_mul, neg_zero, shiftFin_zero, ho']
  · have h1 := (hseg S hS).shift (-(S * e))
    have h2 : (fun t => shiftFin (t * -(S * e)) (W (t * S))) =
        fun t => shiftFin (-(t * S * e)) (W (t * S)) := funext fun t => by
      congr 1
      ring
    rwa [h2] at h1
  · rw [energyFin_shiftFin hG, sub_eq_add_neg]
  · have h1 : u = shiftPot (-(s * e)) w := eq_shiftPot fun x => by rw [hu x, sub_eq_add_neg]
    rw [h1, ← shiftFin_toFin]
    exact (isometry_shiftFin _).dist_eq _ _
  · rintro ψ φ ⟨u, hu, hv⟩ hφ
    refine ⟨fun s x => u s x + ((-(s * e) : ℝ) : EReal), fun s hs => (hu s hs).shift _, fun v => ?_⟩
    refine Eq.trans ?_ (value_shift v (fun x l => u (Real.log ‖l‖) x) e).symm
    rw [← hv v, hφ v, sub_eq_add_neg, EReal.coe_add]

/-- The ray of energy zero of a test configuration has the shifted model function as its potential. -/
theorem rayOfTest (hG : DarvasBermanLu D) (hF : FiniteEnergy D) (hC : CompatibleRay D) : RayOfTest D := by
  have := D.connected
  intro 𝒳 U hU
  obtain ⟨hUw, P', K', hP', hK'⟩ := hU
  obtain ⟨P, hP⟩ := 𝒳.exists_isSmoothRay
  obtain ⟨W, hW, ⟨K, hK⟩, hWe, ψ, hψ, hψv, hψe⟩ := hC 𝒳 P hP
  set e : ℝ := ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω fun _ => 1
  obtain ⟨V, hV, hVe, hVd, hVna⟩ := exists_shift hG hW e
  obtain ⟨φ, hφ, hφe, -, -⟩ := hF.add_const ψ (-e)
  have hVw : D.IsWeakRay V := ⟨hV.1, fun s hs => by rw [hVe s hs, hWe s hs, sub_self], hV.2⟩
  -- the energy of the smooth ray stays close to the linear function
  have hE : ∀ s, 0 ≤ s → |s * e - D.energy (P s).1| ≤ K := fun s hs => by
    rw [← hWe s hs, ← energyFin_toFin hG]
    exact (abs_energyFin_sub_le hG _ _).trans (hK s hs)
  have hdist : ∀ s, 0 ≤ s → dist (V s) (U s) ≤ K + K + K' := fun s hs => by
    obtain ⟨h0, c, hc⟩ := hP' s hs
    have hc' : ∀ x, (P' s).1 x = (P s).1 x + -c := fun x => by rw [hc x, hP s x, sub_eq_add_neg]
    have hcE : c = D.energy (P s).1 := by
      have h1 := energy_add_const D.dim_pos (P s) (P' s) (-c) hc'
      linarith
    have h1 : dist (V s) (D.toFin (shiftPot (-(s * e)) (P s))) ≤ K := by
      rw [hVd s hs (P s) _ fun x => by rw [shiftPot_apply, sub_eq_add_neg]]
      exact hK s hs
    have h2 : dist (D.toFin (shiftPot (-(s * e)) (P s))) (D.toFin (P' s)) ≤ K := by
      refine le_trans ?_ (hE s hs)
      have h3 := d1_add_const_le D.dim_pos (shiftPot (-(s * e)) (P s)) (P' s)
        (s * e - D.energy (P s).1) fun x => by rw [shiftPot_apply, hc' x, hcE]; ring
      rw [← dist_eq_d1] at h3
      exact (UniformSpace.Completion.dist_eq _ _).trans_le h3
    have h4 := hK' s hs
    rw [dist_comm] at h4
    exact (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add h1 h2)) h4)
  have hVU : ∀ s, 0 ≤ s → V s = U s := hVw.eq_of_dist_le hG hUw hdist
  obtain ⟨u, hu, hv⟩ := hVna ψ φ hψ fun v => by rw [hφ v, sub_eq_add_neg]
  refine ⟨φ, ⟨u, fun s hs => ?_, hv⟩, ?_, fun v => ?_⟩
  · rw [← hVU s hs.le]
    exact hu s hs
  · rw [hφe, hψe, add_neg_cancel]
  · rw [hφ v, hψv v, sub_eq_add_neg]

end WeightedYTD
