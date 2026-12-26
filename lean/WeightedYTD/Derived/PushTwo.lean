/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushWeight
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Tools for the weighted energy on curves: complex dimension two

The trace of a form of type `(1,1)` in an arbitrary frame of a surface, and the scalar curvature under
a local biholomorphism.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

section Trace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The values of an invariant form in a frame of two vectors. -/
theorem form_expand {α : SmoothTwoForm 𝓘(ℝ, F) N}
    (hα : ∀ x (v w : F), α.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = α.eval₂ x v w)
    (x : N) (e₁ e₂ : F) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    α.eval₂ x (a₁ • e₁ + a₂ • (Complex.I • e₁) + (a₃ • e₂ + a₄ • (Complex.I • e₂)) : F)
        (b₁ • e₁ + b₂ • (Complex.I • e₁) + (b₃ • e₂ + b₄ • (Complex.I • e₂)) : F) =
      α.eval₂ x e₁ (Complex.I • e₁ : F) * (a₁ * b₂ - a₂ * b₁) +
      α.eval₂ x e₂ (Complex.I • e₂ : F) * (a₃ * b₄ - a₄ * b₃) +
      α.eval₂ x e₁ (Complex.I • e₂ : F) * (a₁ * b₄ - a₄ * b₁ + a₃ * b₂ - a₂ * b₃) +
      α.eval₂ x e₁ e₂ * (a₁ * b₃ - a₃ * b₁ + a₂ * b₄ - a₄ * b₂) := by
  let B : F → F → ℝ := fun a b => α.eval₂ x a b
  have hadd (a b c : F) : B a (b + c) = B a b + B a c := SmoothBundleForm.eval₂_add_right α x a b c
  have hadl (a b c : F) : B (a + b) c = B a c + B b c := SmoothBundleForm.eval₂_add_left α x a b c
  have hsm (t : ℝ) (a b : F) : B a (t • b) = t * B a b := SmoothBundleForm.eval₂_smul_right α x t a b
  have hsl (t : ℝ) (a b : F) : B (t • a) b = t * B a b := SmoothBundleForm.eval₂_smul_left α x t a b
  have hsw (a b : F) : B a b = -B b a := SmoothBundleForm.eval₂_swap α x a b
  have hI (a b : F) : B (Complex.I • a) (Complex.I • b) = B a b := hα x a b
  have h0 (a : F) : B a a = 0 := by have := hsw a a; linarith
  have hII (a : F) : (Complex.I • (Complex.I • a) : F) = (-1 : ℝ) • a := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul]
  have h21 : B e₂ (Complex.I • e₁) = B e₁ (Complex.I • e₂) := by
    rw [hsw, ← hI (Complex.I • e₁) e₂, hII, hsl]; ring
  have hx1 : B (Complex.I • e₁) e₂ = -B e₁ (Complex.I • e₂) := by rw [hsw, h21]
  change B _ _ = B _ _ * _ + B _ _ * _ + B _ _ * _ + B _ _ * _
  simp only [hadd, hadl, hsm, hsl, hI, h0]
  rw [hsw (Complex.I • e₁) e₁, hsw (Complex.I • e₂) e₂, hsw (Complex.I • e₂) e₁, hsw e₂ e₁, h21, hx1]
  ring

variable [FiniteDimensional ℂ F]

/-- The determinant of a form in a frame. -/
def dfr (β : SmoothTwoForm 𝓘(ℝ, F) N) (x : N) (u t : F) : ℝ :=
  β.eval₂ x u (Complex.I • u : F) * β.eval₂ x t (Complex.I • t : F) -
    β.eval₂ x u (Complex.I • t : F) ^ 2 - β.eval₂ x u t ^ 2

/-- The Laplacian in an arbitrary frame of a surface. -/
theorem laplacian_two [T2Space N] (h2F : finrank ℂ F = 2) {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) (f : SmoothFun F N) (x : N) (u t : F) :
    laplacian β f x * dfr β x u t =
      -(2 * (β.eval₂ x t (Complex.I • t : F) * (realIDelDelBar F f).eval₂ x u (Complex.I • u : F) +
        β.eval₂ x u (Complex.I • u : F) * (realIDelDelBar F f).eval₂ x t (Complex.I • t : F) -
        2 * (β.eval₂ x u (Complex.I • t : F) * (realIDelDelBar F f).eval₂ x u (Complex.I • t : F) +
          β.eval₂ x u t * (realIDelDelBar F f).eval₂ x u t))) := by
  obtain ⟨e', h1', h2'⟩ := exists_unitary hβ x
  let e : Basis (Fin 2) ℂ F := e'.reindex (finCongr h2F)
  have h1 : ∀ i j, β.eval₂ x (e i) (e j) = 0 := fun i j => by
    simp only [e, Basis.reindex_apply]; exact h1' _ _
  have h2 : ∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0 := fun i j => by
    simp only [e, Basis.reindex_apply]
    refine (h2' _ _).trans ?_
    simp
  have hexp (w : F) : w = (e.repr w 0).re • e 0 + (e.repr w 0).im • (Complex.I • e 0) +
      ((e.repr w 1).re • e 1 + (e.repr w 1).im • (Complex.I • e 1)) := by
    conv_lhs => rw [← e.sum_repr w, Fin.sum_univ_two]
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_lhs => rw [← Complex.re_add_im (e.repr w 0), add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    · conv_lhs => rw [← Complex.re_add_im (e.repr w 1), add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hexpI (w : F) : Complex.I • w = (-(e.repr w 0).im) • e 0 + (e.repr w 0).re • (Complex.I • e 0) +
      ((-(e.repr w 1).im) • e 1 + (e.repr w 1).re • (Complex.I • e 1)) := by
    have hII (a : F) : (Complex.I • (Complex.I • a) : F) = -a := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    conv_lhs => rw [hexp w]
    rw [smul_add, smul_add, smul_add, smul_comm Complex.I (e.repr w 0).re, smul_comm Complex.I (e.repr w 0).im,
      smul_comm Complex.I (e.repr w 1).re, smul_comm Complex.I (e.repr w 1).im, hII, hII, smul_neg, smul_neg,
      neg_smul, neg_smul]
    abel
  have key {α : SmoothTwoForm 𝓘(ℝ, F) N}
      (hα : ∀ x (v w : F), α.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = α.eval₂ x v w) (v w : F) :
      α.eval₂ x v w = α.eval₂ x (e 0) (Complex.I • e 0 : F) *
          ((e.repr v 0).re * (e.repr w 0).im - (e.repr v 0).im * (e.repr w 0).re) +
        α.eval₂ x (e 1) (Complex.I • e 1 : F) *
          ((e.repr v 1).re * (e.repr w 1).im - (e.repr v 1).im * (e.repr w 1).re) +
        α.eval₂ x (e 0) (Complex.I • e 1 : F) * ((e.repr v 0).re * (e.repr w 1).im -
          (e.repr v 1).im * (e.repr w 0).re + (e.repr v 1).re * (e.repr w 0).im -
            (e.repr v 0).im * (e.repr w 1).re) +
        α.eval₂ x (e 0) (e 1) * ((e.repr v 0).re * (e.repr w 1).re - (e.repr v 1).re * (e.repr w 0).re +
          (e.repr v 0).im * (e.repr w 1).im - (e.repr v 1).im * (e.repr w 0).im) := by
    refine Eq.trans ?_ (form_expand hα x (e 0) (e 1) _ _ _ _ _ _ _ _)
    exact congrArg₂ (fun a b : F => α.eval₂ x a b) (hexp v) (hexp w)
  have hrI (w : F) (k : Fin 2) : e.repr (Complex.I • w) k = Complex.I * e.repr w k := by simp
  unfold dfr
  rw [laplacian_frame hβ f x e h1 h2, Fin.sum_univ_two]
  simp only [key (kahler_I_I hβ) u, key (kahler_I_I hβ) t, key (inv_ddc f) u, key (inv_ddc f) t, hrI, h1, h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp only [if_true, show ((0 : Fin 2) = 1) = False by simp, if_false]
  ring

/-- The determinant of the Hermitian matrix in a chart. -/
theorem hdet_two (b : Basis (Fin 2) ℂ F) {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x₀ : N)
    {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) : hdet b β x₀ z =
      dfr β ((extChartAt 𝓘(ℝ, F) x₀).symm z) (symmDeriv x₀ z (b 0)) (symmDeriv x₀ z (b 1)) := by
  let y := (extChartAt 𝓘(ℝ, F) x₀).symm z
  let B : F → F → ℝ := fun a b => β.eval₂ y a b
  have hsw (a b : F) : B a b = -B b a := SmoothBundleForm.eval₂_swap β y a b
  have hsl (t : ℝ) (a b : F) : B (t • a) b = t * B a b := SmoothBundleForm.eval₂_smul_left β y t a b
  have hI (a b : F) : B (Complex.I • a) (Complex.I • b) = B a b := kahler_I_I hβ y a b
  have h0 (a : F) : B a a = 0 := by have := hsw a a; linarith
  have h21 (a b : F) : B a (Complex.I • b) = B b (Complex.I • a) := by
    have hII : (Complex.I • (Complex.I • b) : F) = (-1 : ℝ) • b := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul]
    rw [hsw, ← hI (Complex.I • b) a, hII, hsl]; ring
  rw [hdet, Matrix.det_fin_two]
  simp only [Matrix.of_apply, inChartAt_eval β x₀ hz, map_smul]
  change ((((B _ _ : ℝ) : ℂ) - Complex.I * ((B _ _ : ℝ) : ℂ)) * (((B _ _ : ℝ) : ℂ) - Complex.I * ((B _ _ : ℝ) : ℂ)) -
    (((B _ _ : ℝ) : ℂ) - Complex.I * ((B _ _ : ℝ) : ℂ)) * (((B _ _ : ℝ) : ℂ) - Complex.I * ((B _ _ : ℝ) : ℂ))).re =
      B _ _ * B _ _ - B _ _ ^ 2 - B _ _ ^ 2
  rw [h0, h0, h21 (symmDeriv x₀ z (b 1)) (symmDeriv x₀ z (b 0)), hsw (symmDeriv x₀ z (b 1)) (symmDeriv x₀ z (b 0))]
  simp
  ring

end Trace

section Pull

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
  [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℂ, F') ∞ N'] [T2Space N']

open Bundle in
/-- The scalar curvature under a local biholomorphism. -/
theorem scal_pull {β : SmoothTwoForm 𝓘(ℝ, F) N} {γ : SmoothTwoForm 𝓘(ℝ, F') N'} (hβ : β.IsKahlerForm F)
    (hγ : γ.IsKahlerForm F') {f : N' → N} (hf : ContMDiff 𝓘(ℂ, F') 𝓘(ℂ, F) ∞ f)
    (hinv : ∀ x, (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f x).IsInvertible)
    (h : ∀ x (v w : F'), γ.eval₂ x v w =
      β.eval₂ (f x) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f x v) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f x w)) (x : N') :
    scal γ x = scal β (f x) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : FiniteDimensional ℝ F' := .trans ℝ ℂ F'
  have h1 : scal γ x = hγ.toContMDiffRiemannianMetric.scalarCurvature x := by rw [scal, dite_eq_left hγ]
  have h2 : scal β (f x) = hβ.toContMDiffRiemannianMetric.scalarCurvature (f x) := by
    rw [scal, dite_eq_left hβ]
  rw [h1, h2, Bundle.ContMDiffRiemannianMetric.scalarCurvature_def,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  letI i1 : Bundle.RiemannianBundle (fun y : N' => TangentSpace 𝓘(ℝ, F') y) :=
    ⟨hγ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  letI i2 : Bundle.RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    ⟨hβ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, F') ∞ F' (fun y : N' => TangentSpace 𝓘(ℝ, F') y) :=
    Bundle.instIsContMDiffRiemannianBundle hγ.toContMDiffRiemannianMetric
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  have hin : ∀ (y : N') (v w : TangentSpace 𝓘(ℝ, F') y),
      inner ℝ (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f y v) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f y w) = inner ℝ v w :=
    fun y v w => by
      have e1 := hβ.toContMDiffRiemannianMetric_inner (f y) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f y v)
        (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f y w)
      have e2 := hγ.toContMDiffRiemannianMetric_inner y v w
      refine e1.trans (Eq.trans ?_ e2.symm)
      have e3 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F') y w
      have e4 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) (f y)
        (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f y w)
      refine (congrArg (fun t : F => β.eval₂ (f y) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f y v) t) e4).trans ?_
      refine Eq.trans ?_ (congrArg (fun t : F' => γ.eval₂ y v t) e3).symm
      refine Eq.trans ?_ (h y v (Complex.I • (show F' from w) : F')).symm
      exact congrArg (fun t : F => β.eval₂ (f y) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, F) f y v) t)
        (mfderiv_smul_I hf y w).symm
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, F') 𝓘(ℝ, F) f :=
    { contMDiff := contMDiff_real_of_complex hf
      isInvertible_mfderiv := hinv
      inner_mfderiv := hin }
  exact (hiso.scalarCurvature_map x).symm

end Pull

section Positive

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The value of a Kähler form on a combination of two vectors. -/
theorem kahler_comb {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N) (u t : F) (a b : ℂ) :
    β.eval₂ x (a • u + b • t : F) (Complex.I • (a • u + b • t) : F) =
      β.eval₂ x u (Complex.I • u : F) * (a.re ^ 2 + a.im ^ 2) +
      β.eval₂ x t (Complex.I • t : F) * (b.re ^ 2 + b.im ^ 2) +
      2 * β.eval₂ x u (Complex.I • t : F) * (a.re * b.re + a.im * b.im) +
      2 * β.eval₂ x u t * (a.im * b.re - a.re * b.im) := by
  have h1 : (a • u + b • t : F) = a.re • u + a.im • (Complex.I • u) + (b.re • t + b.im • (Complex.I • t)) := by
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_lhs => rw [← Complex.re_add_im a, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    · conv_lhs => rw [← Complex.re_add_im b, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hII (a : F) : (Complex.I • (Complex.I • a) : F) = -a := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h2 : (Complex.I • (a • u + b • t) : F) = (-a.im) • u + a.re • (Complex.I • u) +
      ((-b.im) • t + b.re • (Complex.I • t)) := by
    rw [h1, smul_add, smul_add, smul_add, smul_comm Complex.I a.re, smul_comm Complex.I a.im,
      smul_comm Complex.I b.re, smul_comm Complex.I b.im, hII, hII, smul_neg, smul_neg, neg_smul, neg_smul]
    abel
  refine (congrArg₂ (fun p q : F => β.eval₂ x p q) h1 h2).trans ?_
  rw [form_expand (kahler_I_I hβ) x u t]
  ring

/-- The determinant is positive on independent vectors. -/
theorem dfr_pos {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N) {u t : F}
    (h : ∀ a b : ℂ, a • u + b • t = 0 → a = 0 ∧ b = 0) : 0 < dfr β x u t := by
  have hu : u ≠ 0 := fun h0 => one_ne_zero (h 1 0 (by rw [h0]; simp)).1
  have h1 := kahler_pos_push hβ x hu
  set A := β.eval₂ x u (Complex.I • u : F) with hA
  set B := β.eval₂ x u (Complex.I • t : F) with hB
  set C := β.eval₂ x u t with hC
  let a : ℂ := ⟨-(B / A), -(C / A)⟩
  have hv : a • u + (1 : ℂ) • t ≠ 0 := fun h0 => one_ne_zero (h a 1 h0).2
  have h2 := kahler_pos_push hβ x hv
  rw [kahler_comb hβ x u t a 1] at h2
  simp only [a, Complex.one_re, Complex.one_im] at h2
  rw [← hA, ← hB, ← hC] at h2
  have h3 := mul_pos h1 h2
  unfold dfr
  rw [← hA, ← hB, ← hC]
  have h4 : A * (A * ((-(B / A)) ^ 2 + (-(C / A)) ^ 2) + β.eval₂ x t (Complex.I • t : F) * (1 ^ 2 + 0 ^ 2) +
      2 * B * (-(B / A) * 1 + -(C / A) * 0) + 2 * C * (-(C / A) * 1 - -(B / A) * 0)) =
        A * β.eval₂ x t (Complex.I • t : F) - B ^ 2 - C ^ 2 := by
    field_simp
    ring
  linarith

/-- The norm of a linear form that vanishes on `u`. -/
theorem sSup_comb {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N) {u t : F}
    (h : ∀ a b : ℂ, a • u + b • t = 0 → a = 0 ∧ b = 0) (hs : ∀ w : F, ∃ a b : ℂ, w = a • u + b • t)
    (L : F → ℂ) (c : ℂ) (hL : ∀ a b : ℂ, L (a • u + b • t) = b * c) :
    sSup {a : ℝ | ∃ w : F, β.eval₂ x w (Complex.I • w : F) ≤ 1 ∧ a = ‖L w‖ ^ 2} =
      ‖c‖ ^ 2 * (β.eval₂ x u (Complex.I • u : F) / dfr β x u t) := by
  have hu : u ≠ 0 := fun h0 => one_ne_zero (h 1 0 (by rw [h0]; simp)).1
  have h1 := kahler_pos_push hβ x hu
  have h2 := dfr_pos hβ x h
  set A := β.eval₂ x u (Complex.I • u : F) with hA
  set B := β.eval₂ x u (Complex.I • t : F) with hB
  set C := β.eval₂ x u t with hC
  set G := β.eval₂ x t (Complex.I • t : F) with hG
  have hd : dfr β x u t = A * G - B ^ 2 - C ^ 2 := rfl
  have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  refine IsLUB.csSup_eq ⟨?_, ?_⟩ ⟨_, 0, by
    have h0 : β.eval₂ x (0 : F) (Complex.I • (0 : F) : F) = 0 := by
      have := kahler_comb hβ x u t 0 0
      simpa using this
    rw [h0]; exact zero_le_one, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, b, rfl⟩ := hs w
    rw [hL, norm_mul, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [le_div_iff₀ h2, hn, hd]
    rw [kahler_comb hβ x u t a b, ← hA, ← hB, ← hC, ← hG] at hw
    nlinarith [sq_nonneg (A * a.re + B * b.re - C * b.im), sq_nonneg (A * a.im + B * b.im + C * b.re),
      mul_le_mul_of_nonneg_left hw h1.le]
  · intro M hM
    set k : ℝ := Real.sqrt (A / dfr β x u t) with hk
    have hk2 : k ^ 2 = A / dfr β x u t := Real.sq_sqrt (div_nonneg h1.le h2.le)
    let a : ℂ := ⟨-(B * k / A), -(C * k / A)⟩
    refine hM ⟨a • u + (k : ℂ) • t, ?_, ?_⟩
    · rw [kahler_comb hβ x u t a k, ← hA, ← hB, ← hC, ← hG]
      simp only [a, Complex.ofReal_re, Complex.ofReal_im]
      have h5 : A * ((-(B * k / A)) ^ 2 + (-(C * k / A)) ^ 2) + G * (k ^ 2 + 0 ^ 2) +
          2 * B * (-(B * k / A) * k + -(C * k / A) * 0) + 2 * C * (-(C * k / A) * k - -(B * k / A) * 0) =
            k ^ 2 * (dfr β x u t / A) := by
        rw [hd]; field_simp; ring
      rw [h5, hk2]
      have : A / dfr β x u t * (dfr β x u t / A) = 1 := by field_simp
      rw [this]
    · rw [hL, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hk2, mul_comm]

end Positive

end WeightedYTD.Push
