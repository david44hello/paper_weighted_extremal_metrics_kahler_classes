/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushBase
public import WeightedYTD.Derived.PushPd
public import WeightedYTD.Derived.PushFrame
public import WeightedYTD.Derived.PushRicci

/-!
# Tools for the weighted energy on curves: scalar curvature and Laplacian in a chart

The scalar curvature is the Laplacian of the logarithm of the determinant in a chart. In dimension one
the scalar curvature and the Laplacian are second derivatives in a chart divided by the density.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The scalar curvature is the Laplacian of the logarithm of the determinant. -/
theorem scal_eq_laplacian [FiniteDimensional ℂ F] [T2Space N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ F) {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (p : N) (K : SmoothFun F N)
    (hK : K =ᶠ[𝓝 p] fun y => Real.log (hdet b β p (extChartAt 𝓘(ℝ, F) p y))) :
    scal β p = laplacian β K p := by
  obtain ⟨e, h1, h2⟩ := exists_unitary hβ p
  rw [scal_frame hβ p e h1 h2, laplacian_frame hβ K p e h1 h2, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => ricci_eq_of_logdet b hβ p K hK (e i) (Complex.I • e i)

/-- The derivative of the inverse of a chart, as a complex linear map. -/
def symmDeriv (x₀ : N) (z : F) : F →L[ℂ] F :=
  mfderivWithin 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x₀).symm (Set.range 𝓘(ℂ, F)) z

theorem mvfderiv_chart' (u : SmoothFun F N) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    fderiv ℝ (inChart u x₀) z v = mvfderiv 𝓘(ℝ, F) u ((extChartAt 𝓘(ℝ, F) x₀).symm z)
      (symmDeriv x₀ z v : F) := mvfderiv_chart u x₀ hz v

theorem symmDeriv_real (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    (mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm (Set.range 𝓘(ℝ, F)) z v : F) =
      symmDeriv x₀ z v := by
  have hsymmC : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, F)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, F)) x₀).mem_nhds hz)
  have h1 : mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm (Set.range 𝓘(ℝ, F)) z =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) x₀).symm z := by
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  have h2 : symmDeriv x₀ z = mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) x₀).symm z := by
    unfold symmDeriv
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [h1, h2]
  exact hsymmC.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v

theorem inChartAt_eval (β : SmoothTwoForm 𝓘(ℝ, F) N) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v w : F) :
    RoughForm.inChartAt β.val x₀ z ![v, w] =
      β.eval₂ ((extChartAt 𝓘(ℝ, F) x₀).symm z) (symmDeriv x₀ z v : F) (symmDeriv x₀ z w : F) := by
  rw [RoughForm.inChartAt_apply]
  refine Eq.trans ?_ (SmoothBundleForm.eval₂_apply β _ _ _).symm
  congr 1
  funext i
  fin_cases i
  · exact symmDeriv_real x₀ hz v
  · exact symmDeriv_real x₀ hz w

/-- The derivative of the inverse of a chart is injective. -/
theorem symmDeriv_ne_zero (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) {v : F}
    (hv : v ≠ 0) : symmDeriv x₀ z v ≠ 0 := by
  intro h
  have h1 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, F)) (x := x₀) hz
  obtain ⟨A, hA⟩ := h1
  have h2 : symmDeriv x₀ z v = A v := by
    unfold symmDeriv; rw [← hA]; rfl
  rw [h2] at h
  exact hv (A.map_eq_zero_iff.1 h)

/-- A form of type `(1,1)` on the complex line of a vector. -/
theorem sq_eval {α : SmoothTwoForm 𝓘(ℝ, F) N}
    (hα : ∀ x (v w : F), α.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = α.eval₂ x v w)
    (x : N) (c : ℂ) (v : F) : α.eval₂ x (c • v : F) (Complex.I • (c • v) : F) =
      (c.re ^ 2 + c.im ^ 2) * α.eval₂ x v (Complex.I • v : F) := by
  have hc : (c • v : F) = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hd : (Complex.I • (c • v) : F) = c.re • (Complex.I • v) + (-c.im) • v := by
    rw [hc, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, smul_smul Complex.I,
      Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul]
  have h0 : ∀ u : F, α.eval₂ x u u = 0 := fun u => by
    have h := SmoothBundleForm.eval₂_swap α x u u
    linarith
  have hs : α.eval₂ x (Complex.I • v : F) v = -α.eval₂ x v (Complex.I • v : F) :=
    SmoothBundleForm.eval₂_swap α x _ _
  rw [hd, hc]
  have e1 := SmoothBundleForm.eval₂_add_left α x (c.re • v : F) (c.im • (Complex.I • v) : F)
    (c.re • (Complex.I • v) + (-c.im) • v : F)
  have e2 := SmoothBundleForm.eval₂_add_right α x (c.re • v : F) (c.re • (Complex.I • v) : F)
    ((-c.im) • v : F)
  have e3 := SmoothBundleForm.eval₂_add_right α x (c.im • (Complex.I • v) : F)
    (c.re • (Complex.I • v) : F) ((-c.im) • v : F)
  have l (a b : ℝ) (p q : F) : α.eval₂ x (a • p : F) (b • q : F) = a * (b * α.eval₂ x p q) :=
    (SmoothBundleForm.eval₂_smul_left α x a p (b • q : F)).trans
      (congrArg (a * ·) (SmoothBundleForm.eval₂_smul_right α x b p q))
  refine e1.trans ?_
  rw [show α.eval₂ x (c.re • v : F) (c.re • (Complex.I • v) + (-c.im) • v : F) = _ from e2,
    show α.eval₂ x (c.im • (Complex.I • v) : F) (c.re • (Complex.I • v) + (-c.im) • v : F) = _ from e3]
  rw [l, l, l, l, h0, h0, hs]
  ring

section One

variable [FiniteDimensional ℂ F]

theorem exists_smul_eq (h1F : finrank ℂ F = 1) {e : F} (he : e ≠ 0) (v : F) : ∃ c : ℂ, v = c • e := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' e he).1 h1F v
  exact ⟨c, hc.symm⟩

theorem inv_ddc (f : SmoothFun F N) (x : N) (v w : F) :
    (realIDelDelBar F f).eval₂ x (Complex.I • v : F) (Complex.I • w : F) =
      (realIDelDelBar F f).eval₂ x v w := by
  have h := SmoothTwoForm.invariant_iff.mp (invariant_realIDelDelBar f) x v w
  simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h

theorem inv_ricci [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N) (v w : F) :
    hβ.ricciForm.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = hβ.ricciForm.eval₂ x v w := by
  have h := SmoothTwoForm.invariant_iff.mp hβ.invariant_ricciForm x v w
  simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h

/-- In dimension one the trace is a quotient. -/
theorem laplacian_one [T2Space N] (h1F : finrank ℂ F = 1) {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) (f : SmoothFun F N) (x : N) (v : F) :
    laplacian β f x * β.eval₂ x v (Complex.I • v : F) =
      -(2 * (realIDelDelBar F f).eval₂ x v (Complex.I • v : F)) := by
  obtain ⟨b, h1, h2⟩ := exists_unitary hβ x
  have hu : Unique (Fin (finrank ℂ F)) := by rw [h1F]; infer_instance
  obtain ⟨c, hc⟩ := exists_smul_eq h1F (b.ne_zero default) v
  rw [laplacian_frame hβ f x b h1 h2, Fintype.sum_unique, hc, sq_eval (kahler_I_I hβ) x c,
    sq_eval (inv_ddc f) x c, h2]
  simp only [if_true]
  ring

theorem scal_one [T2Space N] (h1F : finrank ℂ F = 1) {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) (x : N) (v : F) :
    scal β x * β.eval₂ x v (Complex.I • v : F) = 2 * hβ.ricciForm.eval₂ x v (Complex.I • v : F) := by
  obtain ⟨b, h1, h2⟩ := exists_unitary hβ x
  have hu : Unique (Fin (finrank ℂ F)) := by rw [h1F]; infer_instance
  obtain ⟨c, hc⟩ := exists_smul_eq h1F (b.ne_zero default) v
  rw [scal_frame hβ x b h1 h2, Fintype.sum_unique, hc, sq_eval (kahler_I_I hβ) x c,
    sq_eval (inv_ricci hβ) x c, h2]
  simp only [if_true]
  ring

/-- The density of a form in the preferred chart at `x₀`. -/
def dens (β : SmoothTwoForm 𝓘(ℝ, F) N) (e : F) (x₀ : N) (z : F) : ℝ :=
  RoughForm.inChartAt β.val x₀ z ![e, Complex.I • e]

theorem dens_eval (β : SmoothTwoForm 𝓘(ℝ, F) N) (e : F) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) : dens β e x₀ z =
      β.eval₂ ((extChartAt 𝓘(ℝ, F) x₀).symm z) (symmDeriv x₀ z e : F)
        (Complex.I • symmDeriv x₀ z e : F) := by
  rw [dens, inChartAt_eval β x₀ hz, map_smul]

theorem dens_pos {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) {e : F} (he : e ≠ 0) (x₀ : N)
    {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) : 0 < dens β e x₀ z := by
  rw [dens_eval β e x₀ hz]
  exact kahler_pos_push hβ _ (symmDeriv_ne_zero x₀ hz he)

theorem dens_smooth (β : SmoothTwoForm 𝓘(ℝ, F) N) (e : F) (x₀ : N) :
    ContDiffOn ℝ ∞ (dens β e x₀) (extChartAt 𝓘(ℝ, F) x₀).target := contDiffOn_inChart_pair β x₀ _ _

/-- The flat Laplacian in the directions `e` and `ie`. -/
def lap (e : F) (f : F → ℝ) (z : F) : ℝ := pd e (pd e f) z + pd (Complex.I • e) (pd (Complex.I • e) f) z

theorem dens_ddc (f : SmoothFun F N) (e : F) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    dens (realIDelDelBar F f) e x₀ z = 2⁻¹ * lap e (inChart f x₀) z := by
  rw [dens, realIDelDelBar_inChartAt f x₀ hz, lap,
    pd_pd (isOpen_extChartAt_target x₀) (contDiffOn_inChart f x₀) hz,
    pd_pd (isOpen_extChartAt_target x₀) (contDiffOn_inChart f x₀) hz, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_neg]
  ring

/-- The Laplacian in a chart. -/
theorem laplacian_chart [T2Space N] (h1F : finrank ℂ F = 1) {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) (f : SmoothFun F N) (e : F) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    laplacian β f ((extChartAt 𝓘(ℝ, F) x₀).symm z) * dens β e x₀ z = -lap e (inChart f x₀) z := by
  have h := laplacian_one h1F hβ f ((extChartAt 𝓘(ℝ, F) x₀).symm z) (symmDeriv x₀ z e)
  rw [← dens_eval β e x₀ hz, ← dens_eval (realIDelDelBar F f) e x₀ hz, dens_ddc f e x₀ hz] at h
  rw [h]; ring

/-- The scalar curvature in a chart. -/
theorem scal_chart [T2Space N] (h1F : finrank ℂ F = 1) {β : SmoothTwoForm 𝓘(ℝ, F) N}
    (hβ : β.IsKahlerForm F) {e : F} (he : e ≠ 0) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    scal β ((extChartAt 𝓘(ℝ, F) x₀).symm z) * dens β e x₀ z =
      -lap e (fun w => Real.log (dens β e x₀ w)) z := by
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x₀
  have h := scal_one h1F hβ ((extChartAt 𝓘(ℝ, F) x₀).symm z) (symmDeriv x₀ z e)
  rw [← dens_eval β e x₀ hz, ← dens_eval hβ.ricciForm e x₀ hz] at h
  let b : Basis (Fin 1) ℂ F := FiniteDimensional.basisSingleton (Fin 1) h1F e he
  have hb : b 0 = e := FiniteDimensional.basisSingleton_apply (Fin 1) h1F e he 0
  have hdet : (fun w => Real.log (hdet b β x₀ w)) = fun w => Real.log (dens β e x₀ w) := by
    funext w
    rw [hdet, Matrix.det_fin_one, Matrix.of_apply, hb, dens]
    simp
  have h2 := ricci_inChart b hβ x₀ hz 0 0
  rw [hb, hdet] at h2
  have hs : ContDiffOn ℝ ∞ (fun w => Real.log (dens β e x₀ w)) (extChartAt 𝓘(ℝ, F) x₀).target :=
    (dens_smooth β e x₀).log fun w hw => (dens_pos hβ he x₀ hw).ne'
  rw [h, show dens hβ.ricciForm e x₀ z = _ from h2, lap, pd_pd hO hs hz, pd_pd hO hs hz]
  ring

end One

end WeightedYTD.Push
