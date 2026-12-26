/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
Some proofs are adapted from Formal Papers, https://github.com/google-deepmind/formal-papers (Apache License 2.0, The Formal Papers Authors).
-/
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
public import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation

/-!
# The difference of two Ricci forms

Shortened copy of the modules `KahlerCoords`, `KahlerCharts` and `KahlerRicciFormula` of
`PaperLib.Geometry.ComplexGeometricAnalysis` (https://github.com/google-deepmind/formal-papers). The last theorem is new.
-/

section KahlerCoords
noncomputable section



open Bundle FiberBundle Filter Matrix MeasureTheory Module Set Topology VectorField
open scoped ContDiff ComplexConjugate ComplexOrder Manifold Matrix RealInnerProductSpace
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Wirtinger calculus in a complex basis -/

section WirtingerCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Wirtinger holomorphic partial derivative `∂_α f = (1/2)(D_{b α} f - i D_{i b α} f)` in a
complex basis `b`. -/
private def wirtingerDel {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) - Complex.I * fderiv ℝ f z (Complex.I • b α))

/-- Wirtinger antiholomorphic partial derivative `∂_{ᾱ} f = (1/2)(D_{b α} f + i D_{i b α} f)` in a
complex basis `b`. -/
private def wirtingerDelBar {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) + Complex.I * fderiv ℝ f z (Complex.I • b α))

private theorem wirtingerDel_def {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) :
    wirtingerDel b α f z =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) - Complex.I * fderiv ℝ f z (Complex.I • b α)) := rfl

private theorem wirtingerDelBar_def {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) :
    wirtingerDelBar b α f z =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) + Complex.I * fderiv ℝ f z (Complex.I • b α)) := rfl

@[simp]
private theorem wirtingerDel_const {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) (z : E) :
    wirtingerDel b α (fun _ ↦ c) z = 0 := by
  simp [wirtingerDel]

@[simp]
private theorem wirtingerDelBar_const {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) (z : E) :
    wirtingerDelBar b α (fun _ ↦ c) z = 0 := by
  simp [wirtingerDelBar]

private theorem wirtingerDel_add {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel b α (fun y ↦ f y + g y) z = wirtingerDel b α f z + wirtingerDel b α g z := by
  simp only [wirtingerDel, fderiv_fun_add hf hg, add_apply]; ring

private theorem wirtingerDelBar_add {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar b α (fun y ↦ f y + g y) z =
      wirtingerDelBar b α f z + wirtingerDelBar b α g z := by
  simp only [wirtingerDelBar, fderiv_fun_add hf hg, add_apply]; ring

private theorem wirtingerDel_const_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDel b α (fun y ↦ c * f y) z = c * wirtingerDel b α f z := by
  have h : fderiv ℝ (fun y ↦ c * f y) z = c • fderiv ℝ f z :=
    (hf.hasFDerivAt.const_mul c).fderiv
  simp only [wirtingerDel, h, smul_apply, smul_eq_mul]; ring

private theorem wirtingerDelBar_const_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDelBar b α (fun y ↦ c * f y) z = c * wirtingerDelBar b α f z := by
  have h : fderiv ℝ (fun y ↦ c * f y) z = c • fderiv ℝ f z :=
    (hf.hasFDerivAt.const_mul c).fderiv
  simp only [wirtingerDelBar, h, smul_apply, smul_eq_mul]; ring

private theorem wirtingerDel_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel b α (fun y ↦ f y * g y) z =
      wirtingerDel b α f z * g z + f z * wirtingerDel b α g z := by
  simp only [wirtingerDel, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

private theorem wirtingerDelBar_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar b α (fun y ↦ f y * g y) z =
      wirtingerDelBar b α f z * g z + f z * wirtingerDelBar b α g z := by
  simp only [wirtingerDelBar, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

private theorem wirtingerDel_sum {ι κ : Type*} (b : Basis ι ℂ E) (α : ι) (s : Finset κ)
    {f : κ → E → ℂ} {z : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtingerDel b α (fun y ↦ ∑ i ∈ s, f i y) z = ∑ i ∈ s, wirtingerDel b α (f i) z := by
  rw [wirtingerDel, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, wirtingerDel]

private theorem wirtingerDelBar_sum {ι κ : Type*} (b : Basis ι ℂ E) (α : ι) (s : Finset κ)
    {f : κ → E → ℂ} {z : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtingerDelBar b α (fun y ↦ ∑ i ∈ s, f i y) z = ∑ i ∈ s, wirtingerDelBar b α (f i) z := by
  rw [wirtingerDelBar, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, wirtingerDelBar]

private theorem star_wirtingerDel {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    star (wirtingerDel b α f z) = wirtingerDelBar b α (fun y ↦ star (f y)) z := by
  have hconj : fderiv ℝ (fun y ↦ star (f y)) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
    (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [wirtingerDel, wirtingerDelBar, hconj]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def, map_mul, map_sub, map_inv₀, map_ofNat, Complex.conj_I, neg_mul,
    sub_neg_eq_add]

private theorem star_wirtingerDelBar {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    star (wirtingerDelBar b α f z) = wirtingerDel b α (fun y ↦ star (f y)) z := by
  have h := star_wirtingerDel b α (f := fun y ↦ star (f y))
    (Complex.conjCLE.differentiableAt.comp z hf)
  simp only [star_star] at h
  exact (congrArg star h).symm.trans (star_star _)

private theorem star_wirtingerDel_ofReal {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    star (wirtingerDel b α (fun y ↦ (f y : ℂ)) z) =
      wirtingerDelBar b α (fun y ↦ (f y : ℂ)) z := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  simpa [Complex.star_def] using star_wirtingerDel b α hdiff

private theorem wirtingerDel_add_wirtingerDelBar {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ)
    (z : E) :
    wirtingerDel b α f z + wirtingerDelBar b α f z = fderiv ℝ f z (b α) := by
  simp only [wirtingerDel, wirtingerDelBar]; ring

private theorem wirtingerDelBar_sub_wirtingerDel {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ)
    (z : E) :
    wirtingerDelBar b α f z - wirtingerDel b α f z =
      Complex.I * fderiv ℝ f z (Complex.I • b α) := by
  simp only [wirtingerDel, wirtingerDelBar]; ring

/-- Explicit second-order expansion of `2 ∂_α ∂_{β̄} f` for a `C²` real-valued function `f`. -/
private theorem two_mul_wirtingerDel_wirtingerDelBar_ofReal {ι : Type*} (b : Basis ι ℂ E) (α β : ι)
    {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    2 * wirtingerDel b α (wirtingerDelBar b β (fun y ↦ (f y : ℂ))) z =
      ((2⁻¹ * (fderiv ℝ (fderiv ℝ f) z (b α) (b β) +
          fderiv ℝ (fderiv ℝ f) z (Complex.I • b α) (Complex.I • b β)) : ℝ) : ℂ) +
        Complex.I * ((2⁻¹ * (fderiv ℝ (fderiv ℝ f) z (b α) (Complex.I • b β) -
          fderiv ℝ (fderiv ℝ f) z (Complex.I • b α) (b β)) : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hbar_ev : wirtingerDelBar b β (fun y ↦ (f y : ℂ)) =ᶠ[𝓝 z]
      fun y ↦ (2 : ℂ)⁻¹ * (((fderiv ℝ f y (b β) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ f y (Complex.I • b β) : ℝ) : ℂ)) := by
    filter_upwards [hev] with y hy
    have hcomp : fderiv ℝ (fun w ↦ (f w : ℂ)) y = Complex.ofRealCLM.comp (fderiv ℝ f y) :=
      (Complex.ofRealCLM.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
    simp [wirtingerDelBar, hcomp]
  have h1 (v : E) : HasFDerivAt (fun y ↦ ((fderiv ℝ f y v : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)))
      z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd.hasFDerivAt)
  have hF : HasFDerivAt (fun y ↦ (2 : ℂ)⁻¹ * (((fderiv ℝ f y (b β) : ℝ) : ℂ) +
      Complex.I * ((fderiv ℝ f y (Complex.I • b β) : ℝ) : ℂ)))
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (b β)).comp (fderiv ℝ (fderiv ℝ f) z)) +
        Complex.I • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • b β)).comp
            (fderiv ℝ (fderiv ℝ f) z))))) z :=
    ((h1 (b β)).fun_add ((h1 (Complex.I • b β)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  have hfd : fderiv ℝ (wirtingerDelBar b β (fun y ↦ (f y : ℂ))) z =
      (2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (b β)).comp (fderiv ℝ (fderiv ℝ f) z)) +
        Complex.I • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • b β)).comp
            (fderiv ℝ (fderiv ℝ f) z)))) :=
    (hF.congr_of_eventuallyEq hbar_ev).fderiv
  rw [wirtingerDel, hfd]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Symmetry of mixed Wirtinger derivatives `∂_α ∂_{β̄} f = ∂_{β̄} ∂_α f` for a `C²` map `f`. -/
private theorem wirtingerDel_wirtingerDelBar_comm {ι : Type*} (b : Basis ι ℂ E) (α β : ι)
    {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    wirtingerDel b α (wirtingerDelBar b β f) z = wirtingerDelBar b β (wirtingerDel b α f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have h1 (v : E) : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
  have hbar : fderiv ℝ (wirtingerDelBar b β f) z =
      (2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ (b β)).comp (fderiv ℝ (fderiv ℝ f) z) +
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b β)).comp
          (fderiv ℝ (fderiv ℝ f) z))) :=
    (((h1 (b β)).fun_add ((h1 (Complex.I • b β)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  have hdel : fderiv ℝ (wirtingerDel b α f) z =
      (2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ (b α)).comp (fderiv ℝ (fderiv ℝ f) z) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b α)).comp
          (fderiv ℝ (fderiv ℝ f) z))) :=
    (((h1 (b α)).fun_sub ((h1 (Complex.I • b α)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  rw [wirtingerDel, wirtingerDelBar, hbar, hdel]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hsym (b β) (b α), hsym (Complex.I • b β) (b α), hsym (b β) (Complex.I • b α),
    hsym (Complex.I • b β) (Complex.I • b α)]
  ring

/-- Symmetry `∂_α ∂_β f = ∂_β ∂_α f` for a `C²` map `f`. -/
private theorem wirtingerDel_wirtingerDel_comm {ι : Type*} (b : Basis ι ℂ E) (α β : ι)
    {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    wirtingerDel b α (wirtingerDel b β f) z = wirtingerDel b β (wirtingerDel b α f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have h1 (v : E) : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
  have hdel (γ : ι) : fderiv ℝ (wirtingerDel b γ f) z =
      (2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ (b γ)).comp (fderiv ℝ (fderiv ℝ f) z) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b γ)).comp
          (fderiv ℝ (fderiv ℝ f) z))) :=
    (((h1 (b γ)).fun_sub ((h1 (Complex.I • b γ)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  rw [wirtingerDel, wirtingerDel, hdel β, hdel α]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hsym (b β) (b α), hsym (Complex.I • b β) (b α), hsym (b β) (Complex.I • b α),
    hsym (Complex.I • b β) (Complex.I • b α)]
  ring

private lemma differentiableAt_finset_prod {κ : Type*} (s : Finset κ)
    {g : κ → E → ℂ} {z : E} (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, g i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hstep : (fun y ↦ ∏ i ∈ insert a s, g i y) = fun y ↦ g a y * ∏ i ∈ s, g i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hstep]
    exact (hg a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Wirtinger derivative of the matrix determinant (Jacobi's formula):
`∂_γ (det H) = ∑_α ∑_β (adj H)_{β α} ∂_γ H_{α β}`. -/
private theorem wirtingerDel_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (γ : ι) {H : E → Matrix ι ι ℂ} {z : E}
    (hH : ∀ i j, DifferentiableAt ℝ (fun y ↦ H y i j) z) :
    wirtingerDel b γ (fun y ↦ (H y).det) z =
      ∑ α, ∑ β, (H z).adjugate β α * wirtingerDel b γ (fun y ↦ H y α β) z := by
  have hdet_eq : (fun y ↦ (H y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, H y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hprod (σ : Equiv.Perm ι) :
      wirtingerDel b γ (fun y ↦ ∏ i : ι, H y (σ i) i) z =
        ∑ k : ι, wirtingerDel b γ (fun y ↦ H y (σ k) k) z *
          ∏ j ∈ Finset.univ.erase k, H z (σ j) j := by
    have hgen : ∀ s : Finset ι,
        wirtingerDel b γ (fun y ↦ ∏ i ∈ s, H y (σ i) i) z =
          ∑ k ∈ s, wirtingerDel b γ (fun y ↦ H y (σ k) k) z *
            ∏ j ∈ s.erase k, H z (σ j) j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfa : DifferentiableAt ℝ (fun y ↦ H y (σ a) a) z := hH (σ a) a
        have hfs : DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, H y (σ i) i) z :=
          differentiableAt_finset_prod s fun i _ ↦ hH (σ i) i
        have hstep : (fun y ↦ ∏ i ∈ insert a s, H y (σ i) i) =
            fun y ↦ H y (σ a) a * ∏ i ∈ s, H y (σ i) i :=
          funext fun y ↦ Finset.prod_insert ha
        rw [hstep, wirtingerDel_mul b γ hfa hfs, ih, Finset.sum_insert ha, Finset.erase_insert ha,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
        ring
    exact hgen Finset.univ
  rw [hdet_eq, wirtingerDel_sum b γ _ (fun σ _ ↦
    (differentiableAt_finset_prod Finset.univ fun i _ ↦ hH (σ i) i).const_mul _)]
  have h1 : ∑ σ : Equiv.Perm ι, wirtingerDel b γ (fun y ↦ (Equiv.Perm.sign σ : ℂ) *
      ∏ i, H y (σ i) i) z =
      ∑ σ : Equiv.Perm ι, ∑ k : ι, (Equiv.Perm.sign σ : ℂ) *
        (wirtingerDel b γ (fun y ↦ H y (σ k) k) z *
          ∏ j ∈ Finset.univ.erase k, H z (σ j) j) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [wirtingerDel_const_mul b γ _
        (differentiableAt_finset_prod Finset.univ fun i _ ↦ hH (σ i) i),
      hprod σ, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  have hadj (β α : ι) : (H z).adjugate β α =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ β = α),
        (Equiv.Perm.sign σ : ℂ) * ∏ j ∈ Finset.univ.erase β, H z (σ j) j := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    have hupd (σ : Equiv.Perm ι) :
        Equiv.Perm.sign σ • ∏ j : ι, (H z).updateRow α (Pi.single β (1 : ℂ)) (σ j) j =
          if σ β = α then (Equiv.Perm.sign σ : ℂ) * ∏ j ∈ Finset.univ.erase β, H z (σ j) j
          else 0 := by
      rw [Units.smul_def, zsmul_eq_mul,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β)]
      by_cases hσ : σ β = α
      · simp only [hσ, ↓reduceIte, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : σ j ≠ α :=
          fun heq ↦ (Finset.ne_of_mem_erase hj) (σ.injective (heq.trans hσ.symm))
        rw [Matrix.updateRow_ne hne]
      · simp only [hσ, ↓reduceIte]
        have hmem : σ.symm α ∈ Finset.univ.erase β :=
          Finset.mem_erase.mpr
            ⟨fun h ↦ hσ (by simpa [h] using σ.apply_symm_apply α), Finset.mem_univ _⟩
        have hzero : ∏ j ∈ Finset.univ.erase β,
            (H z).updateRow α (Pi.single β (1 : ℂ)) (σ j) j = 0 := by
          refine Finset.prod_eq_zero hmem ?_
          rw [σ.apply_symm_apply, Matrix.updateRow_self,
            Pi.single_eq_of_ne (Finset.ne_of_mem_erase hmem)]
        rw [hzero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun σ _ ↦ hupd σ, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun α β ↦ (H z).adjugate β α * wirtingerDel b γ (fun y ↦ H y α β) z)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hpart : ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
      (wirtingerDel b γ (fun y ↦ H y (σ β) β) z * ∏ j ∈ Finset.univ.erase β, H z (σ j) j) =
      ∑ α : ι, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ β = α),
        (Equiv.Perm.sign σ : ℂ) *
          (wirtingerDel b γ (fun y ↦ H y (σ β) β) z *
            ∏ j ∈ Finset.univ.erase β, H z (σ j) j) :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Equiv.Perm ι ↦ σ β) (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hadj β α, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Finset.mem_filter] at hσ
  rw [hσ.2]
  ring

/-- Logarithmic Wirtinger derivative of the determinant of an invertible matrix field with real
positive determinant: `∂_γ log((det H).re) = ∑_α ∑_β (H⁻¹)_{β α} ∂_γ H_{α β}`. -/
private theorem wirtingerDel_log_det_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (γ : ι) {H : E → Matrix ι ι ℂ} {z : E}
    (hH : ∀ i j, DifferentiableAt ℝ (fun y ↦ H y i j) z)
    (hre : ∀ᶠ y in 𝓝 z, (H y).det.im = 0) (hpos : 0 < (H z).det.re) :
    wirtingerDel b γ (fun y ↦ (Real.log (H y).det.re : ℂ)) z =
      ∑ α, ∑ β, (H z)⁻¹ β α * wirtingerDel b γ (fun y ↦ H y α β) z := by
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (H y).det) z := by
    have : (fun y ↦ (H y).det) =
        fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, H y (σ i) i := by
      funext y
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_finset_prod Finset.univ fun i _ ↦ hH (σ i) i).const_mul _
  have hre_diff : DifferentiableAt ℝ (fun y ↦ (H y).det.re) z :=
    Complex.reCLM.differentiableAt.comp z hdet_diff
  have hlog_fd : HasFDerivAt (fun y ↦ (Real.log (H y).det.re : ℂ))
      ((Complex.ofRealCLM.comp ((H z).det.re⁻¹ • fderiv ℝ (fun y ↦ (H y).det.re) z))) z := by
    have h1 : HasFDerivAt (fun y ↦ Real.log (H y).det.re)
        ((H z).det.re⁻¹ • fderiv ℝ (fun y ↦ (H y).det.re) z) z := by
      change HasFDerivAt (Real.log ∘ fun y ↦ (H y).det.re) _ z
      exact (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt z hre_diff.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp z h1
  have hre_eq : (fun y ↦ ((H y).det.re : ℂ)) =ᶠ[𝓝 z] fun y ↦ (H y).det := by
    filter_upwards [hre] with y hy
    exact Complex.ext rfl (by simp [hy])
  have hfd_re : Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (H y).det.re) z) =
      fderiv ℝ (fun y ↦ (H y).det) z := by
    have h1 : HasFDerivAt (fun y ↦ ((H y).det.re : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (H y).det.re) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hre_diff.hasFDerivAt
    exact (h1.congr_of_eventuallyEq hre_eq.symm).fderiv.symm
  have hdet_eq_re : ((H z).det.re : ℂ) = (H z).det := hre_eq.self_of_nhds
  have hlog_w : wirtingerDel b γ (fun y ↦ (Real.log (H y).det.re : ℂ)) z =
      (H z).det⁻¹ * wirtingerDel b γ (fun y ↦ (H y).det) z := by
    have hcomp (v : E) :
        (Complex.ofRealCLM.comp ((H z).det.re⁻¹ • fderiv ℝ (fun y ↦ (H y).det.re) z)) v =
          ((H z).det.re : ℂ)⁻¹ * fderiv ℝ (fun y ↦ (H y).det) z v := by
      have hv := congrArg (fun L : E →L[ℝ] ℂ ↦ L v) hfd_re
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        Complex.ofRealCLM_apply, smul_eq_mul] at hv ⊢
      rw [← hv]; push_cast; ring
    rw [wirtingerDel, wirtingerDel, hlog_fd.fderiv, hcomp (b γ), hcomp (Complex.I • b γ),
      hdet_eq_re]
    ring
  rw [hlog_w, wirtingerDel_det b γ hH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hinv : (H z)⁻¹ β α = (H z).det⁻¹ * (H z).adjugate β α := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv]; ring

end WirtingerCalculus

/-! ### Part 2: Hermitian matrices and wedge-power ratios -/

section HermitianForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Hermitian matrix `H_{α β} = η(e_α, i e_β) - i η(e_α, e_β)` of a real two-form `η` on `E` in a
complex basis `b`. -/
private def hermMatrixOfForm {ι : Type*} (b : Basis ι ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun α β ↦ (η ![b α, Complex.I • b β] : ℂ) - Complex.I * (η ![b α, b β] : ℂ)

private theorem hermMatrixOfForm_apply {ι : Type*} (b : Basis ι ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) (α β : ι) :
    hermMatrixOfForm b η α β =
      (η ![b α, Complex.I • b β] : ℂ) - Complex.I * (η ![b α, b β] : ℂ) := rfl

@[simp]
private theorem hermMatrixOfForm_add {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (η₁ + η₂) = hermMatrixOfForm b η₁ + hermMatrixOfForm b η₂ := by
  ext α β; simp [hermMatrixOfForm]; ring

@[simp]
private theorem hermMatrixOfForm_sub {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (η₁ - η₂) = hermMatrixOfForm b η₁ - hermMatrixOfForm b η₂ := by
  ext α β; simp [hermMatrixOfForm]; ring

@[simp]
private theorem hermMatrixOfForm_neg {ι : Type*} (b : Basis ι ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (-η) = -hermMatrixOfForm b η := by
  ext α β; simp [hermMatrixOfForm]; ring

@[simp]
private theorem hermMatrixOfForm_smul {ι : Type*} (b : Basis ι ℂ E) (c : ℝ) (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (c • η) = (c : ℂ) • hermMatrixOfForm b η := by
  ext α β; simp [hermMatrixOfForm]; ring

private lemma pair_add_left (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x₁ x₂ y : E) :
    η ![x₁ + x₂, y] = η ![x₁, y] + η ![x₂, y] := by
  have h := η.map_update_add ![x₁, y] 0 x₁ x₂
  have h0 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h; exact h

private lemma pair_add_right (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x y₁ y₂ : E) :
    η ![x, y₁ + y₂] = η ![x, y₁] + η ![x, y₂] := by
  have h := η.map_update_add ![x, y₁] 1 y₁ y₂
  have h0 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h; exact h

private lemma pair_smul_left (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (x y : E) :
    η ![r • x, y] = r * η ![x, y] := by
  have h := η.map_update_smul ![x, y] 0 r x
  have h0 : Function.update ![x, y] 0 (r • x) = ![r • x, y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 0 x = ![x, y] := by ext i; fin_cases i <;> rfl
  rw [h0, h1] at h; exact h

private lemma pair_smul_right (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (x y : E) :
    η ![x, r • y] = r * η ![x, y] := by
  have h := η.map_update_smul ![x, y] 1 r y
  have h0 : Function.update ![x, y] 1 (r • y) = ![x, r • y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 1 y = ![x, y] := by ext i; fin_cases i <;> rfl
  rw [h0, h1] at h; exact h

private lemma pair_neg_right (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    η ![x, -y] = -η ![x, y] := by
  simpa using pair_smul_right η (-1) x y

private lemma pair_swap (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    η ![y, x] = -η ![x, y] := by
  have h := η.map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
  have h0 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext i; fin_cases i <;> rfl
  rw [h0] at h; exact h

private lemma hermForm_smul_left {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) (c : ℂ) (x y : E) :
    (η ![c • x, Complex.I • y] : ℂ) - Complex.I * (η ![c • x, y] : ℂ) =
      c * ((η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)) := by
  have hJleft : η ![Complex.I • x, y] = -η ![x, Complex.I • y] := by
    have h := hinv x (Complex.I • y)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, pair_neg_right] at h
    linarith
  rw [← Complex.re_smul_add_im_smul c x, pair_add_left, pair_add_left, pair_smul_left,
    pair_smul_left, pair_smul_left, pair_smul_left, hinv, hJleft]
  apply Complex.ext
  · simp
  · simp; ring

private lemma hermForm_smul_right {η : E [⋀^Fin 2]→L[ℝ] ℝ} (c : ℂ) (x y : E) :
    (η ![x, Complex.I • (c • y)] : ℂ) - Complex.I * (η ![x, c • y] : ℂ) =
      star c * ((η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)) := by
  have hIc : Complex.I • (c • y) = c.re • (Complex.I • y) + (-c.im) • y := by
    conv_lhs => rw [← Complex.re_smul_add_im_smul c y]
    rw [smul_add, ← smul_comm (M := ℝ) (N := ℂ) c.re Complex.I y,
      ← smul_comm (M := ℝ) (N := ℂ) c.im Complex.I (Complex.I • y),
      smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul]
  rw [hIc, pair_add_right, pair_smul_right, pair_smul_right,
    ← Complex.re_smul_add_im_smul c y, pair_add_right, pair_smul_right, pair_smul_right]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- For an `I`-invariant real two-form `η`, the associated sesquilinear pairing
`u, v ↦ η(u, i v) - i η(u, v)` is `ℂ`-linear in `u` and `ℂ`-antilinear in `v`. -/
private theorem hermForm_eval_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (u v : E) :
    (η ![u, Complex.I • v] : ℂ) - Complex.I * (η ![u, v] : ℂ) =
      ∑ α, ∑ β, b.repr u α * star (b.repr v β) * hermMatrixOfForm b η α β := by
  let L (y : E) : E →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)
      map_add' := fun x₁ x₂ ↦ by simp only [pair_add_left]; push_cast; ring
      map_smul' := fun c x ↦ hermForm_smul_left hinv c x y }
  let R (x : E) : E →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun y ↦ (η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)
      map_add' := fun y₁ y₂ ↦ by simp only [smul_add, pair_add_right]; push_cast; ring
      map_smul' := fun c y ↦ hermForm_smul_right c x y }
  calc L v u = L v (∑ α, b.repr u α • b α) := by rw [b.sum_repr u]
    _ = ∑ α, b.repr u α * R (b α) v := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul, smul_eq_mul]; rfl
    _ = ∑ α, b.repr u α * R (b α) (∑ β, b.repr v β • b β) := by rw [b.sum_repr v]
    _ = ∑ α, ∑ β, b.repr u α * star (b.repr v β) * hermMatrixOfForm b η α β := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_smulₛₗ, smul_eq_mul, ← mul_assoc]
        rfl

/-- The Hermitian matrix of an `I`-invariant real two-form is Hermitian. -/
private theorem hermMatrixOfForm_isHermitian {ι : Type*} (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) :
    (hermMatrixOfForm b η).IsHermitian := by
  ext α β
  have hsymm : η ![b β, Complex.I • b α] = η ![b α, Complex.I • b β] := by
    have h1 := hinv (b β) (Complex.I • b α)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, pair_neg_right] at h1
    have h4 := hinv (Complex.I • b β) (b α)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h4
    have hneg_l : η ![-b β, Complex.I • b α] = -η ![b β, Complex.I • b α] := by
      simpa using pair_smul_left η (-1) (b β) (Complex.I • b α)
    rw [hneg_l] at h4
    linarith [pair_swap η (b α) (Complex.I • b β), pair_swap η (b β) (Complex.I • b α)]
  simp only [Matrix.conjTranspose_apply, hermMatrixOfForm_apply, Complex.star_def, map_sub,
    map_mul, Complex.conj_ofReal, Complex.conj_I, hsymm, pair_swap η (b α) (b β)]
  push_cast; ring

/-- The Hermitian matrix of an `I`-invariant two-form taming `I` is positive definite. -/
private theorem hermMatrixOfForm_posDef {ι : Type*} [Finite ι] (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (htame : ∀ v : E, v ≠ 0 → 0 < η ![v, Complex.I • v]) :
    (hermMatrixOfForm b η).PosDef := by
  cases nonempty_fintype ι
  classical
  refine (Matrix.posDef_iff_dotProduct_mulVec).2
    ⟨hermMatrixOfForm_isHermitian b hinv, fun x hx ↦ ?_⟩
  let u : E := b.repr.symm (Finsupp.equivFunOnFinite.symm (star x))
  have hrepr (α : ι) : b.repr u α = star (x α) := by
    simp [u]
  have hu : u ≠ 0 := by
    intro h0
    apply hx
    ext α
    have hrep : b.repr u α = 0 := by rw [h0, map_zero, zero_apply]
    rw [hrepr] at hrep
    exact star_eq_zero.mp hrep
  have hev := hermForm_eval_eq_sum b hinv u u
  have hdiag : η ![u, u] = 0 :=
    η.map_eq_zero_of_eq ![u, u] (by simp) (by decide : (0 : Fin 2) ≠ 1)
  simp only [hdiag, Complex.ofReal_zero, mul_zero, sub_zero, hrepr, star_star] at hev
  have hdot : star x ⬝ᵥ (hermMatrixOfForm b η).mulVec x = (η ![u, Complex.I • u] : ℂ) := by
    rw [hev]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  rw [hdot]
  exact_mod_cast htame u hu

/-- `hermMatrixOfForm` determines any `I`-invariant real two-form uniquely. -/
private theorem eq_of_hermMatrixOfForm_eq {ι : Type*} [Finite ι] (b : Basis ι ℂ E)
    {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1 : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h2 : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v])
    (heq : hermMatrixOfForm b η₁ = hermMatrixOfForm b η₂) : η₁ = η₂ := by
  cases nonempty_fintype ι
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  have h := (hermForm_eval_eq_sum b h1 (v 0) (v 1)).trans
    (heq ▸ (hermForm_eval_eq_sum b h2 (v 0) (v 1)).symm)
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_inj] at him
  exact him

/-- Basis-change formula for `hermMatrixOfForm`: if `A : E →L[ℂ] E` has matrix `P` in basis `b`
(`A (b α) = ∑_γ P γ α • b γ`), then pulling back `η` by `A` conjugates `H` to `Pᵀ H conj(P)`. -/
private theorem hermMatrixOfForm_compCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (A : E →L[ℂ] E) :
    hermMatrixOfForm b (η.compContinuousLinearMap (A.restrictScalars ℝ)) =
      (LinearMap.toMatrix b b A.toLinearMap)ᵀ * hermMatrixOfForm b η *
        (LinearMap.toMatrix b b A.toLinearMap).map star := by
  ext α β
  rw [hermMatrixOfForm_apply]
  have h1 : (η.compContinuousLinearMap (A.restrictScalars ℝ)) ![b α, Complex.I • b β] =
      η ![A (b α), Complex.I • A (b β)] := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars']
    congr 1; ext i; fin_cases i <;> simp
  have h2 : (η.compContinuousLinearMap (A.restrictScalars ℝ)) ![b α, b β] =
      η ![A (b α), A (b β)] := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars']
    congr 1; ext i; fin_cases i <;> simp
  rw [h1, h2, hermForm_eval_eq_sum b hinv (A (b α)) (A (b β))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  ring

/-- The diagonal positive/Hermitian two-form `∑_k μ_k (dx_k ∧ dy_k)` in a complex basis `b`,
whose Hermitian matrix is `diag(μ)`. -/
private def stdFormOfBasis {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    [FiniteDimensional ℂ E] (μ : ι → ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ k : ι, μ k •
    ContinuousAlternatingMap.wedge
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (Complex.reCLM.comp ((b.coord k).toContinuousLinearMap.restrictScalars ℝ)))
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (Complex.imCLM.comp ((b.coord k).toContinuousLinearMap.restrictScalars ℝ)))

private theorem stdFormOfBasis_apply {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ E] (b : Basis ι ℂ E) (μ : ι → ℝ) (u v : E) :
    stdFormOfBasis b μ ![u, v] =
      ∑ k : ι, μ k * ((b.repr u k).re * (b.repr v k).im - (b.repr u k).im * (b.repr v k).re) := by
  simp only [stdFormOfBasis, sum_apply, smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', Complex.reCLM_apply, Complex.imCLM_apply,
    Basis.coord_apply, Matrix.cons_val_fin_one]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem stdFormOfBasis_invariant {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ E] (b : Basis ι ℂ E) (μ : ι → ℝ) (u v : E) :
    stdFormOfBasis b μ ![Complex.I • u, Complex.I • v] = stdFormOfBasis b μ ![u, v] := by
  simp only [stdFormOfBasis_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem hermMatrixOfForm_stdFormOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℂ E] (b : Basis ι ℂ E) (μ : ι → ℝ) :
    hermMatrixOfForm b (stdFormOfBasis b μ) = Matrix.diagonal (fun k ↦ (μ k : ℂ)) := by
  ext α β
  rw [hermMatrixOfForm_apply, stdFormOfBasis_apply, stdFormOfBasis_apply]
  simp only [Basis.repr_self, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h
    have h1 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (Complex.I * if k = α then 1 else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (Complex.I * if k = α then 1 else 0).re) = μ α := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ α) h
    have h2 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (if k = α then (1 : ℂ) else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (if k = α then (1 : ℂ) else 0).re) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = α <;> simp [hk]
    rw [h1, h2]; simp
  · have h1 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (Complex.I * if k = β then 1 else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (Complex.I * if k = β then 1 else 0).re) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hαk : k = α
      · subst hαk; simp [h]
      · simp [hαk]
    have h2 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (if k = β then (1 : ℂ) else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (if k = β then (1 : ℂ) else 0).re) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hαk : k = α
      · subst hαk; simp [h]
      · simp [hαk]
    rw [h1, h2]; simp [h]

/-- Simultaneous diagonalization of a positive-definite Hermitian matrix `H₁` and a Hermitian matrix
`H₂`: there exist an invertible matrix `P` and real eigenvalues `μ` such that
`Pᵀ H₁ conj(P) = 1` and `Pᵀ H₂ conj(P) = diag(μ)`. -/
private theorem exists_simultaneous_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (h1 : H₁.PosDef) (h2 : H₂.IsHermitian) :
    ∃ (P : Matrix ι ι ℂ) (μ : ι → ℝ), IsUnit P ∧
      Pᵀ * H₁ * P.map star = 1 ∧ Pᵀ * H₂ * P.map star = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
  have h1T : H₁ᵀ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at h1 ⊢
    refine ⟨Matrix.isHermitian_transpose_iff.mpr h1.1, fun x hx ↦ ?_⟩
    have hx' : star x ≠ 0 := fun h ↦ hx (by simpa using congrArg star h)
    have hpos := h1.2 hx'
    have heq : star x ⬝ᵥ H₁ᵀ *ᵥ x = star (star x) ⬝ᵥ H₁ *ᵥ (star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rwa [heq]
  let U₁ : Matrix ι ι ℂ := (h1T.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℝ := h1T.1.eigenvalues
  have hd_pos (i : ι) : 0 < d i := h1T.eigenvalues_pos i
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ)
  let Q : Matrix ι ι ℂ := U₁ * D
  have hU₁_unit : IsUnit U₁ := Unitary.isUnit_coe
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hd_pos i))))
  have hQ_unit : IsUnit Q := hU₁_unit.mul hD_unit
  have hQ_H1 : Qᴴ * H₁ᵀ * Q = 1 := by
    have hspec : U₁ᴴ * H₁ᵀ * U₁ = Matrix.diagonal (RCLike.ofReal ∘ d) := by
      simpa [U₁, d, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc] using h1T.1.conjStarAlgAut_star_eigenvectorUnitary
    have hD_conj : Dᴴ = D := by
      ext i j
      by_cases h : i = j
      · subst h; simp [D]
      · simp [D, h, Ne.symm h]
    calc Qᴴ * H₁ᵀ * Q = Dᴴ * (U₁ᴴ * H₁ᵀ * U₁) * D := by
          simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D * Matrix.diagonal (RCLike.ofReal ∘ d) * D := by rw [hD_conj, hspec]
      _ = 1 := by
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]
            norm_cast
            rw [mul_comm (Real.sqrt (d i))⁻¹, mul_assoc, ← mul_inv,
              Real.mul_self_sqrt (hd_pos i).le, mul_inv_cancel₀ (hd_pos i).ne']
          · simp [h]
  let M : Matrix ι ι ℂ := Qᴴ * H₂ᵀ * Q
  have hM : M.IsHermitian := by
    change (Qᴴ * H₂ᵀ * Q)ᴴ = Qᴴ * H₂ᵀ * Q
    have h2T : H₂ᵀᴴ = H₂ᵀ := (Matrix.isHermitian_transpose_iff.mpr h2).eq
    simp [Matrix.conjTranspose_mul, h2T, Matrix.mul_assoc]
  let U₂ : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let μ : ι → ℝ := hM.eigenvalues
  have hU₂_unit : IsUnit U₂ := Unitary.isUnit_coe
  let R : Matrix ι ι ℂ := Q * U₂
  have hR_unit : IsUnit R := hQ_unit.mul hU₂_unit
  have hU₂_mul : U₂ᴴ * U₂ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
  have hR_H1 : Rᴴ * H₁ᵀ * R = 1 := by
    calc Rᴴ * H₁ᵀ * R = U₂ᴴ * (Qᴴ * H₁ᵀ * Q) * U₂ := by
          simp [R, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U₂ᴴ * 1 * U₂ := by rw [hQ_H1]
      _ = 1 := by simpa using hU₂_mul
  have hR_H2 : Rᴴ * H₂ᵀ * R = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
    have hspec2 : U₂ᴴ * M * U₂ = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
      simpa [U₂, μ, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc, Function.comp_def] using hM.conjStarAlgAut_star_eigenvectorUnitary
    calc Rᴴ * H₂ᵀ * R = U₂ᴴ * M * U₂ := by
          simp [R, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := hspec2
  have hRHT : (Rᴴ)ᵀ = R.map star := by ext i j; rfl
  refine ⟨R, μ, hR_unit, ?_, ?_⟩
  · have h1' := congrArg Matrix.transpose hR_H1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      hRHT, Matrix.mul_assoc] at h1'
    simpa [Matrix.mul_assoc] using h1'
  · have h2' := congrArg Matrix.transpose hR_H2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      hRHT, Matrix.mul_assoc] at h2'
    simpa [Matrix.mul_assoc] using h2'

end HermitianForms

end TauCeti

end
end KahlerCoords

section KahlerCharts
noncomputable section



open Bundle FiberBundle Filter Matrix MeasureTheory Module Set Topology VectorField
open scoped ContDiff ComplexConjugate ComplexOrder Manifold Matrix RealInnerProductSpace
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Wedge-power determinant, trace, and quadratic ratios -/

section WedgePowerRatios

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma stdFormOfBasis_wedgePow {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) (μ : Fin n → ℝ) :
    (stdFormOfBasis b μ).wedgePow n =
      (∏ i : Fin n, μ i) • (stdFormOfBasis b (fun _ ↦ 1)).wedgePow n := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let br : Basis (Fin (2 * n)) ℝ E := b.complexToReal.reindex e
  let A_lin : E →ₗ[ℝ] E :=
    b.complexToReal.constr ℝ fun ik ↦
      if ik.2 = 0 then b.complexToReal (ik.1, 0) else μ ik.1 • b.complexToReal (ik.1, 1)
  let A : E →L[ℝ] E := A_lin.toContinuousLinearMap
  have hA0 (i : Fin n) : A (b i) = b i := by
    have h := b.complexToReal.constr_basis ℝ
      (fun ik : Fin n × Fin 2 ↦
        if ik.2 = 0 then b.complexToReal (ik.1, 0) else μ ik.1 • b.complexToReal (ik.1, 1))
      (i, 0)
    simpa [A, A_lin] using h
  have hA1 (i : Fin n) : A (Complex.I • b i) = μ i • (Complex.I • b i) := by
    have h := b.complexToReal.constr_basis ℝ
      (fun ik : Fin n × Fin 2 ↦
        if ik.2 = 0 then b.complexToReal (ik.1, 0) else μ ik.1 • b.complexToReal (ik.1, 1))
      (i, 1)
    simpa [A, A_lin] using h
  have hA_repr (u : E) (k : Fin n) :
      (b.repr (A u) k).re = (b.repr u k).re ∧ (b.repr (A u) k).im = μ k * (b.repr u k).im := by
    have hu : u = ∑ i : Fin n, ((b.repr u i).re • b i + (b.repr u i).im • (Complex.I • b i)) := by
      conv_lhs => rw [← b.sum_repr u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.re_smul_add_im_smul (b.repr u i) (b i)]
    have hAu : A u = ∑ i : Fin n,
        ((b.repr u i).re • b i + (μ i * (b.repr u i).im) • (Complex.I • b i)) := by
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, hA0, hA1, smul_smul, mul_comm (b.repr u i).im]
    have hAu' : A u = ∑ i : Fin n,
        (((b.repr u i).re : ℂ) + (μ i * (b.repr u i).im : ℝ) * Complex.I) • b i := by
      rw [hAu]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm := Complex.re_smul_add_im_smul
        (((b.repr u i).re : ℂ) + (μ i * (b.repr u i).im : ℝ) * Complex.I) (b i)
      simpa using hterm
    have hrepr : b.repr (A u) k =
        ((b.repr u k).re : ℂ) + (μ k * (b.repr u k).im : ℝ) * Complex.I := by
      change b.coord k (A u) = _
      rw [hAu', map_sum]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hrepr]; simp
  have hpull : (stdFormOfBasis b (fun _ ↦ 1)).compContinuousLinearMap A = stdFormOfBasis b μ := by
    ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hcomp : A ∘ ![v 0, v 1] = ![A (v 0), A (v 1)] := by ext i; fin_cases i <;> rfl
    rw [hcomp, stdFormOfBasis_apply, stdFormOfBasis_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hA_repr (v 0) k).1, (hA_repr (v 0) k).2, (hA_repr (v 1) k).1, (hA_repr (v 1) k).2]
    ring
  have hmat : LinearMap.toMatrix b.complexToReal b.complexToReal A.toLinearMap =
      Matrix.diagonal fun ik : Fin n × Fin 2 ↦ if ik.2 = 0 then (1 : ℝ) else μ ik.1 := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    fin_cases s
    · change b.complexToReal.repr (A (b.complexToReal (j, 0))) (i, r) = _
      have hAj : A (b.complexToReal (j, 0)) = b.complexToReal (j, 0) := by simpa using hA0 j
      rw [hAj, Basis.repr_self]
      by_cases hij : (i, r) = (j, (0 : Fin 2))
      · rw [hij]; simp
      · simp [hij]
    · change b.complexToReal.repr (A (b.complexToReal (j, 1))) (i, r) = _
      have hAj : A (b.complexToReal (j, 1)) = μ j • b.complexToReal (j, 1) := by simpa using hA1 j
      rw [hAj, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self]
      by_cases hij : (i, r) = (j, (1 : Fin 2))
      · rw [hij]; simp
      · simp [hij]
  have hdet : A.toLinearMap.det = ∏ i : Fin n, μ i := by
    rw [← LinearMap.det_toMatrix b.complexToReal, hmat, Matrix.det_diagonal,
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Fin.prod_univ_two]
  ext v
  rw [ContinuousAlternatingMap.apply_eq_det_mul _ br v,
    smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.apply_eq_det_mul _ br v, ← hpull,
    ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply_basis, hdet]
  ring

/-- Evaluation of `(stdFormOfBasis b 1)^n` on the canonical real basis `(b_i, I • b_i)` equals
`n!`. -/
private theorem stdFormOfBasis_one_wedgePow_apply_finProdFinEquiv {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) :
    let B : Fin n × Fin 2 → E := fun ik ↦ if ik.2 = 0 then b ik.1 else Complex.I • b ik.1
    ((stdFormOfBasis b (fun _ ↦ 1)).wedgePow n)
        (fun k ↦ B (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) k))) =
      (n.factorial : ℝ) := by
  let B : Fin n × Fin 2 → E := fun ik ↦ if ik.2 = 0 then b ik.1 else Complex.I • b ik.1
  have h00 : ∀ i j : Fin n, stdFormOfBasis b (fun _ ↦ 1) ![B (i, 0), B (j, 0)] = 0 := by
    intro i j
    simp only [B, ↓reduceIte, stdFormOfBasis_apply, one_mul, Basis.repr_self]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]
  have h01 : ∀ i j : Fin n,
      stdFormOfBasis b (fun _ ↦ 1) ![B (i, 0), B (j, 1)] = if i = j then 1 else 0 := by
    intro i j
    have hB1 : B (j, 1) = Complex.I • b j := by simp [B]
    have hB0 : B (i, 0) = b i := by simp [B]
    rw [hB0, hB1, stdFormOfBasis_apply]
    simp only [one_mul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  exact ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv
    (stdFormOfBasis b (fun _ ↦ 1)) B h00 h01

private lemma stdFormOfBasis_one_wedgePow_ne_zero {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) :
    (stdFormOfBasis b (fun _ ↦ 1)).wedgePow n ≠ 0 := by
  have heval := stdFormOfBasis_one_wedgePow_apply_finProdFinEquiv b
  dsimp only at heval
  intro h0
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at heval
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) heval.symm

/-- **Monge–Ampère pointwise determinant ratio**: if `η₁` is `I`-invariant and tames `I` and `η₂` is
`I`-invariant on a finite-dimensional complex space `E` of complex dimension `n`, then
`η₂^n = Re(det(H₁⁻¹ H₂)) • η₁^n`. -/
private theorem wedgePow_eq_det_smul {n : ℕ} [FiniteDimensional ℂ E] (b : Basis (Fin n) ℂ E)
    {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    η₂.wedgePow n =
      (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).det).re • η₁.wedgePow n := by
  have h1_pos : (hermMatrixOfForm b η₁).PosDef := hermMatrixOfForm_posDef b h1_inv h1_tame
  have h2_herm : (hermMatrixOfForm b η₂).IsHermitian := hermMatrixOfForm_isHermitian b h2_inv
  obtain ⟨P, μ, hP_unit, hP1, hP2⟩ := exists_simultaneous_diag h1_pos h2_herm
  let A_lin : E →ₗ[ℂ] E := Matrix.toLin b b P
  let A : E →L[ℂ] E := A_lin.toContinuousLinearMap
  have hA_mat : LinearMap.toMatrix b b A.toLinearMap = P := by
    simp [A, A_lin]
  have hA_pull1 : η₁.compContinuousLinearMap (A.restrictScalars ℝ) =
      stdFormOfBasis b (fun _ ↦ 1) := by
    refine eq_of_hermMatrixOfForm_eq b
      (fun u v ↦ by
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
          ContinuousLinearMap.coe_restrictScalars']
        have h1 : (fun i : Fin 2 ↦ A (![Complex.I • u, Complex.I • v] i)) =
            ![Complex.I • A u, Complex.I • A v] := by ext i; fin_cases i <;> simp
        have h2 : (fun i : Fin 2 ↦ A (![u, v] i)) = ![A u, A v] := by ext i; fin_cases i <;> rfl
        rw [h1, h2, h1_inv])
      (stdFormOfBasis_invariant b _) ?_
    rw [hermMatrixOfForm_compCLM b h1_inv A, hA_mat, hP1, hermMatrixOfForm_stdFormOfBasis]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hA_pull2 : η₂.compContinuousLinearMap (A.restrictScalars ℝ) = stdFormOfBasis b μ := by
    refine eq_of_hermMatrixOfForm_eq b
      (fun u v ↦ by
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
          ContinuousLinearMap.coe_restrictScalars']
        have h1 : (fun i : Fin 2 ↦ A (![Complex.I • u, Complex.I • v] i)) =
            ![Complex.I • A u, Complex.I • A v] := by ext i; fin_cases i <;> simp
        have h2 : (fun i : Fin 2 ↦ A (![u, v] i)) = ![A u, A v] := by ext i; fin_cases i <;> rfl
        rw [h1, h2, h2_inv])
      (stdFormOfBasis_invariant b _) ?_
    rw [hermMatrixOfForm_compCLM b h2_inv A, hA_mat, hP2, hermMatrixOfForm_stdFormOfBasis]
  let B_lin : E →ₗ[ℂ] E := Matrix.toLin b b P⁻¹
  let B : E →L[ℂ] E := B_lin.toContinuousLinearMap
  have hAB : (A.restrictScalars ℝ).comp (B.restrictScalars ℝ) = ContinuousLinearMap.id ℝ E := by
    ext v
    have hPP : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det _ |>.mp hP_unit)
    change Matrix.toLin b b P (Matrix.toLin b b P⁻¹ v) = v
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b b b, hPP, Matrix.toLin_one, LinearMap.id_apply]
  have hpow_pull : (η₂.wedgePow n).compContinuousLinearMap (A.restrictScalars ℝ) =
      (∏ i : Fin n, μ i) • (η₁.wedgePow n).compContinuousLinearMap (A.restrictScalars ℝ) := by
    rw [ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
      ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, hA_pull1, hA_pull2]
    exact stdFormOfBasis_wedgePow b μ
  have hpow_eq : η₂.wedgePow n = (∏ i : Fin n, μ i) • η₁.wedgePow n := by
    have hcomp := congrArg (fun θ ↦ θ.compContinuousLinearMap (B.restrictScalars ℝ)) hpow_pull
    have hleft (θ : E [⋀^Fin (2 * n)]→L[ℝ] ℝ) :
        (θ.compContinuousLinearMap (A.restrictScalars ℝ)).compContinuousLinearMap
          (B.restrictScalars ℝ) = θ := by
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
      congr 1; funext i
      exact congrArg (fun L : E →L[ℝ] E ↦ L (v i)) hAB
    have hsmul (c : ℝ) (θ : E [⋀^Fin (2 * n)]→L[ℝ] ℝ) :
        (c • θ).compContinuousLinearMap (B.restrictScalars ℝ) =
          c • θ.compContinuousLinearMap (B.restrictScalars ℝ) := by ext v; rfl
    rw [hleft, hsmul, hleft] at hcomp
    exact hcomp
  have hdet_eq : (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).det).re =
      ∏ i : Fin n, μ i := by
    have hdetP_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
    have hdet1 : (Pᵀ * hermMatrixOfForm b η₁ * P.map star).det = 1 := by rw [hP1, Matrix.det_one]
    have hdet2 : (Pᵀ * hermMatrixOfForm b η₂ * P.map star).det = ∏ i : Fin n, (μ i : ℂ) := by
      rw [hP2, Matrix.det_diagonal]
    have hdetPstar_ne : (P.map star).det ≠ 0 := by
      have h : (P.map star).det = star P.det := by
        simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
      rw [h]; exact star_ne_zero.mpr hdetP_ne
    have hdetH1_ne : (hermMatrixOfForm b η₁).det ≠ 0 := by
      intro h0
      simp [Matrix.det_mul, h0] at hdet1
    have hratio : ((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).det =
        ∏ i : Fin n, (μ i : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have h1' : P.det * (hermMatrixOfForm b η₁).det * (P.map star).det = 1 := by
        simpa [Matrix.det_mul, Matrix.det_transpose] using hdet1
      have h2' : P.det * (hermMatrixOfForm b η₂).det * (P.map star).det =
          ∏ i : Fin n, (μ i : ℂ) := by
        simpa [Matrix.det_mul, Matrix.det_transpose] using hdet2
      have hprod_ne : P.det * (P.map star).det ≠ 0 := mul_ne_zero hdetP_ne hdetPstar_ne
      apply mul_left_cancel₀ hprod_ne
      have h1'' : (P.det * (P.map star).det) * (hermMatrixOfForm b η₁).det = 1 := by
        linear_combination h1'
      have h2'' : (P.det * (P.map star).det) * (hermMatrixOfForm b η₂).det =
          ∏ i : Fin n, (μ i : ℂ) := by
        linear_combination h2'
      calc P.det * (P.map star).det * ((hermMatrixOfForm b η₁).det⁻¹ * (hermMatrixOfForm b η₂).det)
          = (P.det * (P.map star).det * (hermMatrixOfForm b η₂).det) *
              (hermMatrixOfForm b η₁).det⁻¹ := by ring
        _ = (∏ i : Fin n, (μ i : ℂ)) * (hermMatrixOfForm b η₁).det⁻¹ := by rw [h2'']
        _ = (∏ i : Fin n, (μ i : ℂ)) * (P.det * (P.map star).det) := by
              congr 1
              apply mul_right_cancel₀ hdetH1_ne
              rw [inv_mul_cancel₀ hdetH1_ne, h1'']
        _ = P.det * (P.map star).det * ∏ i : Fin n, (μ i : ℂ) := by ring
    rw [hratio, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hpow_eq, hdet_eq]

/-- The top wedge power of an `I`-invariant real two-form taming `I` is nonzero. -/
private theorem wedgePow_ne_zero_of_tames {n : ℕ} [FiniteDimensional ℂ E] (b : Basis (Fin n) ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (htame : ∀ v, v ≠ 0 → 0 < η ![v, Complex.I • v]) :
    η.wedgePow n ≠ 0 := by
  have h := wedgePow_eq_det_smul b hinv htame (stdFormOfBasis_invariant b (fun _ ↦ 1))
  intro h0
  rw [h0, smul_zero] at h
  exact stdFormOfBasis_one_wedgePow_ne_zero b h

private lemma wedge_two_right_comm {d : ℕ} (α : E [⋀^Fin d]→L[ℝ] ℝ)
    (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    (α.wedge η₁).wedge η₂ = (α.wedge η₂).wedge η₁ := by
  ext v
  rw [ContinuousAlternatingMap.wedge_assoc, ContinuousAlternatingMap.wedge_assoc]
  have hcomm : η₁.wedge η₂ = η₂.wedge η₁ := by
    ext u
    have hc := ContinuousAlternatingMap.wedge_comm η₁ η₂ u
    have hcast : u ∘ Fin.cast (Nat.add_comm 2 2) = u := funext fun _ ↦ rfl
    rw [hcast] at hc
    simpa only [Nat.reduceMul, Even.neg_one_pow (by decide : Even 4), one_smul] using hc
  exact congrArg (fun θ ↦ (α.wedge θ) (v ∘ Fin.cast (Nat.add_assoc d 2 2).symm)) hcomm

private lemma hasDerivAt_wedge {k l : ℕ}
    {Φ : ℝ → E [⋀^Fin k]→L[ℝ] ℝ} {Ψ : ℝ → E [⋀^Fin l]→L[ℝ] ℝ}
    {Φ' : E [⋀^Fin k]→L[ℝ] ℝ} {Ψ' : E [⋀^Fin l]→L[ℝ] ℝ} {t : ℝ}
    (hΦ : ∀ u, HasDerivAt (fun s ↦ Φ s u) (Φ' u) t)
    (hΨ : ∀ w, HasDerivAt (fun s ↦ Ψ s w) (Ψ' w) t)
    (v : Fin (k + l) → E) :
    HasDerivAt (fun s ↦ (Φ s).wedge (Ψ s) v)
      (Φ'.wedge (Ψ t) v + (Φ t).wedge Ψ' v) t := by
  have hrew (s : ℝ) : (Φ s).wedge (Ψ s) v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
        ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
          (Φ s (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ s (fun j ↦ v (σ (Fin.natAdd k j)))) := by
    rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have h1 : HasDerivAt (fun s ↦ (Φ s).wedge (Ψ s) v)
      ((((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
        ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
          (Φ' (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ t (fun j ↦ v (σ (Fin.natAdd k j))) +
            Φ t (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ' (fun j ↦ v (σ (Fin.natAdd k j))))) t := by
    have hfun : (fun s ↦ (Φ s).wedge (Ψ s) v) =
        fun s ↦ (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
          ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
            (Φ s (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ s (fun j ↦ v (σ (Fin.natAdd k j)))) :=
      funext hrew
    rw [hfun]
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_)
    exact (hΦ _).mul (hΨ _)
  refine h1.congr_deriv ?_
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply, ContinuousAlternatingMap.pairedWedge_apply,
    smul_eq_mul, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, ContinuousLinearMap.mul_apply']
  ring

private lemma hasDerivAt_wedgePow_line (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ (m : ℕ) (t : ℝ) (v : Fin (2 * (m + 1)) → E),
      HasDerivAt (fun s ↦ (η₁ + s • η₂).wedgePow (m + 1) v)
        (((m + 1 : ℕ) : ℝ) * ((η₁ + t • η₂).wedgePow m).wedge η₂ v) t := by
  intro m
  induction m with
  | zero =>
    intro t v
    have hrew (s : ℝ) : (η₁ + s • η₂).wedgePow 1 v = η₁ v + s * η₂ v := by
      rw [ContinuousAlternatingMap.wedgePow_succ,
        ContinuousAlternatingMap.pairedWedge_apply_zero_left]
      simp only [ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousLinearMap.mul_apply',
        one_mul, add_apply, smul_apply, smul_eq_mul]
      congr 1
    have hfun : (fun s ↦ (η₁ + s • η₂).wedgePow 1 v) = fun s ↦ η₁ v + s * η₂ v := funext hrew
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ η₁ v + s * η₂ v) (0 + 1 * η₂ v) t :=
      (hasDerivAt_const t (η₁ v)).fun_add ((hasDerivAt_id t).mul_const (η₂ v))
    refine hd.congr_deriv ?_
    rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp only [ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousLinearMap.mul_apply',
      one_mul, Nat.cast_one, zero_add]
    congr 1
  | succ m ih =>
    intro t v
    have hstep : (fun s : ℝ ↦ (η₁ + s • η₂).wedgePow (m + 2) v) =
        fun s : ℝ ↦ ((η₁ + s • η₂).wedgePow (m + 1)).wedge (η₁ + s • η₂) v :=
      funext fun s ↦ by
        rw [ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.wedge_def]
    rw [hstep]
    have hη (w : Fin 2 → E) : HasDerivAt (fun s : ℝ ↦ (η₁ + s • η₂) w) (η₂ w) t := by
      have h : (fun s : ℝ ↦ (η₁ + s • η₂) w) = fun s ↦ η₁ w + s * η₂ w := funext fun s ↦ by simp
      rw [h]
      exact ((hasDerivAt_const t (η₁ w)).fun_add
        ((hasDerivAt_id t).mul_const (η₂ w))).congr_deriv (by ring)
    have hd := hasDerivAt_wedge (Φ' := ((m + 1 : ℕ) : ℝ) •
        ((η₁ + t • η₂).wedgePow m).wedge η₂) (Ψ' := η₂)
      (fun u ↦ by simpa only [smul_apply, smul_eq_mul] using ih t u)
      hη v
    refine hd.congr_deriv ?_
    have hcomm : (((η₁ + t • η₂).wedgePow m).wedge η₂).wedge (η₁ + t • η₂) =
        ((η₁ + t • η₂).wedgePow (m + 1)).wedge η₂ := by
      rw [ContinuousAlternatingMap.wedgePow_succ, ← ContinuousAlternatingMap.wedge_def]
      exact wedge_two_right_comm ((η₁ + t • η₂).wedgePow m) η₂ (η₁ + t • η₂)
    rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_smul_left,
      ← ContinuousAlternatingMap.wedge_def, smul_apply, smul_eq_mul]
    change ((m + 1 : ℕ) : ℝ) * (((η₁ + t • η₂).wedgePow m).wedge η₂).wedge (η₁ + t • η₂) v +
        ((η₁ + t • η₂).wedgePow (m + 1)).wedge η₂ v = _
    rw [hcomm]; push_cast; ring

private lemma hasDerivAt_finset_prod_affine {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∏ i ∈ s, (1 + r * μ i))
      (∑ i ∈ s, μ i * ∏ j ∈ s.erase i, (1 + t * μ j)) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hfun : (fun r : ℝ ↦ ∏ i ∈ insert a s, (1 + r * μ i)) =
        fun r ↦ (1 + r * μ a) * ∏ i ∈ s, (1 + r * μ i) :=
      funext fun r ↦ Finset.prod_insert ha
    rw [hfun]
    have ha' : HasDerivAt (fun r : ℝ ↦ 1 + r * μ a) (μ a) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add
        ((hasDerivAt_id t).mul_const (μ a))).congr_deriv (by ring)
    refine (ha'.mul ih).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Simultaneous congruence diagonalization together with the induced trace and polynomial
wedge-power line formulas for `(η₁ + s • η₂)^n`. -/
private lemma simultaneous_diag_line_and_trace {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ),
      IsUnit P ∧ IsUnit (P.map star) ∧
      Pᵀ * hermMatrixOfForm b η₁ * P.map star = 1 ∧
      Pᵀ * hermMatrixOfForm b η₂ * P.map star = Matrix.diagonal (fun i ↦ (μ i : ℂ)) ∧
      (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re = ∑ i, μ i ∧
      ∀ s : ℝ, (η₁ + s • η₂).wedgePow n = (∏ i : Fin n, (1 + s * μ i)) • η₁.wedgePow n := by
  have h1_pos : (hermMatrixOfForm b η₁).PosDef := hermMatrixOfForm_posDef b h1_inv h1_tame
  have h2_herm : (hermMatrixOfForm b η₂).IsHermitian := hermMatrixOfForm_isHermitian b h2_inv
  obtain ⟨P, μ, hP_unit, hP1, hP2⟩ := exists_simultaneous_diag h1_pos h2_herm
  have hP_det_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
  have hPT_unit : IsUnit Pᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hPstar_unit : IsUnit (P.map star) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have h : (P.map star).det = star P.det := by
      simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
    rw [h]; exact star_ne_zero.mpr hP_det_ne
  have hPT_inv_l : (Pᵀ)⁻¹ * Pᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPT_unit)
  have hPT_inv_r : Pᵀ * (Pᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPT_unit)
  have hPs_inv_l : (P.map star)⁻¹ * P.map star = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPstar_unit)
  have hPs_inv_r : P.map star * (P.map star)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPstar_unit)
  have hH1_right : hermMatrixOfForm b η₁ * (P.map star * Pᵀ) = 1 := by
    calc hermMatrixOfForm b η₁ * (P.map star * Pᵀ)
        = ((Pᵀ)⁻¹ * Pᵀ) * hermMatrixOfForm b η₁ * (P.map star * Pᵀ) := by
            rw [hPT_inv_l, Matrix.one_mul]
      _ = (Pᵀ)⁻¹ * (Pᵀ * hermMatrixOfForm b η₁ * P.map star) * Pᵀ := by simp [Matrix.mul_assoc]
      _ = (Pᵀ)⁻¹ * Pᵀ := by rw [hP1, Matrix.mul_one]
      _ = 1 := hPT_inv_l
  have hH1_left : (P.map star * Pᵀ) * hermMatrixOfForm b η₁ = 1 := by
    calc (P.map star * Pᵀ) * hermMatrixOfForm b η₁
        = (P.map star * Pᵀ) * hermMatrixOfForm b η₁ * (P.map star * (P.map star)⁻¹) := by
            rw [hPs_inv_r, Matrix.mul_one]
      _ = P.map star * (Pᵀ * hermMatrixOfForm b η₁ * P.map star) * (P.map star)⁻¹ := by
            simp [Matrix.mul_assoc]
      _ = P.map star * (P.map star)⁻¹ := by rw [hP1, Matrix.mul_one]
      _ = 1 := hPs_inv_r
  have hH1_inv : (hermMatrixOfForm b η₁)⁻¹ = P.map star * Pᵀ := Matrix.inv_eq_right_inv hH1_right
  have htr : (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re = ∑ i, μ i := by
    have htrC : ((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace = ∑ i, (μ i : ℂ) := by
      rw [hH1_inv, Matrix.mul_assoc, Matrix.trace_mul_comm, hP2, Matrix.trace_diagonal]
    rw [htrC, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine ⟨P, μ, hP_unit, hPstar_unit, hP1, hP2, htr, fun s ↦ ?_⟩
  have hsinv : ∀ u v, (η₁ + s • η₂) ![Complex.I • u, Complex.I • v] = (η₁ + s • η₂) ![u, v] :=
    fun u v ↦ by simp [h1_inv, h2_inv]
  rw [wedgePow_eq_det_smul b h1_inv h1_tame hsinv]
  congr 1
  have hH : hermMatrixOfForm b (η₁ + s • η₂) =
      hermMatrixOfForm b η₁ + (s : ℂ) • hermMatrixOfForm b η₂ := by simp
  have hprod : ((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b (η₁ + s • η₂)).det =
      ∏ i : Fin n, ((1 + s * μ i : ℝ) : ℂ) := by
    rw [hH, hH1_inv, Matrix.mul_add, Matrix.mul_smul, hH1_left]
    have hconj : (P.map star)⁻¹ *
        (1 + (s : ℂ) • (P.map star * Pᵀ * hermMatrixOfForm b η₂)) * P.map star =
        Matrix.diagonal fun i ↦ ((1 + s * μ i : ℝ) : ℂ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPs_inv_l, Matrix.mul_smul,
        Matrix.smul_mul]
      have hterm : (P.map star)⁻¹ * (P.map star * Pᵀ * hermMatrixOfForm b η₂) * P.map star =
          Matrix.diagonal fun i ↦ (μ i : ℂ) := by
        rw [← hP2]
        calc (P.map star)⁻¹ * (P.map star * Pᵀ * hermMatrixOfForm b η₂) * P.map star
            = ((P.map star)⁻¹ * P.map star) * (Pᵀ * hermMatrixOfForm b η₂ * P.map star) := by
                simp [Matrix.mul_assoc]
          _ = Pᵀ * hermMatrixOfForm b η₂ * P.map star := by rw [hPs_inv_l, Matrix.one_mul]
      rw [hterm]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hdet_conj := congrArg Matrix.det hconj
    rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv'] at hdet_conj
    have hdet_ne : (P.map star).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hPstar_unit |>.ne_zero
    have hcancel : (P.map star).det⁻¹ *
        (1 + (s : ℂ) • (P.map star * Pᵀ * hermMatrixOfForm b η₂)).det * (P.map star).det =
        (1 + (s : ℂ) • (P.map star * Pᵀ * hermMatrixOfForm b η₂)).det := by
      field_simp [hdet_ne]
    rw [← hcancel, hdet_conj]
  rw [hprod, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Pointwise Kähler trace formula**: in complex dimension `n = k + 1`,
`(k + 1) • (η₁^k ∧ η₂) = Re(tr(H₁⁻¹ H₂)) • η₁^{k+1}`. -/
private theorem pairedWedge_wedgePow_eq_trace_smul {k : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin (k + 1)) ℂ E) {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    ((k + 1 : ℕ) : ℝ) • (η₁.wedgePow k).wedge η₂ =
      (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re • η₁.wedgePow (k + 1) := by
  obtain ⟨_, μ, _, _, _, _, htr, hline⟩ :=
    simultaneous_diag_line_and_trace b h1_inv h1_tame h2_inv
  ext v
  have hd1 := hasDerivAt_wedgePow_line η₁ η₂ k 0 v
  simp only [zero_smul, add_zero] at hd1
  have hd2 : HasDerivAt (fun s : ℝ ↦ (η₁ + s • η₂).wedgePow (k + 1) v)
      ((∑ i : Fin (k + 1), μ i) * η₁.wedgePow (k + 1) v) 0 := by
    have hfun : (fun s : ℝ ↦ (η₁ + s • η₂).wedgePow (k + 1) v) =
        fun s ↦ (∏ i : Fin (k + 1), (1 + s * μ i)) * η₁.wedgePow (k + 1) v :=
      funext fun s ↦ by rw [hline s, smul_apply, smul_eq_mul]
    rw [hfun]
    simpa using (hasDerivAt_finset_prod_affine Finset.univ μ 0).mul_const (η₁.wedgePow (k + 1) v)
  have heq := hd1.unique hd2
  simp only [smul_apply, smul_eq_mul, htr]
  exact heq

/-- **Pointwise primitive Hodge-Riemann quadratic ratio**: in complex dimension `n = k + 2`,
if `η₁` is `I`-invariant and tames `I` and `η₂` is `I`-invariant, then there exists a real scalar
`c` such that `((k + 2) * (k + 1)) • ((η₁^k ∧ η₂) ∧ η₂) = c • η₁^{k+2}`; furthermore, whenever
`Re(tr(H₁⁻¹ H₂)) = 0`, we have `c ≤ 0` and `c = 0 ↔ η₂ = 0`. -/
private theorem pairedWedge_pairedWedge_wedgePow_eq_smul {k : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin (k + 2)) ℂ E) {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    ∃ c : ℝ,
      (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) • ((η₁.wedgePow k).wedge η₂).wedge η₂ =
        c • η₁.wedgePow (k + 2) ∧
      ((((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re = 0 →
        c ≤ 0 ∧ (c = 0 ↔ η₂ = 0)) := by
  obtain ⟨P, μ, hP_unit, hPstar_unit, _, hP2, htr, hline⟩ :=
    simultaneous_diag_line_and_trace b h1_inv h1_tame h2_inv
  have hfirst (s : ℝ) (v : Fin (2 * (k + 2)) → E) :
      ((k + 2 : ℕ) : ℝ) * ((η₁ + s • η₂).wedgePow (k + 1)).wedge η₂ v =
        (∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j)) *
          η₁.wedgePow (k + 2) v := by
    have hd1 := hasDerivAt_wedgePow_line η₁ η₂ (k + 1) s v
    have hd2 : HasDerivAt (fun r : ℝ ↦ (η₁ + r • η₂).wedgePow (k + 2) v)
        ((∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j)) *
          η₁.wedgePow (k + 2) v) s := by
      have hfun : (fun r : ℝ ↦ (η₁ + r • η₂).wedgePow (k + 2) v) =
          fun r ↦ (∏ i : Fin (k + 2), (1 + r * μ i)) * η₁.wedgePow (k + 2) v :=
        funext fun r ↦ by rw [hline r, smul_apply, smul_eq_mul]
      rw [hfun]
      exact (hasDerivAt_finset_prod_affine Finset.univ μ s).mul_const (η₁.wedgePow (k + 2) v)
    exact hd1.unique hd2
  refine ⟨∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j, ?_, ?_⟩
  · ext v
    have hdL : HasDerivAt
        (fun s : ℝ ↦ ((k + 2 : ℕ) : ℝ) * ((η₁ + s • η₂).wedgePow (k + 1)).wedge η₂ v)
        (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
          (((η₁.wedgePow k).wedge η₂).wedge η₂ v))) 0 := by
      have h0 := hasDerivAt_wedge
        (Φ := fun s ↦ (η₁ + s • η₂).wedgePow (k + 1)) (Ψ := fun _ ↦ η₂)
        (Φ' := ((k + 1 : ℕ) : ℝ) • (η₁.wedgePow k).wedge η₂) (Ψ' := 0) (t := 0)
        (fun u ↦ by
          simpa only [zero_smul, add_zero, smul_apply, smul_eq_mul] using
            hasDerivAt_wedgePow_line η₁ η₂ k 0 u)
        (fun w ↦ hasDerivAt_const 0 (η₂ w)) v
      refine (h0.const_mul ((k + 2 : ℕ) : ℝ)).congr_deriv ?_
      simp only [ContinuousAlternatingMap.wedge_def,
        ContinuousAlternatingMap.pairedWedge_zero_right,
        ContinuousAlternatingMap.pairedWedge_smul_left, FunLike.coe_zero,
        Pi.zero_apply, add_zero, smul_apply, smul_eq_mul]
    have hdR : HasDerivAt
        (fun s : ℝ ↦ ((k + 2 : ℕ) : ℝ) * ((η₁ + s • η₂).wedgePow (k + 1)).wedge η₂ v)
        ((∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j) *
          η₁.wedgePow (k + 2) v) 0 := by
      have hfun : (fun s : ℝ ↦ ((k + 2 : ℕ) : ℝ) *
            ((η₁ + s • η₂).wedgePow (k + 1)).wedge η₂ v) =
          fun s ↦ (∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j)) *
            η₁.wedgePow (k + 2) v := funext fun s ↦ hfirst s v
      rw [hfun]
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j))
          (∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j) 0 := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        simpa using (hasDerivAt_finset_prod_affine (Finset.univ.erase i) μ 0).const_mul (μ i)
      exact hsum.mul_const (η₁.wedgePow (k + 2) v)
    have heq := hdL.unique hdR
    simp only [smul_apply, smul_eq_mul]
    linarith
  · intro htr0
    rw [htr] at htr0
    have hsum_eq : ∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j =
        -(∑ i : Fin (k + 2), (μ i) ^ 2) := by
      have hterm (i : Fin (k + 2)) :
          μ i * ∑ j ∈ Finset.univ.erase i, μ j = -(μ i) ^ 2 := by
        have hadd := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i)
        rw [htr0] at hadd
        have hsub : ∑ j ∈ Finset.univ.erase i, μ j = -μ i := by linarith
        rw [hsub]; ring
      simp_rw [hterm, Finset.sum_neg_distrib]
    rw [hsum_eq]
    refine ⟨neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg (μ i)), ?_⟩
    rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (μ i))]
    constructor
    · intro hμ0
      have hdiag0 : Matrix.diagonal (fun i : Fin (k + 2) ↦ (μ i : ℂ)) = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have h0 : μ i = 0 := sq_eq_zero_iff.mp (hμ0 i (Finset.mem_univ i))
          simp [h0]
        · simp [hij]
      rw [hdiag0] at hP2
      have hH2_zero : hermMatrixOfForm b η₂ = 0 := by
        have hPinv : (Pᵀ)⁻¹ * Pᵀ = 1 :=
          Matrix.nonsing_inv_mul _ (by
            rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
        have hPsinv : P.map star * (P.map star)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPstar_unit)
        calc hermMatrixOfForm b η₂
            = ((Pᵀ)⁻¹ * Pᵀ) * hermMatrixOfForm b η₂ * (P.map star * (P.map star)⁻¹) := by
                rw [hPinv, hPsinv, Matrix.one_mul, Matrix.mul_one]
          _ = (Pᵀ)⁻¹ * (Pᵀ * hermMatrixOfForm b η₂ * P.map star) * (P.map star)⁻¹ := by
                simp [Matrix.mul_assoc]
          _ = 0 := by rw [hP2, Matrix.mul_zero, Matrix.zero_mul]
      exact eq_of_hermMatrixOfForm_eq b h2_inv (fun _ _ ↦ by simp) (by
        rw [hH2_zero]; ext i j; simp [hermMatrixOfForm_apply])
    · intro hη0 i _
      have hH2_zero : hermMatrixOfForm b η₂ = 0 := by
        rw [hη0]; ext a c; simp [hermMatrixOfForm_apply]
      rw [hH2_zero, Matrix.mul_zero, Matrix.zero_mul] at hP2
      have hii := congrArg (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ ↦ M i i) hP2
      simp only [Matrix.zero_apply, Matrix.diagonal_apply_eq] at hii
      have hμi : μ i = 0 := by exact_mod_cast hii.symm
      simp [hμi]

end WedgePowerRatios

/-! ### Part 2: Holomorphic charts, `chartHerm`, and `i∂∂̄` -/

section HolomorphicCharts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma eval_I_smul_of_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) (u v : E) :
    (η.val x) ![Complex.I • u, Complex.I • v] = (η.val x) ![u, v] := by
  have h := SmoothTwoForm.invariant_iff.mp hinv x u v
  have hL : η.eval₂ x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      (η.val x) ![Complex.I • u, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply η x]
    congr 1; ext i; fin_cases i
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  exact hL.symm.trans (h.trans (SmoothBundleForm.eval₂_apply η x u v))

private lemma eval_I_smul_pos_of_tames {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : η.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) {v : E} (hv : v ≠ 0) :
    0 < (η.val x) ![v, Complex.I • v] := by
  let v' : TangentSpace 𝓘(ℝ, E) x := v
  have h := SmoothTwoForm.tames_iff.mp htame x v' hv
  have hL : η.eval₂ x v' (SmoothAlmostComplexStructure.ofComplexManifold E M x v') =
      (η.val x) ![v, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply η x]
    congr 1; ext i; fin_cases i
    · rfl
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  exact hL ▸ h

/-- The coordinate expression of a `J_M`-invariant smooth two-form is `I`-invariant throughout the
chart target. -/
private theorem inChartAt_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u v : E) :
    RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z ![Complex.I • u, Complex.I • v] =
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z ![u, v] := by
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  rw [← hz_eq, RoughForm.inChartAt_chart_apply _ x₀ hy, RoughForm.inChartAt_chart_apply _ x₀ hy]
  have hy_inter : y ∈ (chartAt E x₀).source ∩ (chartAt E y).source :=
    ⟨by simpa using hy, mem_chart_source E y⟩
  have hsmul (w : E) :
      tangentCoordChange 𝓘(ℝ, E) x₀ y y (Complex.I • w) =
        Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y w := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      𝓘(ℂ, E).tangentCoordChange_smul ℝ hy_inter Complex.I w
  have h1 : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![Complex.I • u, Complex.I • v] i))
      = ![Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y u,
          Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y v] := by
    ext i; fin_cases i
    · exact hsmul u
    · exact hsmul v
  have h2 : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![u, v] i)) =
      ![tangentCoordChange 𝓘(ℝ, E) x₀ y y u, tangentCoordChange 𝓘(ℝ, E) x₀ y y v] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2]
  exact eval_I_smul_of_invariant hinv y _ _

/-- The coordinate expression of a smooth two-form taming `J_M` tames `I` throughout the chart
target. -/
private theorem inChartAt_tames {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : η.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) {v : E} (hv : v ≠ 0) :
    0 < RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z ![v, Complex.I • v] := by
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  rw [← hz_eq, RoughForm.inChartAt_chart_apply _ x₀ hy]
  have hy_inter : y ∈ (chartAt E x₀).source ∩ (chartAt E y).source :=
    ⟨by simpa using hy, mem_chart_source E y⟩
  have hpair : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![v, Complex.I • v] i)) =
      ![tangentCoordChange 𝓘(ℝ, E) x₀ y y v,
        Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y v] := by
    ext i; fin_cases i
    · rfl
    · dsimp
      simpa only [modelWithCornersSelf_restrictScalars] using
        𝓘(ℂ, E).tangentCoordChange_smul ℝ hy_inter Complex.I v
  rw [hpair]
  have hne : tangentCoordChange 𝓘(ℝ, E) x₀ y y v ≠ 0 := by
    intro h0
    apply hv
    have hinv := congrArg (tangentCoordChange 𝓘(ℝ, E) y x₀ y) h0
    rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩,
      tangentCoordChange_self hy, map_zero] at hinv
    exact hinv
  exact eval_I_smul_pos_of_tames htame y hne

/-- The Hermitian matrix `H_{α β}(z)` of a smooth real two-form `η` in the preferred chart at `x₀`
with respect to a complex basis `b` of `E`. -/
private def chartHerm {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M) (x₀ : M) (z : E) :
    Matrix ι ι ℂ :=
  hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z)

private theorem chartHerm_def {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b η x₀ z = hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z) := rfl

private theorem chartHerm_self {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    chartHerm b η x (extChartAt 𝓘(ℝ, E) x x) = hermMatrixOfForm b (η.val x) := by
  rw [chartHerm_def, RoughForm.inChartAt_extChartAt_self]

private theorem chartHerm_apply {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) (α β : ι) :
    chartHerm b η x₀ z α β =
      (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z ![b α, Complex.I • b β] : ℂ) -
        Complex.I * (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z ![b α, b β] : ℂ) := rfl

@[simp]
private theorem chartHerm_add {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b (η₁ + η₂) x₀ z = chartHerm b η₁ x₀ z + chartHerm b η₂ x₀ z := by
  change hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (η₁.val + η₂.val) x₀ z) = _
  rw [RoughForm.inChartAt_add, Pi.add_apply, hermMatrixOfForm_add]
  rfl

@[simp]
private theorem chartHerm_sub {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b (η₁ - η₂) x₀ z = chartHerm b η₁ x₀ z - chartHerm b η₂ x₀ z := by
  change hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (η₁.val - η₂.val) x₀ z) = _
  rw [RoughForm.inChartAt_sub, Pi.sub_apply, hermMatrixOfForm_sub]
  rfl

@[simp]
private theorem chartHerm_smul {ι : Type*} (b : Basis ι ℂ E) (c : ℝ) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b (c • η) x₀ z = (c : ℂ) • chartHerm b η x₀ z := by
  change hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (c • η.val) x₀ z) = _
  rw [RoughForm.inChartAt_smul, Pi.smul_apply, hermMatrixOfForm_smul]
  rfl

private theorem chartHerm_isHermitian {ι : Type*} (b : Basis ι ℂ E) {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (chartHerm b η x₀ z).IsHermitian :=
  hermMatrixOfForm_isHermitian b (inChartAt_invariant hinv x₀ hz)

private theorem chartHerm_posDef [FiniteDimensional ℂ E] {ι : Type*} [Finite ι] (b : Basis ι ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (chartHerm b σ x₀ z).PosDef :=
  hermMatrixOfForm_posDef b (inChartAt_invariant hσ.invariant x₀ hz)
    (fun _ hv ↦ inChartAt_tames hσ.tames x₀ hz hv)

/-- Each entry of `chartHerm b η x₀` is smooth on the chart target. -/
private theorem contDiffOn_chartHerm_entry {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (α β : ι) :
    ContDiffOn ℝ ∞ (fun z ↦ chartHerm b η x₀ z α β) (extChartAt 𝓘(ℝ, E) x₀).target := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hform : ContDiffOn ℝ ∞ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    have h := η.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rwa [(isOpen_extChartAt_target x₀).interior_eq] at h
  have hev (v : Fin 2 → E) :
      ContDiffOn ℝ ∞ (fun z ↦ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z v : ℂ))
        (extChartAt 𝓘(ℝ, E) x₀).target := by
    let ev : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ v).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (ev.contDiff.comp_contDiffOn hform)
  exact (hev ![b α, Complex.I • b β]).sub (contDiffOn_const.mul (hev ![b α, b β]))

/-- Holomorphic coordinate-change law for `chartHerm`: on a chart overlap,
`H^{(x₀)}(z) = Pᵀ H^{(x₁)}(T(z)) conj(P)` where `P` is the invertible complex Jacobian matrix of
the holomorphic transition map `T = extChartAt x₁ ∘ (extChartAt x₀).symm`. -/
private theorem chartHerm_coordChange {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hx₁ : (extChartAt 𝓘(ℝ, E) x₀).symm z ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    let J := fderiv ℂ (extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z
    let P := LinearMap.toMatrix b b J.toLinearMap
    chartHerm b η x₀ z =
      Pᵀ * chartHerm b η x₁ (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) *
        P.map star ∧ IsUnit P := by
  let T : E → E := extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  let S : E → E := extChartAt 𝓘(ℂ, E) x₀ ∘ (extChartAt 𝓘(ℂ, E) x₁).symm
  let w : E := extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)
  have hw : w ∈ (extChartAt 𝓘(ℝ, E) x₁).target := (extChartAt 𝓘(ℝ, E) x₁).map_source hx₁
  have hT_cd : ContDiffWithinAt ℂ ∞ T (range 𝓘(ℂ, E)) z :=
    contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) x₁ x₀
      (by rw [PartialEquiv.trans_source, PartialEquiv.symm_source]; exact ⟨hz, hx₁⟩)
  have hT_diff : DifferentiableAt ℂ T z := by
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hT_cd
    exact hT_cd.differentiableAt (by simp)
  have hS_cd : ContDiffWithinAt ℂ ∞ S (range 𝓘(ℂ, E)) w :=
    contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) x₀ x₁ (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨hw, ?_⟩
      change (extChartAt 𝓘(ℝ, E) x₁).symm w ∈ (extChartAt 𝓘(ℝ, E) x₀).source
      rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv hx₁]
      exact (extChartAt 𝓘(ℝ, E) x₀).map_target hz)
  have hS_diff : DifferentiableAt ℂ S w := by
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hS_cd
    exact hS_cd.differentiableAt (by simp)
  have hfd_eq : fderivWithin ℝ T (range 𝓘(ℝ, E)) z = (fderiv ℂ T z).restrictScalars ℝ := by
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact (hT_diff.hasFDerivAt.restrictScalars ℝ).fderiv
  have hST : S ∘ T =ᶠ[𝓝 z] id := by
    have hpre : (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x₁).source ∈ 𝓝 z :=
      (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds (extChartAt_source_mem_nhds' hx₁)
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz, hpre] with ζ hζ hζ₁
    change extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₁).symm
      (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ))) = ζ
    rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv hζ₁, (extChartAt 𝓘(ℝ, E) x₀).right_inv hζ]
  have hcomp_id : (fderiv ℂ S w).comp (fderiv ℂ T z) = ContinuousLinearMap.id ℂ E := by
    have h1 := hS_diff.hasFDerivAt.comp z hT_diff.hasFDerivAt
    have h2 : HasFDerivAt (S ∘ T) (ContinuousLinearMap.id ℂ E) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq hST
    exact h1.unique h2
  have hunit : IsUnit (LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmul : LinearMap.toMatrix b b (fderiv ℂ S w).toLinearMap *
        LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp b b b]
      have hcomp_lm :
          (fderiv ℂ S w).toLinearMap.comp (fderiv ℂ T z).toLinearMap = LinearMap.id := by
        ext v; exact congrArg (fun L : E →L[ℂ] E ↦ L v) hcomp_id
      rw [hcomp_lm, LinearMap.toMatrix_id]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  refine ⟨?_, hunit⟩
  rw [chartHerm, RoughForm.inChartAt_eq_compContinuousLinearMap (I := 𝓘(ℝ, E)) η.val hz hx₁]
  change hermMatrixOfForm b
      ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₁ w).compContinuousLinearMap
        (fderivWithin ℝ T (range 𝓘(ℝ, E)) z)) = _
  rw [hfd_eq, hermMatrixOfForm_compCLM b (inChartAt_invariant hinv x₁ hw) (fderiv ℂ T z)]
  rfl

/-- **Exact holomorphic-chart identity for `i∂∂̄`**: for every smooth real function `φ`,
`chartHerm b (realIDelDelBar E φ) x₀ z α β = 2 ∂_α ∂_{β̄} (φ ∘ extChartAt.symm)(z)`. -/
private theorem chartHerm_realIDelDelBar {ι : Type*} (b : Basis ι ℂ E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (α β : ι) :
    chartHerm b (realIDelDelBar E φ) x₀ z α β =
      2 * wirtingerDel b α (wirtingerDelBar b β
        (fun y ↦ ((φ ((extChartAt 𝓘(ℝ, E) x₀).symm y) : ℝ) : ℂ))) z := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let f : E → ℝ := fun y ↦ φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)
  have hf_cd : ContDiffOn ℝ ∞ f (extChartAt 𝓘(ℝ, E) x₀).target := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀).symm y :=
      (contMDiffOn_extChartAt_symm x₀ y hy).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f y := (φ.contMDiff _).comp y h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).contDiffWithinAt
  have hf_at : ContDiffAt ℝ 2 f z :=
    ((hf_cd z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).of_le (by simp)
  have hhalf_eq (w : E) :
      (fun y ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realHalfDC E φ).val x₀ y (fun _ ↦ w)) =ᶠ[𝓝 z]
        fun y ↦ -(2 : ℝ)⁻¹ * fderiv ℝ f y (Complex.I • w) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with y hy
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (1 : ℕ∞)) x₀ y hy).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt one_ne_zero
    have hmd_φ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, E) x₀).symm y) :=
      (φ.contMDiff _).mdifferentiableAt (by simp)
    have hchain : mvfderiv 𝓘(ℝ, E) φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y (Complex.I • w)) =
        fderiv ℝ f y (Complex.I • w) := by
      have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ))
        (f := (extChartAt 𝓘(ℝ, E) x₀).symm) (g := φ) y hmd_φ hmd_symm
      rw [mfderiv_eq_fderiv] at h
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (Complex.I • w)) h.symm
    rw [RoughForm.inChartAt_apply]
    have hvec : (fun _ : Fin 1 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) y w) =
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (range 𝓘(ℝ, E)) y w] := by
      ext i; fin_cases i; rfl
    rw [hvec, realHalfDC_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_mfderivWithin_extChartAt_symm hy]
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    rw [hchain]
  have hhalf_diff :
      DifferentiableAt ℝ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realHalfDC E φ).val x₀) z := by
    have h := (realHalfDC E φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rw [(isOpen_extChartAt_target x₀).interior_eq] at h
    exact ((h z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt
      (by simp)
  have hddbar (u v : E) :
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realIDelDelBar E φ).val x₀ z ![u, v] =
        (2 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z v (Complex.I • u) -
          fderiv ℝ (fderiv ℝ f) z u (Complex.I • v)) := by
    have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
      rwa [(isOpen_extChartAt_target x₀).interior_eq]
    rw [realIDelDelBar_def, mextDerivₗ_apply,
      ((realHalfDC E φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hz_int,
      extDeriv_apply_pair_of_differentiableAt hhalf_diff]
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hderiv_apply (w dir : E) :
        fderiv ℝ (fun y ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realHalfDC E φ).val x₀ y (fun _ ↦ w))
            z dir =
          -(2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) z dir (Complex.I • w) := by
      have h1 : HasFDerivAt (fun y ↦ -(2 : ℝ)⁻¹ * fderiv ℝ f y (Complex.I • w))
          ((-(2 : ℝ)⁻¹) • ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)).comp
            (fderiv ℝ (fderiv ℝ f) z))) z :=
        ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)).hasFDerivAt.comp z
          hdf.hasFDerivAt).const_mul _
      rw [(h1.congr_of_eventuallyEq (hhalf_eq w)).fderiv]
      simp
    rw [hderiv_apply v u, hderiv_apply u v]; ring
  have hsym := hf_at.isSymmSndFDerivAt (by norm_num)
  have h1 := hddbar (b α) (Complex.I • b β)
  have h2 := hddbar (b α) (b β)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h1
  rw [chartHerm_apply, h1, h2, two_mul_wirtingerDel_wirtingerDelBar_ofReal b α β hf_at,
    hsym (Complex.I • b β) (Complex.I • b α), hsym (b α) (b β), hsym (b β) (Complex.I • b α)]
  push_cast; ring

end HolomorphicCharts

/-! ### Part 3: Global Monge–Ampère volume ratio `τ^n / σ^n` -/

namespace SmoothTwoForm.IsKahler

section MongeAmpereRatio

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [FiniteDimensional ℂ E] in
private lemma contDiffOn_finset_prod_complex {ι : Type*} (s : Finset ι)
    {f : ι → E → ℂ} {t : Set E} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) t) :
    ContDiffOn ℝ ∞ (fun z ↦ ∏ i ∈ s, f i z) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a s ha ih =>
    have hfun : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma det_inv_mul_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (h1 : H₁.PosDef) (h2 : H₂.PosDef) :
    0 < ((H₁⁻¹ * H₂).det).re ∧ ((H₁⁻¹ * H₂).det).im = 0 := by
  have h1_det_pos : 0 < H₁.det.re ∧ H₁.det.im = 0 := by
    have h := h1.det_pos
    exact ⟨(Complex.pos_iff.mp h).1, (Complex.pos_iff.mp h).2.symm⟩
  have h2_det_pos : 0 < H₂.det.re ∧ H₂.det.im = 0 := by
    have h := h2.det_pos
    exact ⟨(Complex.pos_iff.mp h).1, (Complex.pos_iff.mp h).2.symm⟩
  have h1_eq : H₁.det = (H₁.det.re : ℂ) := Complex.ext rfl (by simp [h1_det_pos.2])
  have h2_eq : H₂.det = (H₂.det.re : ℂ) := Complex.ext rfl (by simp [h2_det_pos.2])
  have hdet : (H₁⁻¹ * H₂).det = ((H₁.det.re⁻¹ * H₂.det.re : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    conv_lhs => rw [h1_eq, h2_eq]
    push_cast; ring
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (inv_pos.mpr h1_det_pos.1) h2_det_pos.1, rfl⟩

/-- The chart-independent smooth Monge–Ampère ratio `((H_σ⁻¹ H_τ).det).re` at `z` in chart `x₀`. -/
private lemma det_chartHerm_ratio_eq_of_coordChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hx₁ : (extChartAt 𝓘(ℝ, E) x₀).symm z ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    ((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det =
      ((chartHerm b σ x₁ (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)))⁻¹ *
        chartHerm b τ x₁ (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z))).det := by
  obtain ⟨hσc, hP_unit⟩ := chartHerm_coordChange b hσ.invariant hz hx₁
  obtain ⟨hτc, _⟩ := chartHerm_coordChange b hτ.invariant hz hx₁
  set P := LinearMap.toMatrix b b
    (fderiv ℂ (extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z).toLinearMap
  have hP_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
  have hPs_ne : (P.map star).det ≠ 0 := by
    have h : (P.map star).det = star P.det := by
      simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
    rw [h]; exact star_ne_zero.mpr hP_ne
  rw [hσc, hτc]
  simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
  field_simp [hP_ne, hPs_ne]

/-- The smooth strictly positive **Monge–Ampère volume ratio** `τ^n / σ^n` of two Kähler forms on a
complex manifold `M`. -/
private def mongeAmpereRatio (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  let b := Module.finBasis ℂ E
  ⟨fun x ↦ (((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det).re, by
    intro x₀
    let g : E → ℝ := fun z ↦ (((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det).re
    have hg_cd : ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) x₀).target := by
      intro z hz
      have hdet_cd (η : SmoothTwoForm 𝓘(ℝ, E) M) :
          ContDiffOn ℝ ∞ (fun y ↦ (chartHerm b η x₀ y).det) (extChartAt 𝓘(ℝ, E) x₀).target := by
        have hrew : (fun y ↦ (chartHerm b η x₀ y).det) =
            fun y ↦ ∑ p : Equiv.Perm (Fin (finrank ℂ E)),
              (Equiv.Perm.sign p : ℂ) * ∏ i, chartHerm b η x₀ y (p i) i := by
          funext y; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
        rw [hrew]
        exact ContDiffOn.sum fun p _ ↦ contDiffOn_const.mul
          (contDiffOn_finset_prod_complex Finset.univ fun i _ ↦
            contDiffOn_chartHerm_entry b η x₀ (p i) i)
      have hpos : (chartHerm b σ x₀ z).det ≠ 0 :=
        ((chartHerm_posDef b hσ x₀ hz).det_pos).ne'
      have hratio_cd : ContDiffWithinAt ℝ ∞
          (fun y ↦ ((chartHerm b σ x₀ y).det)⁻¹ * (chartHerm b τ x₀ y).det)
          (extChartAt 𝓘(ℝ, E) x₀).target z :=
        ((hdet_cd σ z hz).inv hpos).mul (hdet_cd τ z hz)
      have hre : ContDiffWithinAt ℝ ∞
          (fun y ↦ (((chartHerm b σ x₀ y).det)⁻¹ * (chartHerm b τ x₀ y).det).re)
          (extChartAt 𝓘(ℝ, E) x₀).target z :=
        Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt z hratio_cd
      exact hre.congr (fun y _ ↦ by
        simp [g, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']) (by
        simp [g, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'])
    have hg_at : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, E) x₀ x₀) :=
      (hg_cd _ (mem_extChartAt_target x₀)).contDiffAt (extChartAt_target_mem_nhds x₀)
    have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ g (extChartAt 𝓘(ℝ, E) x₀ x)) x₀ :=
      (contMDiffAt_iff_contDiffAt.mpr hg_at).comp x₀ (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    have heq := det_chartHerm_ratio_eq_of_coordChange b hσ hτ
      ((extChartAt 𝓘(ℝ, E) x₀).map_source hx) (by
        rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx]; exact mem_extChartAt_source x)
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx] at heq
    exact (congrArg Complex.re heq).symm⟩

/-- In any complex basis `b` and any preferred chart `x₀`, `mongeAmpereRatio hσ hτ` is given by
`Re(det(H_σ⁻¹ H_τ))`. -/
private theorem mongeAmpereRatio_inChart {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    mongeAmpereRatio hσ hτ ((extChartAt 𝓘(ℝ, E) x₀).symm z) =
      (((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det).re := by
  let b₀ := Module.finBasis ℂ E
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hchart := det_chartHerm_ratio_eq_of_coordChange b₀ hσ hτ hz
    (mem_extChartAt_source x)
  have hbasis : (((chartHerm b₀ σ x₀ z)⁻¹ * chartHerm b₀ τ x₀ z).det).re =
      (((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det).re := by
    let e : ι ≃ Fin (finrank ℂ E) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b])
    let b' : Basis (Fin (finrank ℂ E)) ℂ E := b.reindex e
    let A : E →L[ℂ] E := (b₀.equiv b' (Equiv.refl _)).toLinearMap.toContinuousLinearMap
    let P := LinearMap.toMatrix b₀ b₀ A.toLinearMap
    have hP_unit : IsUnit P := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hmul : LinearMap.toMatrix b₀ b₀
          (b₀.equiv b' (Equiv.refl _)).symm.toLinearMap * P = 1 := by
        rw [← LinearMap.toMatrix_comp b₀ b₀ b₀]
        have hcomp : (b₀.equiv b' (Equiv.refl _)).symm.toLinearMap.comp A.toLinearMap =
            LinearMap.id := by ext v; simp [A]
        rw [hcomp, LinearMap.toMatrix_id]
      have h := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h)
    have hA_eq (η : SmoothTwoForm 𝓘(ℝ, E) M)
        (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
        chartHerm b' η x₀ z = Pᵀ * chartHerm b₀ η x₀ z * P.map star := by
      have hpull : hermMatrixOfForm b' (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z) =
          hermMatrixOfForm b₀ ((RoughForm.inChartAt (I :=
              𝓘(ℝ, E)) η.val x₀ z).compContinuousLinearMap
            (A.restrictScalars ℝ)) := by
        ext α β
        rw [hermMatrixOfForm_apply, hermMatrixOfForm_apply]
        have hAb (γ : Fin (finrank ℂ E)) : A (b₀ γ) = b' γ := by simp [A]
        have h1 : ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z).compContinuousLinearMap
              (A.restrictScalars ℝ)) ![b₀ α, Complex.I • b₀ β] =
            RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z ![b' α, Complex.I • b' β] := by
          simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
            ContinuousLinearMap.coe_restrictScalars']
          congr 1; ext i; fin_cases i
          · simp [hAb]
          · simp [map_smul, hAb]
        have h2 : ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z).compContinuousLinearMap
              (A.restrictScalars ℝ)) ![b₀ α, b₀ β] =
            RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.val x₀ z ![b' α, b' β] := by
          simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
            ContinuousLinearMap.coe_restrictScalars']
          congr 1; ext i; fin_cases i <;> simp [hAb]
        rw [h1, h2]
      rw [chartHerm, hpull,
        hermMatrixOfForm_compCLM b₀ (TauCeti.inChartAt_invariant hinv x₀ hz) A]
      rfl
    have hP_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
    have hPs_ne : (P.map star).det ≠ 0 := by
      have h : (P.map star).det = star P.det := by
        simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
      rw [h]; exact star_ne_zero.mpr hP_ne
    have hdet_b' : ((chartHerm b' σ x₀ z)⁻¹ * chartHerm b' τ x₀ z).det =
        ((chartHerm b₀ σ x₀ z)⁻¹ * chartHerm b₀ τ x₀ z).det := by
      rw [hA_eq σ hσ.invariant, hA_eq τ hτ.invariant]
      simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
      field_simp [hP_ne, hPs_ne]
    have hdet_reindex : ((chartHerm b' σ x₀ z)⁻¹ * chartHerm b' τ x₀ z).det =
        ((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det := by
      have hre (η : SmoothTwoForm 𝓘(ℝ, E) M) :
          chartHerm b' η x₀ z = Matrix.reindex e e (chartHerm b η x₀ z) := by
        ext α β; simp [chartHerm_apply, b']
      rw [hre σ, hre τ, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
        Matrix.det_nonsing_inv, Matrix.det_reindex_self, Matrix.det_reindex_self]
    exact congrArg Complex.re (hdet_b'.symm.trans hdet_reindex)
  change (((chartHerm b₀ σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x)).det).re = _
  rw [← congrArg Complex.re hchart, hbasis]

private theorem mongeAmpereRatio_pos (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    0 < mongeAmpereRatio hσ hτ x := by
  let b := Module.finBasis ℂ E
  exact (det_inv_mul_pos_of_posDef (chartHerm_posDef b hσ x (mem_extChartAt_target x))
    (chartHerm_posDef b hτ x (mem_extChartAt_target x))).1

/-- Pointwise top-form identity `τ^n(x) = mongeAmpereRatio hσ hτ x • σ^n(x)`. -/
private theorem wedgePow_eq_mongeAmpereRatio_smul (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    (τ.wedgePow (finrank ℂ E)).val x =
      mongeAmpereRatio hσ hτ x • (σ.wedgePow (finrank ℂ E)).val x := by
  let b := Module.finBasis ℂ E
  rw [SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
  have h := wedgePow_eq_det_smul b (eval_I_smul_of_invariant hσ.invariant x)
    (fun v hv ↦ eval_I_smul_pos_of_tames hσ.tames x hv)
    (eval_I_smul_of_invariant hτ.invariant x)
  have hch (η : SmoothTwoForm 𝓘(ℝ, E) M) :
      chartHerm b η x (extChartAt 𝓘(ℝ, E) x x) = hermMatrixOfForm b (η.val x) := by
    rw [chartHerm, RoughForm.inChartAt_extChartAt_self]
  change (τ.val x).wedgePow (finrank ℂ E) =
    (((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det).re • (σ.val x).wedgePow (finrank ℂ E)
  rw [hch σ, hch τ]
  exact h

private theorem mongeAmpereRatio_self (hσ : σ.IsKahlerForm E) :
    mongeAmpereRatio hσ hσ = ContMDiffMap.const 1 := by
  ext x
  let b := Module.finBasis ℂ E
  change (((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det).re = 1
  have hdet_ne : (chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det ≠ 0 :=
    ((chartHerm_posDef b hσ x (mem_extChartAt_target x)).det_pos).ne'
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.det_one, Complex.one_re]

end MongeAmpereRatio

end SmoothTwoForm.IsKahler

end TauCeti

end
end KahlerCharts

section KahlerRicciFormula
noncomputable section



open Bundle FiberBundle VectorField CovariantDerivative Manifold Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold Matrix
  ComplexOrder

namespace TauCeti
namespace SmoothTwoForm.IsKahler

/-! ### Part 1: Real basis of a complex basis and trace of `ℂ`-linear maps -/

section ComplexRealBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real basis `(b α, i • b α)` of a finite-dimensional complex vector space `E` associated
to a complex basis `b : Basis ι ℂ E`. -/
private def realBasisOfComplex {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) : Basis (ι × Fin 2) ℝ E :=
  let e : E ≃ₗ[ℝ] (ι × Fin 2 → ℝ) :=
    { toFun := fun v p ↦ if p.2 = 0 then (b.repr v p.1).re else (b.repr v p.1).im
      map_add' := fun u v ↦ by
        ext p; by_cases hp : p.2 = 0 <;> simp [hp]
      map_smul' := fun r v ↦ by
        ext p; by_cases hp : p.2 = 0 <;> simp [hp, ← Complex.coe_smul]
      invFun := fun f ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm fun α ↦
        ⟨f (α, 0), f (α, 1)⟩)
      left_inv := fun v ↦ by
        apply b.repr.injective
        ext α
        apply Complex.ext <;> simp
      right_inv := fun f ↦ by
        ext ⟨α, j⟩
        fin_cases j <;> simp }
  Basis.ofEquivFun e

@[simp]
private theorem realBasisOfComplex_repr_zero {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    (v : E) (α : ι) :
    (realBasisOfComplex b).repr v (α, 0) = (b.repr v α).re := by
  simp [realBasisOfComplex]

@[simp]
private theorem realBasisOfComplex_repr_one {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    (v : E) (α : ι) :
    (realBasisOfComplex b).repr v (α, 1) = (b.repr v α).im := by
  simp [realBasisOfComplex]

@[simp]
private theorem realBasisOfComplex_apply_zero {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (α : ι) :
    realBasisOfComplex b (α, 0) = b α := by
  apply (realBasisOfComplex b).repr.injective
  ext ⟨β, j⟩
  by_cases hαβ : α = β <;> fin_cases j <;> simp [hαβ]

@[simp]
private theorem realBasisOfComplex_apply_one {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (α : ι) :
    realBasisOfComplex b (α, 1) = Complex.I • b α := by
  apply (realBasisOfComplex b).repr.injective
  ext ⟨β, j⟩
  by_cases hαβ : α = β <;> fin_cases j <;> simp [hαβ]

/-- The real trace of an `ℝ`-linear endomorphism commuting with `Complex.I • ·` equals twice the
real part of its complex trace. -/
private theorem realTrace_eq_two_mul_re_complexTrace {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    (T : E →ₗ[ℝ] E) (hT : ∀ v, T (Complex.I • v) = Complex.I • T v) :
    ∑ p : ι × Fin 2, (realBasisOfComplex b).repr (T (realBasisOfComplex b p)) p =
      2 * (∑ α : ι, b.repr (T (b α)) α).re := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, realBasisOfComplex_apply_zero, realBasisOfComplex_apply_one,
    realBasisOfComplex_repr_zero, realBasisOfComplex_repr_one, hT, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Complex.I_mul_im, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

end ComplexRealBasis

/-! ### Part 2: Kähler Christoffel `ℂ`-bilinearity and chart Ricci formula -/

section KahlerCoordinateGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Equipping `M` with a `RiemannianBundle` whose inner product is `σ(u, J_M v)` makes the
canonical complex structure `ofComplexManifold E M` a Kähler structure (`∇ J_M = 0`). -/
private theorem isKahlerStructure_of_inner_eq
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hH : J.IsRiemannianHermitian := by
    intro x u v
    rw [hg, hg, SmoothTwoForm.invariant_iff.mp hσ.invariant x u (J x v)]
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero]
  refine ⟨hH, ?_, SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold⟩
  have hfund : J.fundamentalTwoForm = σ := by
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [hH.fundamentalTwoForm_eval₂_eq, hg]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u v
  rw [hfund]
  exact hσ.isClosed

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The tangent trivialization inverse at `x₀` applied to `(y, w)` equals `tangentCoordChange`. -/
private theorem trivializationAt_symm_eq_tangentCoordChange (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (w : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y w =
      tangentCoordChange 𝓘(ℝ, E) x₀ y y w := by
  have hbase : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_apply (R := ℝ) hbase,
    TangentBundle.symmL_trivializationAt_eq_core (by simpa using hy),
    tangentBundleCore_coordChange]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- On a complex manifold, the tangent trivialization inverse `e.symm y` intertwines `I • ·` with
`ofComplexManifold E M y`. -/
private theorem trivializationAt_symm_smul_I (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • v) =
      SmoothAlmostComplexStructure.ofComplexManifold E M y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v) := by
  have hy_inter : y ∈ (chartAt E x₀).source ∩ (chartAt E y).source :=
    ⟨by simpa using hy, mem_chart_source E y⟩
  have hsmul : tangentCoordChange 𝓘(ℝ, E) x₀ y y (Complex.I • v) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y v := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      𝓘(ℂ, E).tangentCoordChange_smul ℝ hy_inter Complex.I v
  rw [trivializationAt_symm_eq_tangentCoordChange x₀ hy (Complex.I • v),
    trivializationAt_symm_eq_tangentCoordChange x₀ hy v, hsmul]
  exact (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y _).symm

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- For a Kähler metric, the chart metric `G(z)` of `ofRiemannianBundle` equals
`inChartAt σ.1 x₀ z ![·, I • ·]`. -/
private theorem chartMetric_eq_inChartAt_I
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (u v : E) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀
        (extChartAt 𝓘(ℝ, E) x₀ y) u v =
      RoughForm.inChartAt (I :=
          𝓘(ℝ, E)) σ.val x₀ (extChartAt 𝓘(ℝ, E) x₀ y) ![u, Complex.I • v] := by
  rw [ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hy,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, hg,
    ← trivializationAt_symm_smul_I x₀ hy v,
    SmoothBundleForm.eval₂_apply σ y,
    RoughForm.inChartAt_chart_apply _ x₀ hy]
  congr 1
  ext i; fin_cases i
  · exact trivializationAt_symm_eq_tangentCoordChange x₀ hy u
  · exact trivializationAt_symm_eq_tangentCoordChange x₀ hy (Complex.I • v)

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- For a Kähler metric, the Hermitian chart matrix `H_{α β}(z)` is expressed in terms of the
Riemannian chart metric `G(z)` as `G(z)(b α, b β) + I * G(z)(b α, I • b β)`. -/
private theorem chartHerm_eq_chartMetric
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} (b : Basis ι ℂ E) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (α β : ι) :
    chartHerm b σ x₀ z α β =
      ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z
          (b α) (b β) : ℂ) +
        Complex.I *
          ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z
            (b α) (Complex.I • b β) : ℂ) := by
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  rw [← hz_eq, chartHerm_apply, chartMetric_eq_inChartAt_I hg x₀ hy (b α) (b β),
    chartMetric_eq_inChartAt_I hg x₀ hy (b α) (Complex.I • b β)]
  have hII : Complex.I • (Complex.I • b β) = -(b β) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hneg : RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.val x₀ (extChartAt 𝓘(ℝ, E) x₀ y)
      ![b α, -(b β)] =
      -(RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.val x₀ (extChartAt 𝓘(ℝ, E) x₀ y) ![b α, b β]) := by
    have h1 : (![b α, -(b β)] : Fin 2 → E) = Function.update ![b α, b β] 1 (-(b β)) := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update (![b α, b β] : Fin 2 → E) 1 (b β) = ![b α, b β] := by
      ext i; fin_cases i <;> rfl
    rw [h1]
    exact ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.val x₀
      (extChartAt 𝓘(ℝ, E) x₀ y)).toAlternatingMap.map_update_neg ![b α, b β] 1 (b β)).trans
      (by rw [h2]; rfl)
  rw [hII, hneg]
  push_cast
  ring

omit [T2Space M] in
private lemma christoffelMap_smul_I_left
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (bℝ : Basis ι ℝ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap bℝ ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
      (s := e.baseSet))
    Γ y (Complex.I • v) u = Complex.I • Γ y v u := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hJ := isKahlerStructure_of_inner_eq hσ hg
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hsymm_eq : (fun z ↦ J z (e.symm z v)) =ᶠ[𝓝 y] fun z ↦ e.symm z (Complex.I • v) := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with z hz
    exact (trivializationAt_symm_smul_I x₀ hz v).symm
  have hV_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) z (e.symm z v)) y :=
    ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) v).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hcovJ : cov (fun z ↦ J z (e.symm z v)) y (e.symm y u) =
      J y (cov (fun z ↦ e.symm z v) y (e.symm y u)) := by
    have h0 := hJ.leviCivita_hom_eq_zero y (e.symm y u) (e.symm y v)
    rw [cov.hom_apply cov (J.toEndomorphism.contMDiff.mdifferentiableAt (x := y) (by simp))
      hV_mdiff (e.symm y u)] at h0
    exact sub_eq_zero.mp h0
  have hVI_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) z (e.symm z (Complex.I • v))) y :=
    ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) (Complex.I • v)).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hJV_mdiff := hVI_mdiff.congr_of_eventuallyEq
    (hsymm_eq.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz)
  have hcongr := congrArg (fun L ↦ L (e.symm y u))
    (hcov.congr_of_eventuallyEq hJV_mdiff hVI_mdiff (e.open_baseSet.mem_nhds hbase) hsymm_eq)
  rw [hcongr,
    covariantDerivative_symm_apply_symm bℝ hcov hbase,
    covariantDerivative_symm_apply_symm bℝ hcov hbase,
    ← trivializationAt_symm_smul_I x₀ hy] at hcovJ
  have h1 := congrArg (fun w : TangentSpace 𝓘(ℝ, E) y ↦ (e ⟨y, w⟩).2) hcovJ
  simpa only [e, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hbase] using h1

omit [T2Space M] in
/-- **Kähler Christoffel `ℂ`-bilinearity**: in any holomorphic chart, the Christoffel map
`Γ y : E →L[ℝ] E →L[ℝ] E` of the Levi-Civita connection commutes with `Complex.I • ·` in both
arguments. -/
private theorem christoffelMap_smul_I
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (bℝ : Basis ι ℝ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap bℝ ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
      (s := e.baseSet))
    Γ y (Complex.I • v) u = Complex.I • Γ y v u ∧
      Γ y v (Complex.I • u) = Complex.I • Γ y v u := by
  refine ⟨christoffelMap_smul_I_left hσ hg bℝ x₀ hy v u, ?_⟩
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have htf : (leviCivitaConnection 𝓘(ℝ, E) M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
  rw [christoffelMap_comm htf bℝ x₀ hy v (Complex.I • u),
    christoffelMap_smul_I_left hσ hg bℝ x₀ hy u v,
    christoffelMap_comm htf bℝ x₀ hy u v]

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Directional derivative of `F : M → V` in direction `e.symm y u` equals the Euclidean Fréchet
derivative of `F ∘ (extChartAt x₀).symm` at `extChartAt x₀ y` in direction `u`. -/
private theorem mvfderiv_symm_eq_fderiv_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) {F : M → V}
    (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F y) (u : E) :
    mvfderiv 𝓘(ℝ, E) F y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u) =
      fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y) u := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : extChartAt 𝓘(ℝ, E) x₀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₀ y) :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hcomp_diff : DifferentiableAt ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀ y) := by
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (extChartAt 𝓘(ℝ, E) x₀ y) :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) x₀).contMDiffAt hz_nhds).mdifferentiableAt
        one_ne_zero
    have hFy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F
        ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ y)) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact mdifferentiableAt_iff_differentiableAt.mp (hFy.comp _ hsymm)
  have hloc : F =ᶠ[𝓝 y] (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘ extChartAt 𝓘(ℝ, E) x₀ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with y' hy'
    dsimp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy']
  have hchart : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hy)
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F y =
      (fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y) :=
    (((hcomp_diff.hasFDerivAt.hasMFDerivAt).comp y hchart.hasMFDerivAt).congr_of_eventuallyEq
      hloc).mfderiv
  have hφ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (e.symm y u) = u := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hy),
      ← e.symmL_apply (R := ℝ) hbase]
    exact e.continuousLinearMapAt_symmL hbase u
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F y (e.symm y u) = _
  rw [hmf]
  change fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (e.symm y u)) = _
  rw [hφ]

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Pointwise `I`-invariance of a `J_M`-invariant smooth two-form on model space vectors. -/
private theorem eval_I_smul_eq_of_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) (u v : E) :
    (η.val x) ![Complex.I • u, Complex.I • v] = (η.val x) ![u, v] := by
  have h := SmoothTwoForm.invariant_iff.mp hinv x u v
  have hL : η.eval₂ x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      (η.val x) ![Complex.I • u, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply η x]
    congr 1; ext i; fin_cases i
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  exact hL.symm.trans (h.trans (SmoothBundleForm.eval₂_apply η x u v))

omit [T2Space M] in
/-- Smoothness (`C^2`) of `z ↦ (Real.log (chartHerm b η x₀ z).det.re : ℂ)` on the chart target. -/
private theorem contDiffAt_log_det_chartHerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) {η : SmoothTwoForm 𝓘(ℝ, E) M} (hη : η.IsKahlerForm E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffAt ℝ 2 (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ)) z := by
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hdet_c : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b η x₀ w).det)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    have hdet_fn : (fun w ↦ (chartHerm b η x₀ w).det) =
        fun w ↦ ∑ p : Equiv.Perm ι, (Equiv.Perm.sign p : ℂ) *
          ∏ i, chartHerm b η x₀ w (p i) i := by
      funext w; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet_fn]
    refine ContDiffOn.sum fun p _ ↦ ContDiffOn.mul contDiffOn_const ?_
    have hprod : ∀ (s : Finset ι), ContDiffOn ℝ ∞
        (fun w ↦ ∏ i ∈ s, chartHerm b η x₀ w (p i) i) (extChartAt 𝓘(ℝ, E) x₀).target := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using (contDiffOn_const (c := (1 : ℂ)))
      | cons a s' ha ih =>
        simpa only [Finset.prod_cons] using
          (contDiffOn_chartHerm_entry b η x₀ (p a) a).mul ih
    exact hprod Finset.univ
  have hre_c : ContDiffAt ℝ 2 (fun w ↦ (chartHerm b η x₀ w).det.re) z :=
    ((Complex.reCLM.contDiff.comp_contDiffOn hdet_c).contDiffAt hz_nhds).of_le (by simp)
  have hpos : 0 < (chartHerm b η x₀ z).det.re :=
    (Complex.pos_iff.mp (chartHerm_posDef b hη x₀ hz).det_pos).1
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (chartHerm b η x₀ w).det.re) z :=
    hre_c.log hpos.ne'
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z hlog

/-- Sesquilinear pairing of the chart metric `G(z)`: `h_z(u, v) = G(z) u v + I * G(z) u (I • v)`. -/
private def chartSesq (G : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : ℂ :=
  (G u v : ℂ) + Complex.I * (G u (Complex.I • v) : ℂ)

omit [FiniteDimensional ℂ E] in
private lemma chartSesq_I_smul_left {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG_inv : ∀ u v, G (Complex.I • u) (Complex.I • v) = G u v) (u v : E) :
    chartSesq G (Complex.I • u) v = Complex.I * chartSesq G u v := by
  have h1 : G (Complex.I • u) v = -(G u (Complex.I • v)) := by
    have h := hG_inv u (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    linarith
  simp only [chartSesq, h1, hG_inv]; push_cast; ring_nf; simp [Complex.I_sq]

omit [FiniteDimensional ℂ E] in
private lemma chartSesq_I_smul_right {G : E →L[ℝ] E →L[ℝ] ℝ} (u v : E) :
    chartSesq G u (Complex.I • v) = -Complex.I * chartSesq G u v := by
  simp only [chartSesq, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  push_cast; ring_nf; simp [Complex.I_sq]

omit [FiniteDimensional ℂ E] in
private lemma chartSesq_sum_left {ι : Type*} [Fintype ι] {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG_inv : ∀ u v, G (Complex.I • u) (Complex.I • v) = G u v)
    (b : Basis ι ℂ E) (u v : E) :
    chartSesq G u v = ∑ k : ι, b.repr u k * chartSesq G (b k) v := by
  have hadd (u₁ u₂ : E) : chartSesq G (u₁ + u₂) v = chartSesq G u₁ v + chartSesq G u₂ v := by
    simp only [chartSesq, map_add, add_apply]; push_cast; ring
  have hsmul (c : ℂ) (w : E) : chartSesq G (c • w) v = c * chartSesq G w v := by
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hsm : c • w = c.re • w + c.im • (Complex.I • w) := by
      conv_lhs => rw [hc]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hreal (r : ℝ) (w' : E) : chartSesq G (r • w') v = (r : ℂ) * chartSesq G w' v := by
      simp only [chartSesq, map_smul, smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsm, hadd, hreal, hreal, chartSesq_I_smul_left hG_inv]
    conv_rhs => rw [hc]
    ring
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ chartSesq G w v, map_add' := hadd, map_smul' := hsmul }
  change L u = ∑ k : ι, b.repr u k * L (b k)
  conv_lhs => rw [← b.sum_repr u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

omit [T2Space M] in
/-- **Complex metric compatibility**: for a Kähler metric,
`∂_γ H_{α β}(z) = ∑ k, Γ^k_{γ α}(z) * H_{k β}(z)`. -/
private lemma wirtingerDel_chartHerm_eq_sum_christoffel
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (γ α β : ι) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap (realBasisOfComplex b)
      ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn (s := e.baseSet))
    wirtingerDel b γ (fun w ↦ chartHerm b σ x₀ w α β) (extChartAt 𝓘(ℝ, E) x₀ y) =
      ∑ k : ι, b.repr (Γ y (b α) (b γ)) k * chartHerm b σ x₀ (extChartAt 𝓘(ℝ, E) x₀ y) k β := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let bℝ := realBasisOfComplex b
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap bℝ hcov
  let gnd := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hint : z ∈ interior (Set.range (𝓘(ℝ, E))) := by simp [modelWithCornersSelf_coe]
  have hLC :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      𝓘(ℝ, E) M
  have hG_diff : DifferentiableAt ℝ (gnd.chartMetric x₀) z :=
    ((gnd.contDiffOn_chartMetric x₀).contDiffAt hz_nhds).differentiableAt (by simp)
  have hev_diff (u v : E) : DifferentiableAt ℝ (fun w ↦ gnd.chartMetric x₀ w u v) z :=
    ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).differentiableAt.comp z hG_diff
  have hev_fderiv (u v d : E) :
      fderiv ℝ (fun w ↦ gnd.chartMetric x₀ w u v) z d =
        fderiv ℝ (gnd.chartMetric x₀) z d u v := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L d) (ev.hasFDerivAt.comp z hG_diff.hasFDerivAt).fderiv
  have hH_eq : (fun w ↦ chartHerm b σ x₀ w α β) =ᶠ[𝓝 z]
      fun w ↦ (gnd.chartMetric x₀ w (b α) (b β) : ℂ) +
        Complex.I * (gnd.chartMetric x₀ w (b α) (Complex.I • b β) : ℂ) := by
    filter_upwards [hz_nhds] with w hw
    exact chartHerm_eq_chartMetric hg b x₀ hw α β
  have hfderiv_H (d : E) :
      fderiv ℝ (fun w ↦ chartHerm b σ x₀ w α β) z d =
        chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) d) (b β) +
          chartSesq (gnd.chartMetric x₀ z) (b α) (Γ y (b β) d) := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z (hev_diff (b α) (b β)).hasFDerivAt
    let mulI : ℝ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
    have h2 := mulI.hasFDerivAt.comp z (hev_diff (b α) (Complex.I • b β)).hasFDerivAt
    have hd := congrArg (fun L : E →L[ℝ] ℂ ↦ L d) ((h1.add h2).congr_of_eventuallyEq hH_eq).fderiv
    simp only [add_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, mulI,
      ContinuousLinearMap.mul_apply', hev_fderiv] at hd
    rw [hd, hLC.isMetricCompatible.fderiv_chartMetric_apply bℝ hy hint d (b α) (b β),
      hLC.isMetricCompatible.fderiv_chartMetric_apply bℝ hy hint d (b α) (Complex.I • b β),
      (christoffelMap_smul_I hσ hg bℝ x₀ hy (b β) d).1]
    simp only [chartSesq]; push_cast; ring
  have hG_inv (u v : E) :
      gnd.chartMetric x₀ z (Complex.I • u) (Complex.I • v) = gnd.chartMetric x₀ z u v := by
    rw [chartMetric_eq_inChartAt_I hg x₀ hy, chartMetric_eq_inChartAt_I hg x₀ hy]
    exact inChartAt_invariant hσ.invariant x₀ hz u (Complex.I • v)
  rw [wirtingerDel_def, hfderiv_H (b γ), hfderiv_H (Complex.I • b γ),
    (christoffelMap_smul_I hσ hg bℝ x₀ hy (b α) (b γ)).2,
    (christoffelMap_smul_I hσ hg bℝ x₀ hy (b β) (b γ)).2,
    chartSesq_I_smul_left hG_inv, chartSesq_I_smul_right]
  have hcancel :
      (2 : ℂ)⁻¹ *
        (chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) (b γ)) (b β) +
            chartSesq (gnd.chartMetric x₀ z) (b α) (Γ y (b β) (b γ)) -
          Complex.I *
            (Complex.I * chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) (b γ)) (b β) +
              -Complex.I * chartSesq (gnd.chartMetric x₀ z) (b α) (Γ y (b β) (b γ)))) =
      chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) (b γ)) (b β) := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [hcancel, chartSesq_sum_left hG_inv b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chartHerm_eq_chartMetric hg b x₀ hz k β]
  rfl

omit [T2Space M] in
/-- **Jacobi trace identity for Kähler Christoffel symbols**:
`∑ α, Γ^α_{γ α}(z) = ∂_γ log((det H_σ).re)`. -/
private lemma sum_christoffel_diag_eq_wirtingerDel_log_det
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (γ : ι) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap (realBasisOfComplex b)
      ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn (s := e.baseSet))
    ∑ α : ι, b.repr (Γ y (b γ) (b α)) α =
      wirtingerDel b γ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))
        (extChartAt 𝓘(ℝ, E) x₀ y) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let Γ := christoffelMap (realBasisOfComplex b)
    ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn (s := e.baseSet))
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hH_diff (i j : ι) : DifferentiableAt ℝ (fun w ↦ chartHerm b σ x₀ w i j) z :=
    ((contDiffOn_chartHerm_entry b σ x₀ i j).contDiffAt hz_nhds).differentiableAt (by simp)
  have hdet_re : ∀ᶠ w in 𝓝 z, (chartHerm b σ x₀ w).det.im = 0 := by
    filter_upwards [hz_nhds] with w hw
    exact (Complex.pos_iff.mp (chartHerm_posDef b hσ x₀ hw).det_pos).2.symm
  have hdet_pos : 0 < (chartHerm b σ x₀ z).det.re :=
    (Complex.pos_iff.mp (chartHerm_posDef b hσ x₀ hz).det_pos).1
  rw [wirtingerDel_log_det_re b γ hH_diff hdet_re hdet_pos]
  have hH_unit : IsUnit (chartHerm b σ x₀ z).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith
  have hH_mul_inv : chartHerm b σ x₀ z * (chartHerm b σ x₀ z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hH_unit
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have htf : (leviCivitaConnection 𝓘(ℝ, E) M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero (leviCivitaConnection 𝓘(ℝ, E) M)).2
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
  calc
    ∑ α : ι, b.repr (Γ y (b γ) (b α)) α
        = ∑ α : ι, ∑ k : ι, b.repr (Γ y (b α) (b γ)) k *
            (chartHerm b σ x₀ z * (chartHerm b σ x₀ z)⁻¹) k α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hH_mul_inv]
          simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [christoffelMap_comm htf (realBasisOfComplex b) x₀ hy (b γ) (b α)]
    _ = ∑ α : ι, ∑ k : ι, b.repr (Γ y (b α) (b γ)) k *
          ∑ β : ι, chartHerm b σ x₀ z k β * (chartHerm b σ x₀ z)⁻¹ β α := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply]
    _ = ∑ α : ι, ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
          ∑ k : ι, b.repr (Γ y (b α) (b γ)) k * chartHerm b σ x₀ z k β := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ α : ι, ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
          wirtingerDel b γ (fun w ↦ chartHerm b σ x₀ w α β) z := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [wirtingerDel_chartHerm_eq_sum_christoffel hσ hg b x₀ hy γ α β]

/-- **Chart Ricci tensor formula for a Kähler manifold**:
`Ric(e.symm y (b γ), e.symm y (b δ)) = (-2 ∂_γ ∂_{\bar δ} log((det H_σ).re)).re` and
`-Ric(e.symm y (I • b γ), e.symm y (b δ)) = (-2 ∂_γ ∂_{\bar δ} log((det H_σ).re)).im`. -/
private lemma ricciTensor_symm_eq_wirtinger
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (γ δ : ι) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let cov := leviCivitaConnection 𝓘(ℝ, E) M
    let Z : ℂ := -2 * wirtingerDel b γ
      (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ)))
      (extChartAt 𝓘(ℝ, E) x₀ y)
    cov.ricciTensor y (e.symm y (b γ)) (e.symm y (b δ)) = Z.re ∧
      -(cov.ricciTensor y (e.symm y (Complex.I • b γ)) (e.symm y (b δ))) = Z.im := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let bℝ := realBasisOfComplex b
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap bℝ hcov
  let Γc : E → E →L[ℝ] E →L[ℝ] E := Γ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hJ := isKahlerStructure_of_inner_eq hσ hg
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hΓ_cont : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ Γ e.baseSet :=
    contMDiffOn_christoffelMap_leviCivitaConnection (I := 𝓘(ℝ, E)) (n := ∞) (m := ∞) (k := ∞)
      (e := e) bℝ (by simp) (by simp)
  have hΓ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ y :=
    (hΓ_cont.contMDiffAt (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hΓc_diff : DifferentiableAt ℝ Γc z := by
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) x₀).contMDiffAt hz_nhds).mdifferentiableAt
        one_ne_zero
    have hΓy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ
        ((extChartAt 𝓘(ℝ, E) x₀).symm z) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact mdifferentiableAt_iff_differentiableAt.mp (hΓy.comp z hsymm)
  have hfd_eval (v a d : E) :
      fderiv ℝ (fun w ↦ Γc w v a) z d = fderiv ℝ Γc z d v a := by
    let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E a).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v)
    exact congrArg (fun L : E →L[ℝ] E ↦ L d) (ev.hasFDerivAt.comp z hΓc_diff.hasFDerivAt).fderiv
  have hfd_I_helper (v a v' a' d : E)
      (heq : (fun w ↦ Γc w v' a') =ᶠ[𝓝 z] fun w ↦ Complex.I • Γc w v a) :
      fderiv ℝ Γc z d v' a' = Complex.I • fderiv ℝ Γc z d v a := by
    rw [← hfd_eval v' a' d, ← hfd_eval v a d]
    let smI : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    have hdiff : DifferentiableAt ℝ (fun w ↦ Γc w v a) z :=
      ((ContinuousLinearMap.apply ℝ E a).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v)).differentiableAt.comp z hΓc_diff
    have h := (smI.hasFDerivAt.comp z hdiff.hasFDerivAt).congr_of_eventuallyEq heq
    simpa [smI] using congrArg (fun L : E →L[ℝ] E ↦ L d) h.fderiv
  have hfd_I_left (d v a : E) :
      fderiv ℝ Γc z d (Complex.I • v) a = Complex.I • fderiv ℝ Γc z d v a :=
    hfd_I_helper v a (Complex.I • v) a d (by
      filter_upwards [hz_nhds] with w hw
      exact (christoffelMap_smul_I hσ hg bℝ x₀ ((extChartAt 𝓘(ℝ, E) x₀).map_target hw) v a).1)
  have hfd_I_right (d v a : E) :
      fderiv ℝ Γc z d v (Complex.I • a) = Complex.I • fderiv ℝ Γc z d v a :=
    hfd_I_helper v a v (Complex.I • a) d (by
      filter_upwards [hz_nhds] with w hw
      exact (christoffelMap_smul_I hσ hg bℝ x₀ ((extChartAt 𝓘(ℝ, E) x₀).map_target hw) v a).2)
  let T (u v : E) : E →ₗ[ℝ] E :=
    { toFun := fun a ↦ -(fderiv ℝ Γc z u v a + Complex.I • fderiv ℝ Γc z (Complex.I • u) v a)
      map_add' := fun a₁ a₂ ↦ by simp [map_add, smul_add]; abel
      map_smul' := fun r a ↦ by
        simp only [map_smul, RingHom.id_apply, smul_add, smul_neg]; rw [smul_comm] }
  have hT_I (u v a : E) : T u v (Complex.I • a) = Complex.I • T u v a := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hfd_I_right, smul_neg, smul_add]
  have hRic_eq (u v : E) :
      cov.ricciTensor y (e.symm y u) (e.symm y v) =
        (∑ α : ι, b.repr (T u v (b α)) α).re := by
    have hinv : cov.ricciTensor y (e.symm y (Complex.I • u)) (e.symm y (Complex.I • v)) =
        cov.ricciTensor y (e.symm y u) (e.symm y v) := by
      rw [trivializationAt_symm_smul_I x₀ hy u, trivializationAt_symm_smul_I x₀ hy v]
      exact hJ.ricciTensor_apply_apply y _ _
    have h2 : 2 * cov.ricciTensor y (e.symm y u) (e.symm y v) =
        cov.ricciTensor y (e.symm y u) (e.symm y v) +
          cov.ricciTensor y (e.symm y (Complex.I • u)) (e.symm y (Complex.I • v)) := by linarith
    conv_rhs at h2 =>
      rw [cov.ricciTensor_eq_sum y (e.basisAt bℝ hbase),
        cov.ricciTensor_eq_sum y (e.basisAt bℝ hbase), ← Finset.sum_add_distrib]
    have hsum_eq : ∑ p : ι × Fin 2,
        ((e.basisAt bℝ hbase).repr
            (cov.curvatureTensor y (e.basisAt bℝ hbase p) (e.symm y u) (e.symm y v)) p +
          (e.basisAt bℝ hbase).repr
            (cov.curvatureTensor y (e.basisAt bℝ hbase p)
              (e.symm y (Complex.I • u)) (e.symm y (Complex.I • v))) p) =
        ∑ p : ι × Fin 2, bℝ.repr (T u v (bℝ p)) p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hbp : e.basisAt bℝ hbase p = e.symm y (bℝ p) := by
        rw [TauCeti.Manifold.basisAt_apply, e.symmL_apply hbase]
      rw [hbp, curvatureTensor_symm_trivializationAt cov bℝ x₀ hy,
        curvatureTensor_symm_trivializationAt cov bℝ x₀ hy]
      have hrepr (w : E) : (e.basisAt bℝ hbase).repr (e.symm y w) p = bℝ.repr w p := by
        have h1 : e.symm y w = ∑ q, bℝ.repr w q • e.basisAt bℝ hbase q := by
          conv_lhs => rw [← bℝ.sum_repr w]
          rw [← e.symmL_apply (R := ℝ) hbase, map_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by
            rw [map_smul, TauCeti.Manifold.basisAt_apply]
        change (e.basisAt bℝ hbase).coord p (e.symm y w) = bℝ.repr w p
        rw [h1, map_sum]
        simp [Basis.coord_apply, Finsupp.single_apply]
      rw [hrepr, hrepr, ← add_apply, ← map_add]
      congr 2
      have hmv (d : E) : mvfderiv 𝓘(ℝ, E) Γ y (e.symm y d) = fderiv ℝ Γc z d :=
        mvfderiv_symm_eq_fderiv_comp_symm x₀ hy hΓ_mdiff d
      have hmv' (d : E) :
          mvfderiv 𝓘(ℝ, E)
              (christoffelMap bℝ (cov.isCovariantDerivativeOn (s := e.baseSet))) y
              ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y d) =
            fderiv ℝ Γc z d := hmv d
      simp_rw [hmv']
      have hII_v (w : E) : Complex.I • (Complex.I • w) = -w := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      have h1 : fderiv ℝ Γc z (bℝ p) (Complex.I • v) (Complex.I • u) =
          -(fderiv ℝ Γc z (bℝ p) v u) := by rw [hfd_I_left, hfd_I_right, hII_v]
      have h2' : fderiv ℝ Γc z (Complex.I • u) (Complex.I • v) (bℝ p) =
          Complex.I • fderiv ℝ Γc z (Complex.I • u) v (bℝ p) := hfd_I_left _ _ _
      have h3 : Γ y (Γ y (Complex.I • v) (Complex.I • u)) (bℝ p) =
          -(Γ y (Γ y v u) (bℝ p)) := by
        rw [(christoffelMap_smul_I hσ hg bℝ x₀ hy v (Complex.I • u)).1,
          (christoffelMap_smul_I hσ hg bℝ x₀ hy v u).2, hII_v, map_neg, neg_apply]
      have h4 : Γ y (Γ y (Complex.I • v) (bℝ p)) (Complex.I • u) =
          -(Γ y (Γ y v (bℝ p)) u) := by
        rw [(christoffelMap_smul_I hσ hg bℝ x₀ hy v (bℝ p)).1,
          (christoffelMap_smul_I hσ hg bℝ x₀ hy (Γ y v (bℝ p)) (Complex.I • u)).1,
          (christoffelMap_smul_I hσ hg bℝ x₀ hy (Γ y v (bℝ p)) u).2, hII_v]
      change (fderiv ℝ Γc z (bℝ p) v u - fderiv ℝ Γc z u v (bℝ p) +
          Γ y (Γ y v u) (bℝ p) - Γ y (Γ y v (bℝ p)) u) +
        (fderiv ℝ Γc z (bℝ p) (Complex.I • v) (Complex.I • u) -
          fderiv ℝ Γc z (Complex.I • u) (Complex.I • v) (bℝ p) +
          Γ y (Γ y (Complex.I • v) (Complex.I • u)) (bℝ p) -
          Γ y (Γ y (Complex.I • v) (bℝ p)) (Complex.I • u)) =
        -(fderiv ℝ Γc z u v (bℝ p) + Complex.I • fderiv ℝ Γc z (Complex.I • u) v (bℝ p))
      rw [h1, h2', h3, h4]; abel
    rw [hsum_eq, realTrace_eq_two_mul_re_complexTrace b (T u v) (hT_I u v)] at h2
    linarith
  have htrace : ∑ α : ι, b.repr (T (b δ) (b γ) (b α)) α =
      -2 * wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
    let g_fn (α : ι) (w : E) : ℂ := b.repr (Γc w (b γ) (b α)) α
    have hg_diff (α : ι) : DifferentiableAt ℝ (g_fn α) z := by
      let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
        (ContinuousLinearMap.apply ℝ E (b α)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (b γ))
      let coord : E →L[ℝ] ℂ := ((b.coord α).restrictScalars ℝ).toContinuousLinearMap
      exact (coord.comp ev).differentiableAt.comp z hΓc_diff
    have hterm (α : ι) :
        b.repr (T (b δ) (b γ) (b α)) α = -2 * wirtingerDelBar b δ (g_fn α) z := by
      have hfd_g (d : E) : fderiv ℝ (g_fn α) z d = b.repr (fderiv ℝ Γc z d (b γ) (b α)) α := by
        let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
          (ContinuousLinearMap.apply ℝ E (b α)).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (b γ))
        let coord : E →L[ℝ] ℂ := ((b.coord α).restrictScalars ℝ).toContinuousLinearMap
        exact congrArg (fun L : E →L[ℝ] ℂ ↦ L d)
          ((coord.comp ev).hasFDerivAt.comp z hΓc_diff.hasFDerivAt).fderiv
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_add, map_smul,
        FunLike.coe_neg, FunLike.coe_add, FunLike.coe_smul, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, wirtingerDelBar_def, hfd_g]
      ring
    simp_rw [hterm, ← Finset.mul_sum,
      ← wirtingerDelBar_sum b δ Finset.univ (fun α _ ↦ hg_diff α)]
    have hsum_eq : (fun w ↦ ∑ α : ι, g_fn α w) =ᶠ[𝓝 z]
        wirtingerDel b γ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ)) := by
      filter_upwards [hz_nhds] with w hw
      have hyw := (extChartAt 𝓘(ℝ, E) x₀).map_target hw
      have hzw : extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm w) = w :=
        (extChartAt 𝓘(ℝ, E) x₀).right_inv hw
      have h := sum_christoffel_diag_eq_wirtingerDel_log_det hσ hg b x₀ hyw γ
      simpa only [g_fn, Γc, Function.comp_apply, hzw] using h
    have hw_eq : wirtingerDelBar b δ (fun w ↦ ∑ α : ι, g_fn α w) z =
        wirtingerDelBar b δ
          (wirtingerDel b γ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
      simp only [wirtingerDelBar_def, hsum_eq.fderiv_eq]
    rw [hw_eq, wirtingerDel_wirtingerDelBar_comm b γ δ (contDiffAt_log_det_chartHerm b hσ x₀ hz)]
  have hT_I_v (a : E) : T (b δ) (Complex.I • b γ) a = Complex.I • T (b δ) (b γ) a := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hfd_I_left, smul_neg, smul_add]
  refine ⟨?_, ?_⟩
  · rw [IsMetricCompatible.ricciTensor_comm _ hLC.isMetricCompatible hLC.torsion,
      hRic_eq (b δ) (b γ), htrace]
  · rw [IsMetricCompatible.ricciTensor_comm _ hLC.isMetricCompatible hLC.torsion,
      hRic_eq (b δ) (Complex.I • b γ)]
    have hsumI : ∑ α : ι, b.repr (T (b δ) (Complex.I • b γ) (b α)) α =
        Complex.I * ∑ α : ι, b.repr (T (b δ) (b γ) (b α)) α := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by
        rw [hT_I_v, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsumI, htrace, Complex.I_mul_re, neg_neg]

/-- **The Kähler–Ricci coordinate formula**: in any holomorphic chart at `x₀`, the Hermitian matrix
of the Ricci form `hσ.ricciForm` is `-2 ∂_γ ∂_{\bar δ} log((det H_σ).re)`. -/
private theorem chartHerm_ricciForm {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (γ δ : ι) :
    chartHerm b hσ.ricciForm x₀ z γ δ =
      -2 * wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hg (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
    hσ.toContMDiffRiemannianMetric_inner x u v
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  have hinChart (u v : E) :
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) hσ.ricciForm.val x₀ z ![u, v] =
        (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor y
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • u))
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v) := by
    rw [← hz_eq, RoughForm.inChartAt_chart_apply _ x₀ hy]
    have hpair : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![u, v] i)) =
        ![(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u,
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v] := by
      ext i; fin_cases i
      · exact (trivializationAt_symm_eq_tangentCoordChange x₀ hy u).symm
      · exact (trivializationAt_symm_eq_tangentCoordChange x₀ hy v).symm
    rw [hpair, ← SmoothBundleForm.eval₂_apply hσ.ricciForm y, hσ.ricciForm_eval₂,
      hσ.ricciTensor_eq_leviCivitaConnection, ← trivializationAt_symm_smul_I x₀ hy u]
  have hJ := isKahlerStructure_of_inner_eq hσ hg
  have ⟨hre, him⟩ := ricciTensor_symm_eq_wirtinger hσ hg b x₀ hy γ δ
  rw [hz_eq] at hre him
  rw [chartHerm_apply, hinChart (b γ) (Complex.I • b δ), hinChart (b γ) (b δ)]
  have hre' : (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • b γ))
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • b δ)) =
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (b γ))
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (b δ)) := by
    rw [trivializationAt_symm_smul_I x₀ hy (b γ), trivializationAt_symm_smul_I x₀ hy (b δ)]
    exact hJ.ricciTensor_apply_apply y _ _
  rw [hre']
  apply Complex.ext
  · simp [hre]
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_sub]
    exact him

end KahlerCoordinateGeometry

/-! ### Part 3: Global Ricci difference formula -/

section GlobalRicciDifference

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Smooth log of the Monge–Ampère volume ratio `log(τ^n / σ^n)`. -/
private def logMongeAmpereRatio (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.log (mongeAmpereRatio hσ hτ x), by
    intro x
    exact ((Real.contDiffAt_log.mpr (mongeAmpereRatio_pos hσ hτ x).ne').contMDiffAt).comp x
      (mongeAmpereRatio hσ hτ).contMDiff.contMDiffAt⟩

omit [T2Space M] in
@[simp]
private theorem logMongeAmpereRatio_apply (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    logMongeAmpereRatio hσ hτ x = Real.log (mongeAmpereRatio hσ hτ x) := rfl

/-- **Global Kähler–Ricci difference formula**:
`ρ_τ - ρ_σ = -i∂∂̄ log(τ^n / σ^n)`. -/
private theorem ricciForm_sub_ricciForm (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    hτ.ricciForm - hσ.ricciForm = -(realIDelDelBar E (logMongeAmpereRatio hσ hτ)) := by
  let b := Module.finBasis ℂ E
  let u := logMongeAmpereRatio hσ hτ
  refine SmoothBundleForm.ext fun x₀ v ↦ ?_
  have hsub_val : (hτ.ricciForm - hσ.ricciForm).val x₀ =
      hτ.ricciForm.val x₀ - hσ.ricciForm.val x₀ := by
    rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm]
    exact (sub_eq_add_neg _ _).symm
  have hinv_L (v₁ v₂ : E) :
      ((hτ.ricciForm - hσ.ricciForm).val x₀) ![Complex.I • v₁, Complex.I • v₂] =
        ((hτ.ricciForm - hσ.ricciForm).val x₀) ![v₁, v₂] := by
    rw [hsub_val, sub_apply, sub_apply,
      eval_I_smul_eq_of_invariant hτ.invariant_ricciForm,
      eval_I_smul_eq_of_invariant hσ.invariant_ricciForm]
  have hinv_R (v₁ v₂ : E) :
      ((-(realIDelDelBar E u)).val x₀) ![Complex.I • v₁, Complex.I • v₂] =
        ((-(realIDelDelBar E u)).val x₀) ![v₁, v₂] := by
    rw [SmoothForm.neg_toRoughForm]
    change -((realIDelDelBar E u).val x₀ ![Complex.I • v₁, Complex.I • v₂]) =
      -((realIDelDelBar E u).val x₀ ![v₁, v₂])
    rw [eval_I_smul_eq_of_invariant (invariant_realIDelDelBar u)]
  refine congrFun (congrArg DFunLike.coe (eq_of_hermMatrixOfForm_eq b hinv_L hinv_R ?_)) v
  ext γ δ
  let z := extChartAt 𝓘(ℝ, E) x₀ x₀
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := mem_extChartAt_target x₀
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hch (η : SmoothTwoForm 𝓘(ℝ, E) M) :
      hermMatrixOfForm b (η.val x₀) γ δ = chartHerm b η x₀ z γ δ := by
    rw [chartHerm_self]
  have hch_neg (η : SmoothTwoForm 𝓘(ℝ, E) M) :
      chartHerm b (-η) x₀ z γ δ = -(chartHerm b η x₀ z γ δ) := by
    have h0 : chartHerm b (0 : SmoothTwoForm 𝓘(ℝ, E) M) x₀ z = 0 := by
      have h := chartHerm_sub b (0 : SmoothTwoForm 𝓘(ℝ, E) M) 0 x₀ z
      simpa using h
    have h := congrArg (fun M : Matrix _ _ ℂ ↦ M γ δ)
      (chartHerm_sub b (0 : SmoothTwoForm 𝓘(ℝ, E) M) η x₀ z)
    simpa only [zero_sub, h0, Matrix.sub_apply, Matrix.zero_apply] using h
  rw [hch (hτ.ricciForm - hσ.ricciForm), hch (-(realIDelDelBar E u)),
    chartHerm_sub, Matrix.sub_apply, hch_neg, chartHerm_ricciForm b hτ x₀ hz,
    chartHerm_ricciForm b hσ x₀ hz, chartHerm_realIDelDelBar b u x₀ hz]
  have hu_eq : (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (Real.log (chartHerm b τ x₀ w).det.re : ℂ) -
        (Real.log (chartHerm b σ x₀ w).det.re : ℂ) := by
    filter_upwards [hz_nhds] with w hw
    have hratio := mongeAmpereRatio_inChart b hσ hτ x₀ hw
    have hσ_pos := Complex.pos_iff.mp (chartHerm_posDef b hσ x₀ hw).det_pos
    have hτ_pos := Complex.pos_iff.mp (chartHerm_posDef b hτ x₀ hw).det_pos
    have hσ_eq : (chartHerm b σ x₀ w).det = ((chartHerm b σ x₀ w).det.re : ℂ) :=
      Complex.ext rfl (by simp [hσ_pos.2.symm])
    have hτ_eq : (chartHerm b τ x₀ w).det = ((chartHerm b τ x₀ w).det.re : ℂ) :=
      Complex.ext rfl (by simp [hτ_pos.2.symm])
    have hdet : (((chartHerm b σ x₀ w)⁻¹ * chartHerm b τ x₀ w).det).re =
        (chartHerm b τ x₀ w).det.re / (chartHerm b σ x₀ w).det.re := by
      have hmul : ((chartHerm b σ x₀ w)⁻¹ * chartHerm b τ x₀ w).det =
          (((chartHerm b τ x₀ w).det.re / (chartHerm b σ x₀ w).det.re : ℝ) : ℂ) := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hσ_eq, hτ_eq]
        simp only [Complex.ofReal_re]
        push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [logMongeAmpereRatio_apply, hratio, hdet, Real.log_div hτ_pos.1.ne' hσ_pos.1.ne']
    push_cast; rfl
  have hlog_c2 (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) :
      ContDiffAt ℝ 2 (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ)) z :=
    contDiffAt_log_det_chartHerm b hη x₀ hz
  have hbar_eq : wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w -
        wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w := by
    have hτ_nhds : ∀ᶠ w in 𝓝 z,
        DifferentiableAt ℝ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w :=
      ((hlog_c2 τ hτ).eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun _ hw ↦
        hw.differentiableAt (by simp)
    have hσ_nhds : ∀ᶠ w in 𝓝 z,
        DifferentiableAt ℝ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w :=
      ((hlog_c2 σ hσ).eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun _ hw ↦
        hw.differentiableAt (by simp)
    filter_upwards [hu_eq.eventuallyEq_nhds, hτ_nhds, hσ_nhds] with w hw hτd hσd
    have h1 : wirtingerDelBar b δ (fun w' ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w') : ℂ)) w =
        wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ) +
          (-1 : ℂ) * (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w := by
      have hsub : (fun w' ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w') : ℂ)) =ᶠ[𝓝 w]
          fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ) +
            (-1 : ℂ) * (Real.log (chartHerm b σ x₀ w').det.re : ℂ) := by
        filter_upwards [hw] with w' hw'; rw [hw']; ring
      simp only [wirtingerDelBar_def, hsub.fderiv_eq]
    rw [h1, wirtingerDelBar_add b δ hτd (hσd.const_mul (-1 : ℂ)),
      wirtingerDelBar_const_mul b δ (-1 : ℂ) hσd]
    ring
  have hdel_diff (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) :
      DifferentiableAt ℝ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ))) z := by
    have hf1 : DifferentiableAt ℝ
        (fderiv ℝ (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ))) z :=
      ((hlog_c2 η hη).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    let ev1 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (b δ)
    let ev2 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Complex.I • b δ)
    have hfn : wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ)) =
        fun w ↦ (2 : ℂ)⁻¹ *
          (ev1 (fderiv ℝ (fun w' ↦ (Real.log (chartHerm b η x₀ w').det.re : ℂ)) w) +
          Complex.I * ev2 (fderiv ℝ (fun w' ↦ (Real.log (chartHerm b η x₀ w').det.re : ℂ)) w)) :=
      funext fun w ↦ wirtingerDelBar_def b δ _ w
    rw [hfn]
    exact ((ev1.differentiableAt.comp z hf1).add
      ((ev2.differentiableAt.comp z hf1).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  have hdel_eq : wirtingerDel b γ
      (wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ))) z =
      wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b τ x₀ w).det.re : ℂ))) z -
      wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
    have h1 : wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ))) z =
        wirtingerDel b γ
          (fun w ↦ wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w +
            (-1 : ℂ) *
              wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w) z := by
      have hsub : wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
          fun w ↦ wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w +
            (-1 : ℂ) *
              wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w := by
        filter_upwards [hbar_eq] with w hw; rw [hw]; ring
      simp only [wirtingerDel_def, hsub.fderiv_eq]
    rw [h1, wirtingerDel_add b γ (hdel_diff τ hτ) ((hdel_diff σ hσ).const_mul (-1 : ℂ)),
      wirtingerDel_const_mul b γ (-1 : ℂ) (hdel_diff σ hσ)]
    ring
  rw [hdel_eq]
  ring

end GlobalRicciDifference

end SmoothTwoForm.IsKahler
end TauCeti

end
end KahlerRicciFormula

@[expose] public section

open TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

/-- The Ricci forms of two Kähler forms differ by `i∂∂bar` of a smooth function. -/
theorem exists_ricciForm_eq {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, hσ.ricciForm = hτ.ricciForm + realIDelDelBar E u := by
  refine ⟨SmoothTwoForm.IsKahler.logMongeAmpereRatio hσ hτ, ?_⟩
  have h := SmoothTwoForm.IsKahler.ricciForm_sub_ricciForm hσ hτ
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

end WeightedYTD
