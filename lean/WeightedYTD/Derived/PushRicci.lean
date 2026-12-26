/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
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
import all WeightedYTD.Proofs.RicciDifference

/-!
# The Ricci form in a chart

The components of the Ricci form of a Kähler form are second derivatives of the logarithm of the determinant of the
Hermitian matrix of the form in a chart.
-/

@[expose] public section

noncomputable section

open TauCeti Module Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold ComplexOrder

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The determinant of the Hermitian matrix of a form in the preferred chart at `x₀`. -/
def hdet {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ F) (β : SmoothTwoForm 𝓘(ℝ, F) N)
    (x₀ : N) (z : F) : ℝ :=
  (Matrix.of fun i j => (RoughForm.inChartAt (I := 𝓘(ℝ, F)) β.val x₀ z ![b i, Complex.I • b j] : ℂ) -
    Complex.I * (RoughForm.inChartAt (I := 𝓘(ℝ, F)) β.val x₀ z ![b i, b j] : ℂ)).det.re

theorem hdet_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) : 0 < hdet b β x₀ z :=
  (Complex.pos_iff.mp (chartHerm_posDef b hβ x₀ hz).det_pos).1

/-- The components of a form in a chart are smooth. -/
theorem contDiffOn_inChart_pair (β : SmoothTwoForm 𝓘(ℝ, F) N) (x₀ : N) (v w : F) :
    ContDiffOn ℝ ∞ (fun z => RoughForm.inChartAt (I := 𝓘(ℝ, F)) β.val x₀ z ![v, w])
      (extChartAt 𝓘(ℝ, F) x₀).target := by
  have : IsManifold 𝓘(ℝ, F) (∞ + 1) N := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, F) ∞ N)
  have hform : ContDiffOn ℝ ∞ (RoughForm.inChartAt (I := 𝓘(ℝ, F)) β.val x₀)
      (extChartAt 𝓘(ℝ, F) x₀).target := by
    have h := β.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rwa [(isOpen_extChartAt_target x₀).interior_eq] at h
  let ev : (F [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ F) ℝ ![v, w]).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
  exact ev.contDiff.comp_contDiffOn hform

/-- Near `p` the Ricci form is `-i∂∂bar` of the logarithm of the determinant in the chart at `p`. -/
theorem ricci_eq_of_logdet [T2Space N] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (p : N) (K : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, ℝ), ℝ⟯)
    (hK : K =ᶠ[𝓝 p] fun y => Real.log (hdet b β p (extChartAt 𝓘(ℝ, F) p y))) (v w : F) :
    hβ.ricciForm.eval₂ p v w = -(realIDelDelBar F K).eval₂ p v w := by
  let z := extChartAt 𝓘(ℝ, F) p p
  have hz : z ∈ (extChartAt 𝓘(ℝ, F) p).target := mem_extChartAt_target p
  have hval : (-(realIDelDelBar F K)).val p = -(realIDelDelBar F K).val p := by
    rw [SmoothForm.neg_toRoughForm]; rfl
  have hinv_L (v₁ v₂ : F) : (hβ.ricciForm.val p) ![Complex.I • v₁, Complex.I • v₂] =
      (hβ.ricciForm.val p) ![v₁, v₂] :=
    SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant hβ.invariant_ricciForm p v₁ v₂
  have hinv_R (v₁ v₂ : F) : ((-(realIDelDelBar F K)).val p) ![Complex.I • v₁, Complex.I • v₂] =
      ((-(realIDelDelBar F K)).val p) ![v₁, v₂] := by
    rw [hval]
    change -((realIDelDelBar F K).val p ![Complex.I • v₁, Complex.I • v₂]) =
      -((realIDelDelBar F K).val p ![v₁, v₂])
    rw [SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant (invariant_realIDelDelBar K)]
  have key : hβ.ricciForm.val p = (-(realIDelDelBar F K)).val p := by
    refine eq_of_hermMatrixOfForm_eq b hinv_L hinv_R ?_
    ext γ δ
    have e1 : hermMatrixOfForm b (hβ.ricciForm.val p) γ δ = chartHerm b hβ.ricciForm p z γ δ :=
      (congrFun (congrFun (chartHerm_self b hβ.ricciForm p) γ) δ).symm
    have e2 : hermMatrixOfForm b ((-(realIDelDelBar F K)).val p) γ δ =
        -chartHerm b (realIDelDelBar F K) p z γ δ := by
      have h3 := congrFun (congrFun (hermMatrixOfForm_neg b ((realIDelDelBar F K).val p)) γ) δ
      refine (congrArg (fun η : F [⋀^Fin 2]→L[ℝ] ℝ => hermMatrixOfForm b η γ δ) hval).trans ?_
      refine h3.trans ?_
      exact congrArg Neg.neg (congrFun (congrFun (chartHerm_self b (realIDelDelBar F K) p) γ) δ).symm
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [SmoothTwoForm.IsKahler.chartHerm_ricciForm b hβ p hz, chartHerm_realIDelDelBar b K p hz]
    have hev : (fun y : F => ((K ((extChartAt 𝓘(ℝ, F) p).symm y) : ℝ) : ℂ)) =ᶠ[𝓝 z]
        fun y => (Real.log (chartHerm b β p y).det.re : ℂ) := by
      have hc : Tendsto (extChartAt 𝓘(ℝ, F) p).symm (𝓝 z) (𝓝 p) := by
        have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, F)) p).tendsto
        rwa [(extChartAt 𝓘(ℝ, F) p).left_inv (mem_extChartAt_source p)] at this
      filter_upwards [hc.eventually hK, (isOpen_extChartAt_target p).mem_nhds hz] with y hy hyt
      rw [hy, (extChartAt 𝓘(ℝ, F) p).right_inv hyt]
      rfl
    have hbar : wirtingerDelBar b δ (fun y : F => ((K ((extChartAt 𝓘(ℝ, F) p).symm y) : ℝ) : ℂ)) =ᶠ[𝓝 z]
        wirtingerDelBar b δ (fun y => (Real.log (chartHerm b β p y).det.re : ℂ)) := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      simp only [wirtingerDelBar_def, hy.fderiv_eq]
    simp only [wirtingerDel_def, hbar.fderiv_eq]
    ring
  have h1 := SmoothBundleForm.eval₂_apply hβ.ricciForm p v w
  have h2 := SmoothBundleForm.eval₂_apply (realIDelDelBar F K) p v w
  rw [h1, h2, key, hval]
  rfl

/-- The components of the Ricci form in a chart, with real second derivatives. -/
theorem ricci_inChart [T2Space N] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (i j : ι) :
    RoughForm.inChartAt (I := 𝓘(ℝ, F)) hβ.ricciForm.val x₀ z ![b i, Complex.I • b j] =
      -(2⁻¹ * (fderiv ℝ (fderiv ℝ fun w => Real.log (hdet b β x₀ w)) z (b i) (b j) +
        fderiv ℝ (fderiv ℝ fun w => Real.log (hdet b β x₀ w)) z (Complex.I • b i) (Complex.I • b j))) := by
  have h1 := SmoothTwoForm.IsKahler.chartHerm_ricciForm b hβ x₀ hz i j
  have hC : ContDiffAt ℝ 2 (fun w => Real.log (hdet b β x₀ w)) z := by
    have h := SmoothTwoForm.IsKahler.contDiffAt_log_det_chartHerm b hβ x₀ hz
    exact Complex.reCLM.contDiff.contDiffAt.comp z h
  have h2 := two_mul_wirtingerDel_wirtingerDelBar_ofReal b i j hC
  have h3 : chartHerm b hβ.ricciForm x₀ z i j =
      -(2 * wirtingerDel b i (wirtingerDelBar b j fun y => (Real.log (hdet b β x₀ y) : ℂ)) z) := by
    rw [h1]; simp only [neg_mul]; rfl
  rw [h2, chartHerm_apply] at h3
  have h4 := congrArg Complex.re h3
  simpa using h4

end WeightedYTD.Push
