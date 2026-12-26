/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import all WeightedYTD.Proofs.LaplacianIntegral
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic

/-!
# Unitary frames of a Kähler form

The Laplacian and the scalar curvature are traces in a unitary frame at a point.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

namespace Push

/-- A unitary frame of a Kähler form at a point. -/
theorem exists_unitary {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N) :
    ∃ e : Basis (Fin (finrank ℂ F)) ℂ F, (∀ i j, β.eval₂ x (e i) (e j) = 0) ∧
      ∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0 := by
  obtain ⟨e, μ, h1, h2, -, -⟩ := WeightedYTD.exists_frame hβ hβ.invariant x
  exact ⟨e, h1, h2⟩

/-- The Laplacian is minus twice the trace of `i∂∂bar f`. -/
theorem laplacian_frame [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    (f : SmoothFun F N) (x : N) {n : ℕ} (e : Basis (Fin n) ℂ F)
    (h1 : ∀ i j, β.eval₂ x (e i) (e j) = 0)
    (h2 : ∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0) :
    laplacian β f x = -(2 * ∑ i, (realIDelDelBar F f).eval₂ x (e i) (Complex.I • e i : F)) :=
  WeightedYTD.laplacian_eq_sum hβ f x e h1 h2

/-- The integral of the Laplacian is zero. -/
theorem intDiv_laplacian_zero [T2Space N] [CompactSpace N] (hF : 0 < finrank ℂ F)
    {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (f : SmoothFun F N) :
    intDiv β (laplacian β f) = 0 := WeightedYTD.intDiv_laplacian hF hβ f

/-- The scalar curvature is twice the trace of the Ricci form. -/
theorem scal_frame [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F)
    (x : N) {n : ℕ} (e : Basis (Fin n) ℂ F) (h1 : ∀ i j, β.eval₂ x (e i) (e j) = 0)
    (h2 : ∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0) :
    scal β x = 2 * ∑ i, hβ.ricciForm.eval₂ x (e i) (Complex.I • e i : F) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  let g := hβ.toContMDiffRiemannianMetric
  let J : F → F := fun v => Complex.I • v
  have hJ : ∀ (y : N) (v : F), SmoothAlmostComplexStructure.ofComplexManifold F N y v = J v :=
    fun y v => SmoothAlmostComplexStructure.ofComplexManifold_apply y v
  have hB := isInvForm_eval₂ hβ.invariant x
  let _ : Bundle.RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, F) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N => TangentSpace 𝓘(ℝ, F) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hin : ∀ u v : F, inner ℝ (show TangentSpace 𝓘(ℝ, F) x from u)
      (show TangentSpace 𝓘(ℝ, F) x from v) = β.eval₂ x u (J v) := fun u v => by
    have h := hβ.toContMDiffRiemannianMetric_inner x u v
    rw [hJ x v] at h
    exact h
  have hJJ : ∀ u v : F, β.eval₂ x (J u) (J v) = β.eval₂ x u v := hB.inv
  have hJ2 : ∀ u : F, J (J u) = -u := fun u => by
    simp only [J]; rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hb0 : ∀ i, e.complexToReal (i, 0) = e i := fun i => by simp
  have hb1 : ∀ i, e.complexToReal (i, 1) = J (e i) := fun i => by simp [J]
  let v : Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, F) x) := e.complexToReal
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, k⟩ ⟨j, l⟩
    have h3 : ∀ i j, β.eval₂ x (e i) (-e j) = 0 := fun i j => by
      have h := SmoothBundleForm.eval₂_neg_right β x (e i) (e j)
      rw [h1, neg_zero] at h
      exact h
    refine (hin _ _).trans ?_
    fin_cases k <;> fin_cases l
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb0 i) (hb0 j)).trans ?_
      refine (h2 i j).trans ?_
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb0 i) (hb1 j)).trans ?_
      simp only [hJ2, h3]
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb1 i) (hb0 j)).trans ?_
      simp only [hJJ, h1]
      simp
    · refine (congrArg₂ (fun a b => β.eval₂ x a (J b)) (hb1 i) (hb1 j)).trans ?_
      simp only [hJJ]
      refine (h2 i j).trans ?_
      simp
  let b := v.toOrthonormalBasis hv
  have hbv : ∀ p, b p = e.complexToReal p := fun p => by
    simp only [b, Basis.coe_toOrthonormalBasis]
    rfl
  have hric : ∀ u : F, hβ.ricciTensor x (J u) (J u) = hβ.ricciForm.eval₂ x u (J u) := fun u => by
    have h := hβ.ricciForm_eval₂ x u (J u)
    rw [hJ x u] at h
    exact h.symm
  have hric2 : ∀ u : F, hβ.ricciTensor x u u = hβ.ricciForm.eval₂ x u (J u) := fun u => by
    have h := hβ.ricciTensor_apply_apply x u u
    rw [hJ x u] at h
    exact h.symm.trans (hric u)
  have hs : g.scalarCurvature x = 2 * ∑ i, hβ.ricciForm.eval₂ x (e i) (Complex.I • e i : F) := by
    rw [g.scalarCurvature_def]
    refine (CovariantDerivative.scalarCurvature_eq_sum _ x b).trans ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two, hbv, hbv, hb0, hb1, two_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (hβ.ricciTensor_eq_leviCivitaConnection x (e i) (e i)).symm.trans (hric2 (e i))
    · exact (hβ.ricciTensor_eq_leviCivitaConnection x (J (e i)) (J (e i))).symm.trans (hric (e i))
  rw [scal, dite_eq_left hβ]
  exact hs

end Push

end WeightedYTD
