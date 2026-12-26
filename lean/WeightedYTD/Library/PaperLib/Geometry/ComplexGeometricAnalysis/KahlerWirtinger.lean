/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
-- Shortened copy of the module PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger of https://github.com/google-deepmind/formal-papers at commit da9b15ab8c97: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import WeightedYTD.Library.TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.LieBracket
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Determinant
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.AbsolutelyMonotone
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import Mathlib.Topology.Instances.AddCircle.Real
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy

/-!
# Holomorphic Pullbacks, Wirtinger Calculus, and Kähler Hermitian Matrices

Under standard Lean axioms, local holomorphic coordinate foundations on Kähler manifolds:

1. **Holomorphic pullbacks and local holomorphic charts**:
   `TauCeti.mpullback_realHalfDC`, `TauCeti.mpullback_realIDelDelBar`,
   `TauCeti.mpullback_wedgePow`,
   `TauCeti.SmoothTwoForm.IsKahler.ricciForm_mpullback_of_isLocalDiffeomorph`,
   `TauCeti.exists_holomorphicChart`.
2. **Wirtinger calculus and Jacobi's determinant formula**:
   `TauCeti.stdReVec`, `TauCeti.stdImVec`, `TauCeti.stdRealBasis`, `TauCeti.extZero`,
   `TauCeti.wirtDel`, `TauCeti.wirtDelBar`, Schwarz commutativity, real log derivative,
   and `TauCeti.wirtDel_det_eq_det_mul_trace`.
3. **Hermitian matrix representation and determinant–volume identity**:
   `TauCeti.hermMat`, `TauCeti.constVF`, `TauCeti.hermMat_isHermitian`,
   `TauCeti.hermMat_posDef`, `TauCeti.hermMat_realIDelDelBar`, and
   `TauCeti.wedgePow_interleaveStd_eq_factorial_mul_det_re`.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap FiberBundle Finset Matrix Module Set
open TopologicalSpace VectorField
open scoped ComplexOrder ContDiff InnerProductSpace Manifold Matrix
open scoped Matrix.Norms.Elementwise Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Holomorphic pullbacks and local holomorphic charts -/

section HolomorphicPullbacks

variable {E E' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

/-- Pullback along a holomorphic map commutes with `realHalfDC`. -/
theorem mpullback_realHalfDC {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f (by simpa using hf.restrictScalars ℝ) (realHalfDC E' φ) =
      realHalfDC E (φ.comp ⟨f, by simpa using hf.restrictScalars ℝ⟩) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
  have hcomp_v : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := funext fun i ↦ by fin_cases i; rfl
  rw [hcomp_v, realHalfDC_apply,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (v 0)]
  have hchain : mvfderiv 𝓘(ℝ, E) (φ.comp ⟨f, hfR⟩) x
      (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0)) =
      mvfderiv 𝓘(ℝ, E') φ (f x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x
          (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0))) := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (φ ∘ f) x _ = mfderiv 𝓘(ℝ, E') 𝓘(ℝ) φ (f x) _
    rw [mfderiv_comp x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
  rw [hchain]

/-- Pullback along a holomorphic map commutes with `realIDelDelBar`. -/
theorem mpullback_realIDelDelBar {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f (by simpa using hf.restrictScalars ℝ) (realIDelDelBar E' φ) =
      realIDelDelBar E (φ.comp ⟨f, by simpa using hf.restrictScalars ℝ⟩) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1,
    mpullback_realHalfDC hf φ, realIDelDelBar_def]

end HolomorphicPullbacks

/-! ### Part 2: Wirtinger calculus and Jacobi's determinant formula -/

/-! ### Part 3: Hermitian matrix representation and determinant–volume identity -/

end TauCeti

end
