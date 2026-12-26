/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
-- Shortened copy of the module PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein of https://github.com/google-deepmind/formal-papers at commit da9b15ab8c97: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Holomorphic `∂bar` Operator, Chern Connections, and Hermitian–Einstein Metrics

Under standard Lean axioms, differential-geometric foundations for holomorphic vector bundles on
Kähler manifolds:
- Smooth real bundle restriction `contMDiffVectorBundle_restrictScalars_real` and the canonical
  holomorphic `(0, 1)`-operator `holomorphicDbar`.
- The pointwise Kähler Hermitian tangent inner product `kahlerTangentInnerProductSpace`,
  complexified curvature operator `curvatureComplexOp`, and Kähler-contracted curvature
  endomorphism `kahlerCurvatureEnd`.
- Chern connections (`IsBundleChernConnection`) and Hermitian–Einstein metrics
  (`IsHermitianEinsteinMetric`, `AdmitsHermitianEinsteinMetric`).

## Main declarations

- `TauCeti.contMDiffVectorBundle_restrictScalars_real`, `TauCeti.holomorphicDbar`,
  `TauCeti.kahlerTangentInnerProductSpace`, `TauCeti.kahlerTangent_finiteDimensional`,
  `TauCeti.curvatureComplexOp`, `TauCeti.kahlerCurvatureEnd`.
- `TauCeti.IsBundleChernConnection`, `TauCeti.isBundleChernConnection_of_real_metricCompatible`,
  `TauCeti.IsHermitianEinsteinMetric`, `TauCeti.AdmitsHermitianEinsteinMetric`.
-/

@[expose] public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

/-! ### Part 1: Canonical holomorphic `∂bar` operator and Hermitian–Einstein metrics -/

section KahlerCurvatureEnd

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The complex inner product space structure on `TangentSpace 𝓘(ℝ, E) x` induced by a Kähler
form `σ` (`g_σ(u, v) = σ(u, J_M v)`), using the complex structure `ofComplexManifold E M x`. -/
@[implicit_reducible]
def kahlerTangentInnerProductSpace (hσ : σ.IsKahlerForm E) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let J := (SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x
  refine J.complexInnerProductSpace (AlmostComplexStructure.norm_apply fun u v ↦ ?_)
  change hσ.toContMDiffRiemannianMetric.inner x (J u) (J v) =
    hσ.toContMDiffRiemannianMetric.inner x u v
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
    SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
  exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u _

/-- Scalar multiplication by `Complex.I` in `kahlerTangentInnerProductSpace` is
`SmoothAlmostComplexStructure.ofComplexManifold E M x`. -/
theorem kahlerTangentInnerProductSpace_I_smul (hσ : σ.IsKahlerForm E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    Complex.I • v = SmoothAlmostComplexStructure.ofComplexManifold E M x v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  dsimp only
  rw [AlmostComplexStructure.complexInnerProductSpace_smul_def]; simp

/-- The real part of the Kähler Hermitian inner product on `TangentSpace 𝓘(ℝ, E) x` is `g_σ`. -/
theorem kahlerTangentInnerProductSpace_re_inner (hσ : σ.IsKahlerForm E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    (inner ℂ u v).re = hσ.toContMDiffRiemannianMetric.inner x u v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  dsimp only
  rw [AlmostComplexStructure.complexInnerProductSpace_inner]
  simp [Bundle.ContMDiffRiemannianMetric.inner_eq]

/-- Finite-dimensionality over `ℂ` of `TangentSpace 𝓘(ℝ, E) x` under
`kahlerTangentInnerProductSpace`. -/
theorem kahlerTangent_finiteDimensional (hσ : σ.IsKahlerForm E) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

end KahlerCurvatureEnd

end TauCeti
end
