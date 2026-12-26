/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
-- Shortened copy of the module PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldPoisson of https://github.com/google-deepmind/formal-papers at commit da9b15ab8c97: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCoordinates
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.EuclideanCoordinates
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.MeasureTheory.Integral.CompactlySupported
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Gradient.Coordinates
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Harmonic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Smooth Poisson Solver and Chart Divergence Infrastructure on Closed Riemannian Manifolds

This module provides (under standard Lean axioms) chart coordinate complements and unique classical
Poisson solvability on closed connected smooth Riemannian manifolds `(M, g)` without boundary,
built over `TauCeti`'s canonical Euclidean chart coordinates (`TauCeti.Manifold.chartInvMap`,
`TauCeti.Manifold.chartSet`, `TauCeti.Manifold.SobolevH1.chartMatrix`) and smooth Poisson existence
(`TauCeti.Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq`):

1. **Chart divergence-form bridge**: lower Lebesgue volume coordinate change
   (`setLIntegral_riemannianVolume_eq_coord`), test-function lifting
   (`exists_smooth_lift_testFunction`), and gradient Dirichlet-form matching
   (`integral_inner_mgradient_eq_energyFormH1`).
2. **Unique classical smooth Poisson solver** (`existsUnique_smooth_laplaceBeltrami_eq`): given any
   smooth zero-mean function `f : C^∞⟮I, M; ℝ⟯`, there exists a unique smooth zero-mean function
   `w : C^∞⟮I, M; ℝ⟯` solving `laplaceBeltrami I w = f`.
-/

public section

noncomputable section

open Bundle FiberBundle _root_.MeasureTheory Metric Module Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions Gradient Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti.Manifold

section SmoothPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Smooth classical Poisson solver on a closed connected Riemannian manifold.** For every smooth
function `f : C^∞⟮I, M; ℝ⟯` of integral zero, there is a unique smooth function `w : C^∞⟮I, M; ℝ⟯`
of integral zero solving `laplaceBeltrami I w = f`. -/
theorem existsUnique_smooth_laplaceBeltrami_eq
    (f : C^∞⟮I, M; ℝ⟯) (hf : ∫ x, f x ∂riemannianVolume I M = 0) :
    ∃! w : C^∞⟮I, M; ℝ⟯,
      (∫ x, w x ∂riemannianVolume I M = 0) ∧ ∀ x : M, laplaceBeltrami I w x = f x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hneg_int : ∫ x, (-f : M → ℝ) x ∂riemannianVolume I M = 0 := by
    change ∫ x, -(f x) ∂riemannianVolume I M = 0
    rw [integral_neg, hf, neg_zero]
  obtain ⟨W, hW_int, hW_neg⟩ :=
    SobolevH1.exists_neg_laplaceBeltrami_eq (I := I) f.contMDiff.neg hneg_int
  have hW_pde : ∀ x : M, laplaceBeltrami I W x = f x := fun x ↦ neg_inj.1 (hW_neg x)
  refine ⟨W, ⟨hW_int, hW_pde⟩, fun W' ⟨hW'_int, hW'_pde⟩ ↦ ?_⟩
  ext x
  have hΔdiff : ∀ y, laplaceBeltrami I (fun z ↦ W' z - W z) y = 0 := fun y ↦ by
    change laplaceBeltrami I (⇑W' - ⇑W) y = 0
    rw [laplaceBeltrami_sub I (W'.contMDiff.of_le (WithTop.coe_le_coe.2 le_top))
        (W.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)),
      hW'_pde y, hW_pde y, sub_self]
  have hconst : ∀ y, W' y - W y = W' x - W x := fun y ↦
    apply_eq_of_laplaceBeltrami_eq_zero
      ((W'.contMDiff.sub W.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))
      hΔdiff y x
  have hint_diff : ∫ y, (W' y - W y) ∂riemannianVolume I M = 0 := by
    rw [integral_sub
        (W'.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (W.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      hW'_int, hW_int, sub_self]
  have hvol_pos : 0 < (riemannianVolume I M).real univ := by
    have hpos : (0 : ENNReal) < riemannianVolume I M univ :=
      isOpen_univ.measure_pos _ ⟨x, mem_univ x⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hmul : (riemannianVolume I M).real univ * (W' x - W x) = 0 := by
    simpa [hconst, smul_eq_mul] using hint_diff
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hvol_pos.ne')

end SmoothPoisson

end TauCeti.Manifold
