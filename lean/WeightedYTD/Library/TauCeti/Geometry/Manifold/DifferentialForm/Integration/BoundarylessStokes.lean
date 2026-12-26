/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.SmoothPartition
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Integral
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Sets.BaseChangeNhds
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Coordinates
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Group.BallSphere
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Ball
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Preserving
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity
public import WeightedYTD.Library.TauCeti.GroupTheory.Perm.Basic
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension
public import WeightedYTD.Library.TauCeti.Topology.ConnectedComponents

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Stokes' theorem away from the boundary

Compactly supported exact top forms have zero canonical oriented integral when the primitive
is supported away from the boundary. The manifold may use any model with corners.
Extension by zero reduces a chart-supported form to flat compact Stokes, and an actual finite
smooth partition gives the global result. On a compact boundaryless manifold this says that the
integration functional kills exact smooth top forms
(`TauCeti.SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero`).
-/

public section

noncomputable section

open Set _root_.MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The canonical integral of a chart-supported exterior derivative vanishes when the form's
support avoids the boundary. This applies to every real model with corners. -/
theorem integralTopForm_mextDeriv_eq_zero_of_tsupport_subset_chart [IsManifold I 2 M]
    (l : Manifold.OrientationLift I M (Fin (n + 1)))
    {φ : RoughForm I M ℝ n} (hφ : IsSmoothForm I 1 φ) (α : M)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ) ⊆ (extChartAt I α).source)
    (hσ : ∀ x ∈ (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ), l.signAt α x = l.signAt α α)
    (hd : Disjoint (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ) (I.boundary M)) :
    integralTopForm (Manifold.Orientation.mk l) (TauCeti.mextDeriv φ) = 0 := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
  let η := (extChartAt I α).target.indicator (φ.inChartAt α)
  have hω := hφ.contDiff_indicator_inChartAt α hc hs hd
  have hcω := φ.hasCompactSupport_indicator_inChartAt α hc hs
  have hr := Module.Basis.integral_extDeriv_eq_zero b hω hcω
  have he (y : E) : (TauCeti.mextDeriv φ).signedInChartAt b α (fun _ ↦ 1) y =
      extDeriv η y b := by
    by_cases hy : y ∈ (extChartAt I α).target
    · have hderiv := hφ.extDerivWithin_indicator_inChartAt α hc hs
        (extChartAt_target_subset_range α hy)
      have hde : extDerivWithin η (range I) y = extDeriv η y := by
        by_cases ht : y ∈ _root_.tsupport η
        · have hn := mem_interior_iff_mem_nhds.mp
            (φ.tsupport_indicator_inChartAt_subset_interior α hc hs hd ht)
          rw [extDerivWithin, extDeriv,
            fderivWithin_of_mem_nhds (mem_of_superset hn (extChartAt_target_subset_range α))]
        · rw [extDerivWithin, extDeriv, fderiv_of_notMem_tsupport ℝ ht,
            (HasFDerivWithinAt.of_notMem_tsupport ℝ ht).fderivWithin
              (I.uniqueDiffOn y (extChartAt_target_subset_range α hy))]
      rw [indicator_of_mem hy, hde] at hderiv
      rw [RoughForm.signedInChartAt_apply, dite_eq_left hy]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact (congrArg (fun A ↦ A b) hderiv).symm
    · have hn : y ∉ _root_.tsupport η := φ.notMem_tsupport_indicator_inChartAt α hc hs hy
      rw [RoughForm.signedInChartAt_apply, dite_eq_right hy, extDeriv,
        fderiv_of_notMem_tsupport ℝ hn]
      simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        zero_apply,
        smul_zero, Finset.sum_const_zero]
  have hi := hφ.continuous_mextDeriv.integrableTopForm
    (φ.isCompact_tsupport_mextDeriv hc) b
  rw [integralTopForm_eq_chartIntegral l _ hi α (φ.tsupport_mextDeriv_subset.trans hs),
    l.chartIntegral_eq_const_mul_unsigned _ b α (l.signAt α α)
      (fun x hx ↦ hσ x (φ.tsupport_mextDeriv_subset hx))]
  simp_rw [he]
  rw [hr.2, mul_zero]

/-- On any smooth manifold with corners, the actual exterior derivative of a compactly
supported C1 form whose support avoids the boundary has zero canonical oriented integral. -/
theorem integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin (n + 1)))
    {φ : RoughForm I M ℝ n} (hφ : IsSmoothForm I 1 φ) (hc : IsCompact
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ))
    (hd : Disjoint (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ) (I.boundary M)) :
    integralTopForm o (TauCeti.mextDeriv φ) = 0 := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨l, rfl⟩ := o.exists_lift
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
  obtain ⟨s, ρ, heq, hp⟩ := φ.exists_finset_smooth_partition_in_charts l hφ hc
  let ψ : M → RoughForm I M ℝ n := fun i x ↦ ρ i x • φ x
  have hψ : ∀ i ∈ s, IsSmoothForm I 1 (ψ i) := fun i hi ↦ (hp i hi).1
  have hcψ : ∀ i ∈ s, IsCompact
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) (ψ i)) := fun i hi ↦ (hp i hi).2.1
  have hm : ∀ i ∈ s, IntegrableTopForm (TauCeti.mextDeriv (ψ i)) := by
    intro i hi
    exact (hψ i hi).continuous_mextDeriv.integrableTopForm
      ((ψ i).isCompact_tsupport_mextDeriv (hcψ i hi)) b
  have hmd : TauCeti.mextDeriv φ = ∑ i ∈ s, TauCeti.mextDeriv (ψ i) := by
    rw [heq]
    exact mextDeriv_sum ψ s hψ
  rw [hmd, integralTopForm_sum _ _ _ hm]
  apply Finset.sum_eq_zero
  intro i hi
  apply integralTopForm_mextDeriv_eq_zero_of_tsupport_subset_chart l (hψ i hi) i (hcψ i hi)
  · simpa only [extChartAt_source] using (hp i hi).2.2.1
  · exact (hp i hi).2.2.2.1
  -- Give the support lemma the fixed model fibre explicitly; inferring this tangent-fibre
  -- identification here exceeds the elaborator's standard heartbeat budget.
  · exact hd.mono_left (_root_.tsupport_smul_subset_right (ρ i)
    (show M → E [⋀^Fin _]→L[ℝ] ℝ from φ))

/-- On a boundaryless smooth manifold, compactly supported exact top forms have zero integral.
Intrinsic boundarylessness suffices, even when the model itself has boundary. -/
theorem integralTopForm_mextDeriv_eq_zero [BoundarylessManifold I M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M (Fin (n + 1)))
    {φ : RoughForm I M ℝ n} (hφ : IsSmoothForm I 1 φ) (hc : IsCompact
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ)) :
    integralTopForm o (TauCeti.mextDeriv φ) = 0 :=
  integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary o hφ hc
    (by simp only [ModelWithCorners.Boundaryless.boundary_eq_empty, disjoint_empty])

/-- On a compact boundaryless smooth manifold, the integration functional vanishes on exact smooth
top forms: `∫_M dφ = 0`. -/
theorem SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero [BoundarylessManifold I M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin (n + 1))) (φ : SmoothForm I M ℝ n) :
    SmoothForm.integralTopFormₗ o (mextDerivₗ I n φ) = 0 := by
  rw [SmoothForm.integralTopFormₗ_apply, mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (φ.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

end TauCeti
