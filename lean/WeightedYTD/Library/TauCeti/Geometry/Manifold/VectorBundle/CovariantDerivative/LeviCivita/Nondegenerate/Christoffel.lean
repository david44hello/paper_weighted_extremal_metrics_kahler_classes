/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import WeightedYTD.Library.TauCeti.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Christoffel symbols of a nondegenerate Levi-Civita connection in a chart

Let `g` be a smooth symmetric nondegenerate metric on `M`, of any signature. Read in the chart at
`x₀`, it becomes a field `chartMetric g x₀ : E → E →L[ℝ] E →L[ℝ] ℝ` of symmetric nondegenerate
bilinear forms on the chart target. This file identifies the Christoffel map of a Levi-Civita
connection of `g`, read in the canonical tangent-bundle trivialization at `x₀`, with the
Christoffel symbols of the second kind `christoffelSecondKind` of the chart metric. In particular
the scalar Christoffel symbols of the connection are given on the chart domain by the classical
index formula

`Γᵏᵢⱼ = (1/2) Σ_l g^(kl) (∂ᵢ g_jl + ∂ⱼ g_il - ∂_l g_ij)`.

The index formula using derivatives within the chart target holds throughout the chart domain,
including boundary and corner points. At interior chart points it also holds with unrestricted
Fréchet derivatives, giving the comparison with `christoffelSecondKind`. Its metric input is
the coordinate form `Dg(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))` of metric compatibility, valid
for every compatible connection. No extension of the chart metric to an open model domain is
assumed in the within-derivative formula.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.fderivWithin_chartMetric_apply`: metric compatibility throughout a chart
  target, using within derivatives; `fderiv_chartMetric_apply` is its interior form.
* `IsLeviCivitaConnection.christoffelMap_apply_eq_christoffelSecondKind`: the Christoffel map of a
  Levi-Civita connection is given by the Christoffel symbols of the second kind of the chart
  metric.
* `IsLeviCivitaConnection.christoffelSymbol_eq_fderivWithin`: the inverse-matrix index formula
  throughout the chart domain; `christoffelSymbol_eq` is its interior form.
* `IsLeviCivitaConnection.christoffelSymbol_eventuallyEq`: near a point, the scalar Christoffel
  symbols are the coordinates of the Christoffel symbols of the second kind of the chart metric.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3, the Christoffel symbols of the Levi-Civita connection in a coordinate system.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Ch. 5,
  the formula for the Christoffel symbols of the Levi-Civita connection in coordinates.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}

/-! ### Metric compatibility in coordinates -/

section Coordinates

variable [FiniteDimensional ℝ E] {g} {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **Metric compatibility in coordinates.** Let `∇` be compatible with the nondegenerate metric
`g`, and let `y` be any point of the chart domain at `x₀`, including a boundary or corner point.
Writing `G` for the chart metric and `Γ(u, v) = christoffelMap b _ y v u` for the
Christoffel map of `∇` in the trivialization at `x₀`, applied to the field value `v` and the
direction `u`, the derivative within the chart target is
`DG(u)(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`.
-/
theorem IsMetricCompatible.fderivWithin_chartMetric_apply (h : g.IsMetricCompatible cov)
    (hy : y ∈ (extChartAt I x₀).source)
    (u v w : E) :
    fderivWithin ℝ (g.chartMetric x₀) (extChartAt I x₀).target (extChartAt I x₀ y) u v w =
      g.chartMetric x₀ (extChartAt I x₀ y)
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y v u) w +
        g.chartMetric x₀ (extChartAt I x₀ y) v
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y w u) := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  have hd := ((g.contDiffOn_chartMetric x₀) _ ((extChartAt I x₀).map_source hy))
    |>.differentiableWithinAt (by simp)
  have hV (v : E) : MDiffAt (T% (fun y' ↦ e.symm y' v)) y :=
    ((contMDiffOn_symm_baseSet (n := 1) v).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hbase)
  -- The pairing of the fields with constant coordinates `v` and `w` is, near `y`, the chart
  -- metric evaluated on `v` and `w`, composed with the chart.
  have hloc : (fun y' ↦ g y' (e.symm y' v) (e.symm y' w)) =ᶠ[𝓝 y]
      (fun z ↦ g.chartMetric x₀ z v w) ∘ extChartAt I x₀ :=
    eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hy) fun y' hy' ↦
      (g.chartMetric_extChartAt_apply hy' v w).symm
  have hF : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun z ↦ g.chartMetric x₀ z v w) (extChartAt I x₀).target (extChartAt I x₀ y)
      (((fderivWithin ℝ (g.chartMetric x₀) (extChartAt I x₀).target
        (extChartAt I x₀ y)).flip v).flip w) := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((hd.hasFDerivWithinAt.clm_apply
        (hasFDerivWithinAt_const v (extChartAt I x₀ y) (extChartAt I x₀).target)).clm_apply
          (hasFDerivWithinAt_const w (extChartAt I x₀ y) (extChartAt I x₀).target))
        |>.hasMFDerivWithinAt
  have hderiv := (((hF.comp y
      (mdifferentiableAt_extChartAt (by simpa using hy)).hasMFDerivAt.hasMFDerivWithinAt
      (fun _ hz ↦ (extChartAt I x₀).map_source hz)).hasMFDerivAt
        ((isOpen_extChartAt_source x₀).mem_nhds hy))
      |>.congr_of_eventuallyEq hloc).mfderiv
  have hcomp : mvfderiv I (fun y' ↦ g y' (e.symm y' v) (e.symm y' w)) y (e.symm y u) =
      g y (cov (fun y' ↦ e.symm y' v) y (e.symm y u)) (e.symm y w) +
        g y (e.symm y v) (cov (fun y' ↦ e.symm y' w) y (e.symm y u)) :=
    h.mvfderiv_eq (hV v) (hV w) (e.symm y u)
  rw [covariantDerivative_symm_apply_symm b hcov hbase,
    covariantDerivative_symm_apply_symm b hcov hbase,
    ← g.chartMetric_extChartAt_apply hy, ← g.chartMetric_extChartAt_apply hy] at hcomp
  rw [← hcomp]
  have hφ : mfderiv% (extChartAt I x₀) y (e.symm y u) = u := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hy),
      ← e.symmL_apply (R := ℝ) hbase]
    exact e.continuousLinearMapAt_symmL hbase u
  simp only [mvfderiv, hderiv, ContinuousLinearMap.comp_apply]
  -- The tangent identifications for the scalar model space are definitionally identities.
  change _ = fderivWithin ℝ (g.chartMetric x₀) (extChartAt I x₀).target
    (extChartAt I x₀ y) (mfderiv% (extChartAt I x₀) y (e.symm y u)) v w
  rw [hφ]

/-- **Metric compatibility in coordinates.** Let `∇` be compatible with the nondegenerate metric
`g`, and let `y` be a point of the chart domain at `x₀` whose chart image lies in the interior of
the model. Writing `G` for the chart metric and `Γ(u, v) = christoffelMap b _ y v u` for the
Christoffel map of `∇` in the trivialization at `x₀`, applied to the field value `v` and the
direction `u`, the derivative of the chart metric is `DG(u)(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`.
-/
theorem IsMetricCompatible.fderiv_chartMetric_apply (h : g.IsMetricCompatible cov)
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (u v w : E) :
    fderiv ℝ (g.chartMetric x₀) (extChartAt I x₀ y) u v w =
      g.chartMetric x₀ (extChartAt I x₀ y)
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y v u) w +
        g.chartMetric x₀ (extChartAt I x₀ y) v
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y w u) := by
  have htarget : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ y) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  simpa only [fderivWithin_of_mem_nhds (f := g.chartMetric x₀) htarget] using
    h.fderivWithin_chartMetric_apply b hy u v w

/-! ### The Christoffel symbols of a Levi-Civita connection -/

end Coordinates

end TauCeti.Manifold.ContMDiffNondegenerateMetric
