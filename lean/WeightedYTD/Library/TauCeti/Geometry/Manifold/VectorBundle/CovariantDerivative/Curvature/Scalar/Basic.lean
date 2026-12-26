/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import WeightedYTD.Library.TauCeti.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.Real
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Scalar curvature of a smooth connection

The scalar curvature of a connection on a Riemannian tangent bundle is the metric trace of its
Ricci tensor. The definition is basis-free; in an orthonormal basis it is the sum of the diagonal
Ricci curvatures. In the chart-local frame of a tangent trivialization it is the classical
contraction `gⁱʲ Rᵢⱼ` of the Ricci coefficients against the inverse Gram matrix. Applying it to
the Levi-Civita connection gives the scalar curvature of a Riemannian manifold; for a smooth
metric `g`, `Bundle.ContMDiffRiemannianMetric.scalarCurvature` records it as a function of `g`, so
that several metrics on one manifold can be compared. For a metric `f g` rescaled by a positive
function, `Bundle.ContMDiffRiemannianMetric.scalarCurvature_rescale_eq_sum` computes its scalar
curvature in an orthonormal basis for `g`.

As for `CovariantDerivative.ricciTensor`, the connection need not preserve the metric or be torsion
free. The pointwise formulas do not need the metric to vary smoothly; for a smooth metric, the
chart formula shows that scalar curvature is a smooth function. Compactness and absence of
boundary are not required.

For the convention
`R(w,u)v = κ (⟨u,v⟩ w - ⟨w,v⟩ u)`, the scalar curvature is `n (n - 1) κ` in
real dimension `n`. Consequently, in dimension at least two, a function `κ` for which the curvature
has this form near a point is differentiable there
(`CovariantDerivative.mdifferentiableAt_of_eventually_curvatureTensor_eq_smul_inner_sub`).
Likewise, a function `a` with `Ric = a g` near a point is smooth there, in every dimension
(`CovariantDerivative.contMDiffAt_of_eventually_ricciTensor_eq_smul_inner`).

The definition and convention follow J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
Springer GTM 176 (2018), Chapter 7.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The scalar curvature of a smooth connection on the tangent bundle, defined as the metric
trace of its Ricci tensor. -/
def scalarCurvature (x : M) : ℝ :=
  LinearMap.BilinMap.metricTrace (cov.ricciTensor x)

/-- Scalar curvature is the metric trace of Ricci curvature. -/
theorem scalarCurvature_apply (x : M) :
    cov.scalarCurvature x = LinearMap.BilinMap.metricTrace (cov.ricciTensor x) :=
  (rfl)

/-- In an orthonormal basis, scalar curvature is the sum of the diagonal Ricci curvatures. -/
theorem scalarCurvature_eq_sum {i : Type*} [Fintype i] (x : M)
    (b : OrthonormalBasis i ℝ (TangentSpace I x)) :
    cov.scalarCurvature x = ∑ j, cov.ricciTensor x (b j) (b j) := by
  rw [scalarCurvature_apply]
  exact LinearMap.BilinMap.metricTrace_eq_sum _ b

open Riemannian.Tensor in
/-- In the chart-local frame `eᵢ` at `a`, scalar curvature is the contraction `gⁱʲ Ric(eᵢ, eⱼ)`
of the Ricci coefficients against the inverse Gram matrix of the frame. This holds at every point
of the chart source; the frame need not be orthonormal. -/
theorem scalarCurvature_eq_sum_chartInvGramMatrix (a : M) {x : M}
    (hx : x ∈ (chartAt H a).source) :
    cov.scalarCurvature x = ∑ i, ∑ j, chartInvGramMatrix (I := I) a x i j *
      cov.ricciTensor x (chartLocalFrame (I := I) a i x) (chartLocalFrame (I := I) a j x) := by
  rw [scalarCurvature_apply, metricTrace_eq_sum_chartInvGramMatrix a hx]
  simp only [smul_eq_mul]

open Riemannian.Tensor in
/-- The scalar curvature of a smooth connection on the tangent bundle is `C^n` when the metric is
`C^n`. Neither metric compatibility nor vanishing torsion is required, so this applies in
particular to the Levi-Civita connection of a smooth metric. -/
theorem contMDiff_scalarCurvature {n : ℕ∞}
    [IsContMDiffRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    ContMDiff I 𝓘(ℝ) n cov.scalarCurvature := by
  have : IsManifold I ((n : ℕ∞ω) + 1) M := .of_le (n := ∞) (by exact_mod_cast le_top)
  intro a
  have hGinv (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) n (fun x ↦ chartInvGramMatrix (I := I) a x i j)
        (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartInvGramMatrix_entry (I := I) (n := n) a i j
  have hsum : ContMDiffOn I 𝓘(ℝ) n
      (fun x ↦ ∑ i, ∑ j, chartInvGramMatrix (I := I) a x i j *
        cov.ricciTensor x (chartLocalFrame (I := I) a i x) (chartLocalFrame (I := I) a j x))
      (chartAt H a).source :=
    contMDiffOn_finsetSum fun i _ ↦ contMDiffOn_finsetSum fun j _ ↦
      (hGinv i j).mul
        ((cov.contMDiffOn_ricciTensor_chartLocalFrame a i j).of_le (by exact_mod_cast le_top))
  exact (hsum.congr fun x hx ↦ cov.scalarCurvature_eq_sum_chartInvGramMatrix a hx).contMDiffAt
    ((chartAt H a).open_source.mem_nhds (mem_chart_source H a))

end CovariantDerivative

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The scalar curvature of a smooth Riemannian metric `g`: the scalar curvature of the
Levi-Civita connection of `g`, with `g` as the fibre inner product. -/
def scalarCurvature (x : M) : ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x

/-- The scalar curvature of `g` is that of its Levi-Civita connection, with `g` installed as the
fibre inner product. -/
theorem scalarCurvature_def (x : M) :
    g.scalarCurvature x =
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x :=
  (rfl)

/-- The scalar curvature of a smooth Riemannian metric is a smooth function. -/
theorem contMDiff_scalarCurvature : ContMDiff I 𝓘(ℝ) ∞ g.scalarCurvature := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature

/-- The scalar curvature of a smooth Riemannian metric is continuous. -/
theorem continuous_scalarCurvature : Continuous g.scalarCurvature :=
  g.contMDiff_scalarCurvature.continuous

end Bundle.ContMDiffRiemannianMetric
