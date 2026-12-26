/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Giada Franz, Otis Chodosh
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.Laplacian of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Trace
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.BilinearForm.End
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.LinearMap
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.Defs
import WeightedYTD.Library.TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.LieBracket
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorField.Regularity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.Module
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Bilinear
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Prod
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import WeightedYTD.Library.TauCeti.Analysis.Matrix.EuclideanLin
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation
import WeightedYTD.Library.TauCeti.LinearAlgebra.Dimension.Submodule
import WeightedYTD.Library.TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.BilinearForm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Divergence, Hessian, and Laplace–Beltrami operators

This file introduces the pointwise Riemannian divergence as the trace of the Levi–Civita
covariant derivative, the scalar Hessian obtained by pairing that derivative of the gradient,
and the Laplace–Beltrami operator with the convention `Δ = div ∘ grad`.  The orthonormal-basis
trace formula makes the relationship between the Laplacian and the Hessian explicit, and
`ModelWithCorners.laplaceBeltrami_eq_metricTrace_hessianForm` identifies the Laplacian with the
metric trace of the Hessian as a continuous bilinear form `ModelWithCorners.hessianForm`, which is
symmetric at points of `C²` regularity, homogeneous where the gradient is differentiable at the
point, and additive when in addition both functions are differentiable near the point. The
linearity laws of the Laplacian are the metric traces of those of the Hessian form, under the same
hypotheses. The operator laws include the Leibniz rule and the chain rule
`Δ (h ∘ f) = h'(f) Δ f + h''(f) |grad f|²` for a real function `h`, with its special case
`Δ (log f) = Δ f / f - |grad f|² / f²`. On a finite-dimensional normed space whose metric is a
field of bilinear forms `g`, the Hessian in linear coordinates is `D²f(u, v) - Df(Γ(u, v))` with
`Γ` the Christoffel symbols of `g`. On a finite-dimensional inner-product space, the operator
agrees with Mathlib's flat Laplacian, constant vector fields have divergence `0`, the Hessian of
the squared norm is twice the inner product, that of the quadratic form `x ↦ ⟪A x, x⟫` of a
symmetric `A` is `2 ⟪A v, w⟫`, and the Hessian of a linear functional vanishes. The Hessian
conventions follow Lee, *Introduction to Riemannian Manifolds*, Chapter 3.

The Laplace–Beltrami locality lemmas are adapted from Giada Franz's locality helper.
The operator depends only on the germ of the function: locally equal functions have equal
Hessian forms (`ModelWithCorners.hessianForm_congr_of_eventuallyEq`), hence equal Laplacians,
when the gradient is differentiable at the point, and the Laplacian vanishes off the function's
topological support without any regularity assumption.

The pointwise Hessian linearity lemmas are adapted from Otis Chodosh's formalization in
`riccardobrasca/ColdingMinicozziTheory`,
`ForTauCeti/Geometry/Manifold/Riemannian/Hessian/Contact.lean`,
revision `d540eafdb38a37ee49e7298d601131ceaa207ced`.
-/

noncomputable section
public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The Riemannian divergence of a vector field, defined as the trace of its
Levi–Civita covariant derivative. -/
noncomputable def divergence (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    (CovariantDerivative.leviCivitaConnection I M X x).toLinearMap

theorem divergence_def (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) (x : M) :
    divergence I X x =
      LinearMap.trace ℝ (TangentSpace I x)
        (CovariantDerivative.leviCivitaConnection I M X x).toLinearMap := by
  rw [divergence]

/-- A `C^(n + 1)` vector field on a `C^m` Riemannian manifold with `C^k` metric has `C^n`
divergence when `n + 2 ≤ m` and `n + 1 ≤ k`. -/
theorem contMDiff_divergence {n m k : ℕ∞ω}
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [IsManifold I m M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent (n + 1)
      (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ) n (divergence I X) := by
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y
        ((CovariantDerivative.leviCivitaConnection I M X y))) Set.univ := by
    exact CovariantDerivative.contMDiffOn_leviCivitaConnection (n := n) (m := m) (k := k)
      isOpen_univ hm hk hX.contMDiffOn
  intro x
  let _ : IsManifold I (n + 1) M := IsManifold.of_le (n := m)
    ((by gcongr; norm_num : n + 1 ≤ n + 2).trans hm)
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have he : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y
        ((CovariantDerivative.leviCivitaConnection I M X y))) e.baseSet := hA.mono (by simp)
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) n
      (fun y ↦ (eh ⟨y, CovariantDerivative.leviCivitaConnection I M X y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact he
  have ht : ContMDiffOn I 𝓘(ℝ) n
      (fun y ↦ TauCeti.traceCLM ℝ E
        ((eh ⟨y, CovariantDerivative.leviCivitaConnection I M X y⟩).2)) e.baseSet := by
    exact ContMDiffOn.clm_apply contMDiffOn_const heh
  have hEq (y : M) (hy : y ∈ e.baseSet) :
      TauCeti.traceCLM ℝ E ((eh ⟨y, CovariantDerivative.leviCivitaConnection I M X y⟩).2) =
        divergence I X y := by
    let L := e.continuousLinearEquivAt ℝ y hy
    have hconj : (eh ⟨y, CovariantDerivative.leviCivitaConnection I M X y⟩).2 =
        L.toContinuousLinearMap.comp
          ((CovariantDerivative.leviCivitaConnection I M X y).comp
            L.symm.toContinuousLinearMap) := by
      ext v
      simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy]
    rw [hconj, TauCeti.traceCLM_apply, divergence]
    have hcomp :
        (L.toContinuousLinearMap.comp
          ((CovariantDerivative.leviCivitaConnection I M X y).comp
            L.symm.toContinuousLinearMap)).toLinearMap =
          L.toLinearEquiv.conj
            (CovariantDerivative.leviCivitaConnection I M X y).toLinearMap := by
      ext v
      rfl
    rw [hcomp, LinearMap.trace_conj']
  refine (ht.congr (fun y hy ↦ (hEq y hy).symm)).contMDiffAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))

/-- The divergence of a `C¹` vector field on a `C²` Riemannian manifold with `C¹` metric is
continuous. -/
theorem continuous_divergence {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X)) :
    Continuous (divergence I X) :=
  (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
    (by simpa using hX)).continuous

/-- The scalar Hessian of `f` at `x` as a continuous bilinear form on the tangent space,
`(v, w) ↦ ⟪∇_v grad f, w⟫`: the metric lowering of the Levi–Civita covariant derivative of the
gradient. Its values are `TauCeti.Manifold.hessian` (`ModelWithCorners.hessianForm_apply`). -/
noncomputable def _root_.ModelWithCorners.hessianForm (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ).comp (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x)

/-- The Hessian form is the metric lowering `innerSL ℝ ∘L ∇ grad f` of the Levi–Civita covariant
derivative of the gradient. -/
theorem _root_.ModelWithCorners.hessianForm_def (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) :
    I.hessianForm f x =
      (innerSL ℝ).comp (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x) := by
  rw [ModelWithCorners.hessianForm]

/-- The scalar Hessian of `f`, pairing the covariant derivative of its gradient with a second
tangent vector: the values of `ModelWithCorners.hessianForm`. -/
noncomputable def hessian (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  I.hessianForm f x v w

/-- The scalar Hessian of `f` is `⟪∇_v grad f, w⟫` for the Levi–Civita connection. -/
theorem _root_.ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    hessian I f x v w =
      inner ℝ (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x v) w := by
  rw [hessian, I.hessianForm_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Evaluating the Hessian form at two tangent vectors gives `TauCeti.Manifold.hessian`. -/
@[simp]
theorem _root_.ModelWithCorners.hessianForm_apply (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    I.hessianForm f x v w = hessian I f x v w := by
  rw [hessian]

section HessianSymmetry

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The Hessian applied to a vector field and a differentiable vector field is the directional
derivative of the directional derivative of `f`, minus the derivative in the covariant derivative
direction. -/
theorem hessian_apply_eq_mvfderiv_sub [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (x : M) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (V W : (y : M) → TangentSpace I y)
    (hW : MDiffAt (T% W) x) :
    hessian I f x (V x) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x) -
        mvfderiv I f x ((CovariantDerivative.leviCivitaConnection I M W) x (V x)) := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hG : ContMDiffAt I I.tangent 1
      (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
    simpa only [one_add_one_eq_two] using
      (contMDiffAt_mgradient (I := I) (f := f) (x := x) (n := 1)
        (by simpa only [one_add_one_eq_two] using hf))
  have hG' : MDiffAt (T% (mgradient I f)) x := hG.mdifferentiableAt (by simp)
  have hinner :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      V (σ := mgradient I f) (τ := W) hG' hW
  have hinner' : (fun y ↦ inner ℝ (mgradient I f y) (W y)) =
      (fun y ↦ mvfderiv I f y (W y)) := by
    funext y
    exact inner_mgradient (I := I) (f := f) (x := y) (W y)
  rw [hinner'] at hinner
  have _ :
      mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x) =
        inner ℝ (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x (V x))
            (W x) +
          inner ℝ (mgradient I f x)
            ((CovariantDerivative.leviCivitaConnection I M W) x (V x)) := by
    simpa only [Function.comp_apply] using hinner
  have hgrad := inner_mgradient (I := I) (f := f) (x := x)
    ((CovariantDerivative.leviCivitaConnection I M W) x (V x))
  rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
  linarith

/-- The Hessian of a twice continuously differentiable function is symmetric for the
Levi–Civita connection. -/
theorem hessian_symm [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (x : M) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (v w : TangentSpace I x) :
    hessian I f x v w = hessian I f x w v := by
  let V : (y : M) → TangentSpace I y := FiberBundle.extend E v
  let W : (y : M) → TangentSpace I y := FiberBundle.extend E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hessianVW := hessian_apply_eq_mvfderiv_sub x hf V W hW
  have hessianWV := hessian_apply_eq_mvfderiv_sub x hf W V hV
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := 2) hmin
  -- The mixed-derivative identity and torsion-freeness identify the remaining bracket term.
  have hbracket := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ)
    (n := (2 : ℕ∞ω)) hf (by simp) hV hW
  have hzero :
      (CovariantDerivative.leviCivitaConnection I M).torsion x (V x) (W x) = 0 := by
    rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero I]
    simp
  have htw := CovariantDerivative.torsion_apply
    (CovariantDerivative.leviCivitaConnection I M) hV hW
  rw [hzero] at htw
  have htw' :
      CovariantDerivative.leviCivitaConnection I M W x (V x) -
          CovariantDerivative.leviCivitaConnection I M V x (W x) =
        VectorField.mlieBracket I V W x := by
    exact sub_eq_zero.mp htw.symm
  dsimp [V, W] at hessianVW hessianWV htw' hbracket
  simp only [FiberBundle.extend_apply_self] at hessianVW hessianWV htw' hbracket
  have htw_mvfderiv := congrArg (mvfderiv I f x) htw'
  simp only [map_sub] at htw_mvfderiv
  -- The two directional-derivative equations now differ only by the torsion equation.
  rw [hessianVW, hessianWV]
  linarith [hbracket, htw_mvfderiv]

end HessianSymmetry

/-- The Laplace–Beltrami operator, with the sign convention `Δ = div ∘ grad`. -/
noncomputable def laplaceBeltrami (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) : ℝ :=
  divergence I (mgradient I f) x

theorem laplaceBeltrami_def (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) :
    laplaceBeltrami I f x = divergence I (mgradient I f) x := by
  rw [laplaceBeltrami]

/-- The Laplace–Beltrami operator is the metric trace of the Hessian form. -/
theorem _root_.ModelWithCorners.laplaceBeltrami_eq_metricTrace_hessianForm
    (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] (f : M → ℝ) (x : M) :
    laplaceBeltrami I f x =
      LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (I.hessianForm f x)) := by
  -- The Hessian form is the metric lowering of the covariant derivative of the gradient.
  rw [laplaceBeltrami_def, divergence_def, I.hessianForm_def,
    ContinuousLinearMap.toLinearMap₁₂_comp, ContinuousLinearMap.toLinearMap₁₂_innerSL, ← innerₗ,
    ← LinearMap.BilinForm.trace_bilinFormToEnd, LinearMap.bilinFormToEnd_innerₗ_comp]

/-- On a `C^m` manifold with a `C^k` Riemannian metric, the Laplace--Beltrami operator of a
`C^(n + 2)` function is `C^n` when `n + 2 ≤ m` and `n + 1 ≤ k`; like the flat Laplacian, it
loses two derivatives.  The finite-regularity statement is useful when the operator is used under
an integral, where smoothness of the resulting scalar function must be supplied explicitly. -/
theorem contMDiff_laplaceBeltrami {n m k : ℕ∞ω}
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [IsManifold I m M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 2) f) :
    ContMDiff I 𝓘(ℝ) n (laplaceBeltrami I f) := by
  let _ : IsManifold I (n + 1 + 1) M := IsManifold.of_le (n := m) (by
    simpa only [add_assoc, one_add_one_eq_two] using hm)
  let _ : IsContMDiffRiemannianBundle I (n + 1) E
      (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := k) hk
  have hgrad : ContMDiff I I.tangent (n + 1)
      (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) := by
    simpa only [add_assoc] using
      (contMDiff_mgradient (I := I) (n := n + 1)
        (f := f) (by simpa only [add_assoc, one_add_one_eq_two] using hf))
  have hdiv := contMDiff_divergence (I := I) (n := n) (m := m) (k := k) hm hk hgrad
  have hEq : laplaceBeltrami I f = divergence I (mgradient I f) := by
    funext x
    exact laplaceBeltrami_def I f x
  rw [hEq]
  exact hdiv

/-- For a `C¹` Riemannian metric, the Laplace--Beltrami operator of a `C²` function is
continuous. -/
theorem continuous_laplaceBeltrami
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    Continuous (laplaceBeltrami I f) :=
  (contMDiff_laplaceBeltrami (n := 0) (m := 2) (k := 1) (by simp) (by simp)
    (by simpa using hf)).continuous

section OperatorLaws

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The divergence of the zero vector field is zero. -/
@[simp]
theorem divergence_zero (x : M) : divergence I 0 x = 0 := by
  simp [divergence]

/-- Divergence is additive at a point where both vector fields are differentiable. -/
theorem divergence_add (X Y : (x : M) → TangentSpace I x) (x : M)
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) x) :
    divergence I (X + Y) x = divergence I X x + divergence I Y x := by
  simp only [divergence,
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hX hY,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Product rule for the divergence at a point where `f` and `X` are differentiable:
`divergence I (f • X) x = f x * divergence I X x + mvfderiv I f x (X x)`.
This is the pointwise input for integrating the Laplace--Beltrami operator by parts. -/
theorem divergence_smul_function (f : M → ℝ) (X : (x : M) → TangentSpace I x) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x) :
    divergence I (f • X) x = f x * divergence I X x + mvfderiv I f x (X x) := by
  have h := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz
    hX hf
  rw [divergence, h]
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul]
  -- Name the projection from the continuous rank-one constructor before applying the trace rule.
  have h_smulRight :
      ((d% f x).smulRight (X x)).toLinearMap = (d% f x).toLinearMap.smulRight (X x) := by
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe]
  -- The `d%` notation is `mvfderiv`; use its named coercion fact at the final application.
  have h_trace :
      LinearMap.trace ℝ (TangentSpace I x) ((d% f x).smulRight (X x)).toLinearMap =
        mvfderiv I f x (X x) := by
    rw [h_smulRight, LinearMap.trace_smulRight]
    exact congrFun (ContinuousLinearMap.coe_coe (d% f x)) (X x)
  rw [h_trace]
  simp only [smul_eq_mul, divergence]

/-- Divergence is additive over a finite family of vector fields, at a point where every field is
differentiable. -/
theorem divergence_finsetSum {ι : Type*} (s : Finset ι) (X : ι → (x : M) → TangentSpace I x)
    (x : M)
    (hX : ∀ i ∈ s, MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X i y⟩ : TangentBundle I M)) x) :
    divergence I (fun y ↦ ∑ i ∈ s, X i y) x = ∑ i ∈ s, divergence I (X i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact divergence_zero I x
  | insert i s hi h =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hX
    simp only [Finset.sum_insert hi, ← h hX.2]
    exact divergence_add I (X i) (fun y ↦ ∑ j ∈ s, X j y) x hX.1
      (MDifferentiableAt.sum_section hX.2)

/-- The divergence vanishes off the topological support of a vector field, since the field is zero
near such a point. No regularity of the field is needed. -/
theorem divergence_eq_zero_of_notMem_tsupport {X : (x : M) → TangentSpace I x} {x : M}
    (hx : x ∉ tsupport (α := E) X) : divergence I X x = 0 := by
  have h : (fun y ↦ (X y : E)) =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hT : (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) =ᶠ[nhds x]
      fun y ↦ (⟨y, (0 : (x : M) → TangentSpace I x) y⟩ : TangentBundle I M) :=
    h.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy
  have h0 : MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, (0 : (x : M) → TangentSpace I x) y⟩ : TangentBundle I M)) x :=
    mdifferentiableAt_zeroSection ..
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [divergence_def, hcov.congr_of_eventuallyEq (h0.congr_of_eventuallyEq hT) h0 Filter.univ_mem h,
    hcov.zero]
  simp

/-- The divergence of a compactly supported vector field is compactly supported. -/
protected theorem _root_.HasCompactSupport.divergence {X : (x : M) → TangentSpace I x}
    (hX : HasCompactSupport (β := E) X) : HasCompactSupport (divergence I X) :=
  hX.mono' fun _ hx ↦ by_contra fun h ↦ hx (divergence_eq_zero_of_notMem_tsupport I h)

/-- The Hessian form is additive at `x` when both functions are differentiable near `x` and
their gradients are differentiable at `x`. -/
theorem _root_.ModelWithCorners.hessianForm_add_of_mdifferentiableAt_mgradient {f g : M → ℝ}
    {x : M} (hf : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ) f y)
    (hg : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ) g y)
    (hf' : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x)
    (hg' : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I g y⟩ : TangentBundle I M)) x) :
    I.hessianForm (f + g) x = I.hessianForm f x + I.hessianForm g x := by
  have hev := mgradient_add_eventuallyEq hf hg
  have hsum := mdifferentiableAt_add_section hf' hg'
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [I.hessianForm_def, I.hessianForm_def, I.hessianForm_def,
    hcov.congr_of_eventuallyEq
      (hsum.congr_of_eventuallyEq (hev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy))
      hsum Filter.univ_mem hev,
    hcov.add hf' hg', ContinuousLinearMap.comp_add]

/-- The Hessian form commutes with constant scalar multiplication at a point where the gradient
is differentiable. -/
theorem _root_.ModelWithCorners.hessianForm_smul_of_mdifferentiableAt_mgradient (c : ℝ)
    {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x) :
    I.hessianForm (c • f) x = c • I.hessianForm f x := by
  rw [I.hessianForm_def, I.hessianForm_def, mgradient_smul,
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hf,
    ContinuousLinearMap.comp_smul]

/-- Negating a function negates its Hessian form at a point where its gradient is
differentiable. -/
theorem _root_.ModelWithCorners.hessianForm_neg_of_mdifferentiableAt_mgradient {f : M → ℝ}
    {x : M}
    (hf : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x) :
    I.hessianForm (-f) x = -I.hessianForm f x := by
  rw [← neg_one_smul ℝ f, I.hessianForm_smul_of_mdifferentiableAt_mgradient (-1) hf,
    neg_one_smul ℝ (I.hessianForm f x)]

/-- The Hessian form respects subtraction at `x` when both functions are differentiable near `x`
and their gradients are differentiable at `x`. -/
theorem _root_.ModelWithCorners.hessianForm_sub_of_mdifferentiableAt_mgradient {f g : M → ℝ}
    {x : M} (hf : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ) f y)
    (hg : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ) g y)
    (hf' : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x)
    (hg' : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I g y⟩ : TangentBundle I M)) x) :
    I.hessianForm (f - g) x = I.hessianForm f x - I.hessianForm g x := by
  have hg'' : MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, mgradient I (-g) y⟩ : TangentBundle I M)) x := by
    simpa only [mgradient_neg, Pi.neg_apply] using mdifferentiableAt_neg_section hg'
  -- Instance search for `AddGroup` on the continuous bilinear forms on `T_x M` times out; supply it
  -- from their `AddCommGroup` instance.
  let _ : AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := inferInstance
  rw [sub_eq_add_neg f g, I.hessianForm_add_of_mdifferentiableAt_mgradient hf
    (hg.mono fun _ hy ↦ hy.neg) hf' hg'', I.hessianForm_neg_of_mdifferentiableAt_mgradient hg',
    ← sub_eq_add_neg]

/-- The Laplace–Beltrami operator vanishes on constants. -/
@[simp]
theorem laplaceBeltrami_const (c : ℝ) (x : M) :
    laplaceBeltrami I (fun _ : M ↦ c) x = 0 := by
  simp [laplaceBeltrami]

/-- The Laplace–Beltrami operator respects subtraction at `x` when both functions are
differentiable near `x` and their gradients are differentiable at `x`. -/
theorem _root_.ModelWithCorners.laplaceBeltrami_sub_of_mdifferentiableAt_mgradient {f g : M → ℝ}
    {x : M}
    (hf : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ) f y)
    (hg : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ) g y)
    (hf' : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x)
    (hg' : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I g y⟩ : TangentBundle I M)) x) :
    laplaceBeltrami I (f - g) x = laplaceBeltrami I f x - laplaceBeltrami I g x := by
  -- Instance search for `AddGroup` on the continuous bilinear forms on `T_x M` times out; supply it
  -- from their `AddCommGroup` instance.
  let _ : AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := inferInstance
  simp only [I.laplaceBeltrami_eq_metricTrace_hessianForm,
    I.hessianForm_sub_of_mdifferentiableAt_mgradient hf hg hf' hg', map_sub]

/-- The Laplace–Beltrami operator is additive with respect to subtraction of `C²` functions. -/
theorem laplaceBeltrami_sub {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    laplaceBeltrami I (f - g) x = laplaceBeltrami I f x - laplaceBeltrami I g x :=
  I.laplaceBeltrami_sub_of_mdifferentiableAt_mgradient
    ((hf x).eventually_mdifferentiableAt two_ne_zero)
    ((hg x).eventually_mdifferentiableAt two_ne_zero) (mdifferentiableAt_mgradient (hf x))
    (mdifferentiableAt_mgradient (hg x))

end OperatorLaws

/-- The Laplace–Beltrami operator is the trace of the scalar Hessian in every orthonormal basis. -/
theorem laplaceBeltrami_eq_sum_hessian (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (f : M → ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I f x = ∑ i, hessian I f x (b i) (b i) := by
  rw [I.laplaceBeltrami_eq_metricTrace_hessianForm, LinearMap.BilinMap.metricTrace_eq_sum _ b]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, I.hessianForm_apply]

/-! ### Linear coordinates -/

/-! ### The flat model -/

open scoped Gradient Laplacian

end TauCeti.Manifold
