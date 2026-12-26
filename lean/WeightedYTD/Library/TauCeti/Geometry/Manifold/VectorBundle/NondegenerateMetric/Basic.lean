/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.VectorBundle.FiniteDimensional
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Nondegenerate metrics on a manifold

This file bundles a field of symmetric nondegenerate real bilinear forms on the tangent bundle of
a smooth manifold, of a regularity class `C^k` with `k : ℕ∞ω`; omitting `k` gives smooth metrics.
Positivity is not required, the model space is an arbitrary normed space, and the manifold may
have boundary or corners.

The metric is stored as a native `ContMDiffSection` of the bundle of continuous bilinear forms.
A metric of class `C^k` is also one of every class `C^l` with `l ≤ k`. When the model space is
finite-dimensional, its pointwise nondegeneracy produces flat and sharp musical isomorphisms
through `LinearMap.BilinForm.toDual`. Every Riemannian metric of class `C^k` gives such a
nondegenerate metric, which connects this general carrier to Mathlib's positive-definite
Riemannian carrier.

These objects are the algebraic and differentiable carrier needed to state the Koszul
construction of the Levi-Civita connection for an indefinite metric.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric`: a symmetric nondegenerate tangent bilinear
  form of class `C^k`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.toContMDiffSection_apply`: evaluation of the
  underlying smooth section agrees with evaluation of the metric.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofLE`: the same metric read at a lower
  regularity, with `ofLE_refl` and `ofLE_ofLE`.
* `TauCeti.Manifold.tangentBilinFormInCoordinates`: a tangent bilinear form read in a
  tangent-bundle trivialization, with its symmetry and nondegeneracy on the base set.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inCoordinates`: the metric read in a
  tangent-bundle trivialization, with its symmetry, nondegeneracy and regularity on the base set.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric`: the metric read in the chart at a
  point, a field of symmetric nondegenerate bilinear forms on the chart target, of class `C^k`
  there for `k ≤ ∞`, with `apply_eq_chartMetric_continuousLinearMapAt` (the metric in terms of
  the chart metric) and `contDiffWithinAt_chartMetric` (its regularity within `range I` at any
  point of the chart domain).
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.flat`: its fibrewise flat musical equivalence,
  for a finite-dimensional model space.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.sharp`: the inverse musical equivalence, for a
  finite-dimensional model space.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle`: the metric of a smooth
  Riemannian bundle instance on the tangent bundle, as a smooth nondegenerate metric.
* `Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric`: the positive-definite specialization,
  at every regularity, compatible with lowering the regularity.
* `Bundle.ContMDiffRiemannianMetric.chartMetric_opens_model_space`: on an open subset of a normed
  space, the chart metric of a Riemannian metric is the metric itself.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 2 and 5.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A field of symmetric nondegenerate real bilinear forms on the tangent bundle, of class `C^k`.
Omitting `k` gives a smooth metric.

The form is a native `C^k` section of the continuous-bilinear-form bundle. Nondegeneracy is the
native algebraic predicate on its underlying `LinearMap.BilinForm`, injectivity of the form into
the algebraic dual; it does not impose positivity or choose any signature, and in infinite
dimensions it does not make the form a continuous linear isomorphism onto the continuous dual. -/
structure ContMDiffNondegenerateMetric (k : ℕ∞ω := ∞) where
  /-- The `C^k` section of continuous bilinear forms. -/
  toContMDiffSection :
    Cₛ^k⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯
  /-- The bilinear form in every tangent fibre is symmetric. -/
  symm (x : M) : (toContMDiffSection x).toBilinForm.IsSymm
  /-- The bilinear form in every tangent fibre is nondegenerate. -/
  nondegenerate (x : M) : (toContMDiffSection x).toBilinForm.Nondegenerate

variable {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

instance : CoeFun (ContMDiffNondegenerateMetric (I := I) (M := M) k) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ where
  coe g := g.toContMDiffSection

/-- The underlying field of bilinear forms is of class `C^k`. -/
theorem contMDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) :=
  g.toContMDiffSection.contMDiff

/-! ### Lowering the regularity -/

end ContMDiffNondegenerateMetric

/-! ### Tangent bilinear forms read in a trivialization -/

/-- A bilinear form `ϕ` on the tangent space at `x`, read in the trivialization of the tangent
bundle at `a`: a continuous bilinear form on the model space. It is meaningful for `x` in the base
set of that trivialization. -/
def tangentBilinFormInCoordinates (a x : M)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (fun y : M ↦ TangentSpace I y)
    (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a x a x ϕ

/-- On the base set of the trivialization at `a`, a tangent bilinear form read in that
trivialization pairs two vectors of the model space as the form pairs the tangent vectors with
these coordinates. -/
theorem tangentBilinFormInCoordinates_apply (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : E) :
    tangentBilinFormInCoordinates a x ϕ v w =
      ϕ ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x v)
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x w) := by
  simpa only [tangentBilinFormInCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq] using
    (inCoordinates_apply_eq₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun y : M ↦ TangentSpace I y) (E₂ := fun y : M ↦ TangentSpace I y)
      (E₃ := Bundle.Trivial M ℝ) (x₀ := a) (x := x)
      (ϕ := ϕ) hx hx (by simp) (v := v) (w := w))

namespace ContMDiffNondegenerateMetric

/-! ### The metric read in a trivialization -/

/-- The metric `g` at `x`, read in the trivialization of the tangent bundle at `a`: a continuous
bilinear form on the model space. It is meaningful for `x` in the base set of that
trivialization. -/
def inCoordinates (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a x : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  tangentBilinFormInCoordinates a x (g x)

/-- On the base set of the trivialization at `a`, the metric read in that trivialization pairs two
vectors of the model space as `g` pairs the tangent vectors with these coordinates. -/
theorem inCoordinates_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) (v w : E) :
    g.inCoordinates a x v w =
      g x ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x v)
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x w) :=
  tangentBilinFormInCoordinates_apply a hx (g x) v w

/-- The metric read in the trivialization at `a` is of class `C^k` at every point of its base
set, for `k ≤ ∞`: the tangent-bundle trivializations of a smooth manifold are only smoothly
compatible. -/
theorem contMDiffAt_inCoordinates [ENat.LEInfty k]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) k (g.inCoordinates a) x := by
  have hsec := ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) a).contMDiffAt_section_iff
      (IB := I) (n := k) (s := fun y ↦ g y) (by simpa using hx)).1 (g.contMDiff x)
  simp only [hom_trivializationAt_apply] at hsec
  exact hsec

/-! ### The metric read in a chart -/

section Chart

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x₀ y : M}

/-- The metric `g` read in the chart at `x₀`: at a point `z` of the model space, the bilinear form
on `E` obtained by reading `g` at `(extChartAt I x₀).symm z` in the trivialization of the tangent
bundle at `x₀`. It is meaningful on the chart target `(extChartAt I x₀).target`. -/
def chartMetric (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  g.inCoordinates x₀ ((extChartAt I x₀).symm z)

/-- At the chart image of a point `y` of the chart domain, the chart metric pairs two vectors of
the model space as `g` pairs the tangent vectors at `y` with these coordinates. -/
theorem chartMetric_extChartAt_apply (hy : y ∈ (extChartAt I x₀).source) (u w : E) :
    g.chartMetric x₀ (extChartAt I x₀ y) u w =
      g y ((trivializationAt E (TangentSpace I) x₀).symm y u)
        ((trivializationAt E (TangentSpace I) x₀).symm y w) := by
  rw [chartMetric, (extChartAt I x₀).left_inv hy]
  exact g.inCoordinates_apply x₀ (by simpa using hy) u w

/-- The chart metric is of class `C^k` on the chart target, for `k ≤ ∞`. -/
theorem contDiffOn_chartMetric [ENat.LEInfty k] (x₀ : M) :
    ContDiffOn ℝ k (g.chartMetric x₀) (extChartAt I x₀).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro z hz
  exact (g.contMDiffAt_inCoordinates x₀ (by simpa using (extChartAt I x₀).map_target hz))
    |>.comp_contMDiffWithinAt z (contMDiffOn_extChartAt_symm x₀ z hz)

end Chart

end ContMDiffNondegenerateMetric

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞ω}

/-- A positive-definite Riemannian metric of class `C^n`, viewed as a symmetric nondegenerate
metric of class `C^n` without forgetting its fibrewise values. -/
def toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) n where
  toContMDiffSection := ⟨g.inner, g.contMDiff⟩
  symm x := ⟨g.symm x⟩
  nondegenerate x := by
    constructor <;>
    · intro v hv
      by_contra hv0
      exact (g.pos x v hv0).ne' (hv v)

/-- Viewing a Riemannian metric as a nondegenerate metric preserves its pointwise pairing. -/
@[simp]
theorem toNondegenerateMetric_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    g.toNondegenerateMetric x v w = g.inner x v w :=
  (rfl)

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section RiemannianBundle

variable (I M) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The metric of a smooth Riemannian bundle structure on the tangent bundle, viewed as a smooth
symmetric nondegenerate metric. -/
def ofRiemannianBundle : ContMDiffNondegenerateMetric (I := I) (M := M) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).toNondegenerateMetric

/-- The metric of a Riemannian bundle structure pairs tangent vectors by their inner product. -/
@[simp]
theorem ofRiemannianBundle_apply (x : M) (v w : TangentSpace I x) :
    ofRiemannianBundle I M x v w = inner ℝ v w := by
  simp only [ofRiemannianBundle,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

end RiemannianBundle

end TauCeti.Manifold.ContMDiffNondegenerateMetric
