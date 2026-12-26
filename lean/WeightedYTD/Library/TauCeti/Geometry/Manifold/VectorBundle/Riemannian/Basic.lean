/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Basic API for `C^n` Riemannian metrics on vector bundles

A `C^n` Riemannian metric on a vector bundle is in particular a `C^m` Riemannian metric for every
`m ≤ n`. This lets a metric built with more regularity than needed, such as an analytic model
metric, be used by results stated for smooth metrics. The file also evaluates the fibre inner
product space structure that `RiemannianBundle` installs from a `C^n` metric `g`: its inner
product is `g.inner` (`Bundle.ContMDiffRiemannianMetric.inner_eq`) and its squared norm is the
diagonal value `g.inner x v v` (`Bundle.ContMDiffRiemannianMetric.norm_sq`). Over the base set of
an atlas trivialization of a `C^n` vector bundle with finite-dimensional model fibre, a `C^n`
metric reads as a `C^n` family of bilinear forms on the model fibre
(`Bundle.ContMDiffRiemannianMetric.exists_contMDiffOn_apply_eq_inner_symm`).

For a `C^n` metric `g`, the inner product `y ↦ g y (a y, b y)` of two `C^n` sections is a `C^n`
function, within a set, at a point, on a set and globally
(`Bundle.ContMDiffRiemannianMetric.contMDiffWithinAt_inner` and its variants). Mathlib states this
for the metric of an `IsContMDiffRiemannianBundle` instance (`ContMDiffWithinAt.inner_bundle`);
here the metric is a term, so several metrics on the same bundle can be compared.

In a `C^n` Riemannian bundle the squared fibre norm is a `C^n` function on the total space, the
smooth counterpart of `TauCeti.continuous_norm_bundle`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.ofLE`: a `C^n` metric regarded as a `C^m` metric, `m ≤ n`.

## Main results

* `TauCeti.contMDiff_norm_sq_bundle`: the squared fibre norm `z ↦ ‖z.snd‖²` is `C^n` on the total
  space of a `C^n` Riemannian bundle.
* `TauCeti.contDiffAt_sum_inner_bundle_smul`: finite sums of fixed vectors weighted by
  fibrewise inner products of regular maps are regular on a normed parameter space.
* `TauCeti.contDiffAt_sum_inner_tangent_smul`: the corresponding result for tangent vectors
  along a map, using the Riemannian fibre norm.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {m n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The native fibre inner product installed from a metric evaluates to that metric. -/
theorem inner_eq [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
    (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v w : E x) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    Inner.inner ℝ v w = g.inner x v w := by
  -- By construction: Mathlib's scoped fibre `InnerProductSpace` instance for `RiemannianBundle`
  -- is built from `RiemannianMetric.toCore`, whose inner product unfolds to `g.inner`.
  rfl

end Bundle.ContMDiffRiemannianMetric


