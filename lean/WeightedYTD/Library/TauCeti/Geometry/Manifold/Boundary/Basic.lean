/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Boundary.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Chart-independent detection of manifold boundary points

This file restates Mathlib's chart-independence results for interior and boundary points against
the range of a model with corners. This is the form used when computing the boundary of a concrete
model.

Mathlib states chart independence for charts of the atlas. The charts produced by local normal
forms, such as the charts of `Manifold.IsImmersionAt`, are only known to lie in the maximal atlas,
so the chart-independence statements here are proved for every chart of
`IsManifold.maximalAtlas`. Membership in the
maximal atlas makes a chart a local diffeomorphism, so Mathlib's
`IsLocalDiffeomorphAt.isInteriorPoint_iff` gives chart independence without a global `IsManifold`
assumption on the charted space.

Under `IsManifold` at nonzero regularity, the preferred extended chart also sends an intrinsic
interior point to coordinates with a neighborhood inside the extended chart target, and its inverse
sends a point of its target to an interior point exactly when that point lies in the interior of
the range of the model.
-/

public section

open Set Topology

open scoped Manifold

namespace TauCeti.ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : WithTop ℕ∞}
  {e e' : OpenPartialHomeomorph M H} {x : M}

/-- A preferred chart target is a neighborhood of the coordinates of an intrinsic interior
point at any nonzero manifold regularity. The model may have boundary or corners. -/
theorem extChartAt_target_mem_nhds_of_isInteriorPoint [IsManifold I k M] (hk : k ≠ 0)
    (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) (hi : I.IsInteriorPoint x) :
    (extChartAt I α).target ∈ nhds (extChartAt I α x) := by
  have h := (I.isInteriorPoint_iff_of_mem_atlas hk (chart_mem_atlas H α)
    (by simpa only [extChartAt_source] using hx)).mp hi
  exact mem_interior_iff_mem_nhds.mp h

/-- An interior point of a charted space is detected by any maximal-atlas chart around it,
provided its differentiability exponent is nonzero. -/
theorem isInteriorPoint_iff_mem_interior_range (hk : k ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I k M) (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ I (e x) ∈ interior (range I) := by
  simpa only [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply] using
    (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hx).isInteriorPoint_iff hk

/-- A boundary point of a charted space is detected by any maximal-atlas chart around it,
provided its differentiability exponent is nonzero. -/
theorem isBoundaryPoint_iff_mem_frontier_range (hk : k ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I k M) (hx : x ∈ e.source) :
    I.IsBoundaryPoint x ↔ I (e x) ∈ frontier (range I) := by
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_mem_interior_range hk he hx, I.isClosed_range.frontier_eq]
  simp

end TauCeti.ModelWithCorners
