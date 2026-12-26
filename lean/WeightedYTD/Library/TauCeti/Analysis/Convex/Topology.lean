/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Convex.Topology of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Sets.Compacts
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.LocallyConvex.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Topological properties of convex sets and segment unions

In a Hausdorff finite-dimensional real topological vector space, the interior of the closure of a
convex set equals its interior (`Convex.interior_closure`, Rockafellar, *Convex Analysis*,
Theorem 6.3); unlike Mathlib's `Convex.interior_closure_eq_interior_of_nonempty_interior`, no
nonempty-interior assumption is needed, because an affine subspace in finite dimension is closed and
so a convex set with empty interior lies in a closed proper affine subspace. Hence a convex set and
its closure have the same frontier (`Convex.frontier_closure`), so measurements of the frontier of a
bounded convex set, such as its surface area, may be computed on its compact closure.

A closed simplex in a finite-dimensional real normed space has nonempty interior exactly when its
vertices span the whole space
(`Affine.Simplex.interior_closedInterior_nonempty_iff_affineSpan_eq_top`), in particular when it
is full-dimensional (`Affine.Simplex.interior_closedInterior_nonempty`).

A convex set symmetric about the origin has `0` in its interior if and only if its interior is
nonempty. This lets volume arguments obtain the neighbourhood of the origin needed to use the
gauge of a symmetric convex set.

The interior of a sum of two convex sets with nonempty interiors is the sum of their
interiors. In particular, this describes the interior of the sum of two interval supports.

A closed segment `segment 𝕜 x y` is compact, being the continuous image of `Icc 0 1`
(`TauCeti.isCompact_segment`). More generally, for segments from a fixed apex `x₀`, the union
`⋃ x ∈ K, segment 𝕜 x₀ x` over a compact set `K` is compact (`IsCompact.biUnion_segment`), and if a
closed set `C` misses `⋃ x ∈ s, segment 𝕜 x₀ x` for an arbitrary set `s`, then `C` also misses
`[x₀, y]` for all `y` in a neighbourhood of `s` (`IsClosed.eventually_disjoint_segment`). In a
topological additive group, the convex join of any two compact sets is compact
(`IsCompact.convexJoin`), so every compact set `K` lies in a compact set star-convex about any
given point `y`, the union of the segments from `y` to `y` and to the points of `K`
(`TopologicalSpace.Compacts.starHull`). For an inducing map `j : U → E` whose range is star-convex
about `y ∈ range j`, the preimages of these star hulls are cofinal among the compact subsets of `U`
(`Topology.IsInducing.exists_compacts_le_starConvex_image`). Over a linearly ordered field with
compact closed intervals (`CompactIccSpace`), in a Hausdorff space with continuous addition and
scalar multiplication, if `convexHull 𝕜 K` is compact and contains `s`, then the closed convex hull
of `insert x s` lies in any set containing `x` and star-convex about every point of `K`
(`IsCompact.closure_convexHull_insert_subset_of_forall_starConvex`). Over a linearly ordered field
with compact closed intervals (`CompactIccSpace`), in a topological vector space, the
convex hull of a finite union of sets with compact convex hulls is compact
(`TauCeti.isCompact_convexHull_union`, `Finset.isCompact_convexHull_biUnion`), although the convex
hull of a single compact set need not be in infinite dimension.

If the unit ray `t • x`, for `t ∈ [0, 1]`, lies in an open set, it has an open parameter
neighborhood whose rays stay in the set throughout a common closed time interval
(`IsOpen.exists_open_radialParameterSet`).
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace TauCeti

/-- A closed segment is compact: it is the continuous image of `Icc 0 1`. -/
theorem isCompact_segment (𝕜 : Type*) {E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
    [TopologicalSpace 𝕜] [CompactIccSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] (x y : E) :
    IsCompact (segment 𝕜 x y) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

end TauCeti


