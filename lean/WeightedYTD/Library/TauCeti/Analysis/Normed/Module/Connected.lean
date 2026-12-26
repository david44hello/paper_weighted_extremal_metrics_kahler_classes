/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Normed.Module.Connected of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import WeightedYTD.Library.TauCeti.Topology.ConnectedComponents

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Connectedness of punctured balls, annuli and thickenings

In an affine space over a real seminormed space of dimension greater than one, removing a countable
set from an open ball of positive radius leaves a path-connected set; in particular so does
removing the centre. This is the local form of Mathlib's
`Set.Countable.isPathConnected_compl_of_one_lt_rank`, to which it reduces through the homeomorphism
`OpenPartialHomeomorph.univBall` of the model vector space onto the ball. The punctured ball is
the local input for showing that removing a discrete set from a connected manifold of dimension
greater than one keeps it connected: through a partial homeomorphism to the affine space, every
point of its source has arbitrarily small neighbourhoods whose punctured versions are connected.
On an open subset of the affine space itself, applying `TauCeti.isPreconnected_compl_of_isDiscrete`
to the open subtype shows that removing a set relatively closed and discrete in `U` from a
preconnected open set `U` keeps it preconnected
(`IsPreconnected.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank`), without manifold machinery.

In any real seminormed space, the `δ`-thickening of a preconnected set is again preconnected
(`IsPreconnected.thickening`), because `thickening δ s = s + ball 0 δ` is the continuous sum image
of the product of two preconnected sets.

## Main declarations

* `Set.Countable.isPathConnected_ball_sdiff`: an open ball with a countable set removed is path
  connected.
* `TauCeti.isPathConnected_ball_sdiff_singleton`, `TauCeti.isConnected_ball_sdiff_singleton`: a
  punctured open ball is path connected, hence connected.
* `TauCeti.isPreconnected_setOf_le_norm_sub_le`: closed annuli in real normed spaces of dimension
  at least two are preconnected.
* `TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source`: every point in the
  source of a partial homeomorphism to the affine space has arbitrarily small neighbourhoods whose
  punctured versions are connected.
* `IsPreconnected.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank`: removing a set relatively closed
  and discrete in `U` from a preconnected open subset `U` of a real affine space of dimension
  greater than one keeps it preconnected.
* `IsPreconnected.thickening`: the `δ`-thickening of a preconnected set in a real seminormed space
  is preconnected.
* `TauCeti.instConnectedSpaceNonZero`: the nonzero vectors of a nontrivial complex normed space are
  connected, since as a real vector space it has dimension at least two.
-/

public section

open Metric Set Topology
open scoped Pointwise

namespace TauCeti

variable {E P : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace P] [NormedAddTorsor E P]

/-- In an affine space over a real seminormed space of dimension greater than one, an open ball of
positive radius with a countable set removed is path connected. -/
theorem _root_.Set.Countable.isPathConnected_ball_sdiff (h : 1 < Module.rank ℝ E) {s : Set P}
    (hs : s.Countable) (x : P) {r : ℝ} (hr : 0 < r) : IsPathConnected (ball x r \ s) := by
  set e := OpenPartialHomeomorph.univBall x r
  have he : Function.Injective e :=
    e.toPartialEquiv.injective_of_source_eq_univ (OpenPartialHomeomorph.univBall_source x r)
  -- `e` maps the whole vector space onto the ball, so `ball x r \ s` is the image of `(e ⁻¹' s)ᶜ`.
  have hrange : range e = ball x r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source x r, e.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target x hr]
  rw [← hrange, ← image_compl_preimage]
  exact ((hs.preimage he).isPathConnected_compl_of_one_lt_rank h).image
    (OpenPartialHomeomorph.continuous_univBall x r)

/-- In an affine space over a real seminormed space of dimension greater than one, an open ball of
positive radius with its centre removed is path connected. -/
theorem isPathConnected_ball_sdiff_singleton (h : 1 < Module.rank ℝ E) (x : P) {r : ℝ}
    (hr : 0 < r) : IsPathConnected (ball x r \ {x}) :=
  (countable_singleton x).isPathConnected_ball_sdiff h x hr

/-- In an affine space over a real seminormed space of dimension greater than one, an open ball of
positive radius with its centre removed is connected. -/
theorem isConnected_ball_sdiff_singleton (h : 1 < Module.rank ℝ E) (x : P) {r : ℝ}
    (hr : 0 < r) : IsConnected (ball x r \ {x}) :=
  (isPathConnected_ball_sdiff_singleton h x hr).isConnected

end TauCeti

