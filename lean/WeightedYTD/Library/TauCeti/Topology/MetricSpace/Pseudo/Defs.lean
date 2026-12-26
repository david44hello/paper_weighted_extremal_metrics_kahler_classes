/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.MetricSpace.Pseudo.Defs of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Spheres and balls in pseudo-metric spaces

A sphere of positive radius `r < R` lies in the open ball of radius `R` about the same centre
(`Metric.sphere_abs_subset_ball`); the radius is written `|r|`, as in circle integrals.

For `R > 0` and a ratio `c > 1`, the annuli `R c ^ k ≤ dist y x < R c ^ (k + 1)`, `k ∈ ℤ`, cover
the points at positive distance from `x` (`Metric.iUnion_ball_diff_ball_mul_zpow`). With `c = 2`
this is the dyadic decomposition used to split singular integrals into shells.

Along `l ×ˢ 𝓝 x`, a radius sequence tending to zero plus the distance to `x` eventually
stays below any positive `r` (`Metric.eventually_add_dist_lt_of_tendsto_zero`), so the closed
balls of those radii about the points near `x` eventually lie in `ball x r`.

The bounded transform `dist x y / (1 + dist x y)` satisfies the triangle inequality
(`Metric.dist_div_one_add_dist_le`).

On the real line, the extended distance from `b` to `a ≤ b` is `b - a`
(`Real.edist_eq_ofReal_sub_of_le`).

In a Hausdorff pseudometric space, if `f → a` and `g → b` along a nontrivial filter `l` with
`dist (g z) (f z) ≤ dist (f z) a` eventually, then `a = b`
(`Filter.Tendsto.eq_of_eventually_dist_le`).

The metric entourages `{p | dist p.1 p.2 < ε}` and `{p | dist p.1 p.2 ≤ ε}` grow with `ε`
(`Metric.monotone_ofPred_dist_lt`, `Metric.monotone_ofPred_dist_le`).
-/

public section

open Metric

open Filter Topology in
/-- Eventually along `l ×ˢ 𝓝 x`, a radius sequence tending to zero plus the distance to `x`
stays below any positive `r`. -/
theorem Metric.eventually_add_dist_lt_of_tendsto_zero {ι X : Type*} [PseudoMetricSpace X] {x : X}
    {l : Filter ι} {r : ℝ} (hr : 0 < r) {rho : ι → ℝ} (hrho : Tendsto rho l (𝓝 0)) :
    ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, rho p.1 + dist p.2 x < r := by
  have ht : Tendsto (fun p : ι × X => rho p.1 + dist p.2 x)
      (l ×ˢ 𝓝 x) (𝓝 (0 + dist x x)) :=
    (hrho.comp tendsto_fst).add
      (((continuous_id.dist continuous_const).tendsto x).comp tendsto_snd)
  have ht0 : Tendsto (fun p : ι × X => rho p.1 + dist p.2 x)
      (l ×ˢ 𝓝 x) (𝓝 0) := by simpa only [dist_self, zero_add] using ht
  exact (tendsto_order.1 ht0).2 r hr


