/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Normed.Module.Ball of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Instances.Nat

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Metric balls and spheres in normed spaces

This file records how the affine map `y ↦ c • y +ᵥ x` pulls metric balls, closed balls, and
spheres back to their corresponding sets centered at zero.

The preimage formulas need only `[Norm 𝕜] [SMul 𝕜 E] [NormSMulClass 𝕜 E]` on the
scalars and their action. Balls and closed balls require `0 < ‖c‖`; spheres only require
`‖c‖ ≠ 0`. Over a normed division ring these conditions are equivalent to `c ≠ 0`, via
`norm_pos_iff` and `norm_ne_zero_iff` respectively. For a distributive action, scaling by `c`
pulls `Metric.ball (c • x) (‖c‖ * r)` back to `Metric.ball x r`
(`TauCeti.preimage_smul_ball_smul_norm`).

For `r ≠ 0`, the blow-up map `y ↦ x + r • y` pulls `closedBall x (|r| * ρ)` back to
`closedBall 0 ρ` (`TauCeti.preimage_add_smul_closedBall`); for `r > 0` it pulls `closedBall x ρ`
back to `closedBall 0 (ρ / r)` (`TauCeti.preimage_add_smul_closedBall_div`).
Sets that agree on `ball x (r * R)` have preimages under the blow-up map `y ↦ x + r • y`,
`r > 0`, that agree on `ball 0 R` (`TauCeti.preimage_add_smul_inter_ball_eq`), and hence the same
symmetric difference with any set inside it (`TauCeti.preimage_add_smul_symmDiff_inter_eq`).

The range formulas identify a positive real scaling of the unit sphere, and its translate by `a`,
with the sphere of that radius about zero, respectively about `a`, in a seminormed real vector
space. Two points on a sphere of nonzero radius
centered at zero lie on the same line exactly when they are equal or antipodal.

The normalization lemmas compute the norm of `R⁻¹ • z` when `R ≥ 0`, and for `R > 0` they
characterize the unit norm conditions for `R⁻¹ • z` and transport bounds `‖z‖ ≤ R * r` and
`R * r ≤ ‖z‖` to `‖R⁻¹ • z‖ ≤ r` and `r ≤ ‖R⁻¹ • z‖` (`TauCeti.norm_inv_smul_le_iff`,
`TauCeti.le_norm_inv_smul_iff`).
They need only a norm homogeneous under real scalar multiplication; no additive structure
or metric on the vector type is required.

For `0 < ε`, the rescaling `z ↦ ε⁻¹ • (z - y)` pulls `closedBall 0 R` back to
`closedBall y (ε * R)` (`TauCeti.inv_smul_sub_mem_closedBall_zero_iff`), so composing it with a
function supported in `closedBall 0 R` gives a function supported in `closedBall y (ε * R)`
(`TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall`). It likewise pulls `ball 0 R` back to
`ball y (ε * R)` (`TauCeti.preimage_inv_smul_sub_ball_zero`).

In a nontrivial real normed space, one ball lies in another exactly when its radius plus the
distance between the centres is at most the radius of the other. The sufficiency holds in every
pseudometric space (`Metric.closedBall_subset_closedBall'`, `Metric.ball_subset_ball'`); the
necessity uses a point of the smaller ball on the far side of its centre. A concentric annulus
`ball x R \ closedBall x r` in a seminormed real space with nontrivial topology is nonempty
exactly when `r < R` and `0 < R` (`TauCeti.ball_sdiff_closedBall_nonempty_iff`).

In a seminormed real space, no point of an open ball disjoint from `ball c r`, `r ≠ 0`, lies on
the sphere of radius `r` about `c` (`TauCeti.norm_sub_ne_of_disjoint_ball`).

A set on which `1 + ‖ξ‖ ^ 2 ≤ b R ^ 2`, `R ≥ 0`, lies in the closed ball of radius `√b R` about
zero (`TauCeti.subset_closedBall_of_one_add_norm_sq_le`).

For `t ≥ 0`, the outer parallel set `K + t • closedBall 0 1` of a compact set `K` is its closed
`t`-thickening (`IsCompact.add_smul_closedBall_eq_cthickening`). If `x ∈ S` and
`2 ‖x - y‖ ≤ δ`, the ball of radius `‖x - y‖` about the midpoint of `x` and `y` lies in the closed
`δ`-thickening of `S` (`TauCeti.ball_midpoint_subset_cthickening`). In a seminormed real affine
space, the open ball of radius `dist x y / 2` about the midpoint of `x` and `y` lies in the ball of
radius `dist x y` about `x` (`TauCeti.ball_midpoint_subset_ball`).

A scalar of norm one maps the product of a set with a ball about zero to itself when it acts on the
ball factor (`TauCeti.mapsTo_prodMk_smul_ball`). A scalar `c` maps the ball of radius `R` about
zero into the ball of radius `ρ` once `‖c‖ * R < ρ` (`TauCeti.smul_mem_ball_zero_of_norm_mul_lt`),
and `t • v`, for a unit vector `v` and `0 ≤ t < R`, lies in the ball of radius `R`
(`TauCeti.smul_mem_ball_zero_of_norm_eq_one`).

A closed ball of positive radius is homeomorphic to the closed unit ball by a rescaling that
matches the boundary spheres (`TauCeti.exists_homeomorph_closedBall_one_norm_eq`).

Half the difference body of a bounded set lies in a ball of half its diameter. A bounded set
centrally symmetric up to translation lies in a ball of half its diameter about its center.

The balls of radius `‖v‖ / 2` about the points `x + j • v`, `j : ℕ`, are pairwise disjoint
(`TauCeti.pairwise_disjoint_ball_add_natCast_smul`).

For `ρ ≤ ‖ξ‖ / 2`, the points of the dilate `t • ball ξ ρ` with `t > 0` have norms strictly between
`t ‖ξ‖ / 2` and `3 t ‖ξ‖ / 2` (`TauCeti.norm_bounds_of_mem_smul_ball`), so the dilates
`c ^ k • ball ξ ρ` with `c ≥ 3` are pairwise disjoint (`TauCeti.pairwise_disjoint_pow_smul_ball`).

Along any nonzero-norm direction, a sufficiently large positive ray parameter pushes any base point
outside any closed ball (`TauCeti.exists_pos_add_smul_notMem_closedBall`).
-/

public section

namespace TauCeti

section Normalization

variable {E : Type*} [Norm E] [SMul ℝ E] [NormSMulClass ℝ E]

/-- Scaling a vector by the inverse of a nonnegative real divides its norm by that real. -/
theorem norm_inv_smul_of_nonneg {z : E} {R : ℝ} (hR : 0 ≤ R) : ‖R⁻¹ • z‖ = ‖z‖ / R := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR, inv_mul_eq_div]

/-- Rescaling by the inverse of a positive real `R` turns an upper bound `‖z‖ ≤ R * r` into
`‖R⁻¹ • z‖ ≤ r`. -/
theorem norm_inv_smul_le_iff {z : E} {R r : ℝ} (hR : 0 < R) :
    ‖R⁻¹ • z‖ ≤ r ↔ ‖z‖ ≤ R * r := by
  rw [norm_inv_smul_of_nonneg hR.le, div_le_iff₀ hR, mul_comm]

/-- Rescaling by the inverse of a positive real `R` turns a lower bound `R * r ≤ ‖z‖` into
`r ≤ ‖R⁻¹ • z‖`. -/
theorem le_norm_inv_smul_iff {z : E} {R r : ℝ} (hR : 0 < R) :
    r ≤ ‖R⁻¹ • z‖ ↔ R * r ≤ ‖z‖ := by
  rw [norm_inv_smul_of_nonneg hR.le, le_div_iff₀ hR, mul_comm]

end Normalization

end TauCeti


