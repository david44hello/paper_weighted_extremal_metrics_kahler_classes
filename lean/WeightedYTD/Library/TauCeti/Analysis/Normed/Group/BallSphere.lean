/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Normed.Group.BallSphere of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.GroupAction.Hom

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Spheres and open subsets of closed balls

On a sphere of nonzero radius in a torsion-free seminormed additive group, a point and its
antipode are distinct. Their complements therefore cover the sphere. This cover is useful for
decomposing spheres into punctured spheres. Two points of a sphere centred at zero that are not
antipodal have nonzero sum (`TauCeti.coe_add_coe_ne_zero`).

An open subset of a closed ball contained in the corresponding open ball embeds openly into the
ambient space.

A map lifting every vector of norm less than `r` to a vector of norm less than `r` lifts each `y`
to a vector of norm less than `‖y‖ + ε` (`TauCeti.exists_apply_eq_norm_lt_add`).

Under an injective map, the image of `v` lies outside the image of the closed ball of radius `r`
centred at zero exactly when `r < ‖v‖`
(`Function.Injective.apply_notMem_image_closedBall_zero_iff`).

Translating by `-h` maps `{x | s < ‖x‖}` into `{x | r < ‖x‖}` whenever `r + ‖h‖ ≤ s`
(`TauCeti.image_sub_const_setOf_lt_norm_subset`).

For `a ≠ 0` and `r ≥ 0`, the level set `a ‖y‖² = a r²` is the sphere of radius `r` about zero
(`TauCeti.setOf_mul_norm_sq_eq_eq_sphere`); when `a c > 0`, the level set `a ‖y‖² = c` is the
sphere of radius `√(c / a)` (`TauCeti.setOf_mul_norm_sq_eq_eq_sphere_sqrt`).

A bijection of the closed unit ball preserving the unit sphere restricts to a bijection of the
unit sphere (`Equiv.restrictUnitSphere`).

Points chosen from annularly separated open balls (`‖c n‖ + r n < ‖c (n + 1)‖ - r (n + 1)`) have
strictly increasing norms (`TauCeti.strictMono_norm_of_forall_mem_ball`).

An action by isometries fixing zero (`SMulZeroClass`) preserves every sphere centred at zero, so
it restricts to a scalar action on the sphere (`TauCeti.Sphere.instSMulOfIsIsometricSMul`),
continuous when the ambient action is and again by isometries, and the inclusion of the sphere is
equivariant (`TauCeti.Sphere.subtypeMulActionHom`). A monoid acting distributively
(`DistribMulAction`) by isometries acts on the sphere
(`TauCeti.Sphere.instMulActionOfIsIsometricSMul`). For instance, the unit circle acts in this way
on the spheres of a complex normed space.
-/

public section

open Metric Set Topology

namespace TauCeti

/-- Translating by `-h` maps `{x | s < ‖x‖}` into `{x | r < ‖x‖}` when `r + ‖h‖ ≤ s`. -/
theorem image_sub_const_setOf_lt_norm_subset {E : Type*} [SeminormedAddGroup E] {h : E}
    {r s : ℝ} (hrs : r + ‖h‖ ≤ s) : (· - h) '' {x : E | s < ‖x‖} ⊆ {x | r < ‖x‖} := by
  rintro _ ⟨x, hx, rfl⟩
  have := norm_le_norm_sub_add x h
  grind

/-! ### Bijections of the closed ball preserving the unit sphere -/

end TauCeti
