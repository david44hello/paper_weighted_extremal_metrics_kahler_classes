/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Ray of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Ray
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.SimpleRing.DivisionRing

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Vectors in the same ray: partitions, sums, finite orbits, and durations of segments

Mathlib's `SameRay.trans` chains two ray relations `SameRay R x y` and `SameRay R y z` into
`SameRay R x z`, provided the middle vector `y` vanishes only when `x` or `z` does.
`TauCeti.sameRay_of_partition` iterates this step along a finite ordered partition of an interval
in a linear order: if a map `w` into an ordered scalar module lies, on each piece of the
partition, on the ray of its value at the end of that piece, and `w` vanishes at a point of the
interval only if it vanishes at every earlier point, then every value of `w` lies on the ray of
the final value. The explicit-partition induction follows the pattern of the Apache-2.0
[`frenzymath/Poincare-Conjecture`](https://github.com/frenzymath/Poincare-Conjecture)
formalization, revision `24f32e4d600878bfaac6bc2f2f9324175571c321`, as used in
`TauCeti/Geometry/Manifold/Riemannian/EDistComparison.lean`.

Tensor products of vectors on the same rays lie on the same ray (`SameRay.tmul`).

Negating a ray twice gives it back (`Module.Ray.neg_neg`), in a form that `rw` and `simp` find on
orientations. Scaling a ray by a unit commutes with negating it (`Module.Ray.units_smul_neg`),
complementing Mathlib's `Module.Ray.neg_units_smul`, and with transporting it along a linear
equivalence (`Module.Ray.map_units_smul`). Transporting a ray along a composite of linear
equivalences is transporting it along each in turn (`Module.Ray.map_trans`). The sign comparing
two signed copies `(-1) ^ m • x` and `(-1) ^ n • x` of a ray is `(-1) ^ m * (-1) ^ n`
(`Module.Ray.ite_neg_one_pow_smul_eq`, `Module.Ray.ite_neg_one_pow_smul_eq_self`). Over a
linearly ordered ring, any map of rays commuting with negation also commutes with scaling by units
(`Module.Ray.units_smul_of_map_neg`).
Over a linearly ordered field, the chosen vector of a ray is a positive multiple of any nonzero
vector representing it (`Module.Ray.exists_pos_someVector_eq_smul`), and that of `-x` a positive
multiple of minus that of `x` (`Module.Ray.exists_pos_someVector_neg_eq_smul`).

Two nonzero vectors in the same ray cannot cancel: their sum is again nonzero. This is the
non-degeneracy needed to merge adjacent segments of a piecewise-linear path that point in the same
direction. A vector lies in the same ray as such a sum exactly when it lies in the same ray as the
summands, since `SameRay` is transitive through a nonzero vector.

Two distinct points of a finite orbit of a linear group action never lie in the same ray. This is
what makes the velocity of each segment of a path with velocities in a Weyl orbit recoverable from
the segment alone: if no two distinct points of a set `S ∌ 0` lie in the same ray, a segment `v`
traversed in a positive time `d` at a velocity `d⁻¹ • v ∈ S` determines `d`
(`Set.Pairwise.eq_of_snd_eq_of_inv_smul_mem`), and a list of such segments determines its list
of durations (`Set.Pairwise.eq_of_map_snd_eq_of_inv_smul_mem`). Two pairs `(d, v)` and `(e, w)`
of positive durations lie in the same ray exactly when they have the same velocity
(`Prod.sameRay_iff_inv_fst_smul_snd_eq`).
-/

public section

open Module

section Semiring

variable {R M : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] {x y z : M}

/-- Transporting a ray along a linear equivalence commutes with scaling it by a unit. -/
@[simp]
theorem Module.Ray.map_units_smul {N : Type*} [AddCommMonoid N] [Module R N] (f : M ≃ₗ[R] N)
    (u : Rˣ) (v : Module.Ray R M) : Module.Ray.map f (u • v) = u • Module.Ray.map f v := by
  induction v using Module.Ray.ind with | h v hv =>
    simp only [smul_rayOfNeZero, Module.Ray.map_apply, Units.smul_def, map_smul]

end Semiring

section Neg

variable {R M : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M]

/-- Negating a ray twice produces the original ray. This is Mathlib's `neg_neg` stated with the
instance `Neg (Module.Ray R M)`, so that `rw` and `simp` also find it on orientations, where the
generic lemma does not match. -/
theorem Module.Ray.neg_neg (v : Module.Ray R M) : - -v = v :=
  _root_.neg_neg v

end Neg

variable {R M : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [IsTorsionFree R M] {x y z : M}


