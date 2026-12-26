/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Convex.Measure of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import WeightedYTD.Library.TauCeti.Algebra.Order.Field.Basic
import WeightedYTD.Library.TauCeti.Analysis.Convex.Topology
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Ball

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Measure of convex sets

In a Hausdorff finite-dimensional real topological vector space carrying a measure positive on
nonempty open sets, an open set contained almost everywhere in a convex set lies in its interior
(`IsOpen.subset_interior_of_ae_le`): positivity on open sets puts the open set in the closure of
the convex set, and in finite dimension `interior (closure s) = interior s`.

The frontier of a convex set in a finite-dimensional real normed space is null for any additive
Haar measure (`Convex.addHaar_frontier`). Consequently, almost every point of the set is in its
interior (`Convex.ae_mem_interior`), so a subset of the convex set agrees almost everywhere with
its intersection with the interior (`Convex.inter_interior_ae_eq`), and the interior meets every
set that the convex set meets in positive measure
(`Convex.interior_inter_nonempty_of_addHaar_inter_ne_zero`). Restricting Haar measure to a convex
set agrees with restricting to its interior (`Convex.restrict_eq_restrict_interior`), so weighting
`μ.restrict s` by `g` agrees with weighting `μ` by `(interior s).indicator g`
(`Convex.withDensity_restrict_eq_withDensity_indicator_interior`), is carried by `interior s`
(`Convex.ae_withDensity_restrict_mem_interior`), and has `(interior s).indicator g` nonzero almost
everywhere on `closure s` exactly when `g` is nonzero almost everywhere for `μ.restrict s`
(`Convex.ae_mem_closure_imp_indicator_interior_ne_zero_iff`). A convex set has positive Haar
measure exactly when its interior is nonempty, equivalently when its affine span is the whole space
(`Convex.addHaar_pos_iff_interior_nonempty`, `Convex.addHaar_pos_iff_affineSpan_eq_top`).

For the same reason, convex sets with disjoint interiors are almost everywhere disjoint
(`Convex.aedisjoint_of_disjoint_interior`), and so are unions of countably many of them
(`TauCeti.aedisjoint_iUnion_of_convex`). Hence Haar measure is additive over countable families of
convex sets with pairwise disjoint interiors (`TauCeti.addHaar_iUnion_of_convex`), and finitely
many interior-disjoint translates of a convex set `K` have total measure `card ι * μ K`
(`Convex.addHaar_iUnion_vadd`). These are the volume computations for packings of lattice
translates of a convex body in the proof of the upper half of Minkowski's second theorem by
M. Henk, *Successive minima and lattice points*, Rend. Circ. Mat. Palermo (2) Suppl. 70 (2002),
377–384, §3, arXiv:math/0204158.

For a simplex of positive dimension, the closed simplex minus the open simplex is the union of the
closed facets, each contained in a proper affine subspace, so it is null for every additive Haar
measure (`Affine.Simplex.addHaar_closedInterior_sdiff_interior`). Hence the open and closed
simplices agree almost everywhere (`Affine.Simplex.interior_ae_eq_closedInterior`).

A convex set containing a ball of radius `r > 0` and a point at distance `L` from its centre has
measure at least `2 ^ (-(n + 1)) * μ (ball 0 1) * L * r ^ (n - 1)`, which is the order of the
volume of the cone spanned by the ball and the point
(`Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`). This is the volume estimate behind the
Aleksandrov maximum principle for the Monge–Ampère equation.

A convex set containing a ball of radius `ρ > 0` has the **measure density property**: it fills at
least the fraction `(ρ / R) ^ n` of every closed ball centred in its closure of radius at most `R`,
for `R` at least the distance from the centre to the far side of the ball
(`Convex.ofReal_div_pow_mul_addHaar_closedBall_le_addHaar_closedBall_inter`). This is the geometric
input of estimates up to the boundary of a convex domain, such as Morrey's inequality.

A convex set with nonempty interior in a finite-dimensional real normed space has finite
Haar measure exactly when it is bounded. Consequently, a set of positive finite measure
which agrees almost everywhere with a convex set has a compact convex representative
with nonempty interior. No Borel measurability or closedness of the original set is needed.
This permits geometric arguments on compact convex sets to apply to essentially convex sets.

The boundedness argument uses `Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`, the
ball-and-point volume estimate. The representative is the closure of the convex set;
Mathlib's `Convex.addHaar_frontier` ensures that taking this closure changes only a null set.
-/

public section

open _root_.MeasureTheory _root_.MeasureTheory.Measure Set Metric Module Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

variable {μ : Measure E} [IsAddHaarMeasure μ]

/-- Almost every point of a convex set in a finite-dimensional real normed space is an interior
point, since the frontier of the set is null for every additive Haar measure. -/
theorem Convex.ae_mem_interior (hs : Convex ℝ s) : ∀ᵐ x ∂μ, x ∈ s → x ∈ interior s :=
  (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm.subset

/-- A subset of a convex set `s` in a finite-dimensional real normed space differs from its
intersection with `interior s` by a null set, since the frontier of `s` is null for every additive
Haar measure. -/
theorem Convex.inter_interior_ae_eq (hs : Convex ℝ s) {t : Set E} (ht : t ⊆ s) :
    t ∩ interior s =ᵐ[μ] t := by
  simpa [inter_eq_left.2 ht] using ae_eq_set_inter (EventuallyEqSet.rfl : t =ᵐ[μ] t)
    (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ))

open Function
open scoped Pointwise

open Bornology

