/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Algebra.Module.BilinearForm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Strict.Module

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1
-- Private: `ContinuousLinearMap.dual_finrank_eq` is used only inside proofs.
-- Private: `TauCeti.ModuleTopology.t2Space` is used only inside a proof.

/-!
# Nondegeneracy of the bilinear form of a continuous linear map into the dual

A continuous linear map `L : E →L[𝕜] E →L[𝕜] 𝕜` carries a bilinear form
`ContinuousLinearMap.toBilinForm L`, and that form is left-separating exactly when `L` is
injective: both say that no nonzero vector is annihilated by `L`. Reading nondegeneracy of the
form off injectivity of the map is the step that connects the two ways a Hessian is presented —
as a map into the dual space and as a bilinear form — and it has nothing to do with the analysis
that produces the Hessian, so it is recorded here, next to `ContinuousLinearMap.toBilinForm`
itself, rather than with any of its users.

The file also records that the continuous bilinear forms which are symmetric, positive definite
and have a von Neumann bounded unit set form a convex set. These are the fibrewise conditions of a
Riemannian metric, and convexity is what lets local metrics be glued by partitions of unity; the
statement itself involves no manifolds, so it is recorded here with the other facts about
continuous bilinear forms. In finite dimensions, strict diagonal positivity is open, by
transporting `TauCeti.isOpen_setOfPred_re_dotProduct_pos` from matrices through a basis, and
strict diagonal positivity along a compact family is uniform: one constant bounds the whole family
below by a multiple of the squared norm. This gives the uniform coercivity constants of tamed
almost complex structures over compact windows that energy estimates for pseudoholomorphic maps
use.

## Main results

* `Module.Basis.tendsto_bilinForm_apply`: convergence on pairs of basis vectors
  gives convergence on any pair of vectors.
* `LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap`: making a finite-dimensional
  bilinear form continuous and then forgetting continuity returns the original form.
* `ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective`: the bilinear form of a
  continuous linear map into the dual is left-separating if and only if the map is injective.
* `ContinuousLinearMap.isSymm_toBilinForm_iff`: the bilinear form of a continuous linear map into
  the dual is symmetric if and only if the map takes symmetric values.
* `ContinuousLinearMap.ker_toBilinForm`: the kernel of the bilinear form of a continuous linear
  map into the dual is the kernel of the map.
* `ContinuousLinearMap.apply_eq_zero_of_ker_eq_span_singleton`: a vector spanning the kernel of a
  continuous linear map is killed by it; and
  `ContinuousLinearMap.eq_zero_of_forall_apply_eq_zero_of_ker_eq_span_singleton`: a symmetric form
  with kernel `𝕜 ∙ v` is nondegenerate on the kernel of a functional `ℓ` with `ℓ v = 1`.
* `ContinuousLinearMap.exists_apply_self_eq_sum_mul_sq`: a weighted sum of squares of finitely
  many continuous linear functionals is the diagonal `x ↦ Q x x` of a continuous bilinear form.
* `ContinuousLinearMap.isInvertible_of_injective` and
  `ContinuousLinearMap.isInvertible_of_surjective`: in finite dimensions an injective, equivalently
  a surjective, map into the dual is already invertible, the dual having the same dimension as the
  space (`ContinuousLinearMap.dual_finrank_eq`).
* `ContinuousLinearMap.isInvertible_of_separatingLeft`: in finite dimensions, a map into the dual
  with left-separating bilinear form is invertible.
* `TauCeti.isOpen_setOf_nondegenerate`: nondegeneracy is open for a family of bilinear forms
  on a finite free module over a `T₁` topological domain with continuous scalar evaluations.
* `ContinuousLinearMap.isOpen_setOf_nondegenerate_toBilinForm`: in finite dimensions,
  the continuous bilinear forms with nondegenerate bilinear form are an open set.
* `ContinuousAt.eventually_toBilinForm_nondegenerate`: in finite dimensions, nondegeneracy of a
  continuous family of bilinear forms at a point holds on a neighbourhood of the point.
* `ContinuousLinearMap.isInvertible_of_pos`: in finite dimensions, a map into the dual that is
  positive on nonzero diagonal vectors is invertible.
* `ContinuousLinearMap.exists_pos_forall_le_neg_mul_sq`: a continuous bilinear form negative on
  the nonzero vectors of a finite-dimensional subspace is bounded there by a negative multiple of
  the squared norm.
* `TauCeti.isInvertible_toContinuousBilinearMap_iff_separatingLeft`:
  contraction with a bilinear form is invertible exactly when it is left-separating in
  finite dimensions, identifying covectors with vectors for local contraction equations.
* `LinearMap.SeparatingLeft.isClosedEmbedding`: in finite dimensions, a left-separating form is a
  closed embedding into the algebraic dual with its module topology.
* `ContinuousLinearMap.isInvertible_iff_separatingLeft` and
  `ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm`: in finite dimensions, a map
  into the dual is invertible exactly when its bilinear form is left-separating, respectively
  nondegenerate.
* `ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos`: in finite dimensions, positivity on
  nonzero diagonal vectors already implies the bounded-unit-set condition.
* `TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos`: strict diagonal positivity is open
  among all continuous bilinear forms in finite dimensions, without imposing symmetry.
* `TauCeti.isOpen_setOf_forall_bilinear_apply_endomorphism_pos`: the pairs `(B, A)` of a
  continuous bilinear form and an endomorphism with `B(u, A u) > 0` for `u ≠ 0` form an open set;
  `TauCeti.isOpen_setOf_forall_endomorphism_pos` is its case of a fixed form, the openness of
  taming in the endomorphism.
* `IsCompact.exists_forall_le_mul_norm_sq`: a family of continuous bilinear forms continuous on a
  compact set is bounded by a uniform multiple of `‖v‖²`.
* `ContinuousLinearMap.apply_self_eq_norm_sq_mul_apply_inv_norm_smul`: the diagonal of a
  continuous bilinear form at `v` is `‖v‖²` times its value at the unit vector `‖v‖⁻¹ • v`.
* `TauCeti.mul_norm_sq_le_of_forall_mem_sphere`: a lower bound `c` for the diagonal of a
  continuous bilinear form on the unit sphere gives `c ‖v‖² ≤ b v v` for every `v`;
  `LinearMap.BilinForm.mul_norm_sq_le_of_forall_mem_sphere` is the same for a bilinear form on a
  finite-dimensional space.
* `IsCompact.exists_pos_forall_mul_norm_sq_le`: in finite dimensions, a family of continuous
  bilinear forms, continuous on a compact set and positive on nonzero diagonal vectors, is bounded
  below on the diagonal by one positive multiple of the squared norm.
* `IsCompact.eventually_forall_mul_norm_sq_le`: coercivity of such a family at a point persists,
  with any smaller constant, on a neighbourhood of the point, uniformly over a compact family.
* `IsCompact.exists_pos_cthickening_subset_forall_mul_norm_sq_le`: over a proper metric space, a
  family continuous on an open set and positive on nonzero diagonal vectors at the points of a
  compact subset is bounded below by one positive multiple of the squared norm on a closed
  thickening of that subset.
* `TauCeti.exists_eventually_forall_pos_and_le_mul`: the same persistence for two families of
  functions on `ι → ℝ` that are homogeneous of degree two and jointly continuous in the parameter:
  if the first is positive away from `0` at `x₀`, then near `x₀` it stays positive and bounds the
  second, nonnegative one, up to one constant factor.
* `IsCompact.exists_pos_forall_mul_norm_sq_le_compRight`: the same for the forms `b(·, B ·)` with
  `B` in a compact set of endomorphisms, which gives uniform tameness constants.
* `IsCompact.eventually_exists_pos_forall_mul_norm_sq_le_mul_add`: the case of Finsler's
  lemma where the first form is positive semidefinite, over a compact family. If the diagonal of
  `a x` is nonnegative and that of `b x` is positive at the nonzero zeros of the diagonal of
  `a x`, then `t a x + b x` is uniformly coercive for every large `t`.
* `TauCeti.convex_setOfPred_symm_pos`: the symmetric, positive definite continuous bilinear forms
  on a real topological vector space form a convex set.
* `TauCeti.convex_setOfPred_symm_pos_isVonNBounded`: the continuous bilinear forms on a real
  topological vector space that are symmetric, positive definite and have a von Neumann bounded
  unit set form a convex set; these are the fibrewise conditions of a Riemannian metric.
* `ContinuousLinearEquiv.mem_setOfPred_symm_pos_isVonNBounded_of_inner`: a form reading as an inner
  product through a continuous linear equivalence satisfies these conditions; this supplies the
  local metrics that are glued.
* `LinearMap.continuous_apply_self`: the diagonal `v ↦ B v v` of a bilinear map on a
  finite-dimensional Hausdorff topological vector space over a complete field is continuous.
* `ContinuousLinearMap.map_nsmul_nsmul`: scaling both arguments of a continuous bilinear map by
  natural numbers `m` and `n` multiplies its value by `m * n`.
-/

public section

open scoped Matrix

namespace TauCeti

/-- The diagonal of a continuous bilinear form at `v` is `‖v‖²` times its value at the unit
vector `‖v‖⁻¹ • v` (both sides vanish at `v = 0`). -/
theorem _root_.ContinuousLinearMap.apply_self_eq_norm_sq_mul_apply_inv_norm_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    b v v = ‖v‖ ^ 2 * b (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.2 hv]

/-- On a real normed space, a continuous bilinear form `b` with `c ≤ b u u` on the unit sphere
satisfies `c ‖v‖² ≤ b v v` for every `v`. -/
theorem mul_norm_sq_le_of_forall_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ}
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, c ≤ b u u) (v : E) : c * ‖v‖ ^ 2 ≤ b v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [ContinuousLinearMap.apply_self_eq_norm_sq_mul_apply_inv_norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h _ (by simp [norm_smul, hv])) (by positivity)

/-- **Uniform coercivity over a compact family.** On a finite-dimensional real normed space, let
`b x` be a family of continuous bilinear forms, continuous on a compact set `K`, such that
`b x v v` is positive for every `x ∈ K` and every nonzero `v`. Then one positive constant `c`
gives `c ‖v‖² ≤ b x v v` for every `x ∈ K` and every `v`. Symmetry of the forms is not needed. -/
theorem _root_.IsCompact.exists_pos_forall_mul_norm_sq_le
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set X} (hK : IsCompact K) {b : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ContinuousOn b K) (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < b x v v) :
    ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ b x v v := by
  -- The minimum over the compact set `K × S`, with `S` the unit sphere, is the constant.
  have hcont : ContinuousOn (fun p : X × E ↦ b p.1 p.2 p.2) (K ×ˢ Metric.sphere (0 : E) 1) :=
    ((hb.comp continuousOn_fst fun _ (hp : _ ∈ K ×ˢ _) ↦ hp.1).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨c, hc, hle⟩ := (hK.prod (isCompact_sphere 0 1)).exists_forall_le' hcont
    fun p hp ↦ hpos p.1 hp.1 p.2 (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  exact ⟨c, hc, fun x hx ↦ mul_norm_sq_le_of_forall_mem_sphere fun u hu ↦ hle (x, u) ⟨hx, hu⟩⟩

/-- On a finite-dimensional real normed space, a continuous bilinear form positive on
nonzero diagonal vectors has a bounded unit sublevel set. Symmetry is not needed. -/
theorem _root_.ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : E →L[ℝ] E →L[ℝ] ℝ) (hb : ∀ v, v ≠ 0 → 0 < b v v) :
    Bornology.IsVonNBounded ℝ {v : E | b v v < 1} := by
  obtain ⟨c, hc, hbound⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ b) continuousOn_const fun _ _ ↦ hb
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨Real.sqrt c⁻¹, fun v hv ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [inv_eq_one_div, le_div_iff₀ hc]
  linarith [hbound () rfl v, show b v v < 1 from hv]

end TauCeti

end
