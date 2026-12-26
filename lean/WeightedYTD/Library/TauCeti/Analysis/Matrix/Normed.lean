/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Matrix.Normed of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.UniformSpace.Matrix
import WeightedYTD.Library.TauCeti.Topology.Instances.Matrix

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Topologies from matrix norms, and limits of products

This file exposes the topology underlying Mathlib's `L∞` operator norm on finite matrices. Since
matrix norms are scoped, consumers can select this topology locally without reconstructing the
instance projection chain. The norm is bounded by a nonnegative uniform bound on the row sums
of entry norms (`Matrix.linfty_opNorm_le_of_sum_norm_le`), and it bounds each such row sum
(`Matrix.sum_norm_le_linfty_opNorm`).

Mathlib's `ContinuousStar` instance for matrices is stated for the entrywise topology. The `L∞`
operator topology agrees with it definitionally (`Matrix.linftyOpTopologicalSpace_eq`), but it is
not syntactically the same instance, so continuity of the conjugate transpose is transported along
that equality to the topology selected here.

The operator uniformity also agrees with the complete product uniformity when the entries are
complete. Its completeness instance is activated by `Matrix.Norms.Operator`, alongside the norm.
Similarly, the entrywise sup norm makes finite matrices over a proper space a proper space; this
instance is activated by `Matrix.Norms.Elementwise`, alongside the norm.

Over a seminormed ring, a family of matrices whose entries are bounded along a filter, multiplied
on either side by a family tending to `0`, tends to `0`. This is entrywise the corresponding
fact for the ring of entries, so it needs no matrix norm. A square matrix `G` with
`‖G *ᵥ v‖ ≤ q ‖v‖` for every vector `v` in the maximum norm, with `q < 1`, has powers tending
to `0`.

Over a normed field, square matrices `g` tending to the identity along a filter have inverses with
bounded entries, and if `g - 1 = O(a)` entrywise, then so is `g⁻¹ - 1 = -g⁻¹ (g - 1)`.

For the `L∞` operator norm itself, the norm of a matrix is unchanged by a norm-preserving
entrywise map such as the entrywise absolute value, and the norm of a real matrix is the largest
absolute row sum, the maximum norm of `|A| *ᵥ 1`.

## Main declarations

* `Matrix.linftyOpTopologicalSpace`: the topology induced by the `L∞` operator norm.
* `Matrix.linftyOpTopologicalSpace_eq`: that topology is the entrywise topology on matrices.
* `Matrix.linftyOpContinuousStar`: conjugate transposition is continuous for that topology.
* `Matrix.linftyOpCompleteSpace`: completeness for the operator uniformity, scoped with the norm.
* `Matrix.ofContinuousLinearEquiv`: `Matrix.of` as a continuous linear equivalence from entry
  functions to matrices with the topology of the `L∞` operator norm.
* `Matrix.norm_mul_apply_le_of_le`: entrywise bounds on a matrix product.
* `Matrix.norm_mul_le_card_mul_norm`, `Matrix.norm_mul_le_two_mul_norm`: entrywise norm bounds on
  products, with a factor given by the inner dimension.
* `Matrix.norm_adjugate_fin_two`, `Matrix.norm_inv_fin_two_of_det_eq_one`: adjugation and
  determinant-one inversion preserve the entrywise norm in dimension two. For this height on
  integral matrices, see Bakker and Tsimerman, *p-torsion monodromy representations of elliptic
  curves over geometric function fields*, §3.3, p. 721.
* `Matrix.norm_mulVec_apply_le`: `‖(A *ᵥ v) i‖ ≤ (∑ j, ‖A i j‖) * ‖v‖` in the maximum norm.
* `Matrix.linfty_opNorm_map_eq`: the `L∞` operator norm is invariant under norm-preserving
  entrywise maps.
* `Matrix.linfty_opNorm_eq_norm_map_abs_mulVec_one`: the `L∞` operator norm of a real matrix is
  the largest absolute row sum, `‖A‖ = ‖|A| *ᵥ 1‖`.
* `Matrix.isBoundedBilinearMap_mulVec`: `(A, v) ↦ A *ᵥ v` is a bounded bilinear map for the
  `L∞` operator norm.
* `Matrix.lipschitzWith_linfty_opNNNorm_mulVec_add` and
  `Matrix.linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add`: the `L∞` operator norm `‖A‖` is a
  Lipschitz constant of the affine map `x ↦ A x + b` in the maximum norm, and over a nontrivially
  normed field that is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, it is the least one.
* `Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le`: entries of norm at most `c ≥ 0` give `L∞`
  operator norm at most `card n * c`.
* `Matrix.isBoundedUnder_le_mul_tendsto_zero`, `Matrix.tendsto_zero_mul_isBoundedUnder_le`: an
  entrywise bounded family times a family tending to `0`, in either order, tends to `0`.
* `Matrix.isTopologicallyNilpotent_of_norm_mulVec_le`: a square matrix contracting the maximum
  norm on vectors has powers tending to `0`.
* `Matrix.isBigO_inv_apply_of_tendsto_one`, `Matrix.isBigO_inv_sub_one_apply_of_tendsto_one`:
  entrywise control of the inverses of matrices tending to the identity.
-/

public section

namespace Matrix

/-- The topology underlying the `L∞` operator norm on finite matrices. -/
protected noncomputable abbrev linftyOpTopologicalSpace
    (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

section

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable (R : Type*) {m n α : Type*} [Fintype m] [Fintype n] [Semiring R]
  [SeminormedAddCommGroup α] [Module R α]

/-- `Matrix.of` as a continuous linear equivalence from entry functions to matrices with the
topology of the `L∞` operator norm. That topology is the entrywise topology
(`Matrix.linftyOpTopologicalSpace_eq`), so both directions are continuous as the identity. -/
def ofContinuousLinearEquiv : (m → n → α) ≃L[R] Matrix m n α :=
  { ofLinearEquiv R with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

@[simp]
theorem coe_ofContinuousLinearEquiv :
    ⇑(ofContinuousLinearEquiv R : (m → n → α) ≃L[R] Matrix m n α) = of :=
  (rfl)

@[simp]
theorem coe_ofContinuousLinearEquiv_symm :
    ⇑(ofContinuousLinearEquiv R : (m → n → α) ≃L[R] Matrix m n α).symm = of.symm :=
  (rfl)

end

end Matrix
