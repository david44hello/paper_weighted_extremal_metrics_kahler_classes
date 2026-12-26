/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.MetricSpace.Holder
import WeightedYTD.Library.TauCeti.Topology.MetricSpace.Holder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The norm of a multilinear map on an orthonormal basis

A continuous multilinear map `M` on finite-dimensional inner product spaces is determined by its
values on tuples of vectors of orthonormal bases `b j`, and its operator norm is controlled by
them: `‖M‖ ≤ ∑_r ‖M (fun j => b j (r j))‖`, the sum running over all tuples `r` of basis indices
(`ContinuousMultilinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`). This is the case of the
bound `ContinuousMultilinearMap.opNorm_le_prod_mul_sum_norm_apply_basis` for arbitrary bases in
which the coordinate isomorphisms have norm at most one. For a second derivative, this bounds the
norm of the Hessian by the sum of the absolute values of its matrix entries.
The linear case, `‖L‖ ≤ ∑ i, ‖L (b i)‖`, is
`ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`; for a first derivative it bounds
the norm of the gradient by the sum of the absolute values of the partial derivatives. If `G` also
has an orthonormal basis `c`, then `‖L‖ ≤ ∑ i, ∑ j, ‖⟪c j, L (b i)⟫‖`, the sum of the norms of the
matrix entries (`ContinuousLinearMap.opNorm_le_sum_sum_norm_inner_orthonormalBasis`). The square
form `‖L‖² ≤ ∑ i, ‖L (b i)‖²` of the linear case
(`ContinuousLinearMap.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis`) bounds the squared operator
norm by the sum of the squared norms of the values on the basis (the squared Hilbert–Schmidt norm
when `G` is an inner product space), and hence the norm of a matrix by its columns in square mean,
`‖L‖² ≤ (card ι) ∑ i, ‖L (b i)‖²`
(`ContinuousLinearMap.opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis`). For a bilinear
map `B`, the square form in each slot bounds `‖B v w‖` by `‖v‖ ‖w‖` times the Hilbert–Schmidt norm
`(∑ i, ∑ j, ‖B (b i) (b' j)‖²)^(1/2)`
(`LinearMap.norm_apply_apply_le_mul_mul_sqrt_sum_sum_sq_orthonormalBasis`), and on a vector of an
orthonormal basis a continuous bilinear map is bounded by its norm
(`ContinuousLinearMap.norm_apply_orthonormalBasis_apply_le`).
In the last slot alone: a multilinear map `M` that reads its last argument through the orthogonal
projection onto a subspace `K` is bounded by the sum of the norms of the maps it induces with the
vectors of an orthonormal basis of `K` in that slot
(`ContinuousMultilinearMap.opNorm_le_sum_of_apply_snoc_orthonormalBasis`).

Conversely, the entries `H ![b i, b j]` of a bilinear map on an orthonormal basis are bounded by
the operator norm (`ContinuousMultilinearMap.norm_apply_orthonormalBasis_le`). For a bilinear map
`H` on a space with an orthonormal basis indexed by `ι`, an entry bound `‖H ![b i, b j]‖ ≤ B`
gives `‖H‖ ≤ (card ι)² B` (`ContinuousMultilinearMap.opNorm_le_card_sq_mul_of_norm_apply_le`).
A Hölder family of bilinear maps has Hölder entries with the same constant
(`HolderOnWith.apply_orthonormalBasis`), and conversely a family whose entries are Hölder with
constant `C` is Hölder with constant `(card ι)² C` (`HolderOnWith.of_apply_orthonormalBasis`).
These are the bounds relating a Hessian to its matrix entries.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E G ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

/-- The operator norm of a continuous linear map on an inner product space is at most the sum of
the norms of its values on the vectors of an orthonormal basis. -/
theorem opNorm_le_sum_norm_apply_orthonormalBasis (L : E →L[𝕜] G) (b : OrthonormalBasis ι 𝕜 E) :
    ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  -- Expand the argument in the basis and use linearity.
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  gcongr
  exact (PiLp.norm_apply_le (b.repr x) i).trans_eq (b.repr.norm_map x)

end ContinuousLinearMap


