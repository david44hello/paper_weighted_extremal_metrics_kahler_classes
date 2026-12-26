/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Instances.Matrix of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Connected.LocallyPathConnected

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Topological properties of matrices

Mathlib gives `Matrix m n α` the product topology of `m → n → α`, so for countable index types it
is pseudo-metrizable whenever `α` is. This makes metrizable-codomain results, such as measurability
of pointwise limits of measurable maps, available for matrix-valued functions without choosing a
matrix norm.

Matrices with countably many rows and columns are second countable when their entries are, and
matrices with finitely many rows and columns are σ-compact, respectively locally compact, when
their entries are. Matrices over a compact space are compact, matrices over an `R1Space` form an
`R1Space`, and matrices over a totally disconnected space are totally disconnected.

Square matrices act jointly continuously on column vectors by `Matrix.mulVec`, the action of
`Mathlib.LinearAlgebra.Matrix.Action`; through the unit group, so does `GL n R`
(`Units.continuousSMul`).

A matrix-valued function is continuous on a set when each of its entries is
(`TauCeti.continuousOn_matrix`). The Vandermonde matrix varies continuously with its nodes
(`Continuous.matrix_vandermonde`).

The same product topology gives entrywise control of a matrix-valued map into any pseudo-metric
space near a point of continuity, again without a matrix norm
(`ContinuousAt.exists_ball_subset_forall_dist_lt`), and the product uniformity gives the
uniform version for uniformly continuous maps (`UniformContinuous.exists_pos_forall_dist_lt`).

Over a topological field, the inverse of a matrix-valued function that is continuous at a point
with invertible value is continuous there (`ContinuousAt.matrix_inv`), and so are its entries
(`ContinuousAt.matrix_inv_apply`). For an everywhere invertible family, inversion preserves
continuity (`Continuous.matrix_inv`).

Square matrices over a commutative topological ring `R` with open units again have open units
(`Matrix.instIsOpenUnits`). The invertible matrices are the preimage of the open set of units of
`R` under the continuous determinant, and the inverse `A⁻¹ = (det A)⁻¹ • adj A` is continuous on
them because the inverse of the determinant is. Over a nonarchimedean local field `E`, which has
open units because it is a Hausdorff topological field, this says that `GL_n(E)` with the
topology of the unit group is the open subspace `{det ≠ 0}` of the matrices `M_n(E)`. The
hypothesis on `R` cannot be dropped: over the adeles, inversion is not continuous on the units
for the subspace topology, already for `n = 1`.

Each characteristic coefficient is continuous over a commutative topological ring
(`Matrix.continuous_charpoly_coeff`). The proof uses Mathlib's universal characteristic polynomial
`Matrix.charpoly.univ`, whose coefficients are multivariate polynomials in the matrix entries;
so is each coefficient of the reversed characteristic polynomial `det (1 - X A)`
(`Matrix.continuous_charpolyRev_coeff`), and over a Hausdorff ring the matrices with a given
characteristic polynomial form a closed set (`Matrix.isClosed_setOf_charpoly_eq`).
Hence two continuous maps `ρ ρ' : Γ → Mₙ(A)` into a Hausdorff topological ring whose
characteristic polynomials agree on a dense subset of `Γ` have the same characteristic polynomial
everywhere (`Matrix.charpoly_eq_of_dense`). In size two the characteristic polynomial is
determined by the trace and the determinant (`Matrix.charpoly_eq_charpoly_iff_fin_two`), so for
maps `ρ ρ' : Γ → M₂(A)`, such as continuous representations `Γ → GL₂(A)` composed with
`Units.val`, it suffices that the traces and determinants agree on the dense subset
(`Matrix.charpoly_eq_of_dense_fin_two`).

The Kronecker map (`Continuous.matrix_kroneckerMap`) and in particular the Kronecker product
(`Continuous.matrix_kronecker`) of two continuously varying matrices are continuous in the product
topology. In particular the ⋆-algebra homomorphisms `A ↦ A ⊗ₖ 1` and `B ↦ 1 ⊗ₖ B` are continuous.
So are both partial traces of a continuously varying matrix on a product index.

A matrix-valued function converges exactly when each of its entries does
(`Matrix.tendsto_iff_tendsto_apply`), and exactly when its products with all column vectors do
(`Matrix.tendsto_iff_forall_tendsto_mulVec`). In particular, Gram matrices of sesquilinear forms in
any pair of finite bases converge exactly when the forms converge on all pairs of basis vectors
(`LinearMap.tendsto_toMatrix₂_iff`). Square matrices tending to a matrix with nonzero determinant
eventually have nonzero determinant (`Filter.Tendsto.eventually_matrix_det_ne_zero`), and over an
ordered ring the matrices close to the identity have `det (1 + Q) > 0`
(`Matrix.eventually_det_one_add_pos`). The matrices with nonnegative diagonal form a closed set
(`Matrix.isClosed_setOfPred_nonneg_diag`), and over a T₁ space so do the matrices with prescribed
entries at the positions satisfying a predicate (`Matrix.isClosed_setOfPred_forall_apply_eq`).

The matrices whose entries all lie in a dense set are dense (`Dense.matrix`), the dense
counterpart of Mathlib's `IsOpen.matrix`.

`Matrix.replicateColHomeomorph` bundles `Matrix.replicateCol` as a homeomorphism from vectors to
matrices with a single column, whose inverse reads that column. Flattening a family of matrices
`(i : ι) → Matrix (κ i) (μ i) α` to `(Σ i, κ i × μ i) → α` is a homeomorphism for the entrywise
product topologies (`TauCeti.piMatrixHomeomorph`), matching `TauCeti.piMatrixLinearEquiv` as a
bijection and yielding continuity of `piMatrixLinearEquiv` and its inverse.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §3, pp. 3–4.
-/

public section

namespace TauCeti

/-- A space of matrices with countably many rows and columns over a pseudo-metrizable space is
pseudo-metrizable. -/
instance {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n α) :=
  open scoped Uniformity in
  let : UniformSpace α := TopologicalSpace.pseudoMetrizableSpaceUniformity α
  have : (𝓤 α).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated α
  -- The topology of `Matrix m n α` is by definition the product topology on `m → n → α`.
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → α))

/-- Matrices with countably many rows and columns over a second-countable space are
second countable. -/
instance {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [SecondCountableTopology α] : SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs (SecondCountableTopology (m → n → α))

end TauCeti

open scoped Kronecker


