/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Basis.Fin of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# A vector followed by a basis of a hyperplane

Let `V` be a vector space of dimension `k + 1`, `W` a subspace and `b` a basis of `W` indexed by
`Fin k`. For any `v ∉ W`, the vectors `v, b 0, …, b (k - 1)` form a basis of `V`
(`Module.Basis.mkFinConsOfNotMem`). This is Mathlib's `Module.Basis.mkFinCons` for vector spaces,
where the dimension count replaces the hypothesis that `v` and `W` together span `V`.

Over any commutative ring, if a basis `c` of `V` is `v` followed by a basis `b` of `W`, then
`u ↦ c.det (v, u)` is the determinant with respect to `b`
(`Module.Basis.det_finCons_eq_det`). In particular, `v` followed by a basis of `W` has nonzero
determinant with respect to every basis of `V` (`Module.Basis.det_finCons_ne_zero`).

Reindexing a basis along `finCongr` and then precomposing with a `Fin.cast` is the original basis
precomposed with the composite cast (`Module.Basis.reindex_finCongr_comp_cast`). This identifies
the families on which top-degree forms are evaluated when the dimension is written in different
but equal ways. A basis `b` indexed by `Fin n` shows that `finrank R M = n`
(`Module.Basis.finrank_eq_of_fin`), so it can be reindexed by `Fin (finrank R M)`
(`Module.Basis.reindexFinrank`), for coordinates indexed by the dimension.

The product of bases `b` of `M` and `c` of `N` indexed by `Fin m` and `Fin n`, reindexed by
`Fin (m + n)`, is `(b 0, 0), …, (b (m - 1), 0), (0, c 0), …, (0, c (n - 1))`
(`Module.Basis.coe_prod_reindex_finSumFinEquiv`), and similarly when it is reindexed by `Fin k`
for `m + n = k` (`Module.Basis.coe_prod_reindex_finSumFinEquiv_trans_finCongr`). For the
coordinate bases of `Fin m → R` and `Fin n → R`, concatenating the two components of its vectors
gives the coordinate basis of `Fin (m + n) → R`
(`Module.Basis.addCases_basisFun_prod_reindex_finSumFinEquiv`). After a further
reindexing it begins with a chosen vector of either factor, followed by the remaining vectors in
their order
(`Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr`,
`Module.Basis.coe_prod_reindex_finSumFinEquiv_cycleRange`). These are the bases of `M × N` that
begin with a vector transverse to a hyperplane of one factor. Similarly, for the unit basis of `R`
and the coordinate basis of `Fin m → R`, reindexed by `Fin (m + 1)`, prepending the first
component of each vector to its second gives the coordinate basis of `Fin (m + 1) → R`
(`Module.Basis.cons_singleton_prod_basisFun_reindex_finSumFinEquiv_trans_finCongr`).

A basis indexed by `Fin n × Fin 2`, reindexed by `Fin k` for `n * 2 = k`, lists its vectors in
the interleaved order (`Module.Basis.coe_reindex_finProdFinEquiv`), as for Darboux bases
`(q₁, p₁, …, qₙ, pₙ)`. Interleaving the product of two such bases lists the interleaved basis of
the first factor before that of the second (`Module.Basis.coe_reindex_prod_finProdFinEquiv`).

## Main definitions

* `Module.Basis.mkFinConsOfNotMem`: the basis `v, b 0, …, b (k - 1)` of `V`.
* `Module.Basis.reindexFinrank`: a basis indexed by `Fin n`, reindexed by `Fin (finrank R M)`.

## Main results

* `Module.Basis.det_finCons_eq_det`: the determinant of `v` followed by a family in `W`, with
  respect to a basis beginning with `v` and continuing with `b`, is its determinant with respect
  to `b`.
* `Module.Basis.det_finCons_ne_zero`: `v` followed by a basis of `W` has nonzero determinant.
* `Module.Basis.exists_repr_zero_ne_zero`: a nonzero vector has nonzero zeroth coordinate in some
  basis indexed by `Fin (k + 1)`.
* `Module.Basis.exists_basis_finCons_of_apply_eq_one`: if a linear functional takes the value one
  on `v`, then `v` followed by a basis of its kernel is a basis.
* `Module.Basis.reindex_finCongr_comp_cast`: a basis reindexed along `finCongr` and precomposed
  with a `Fin.cast` is the original basis precomposed with a `Fin.cast`.
* `Module.Basis.finrank_eq_of_fin`, `Module.Basis.reindexFinrank_apply`,
  `Module.Basis.reindexFinrank_repr_apply`: a basis indexed by `Fin n` shows `finrank R M = n`,
  and reindexed by `Fin (finrank R M)` it has the same vectors and coordinates.
* `Module.Basis.coe_prod_reindex_finSumFinEquiv`,
  `Module.Basis.coe_prod_reindex_finSumFinEquiv_trans_finCongr`: the product basis indexed by
  `Fin (m + n)` or by `Fin k` for `m + n = k`.
* `Module.Basis.addCases_basisFun_prod_reindex_finSumFinEquiv`: concatenating the components of
  the product of two coordinate bases gives the coordinate basis.
* `Module.Basis.cons_singleton_prod_basisFun_reindex_finSumFinEquiv_trans_finCongr`: prepending
  the first component of the product of the unit basis and a coordinate basis gives the coordinate
  basis.
* `Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr`,
  `Module.Basis.coe_prod_reindex_finSumFinEquiv_cycleRange`: the product basis beginning with the
  first vector of the first or of the second factor.
* `Module.Basis.coe_reindex_finProdFinEquiv`: a basis indexed by `Fin n × Fin 2` in the
  interleaved order.
* `Module.Basis.coe_reindex_prod_finProdFinEquiv`: the interleaved product of two bases indexed by
  `Fin m × Fin 2` and `Fin n × Fin 2`.
-/

public section

noncomputable section

namespace Module.Basis

section Prod

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {m n : ℕ}

/-- A basis indexed by `Fin n × Fin 2`, reindexed by `Fin k` for `n * 2 = k` through
`finProdFinEquiv`, lists its vectors in the interleaved order
`d (0, 0), d (0, 1), …, d (n - 1, 0), d (n - 1, 1)`. -/
theorem coe_reindex_finProdFinEquiv {k : ℕ} (d : Basis (Fin n × Fin 2) R M) (h : n * 2 = k) :
    ⇑(d.reindex (finProdFinEquiv.trans (finCongr h))) =
      fun r ↦ d (finProdFinEquiv.symm (Fin.cast h.symm r)) := by
  funext r
  simp only [coe_reindex, Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply]

end Prod

end Module.Basis
