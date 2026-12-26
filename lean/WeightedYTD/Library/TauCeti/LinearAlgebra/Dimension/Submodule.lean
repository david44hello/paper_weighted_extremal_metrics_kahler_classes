/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5, Claude Opus 4.8
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Dimension.Submodule of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Dimensions of submodules

Dimension-counting criteria for nontrivial submodule intersection: two subspaces of a
finite-dimensional space whose dimensions sum to more than the ambient dimension meet
nontrivially, as do three subspaces whose dimensions sum to more than twice the ambient dimension,
and a subspace of rank greater than the rank of a linear map `f` meets `ker f`
nontrivially. Two distinct hyperplanes of a finite-dimensional space meet in a subspace of
codimension two (`Submodule.finrank_inf_add_two_eq_of_ne`). Dually, the preimage of a subspace
`W` under a linear map out of an `m`-dimensional space has codimension at most the codimension
of `W`; without finiteness, the codimension (the rank of the quotient) of a preimage is at most
that of the submodule. The kernel of a linear map has codimension at most the rank of its
codomain (`LinearMap.lift_rank_quotient_ker_le`); over a division ring, every subspace whose
codimension is at most the rank of a target is the kernel of a map into that target
(`Submodule.exists_linearMap_ker_eq_of_lift_rank_quotient_le`). The codimension of an
intersection is at most the sum of the codimensions. Hence an `(n + d)`-dimensional subspace
meets a subspace of codimension at most `d` in a subspace containing an `n`-dimensional one
(`Submodule.exists_le_inf_finrank_eq`). A
subspace whose codimension is less than the number of factors of a finite product maps onto one
of the factors under every surjection onto the product
(`Submodule.exists_map_proj_comp_eq_top_of_rank_quotient_lt`). A set spans a subspace of
dimension at least `n` exactly when it contains `n` linearly independent vectors, and a subspace
of rank at least `k` contains a subspace of rank exactly `k`; for `1 ≤ k ≤ rank E`, every
vector lies in a subspace of rank exactly `k`. Two disjoint subspaces of a
finite-dimensional subspace `U` have dimensions adding to at most that of `U`, with equality
when every element of `U` is a sum of elements of the two
(`Submodule.finrank_inf_add_finrank_inf_eq`).
A submodule of `finrank` at least two contains two linearly independent vectors
(`Submodule.exists_linearIndependent_pair_of_two_le_finrank`).
A subspace of dimension at least three contains `x` outside `𝕜 ∙ a` and `z` outside
`span 𝕜 {a, x}`. A proper subspace of a proper finite-dimensional subspace `P` can be enlarged to a
distinct subspace of the same dimension as `P`.
A finite-dimensional subspace spanning the whole space together with `V`, of dimension at most the
codimension of `V`, is a complement of `V`; here `V` itself may be infinite-dimensional. Dually, a
subspace disjoint from `H`, of dimension at least the finite codimension of `H`, is a complement
of `H` (`Submodule.isCompl_of_disjoint_of_finrank_le`). In finite dimension `n`, a subspace has
codimension `k ≤ n` exactly when it has dimension `n - k`
(`Submodule.rank_quotient_eq_natCast_iff`).

The rank of a product `V.prod W` of free submodules is the sum of their ranks over any
semiring satisfying the strong rank condition. Consequently, the rank of a product map
`f.prodMap g` with free ranges is the sum of the ranks of `f` and `g`. The dimension of the range
of a linear map is unchanged by composing on the left with an injective map and on the right with a
surjective one, and composing on the left with a map that does not lower the dimension of the range
does not enlarge the kernel. Conjugating an endomorphism by a linear equivalence preserves the
dimension of its kernel, and a linear equivalence preserves a finite rank across universes
(`LinearEquiv.rank_eq_natCast_iff`).
The kernel of a surjection from a finite-dimensional space has dimension the difference of the
dimensions, an endomorphism of a finite-dimensional space has kernel and cokernel of the same
dimension, and the preimage of a submodule `p` inside another submodule `q` has the same
`finrank` as the intersection `p ⊓ q` (`Submodule.finrank_comap_subtype`). The preimage of a
finite-dimensional subspace `p` under a map `f` with finite-dimensional kernel has dimension
`dim (range f ⊓ p) + dim (ker f)` (`LinearMap.finrank_comap`). An `R`-submodule of
rank less than `ℵ₀` has finite-dimensional `K`-span over any division ring `K` receiving `R`
faithfully (`Submodule.finiteDimensional_span_of_rank_lt_aleph0`). Two finite-dimensional subspaces
of equal dimension are exchanged by a linear automorphism of the ambient space
(`Submodule.exists_linearEquiv_mem_iff`), which need not itself be finite-dimensional. The
dimensions of the subspaces of a finite-dimensional space `E` are exactly `0, …, dim E`
(`Submodule.range_finrank`, with `Finset` form `Submodule.image_finrank_eq_range`).

The span `⨆ i ∈ t, M i` of finitely many finite-dimensional subspaces is finite-dimensional
(`Submodule.finiteDimensional_biSup`, an instance) of dimension at most `∑ i ∈ t, dim M i`
(`Submodule.finrank_biSup_le_sum`); in particular the images of a subspace `C` under maps `B s`,
`s ∈ t`, span at most `#t dim C` dimensions (`Submodule.finrank_biSup_map_le`), so restricting
the maps to a subspace `U` lowers the dimension of the span of their images by at most
`#t (dim E - dim U)` (`TauCeti.finrank_biSup_range_le`). Adding the image
of `A : V → W` to a subspace `F` adds `dim V - dim A⁻¹(F)` dimensions
(`LinearMap.finrank_sup_range_add_finrank_comap`). A linearly independent family of `k` vectors in
`range f ⊓ X` makes the preimage of `X` under `f` at least `k`-dimensional
(`LinearMap.card_le_finrank_comap_of_linearIndependent`).

An increasing family `V` and a decreasing family `W` of `k` subspaces with
`dim (V l ⊓ W j) ≥ l - j + 1` for `j ≤ l` admit a `k`-dimensional subspace `U` meeting each `V j`
in dimension at least `j + 1` and each `W j` in dimension at least `k - j`
(`TauCeti.exists_submodule_le_finrank_inf`); this is the dimension count behind Wielandt's
lemma on flags of complementary dimensions. Its step adds one vector `u ∉ U` to a
finite-dimensional `U`, which raises the dimension by one in any ambient space
(`TauCeti.finrank_sup_span_singleton_eq_add_one`).

`TauCeti.finrank_biSup_range_le` is adapted from grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), file `src/New/Spanning/SecondMoment/FewTranslates.lean`,
`New.finrank_biSup_range_le`.
-/

public section

open Module (finrank)

universe u v

namespace LinearMap

/-- **Rank–nullity for a surjection**: the kernel of a surjective linear map from a
finite module has dimension the difference of the dimensions. -/
theorem finrank_ker_eq_sub_of_surjective {K : Type*} {M : Type v} {N : Type*} [Ring K]
    [HasRankNullity.{v} K] [StrongRankCondition K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (hf : Function.Surjective f) :
    Module.finrank K (ker f) = Module.finrank K M - Module.finrank K N := by
  have h := (ker f).finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective hf).finrank_eq] at h
  omega

end LinearMap

end
