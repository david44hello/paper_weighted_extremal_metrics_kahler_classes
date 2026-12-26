/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Basis.Triangular of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import WeightedYTD.Library.TauCeti.LinearAlgebra.Matrix.Triangular
import WeightedYTD.Library.TauCeti.Order.Preorder.Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Flags of triangular bases

Let `e` and `b` be bases of a module indexed by `Fin n` over a semiring. If `b` is triangular with
respect to `e`, so that each `b l` is a combination of `e 0, …, e l`, and the semiring is
Dedekind-finite (for instance a division ring or a commutative semiring), then `b` and `e` define
the same flag of submodules in the sense of `Module.Basis.flag`. At a single flag step `k`,
`b.flag k ≤ e.flag k` already implies `b.flag k = e.flag k` whenever square matrices over the
semiring of size `min k (n - k)` are Dedekind-finite (in particular, over any stably finite
semiring). Combined with `Module.Basis.mem_flag_iff_repr_eq_zero`, a vector in the span of
`e 0, …, e (j - 1)` has vanishing `b`-coordinates from the `j`-th on.

For a finite index type with a map `f` into a preorder, a family `v` is triangular with respect to
a basis `b` with diagonal coefficients `c` when each `v i - c i • b i` is a combination of the
`b j` with `f j < f i`. Its matrix in `b` is then block triangular for an injective ranking into
`ℕ` refining `f j < f i`, so its determinant in `b` is the product of the `c i`. Taking `f = id`
gives the same for a preordered index type and the `b j` with `j < i`. In the same way, an
endomorphism `f` with each `f (b j) - c j • b j` in the span of the earlier basis vectors has an
upper-triangular matrix in `b` with diagonal `c`.

## Main results

* `Module.Basis.flag_eq_of_flag_le`: if the `k`-th step of the flag of a basis `b` lies in that of
  a basis `e` and square matrices of size `min k (n - k)` over `K` are Dedekind-finite, then the
  two steps are equal.
* `Module.Basis.flag_eq_of_triangular`: over a Dedekind-finite semiring, a basis triangular with
  respect to `e` has the same flag as `e`.
* `Module.Basis.det_eq_prod_of_sub_smul_mem_span_image_apply_lt`: the determinant of a family
  triangular along a map `f` into a preorder is the product of its diagonal coefficients.
* `Module.Basis.det_pos_of_sub_smul_mem_span_image_apply_lt`: for a relation `<` on the ring
  with `0 < 1` under which products of positive elements are positive, such a family with
  positive diagonal coefficients has positive determinant.
* `Module.Basis.linearMap_toMatrix_isUpperTriangular_of_sub_smul_mem_flag` and
  `Module.Basis.linearMap_toMatrix_apply_self_of_sub_smul_mem_flag`: an endomorphism that is
  triangular with respect to the flag of a basis has an upper-triangular matrix in that basis,
  with the given diagonal.
-/

public section

open Finset Submodule

namespace Module.Basis

variable {K E : Type*} [Semiring K] [AddCommMonoid E] [Module K E] {n : ℕ}

section Det

variable {ι α R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- The determinant of a family `v` that is triangular with respect to a basis `b` along a map
`f` into a preorder, in the sense that each `v i - c i • b i` is a combination of the `b j` with
`f j < f i`, is the product of the diagonal coefficients `c i`. For instance, `f = id` compares
the indices for a preorder on `ι`, and `f = Prod.fst` compares only the first coordinates of a
family indexed by a product. -/
theorem det_eq_prod_of_sub_smul_mem_span_image_apply_lt [Preorder α] (b : Basis ι R M)
    (f : ι → α) {v : ι → M} {c : ι → R}
    (hv : ∀ i, v i - c i • b i ∈ span R (b '' {j | f j < f i})) : b.det v = ∏ i, c i := by
  -- The coordinates of `v i` at the indices `j` with `¬f j < f i` are those of `c i • b i`.
  have hrepr (i j : ι) (hij : ¬f j < f i) : b.repr (v i) j = c i * Finsupp.single i 1 j := by
    have h0 : b.repr (v i - c i • b i) j = 0 := by
      by_contra h
      exact hij (b.mem_span_image.1 (hv i) (Finsupp.mem_support_iff.2 h))
    rwa [map_sub, map_smul, sub_apply, smul_apply, repr_self, smul_eq_mul,
      sub_eq_zero] at h0
  -- The matrix of `v` in `b` is block triangular for an injective ranking refining `f`.
  obtain ⟨g, hg_inj, hlt⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt f
  have htri : (b.toMatrix v).BlockTriangular g := by
    intro i j (hji : g j < g i)
    rw [toMatrix_apply, hrepr _ _ fun hij ↦ (hlt i j hij).not_gt hji,
      Finsupp.single_eq_of_ne (fun h ↦ hji.ne (congrArg g h.symm)), mul_zero]
  rw [det_apply, htri.det_eq_prod_diag hg_inj]
  simp [toMatrix_apply, hrepr _ _ (lt_irrefl _)]

/-- Let `<` be a relation on the ring `R` with `0 < 1` under which products of positive elements
are positive, as in an ordered ring. A family `v` that is triangular with respect to a basis `b`
along a map `f` into a preorder with positive diagonal coefficients `c i`, in the sense of
`Module.Basis.det_eq_prod_of_sub_smul_mem_span_image_apply_lt`, has positive determinant in `b`.
-/
theorem det_pos_of_sub_smul_mem_span_image_apply_lt [LT R] [Preorder α] (b : Basis ι R M)
    (f : ι → α) {v : ι → M} {c : ι → R} (h1 : (0 : R) < 1)
    (hmul : ∀ x y : R, 0 < x → 0 < y → 0 < x * y) (hc : ∀ i, 0 < c i)
    (hv : ∀ i, v i - c i • b i ∈ span R (b '' {j | f j < f i})) : 0 < b.det v := by
  rw [b.det_eq_prod_of_sub_smul_mem_span_image_apply_lt f hv]
  exact prod_induction _ (0 < ·) hmul h1 fun i _ ↦ hc i

end Det

end Module.Basis
