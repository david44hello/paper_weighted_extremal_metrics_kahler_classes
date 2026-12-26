/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Lagrangian.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.LinearAlgebra.Dimension.LinearMap

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Isotropic, coisotropic, Lagrangian, and symplectic subspaces of a symplectic form

A symplectic form `ω` on a real module gives every submodule `L` a *symplectic complement*
`L^ω = {x | ∀ y ∈ L, ω(y, x) = 0}`, the orthogonal complement for the bilinear form `ω`. The three
standard size conditions on `L` relative to its complement organize the whole subject:

* `L` is **isotropic** when `L ≤ L^ω`, equivalently `ω` vanishes on `L × L`;
* `L` is **coisotropic** when `L^ω ≤ L`;
* `L` is **Lagrangian** when `L^ω = L`, i.e. isotropic and coisotropic at once.

The opposite extreme is a **symplectic** subspace, `L ∩ L^ω = 0`, on which `ω` restricts
nondegenerately; in finite dimension it splits off, `V = L ⊕ L^ω`.

Lagrangian subspaces are the linear model for the boundary conditions of Lagrangian Floer homology
and for the totally real tori in `Sym^g(Σ)`. *Totally real* and *Lagrangian* are kept as separate
named hypotheses, so this file builds the Lagrangian notion on the symplectic form `ω` rather than
on an almost complex structure. The two meet on the standard model `V × V`: its coordinate factors
are simultaneously maximal totally real
(`TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_product`) and Lagrangian
(`isLagrangian_prod_top_bot` below).

This is the pointwise linear-algebra layer, with no topology or smoothness bundled, built directly
on Mathlib's bilinear-form orthogonal complement
(`Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean`). Mathlib has the complement and its
dimension count but no isotropic/Lagrangian vocabulary, which this file supplies.

## Main declarations

* `TauCeti.SymplecticForm.orthogonal`: the symplectic complement `L^ω`.
* `TauCeti.SymplecticForm.IsIsotropic`, `IsCoisotropic`, `IsLagrangian`, `IsSymplectic`: the four
  predicates on subspaces.
* `TauCeti.SymplecticForm.isIsotropic_iff`: isotropy is the vanishing of `ω` on `L × L`, and
  `isIsotropic_span_iff` tests it on spanning vectors.
* `TauCeti.SymplecticForm.isLagrangian_iff`: Lagrangian is isotropic and coisotropic.
* `TauCeti.SymplecticForm.isLagrangian_iff_maximal_isIsotropic`: Lagrangian subspaces are exactly
  the maximal isotropic subspaces, in any dimension.
* `TauCeti.SymplecticForm.isIsotropic_of_finrank_le_one`: a subspace of dimension at most one is
  isotropic.
* `TauCeti.SymplecticForm.isSymplectic_iff_nondegenerate_restrict`: a subspace is symplectic exactly
  when `ω` restricts to it nondegenerately, and in finite dimension
  `isSymplectic_iff_isCompl` identifies this with the splitting `V = L ⊕ L^ω`.
* `TauCeti.SymplecticForm.Tames.isSymplectic_of_mem_invtSubmodule`: a subspace invariant under
  an almost complex structure tamed by `ω` is symplectic.
* `TauCeti.SymplecticForm.iSupIndep_of_pairwise_apply_eq_zero`: pairwise `ω`-orthogonal
  symplectic subspaces are independent, so their dimensions add up to at most that of any subspace
  containing them (`sum_finrank_le_finrank_of_pairwise_apply_eq_zero`,
  `card_mul_le_finrank_of_pairwise_apply_eq_zero`).
* `TauCeti.SymplecticForm.finrank_add_finrank_orthogonal`: `dim L + dim L^ω = dim V`.
* `TauCeti.SymplecticForm.ker_eq_comap_orthogonal_range`: the kernel of the form `B` pulled back
  along a linear map `ι` is the preimage of the symplectic orthogonal of the image of `ι`, and
  `finrank_ker_add_finrank_of_isCoisotropic` gives `dim ker B + dim W = dim V` when `ι` is
  injective with coisotropic image.
* `TauCeti.SymplecticForm.IsLagrangian.two_mul_finrank`: a Lagrangian subspace is half-dimensional,
  `2 · dim L = dim V`, and `IsIsotropic.isLagrangian_of_finrank` and
  `IsCoisotropic.isLagrangian_of_finrank` are the converses for an isotropic or coisotropic subspace
  of half the dimension. Isotropic subspaces have at most and coisotropic subspaces at least half
  the dimension (`IsIsotropic.two_mul_finrank_le`, `IsCoisotropic.finrank_le_two_mul_finrank`).
* `TauCeti.SymplecticForm.isCoisotropic_of_finrank_le_finrank_add_one`: a subspace of codimension
  at most one is coisotropic, since its symplectic orthogonal has dimension at most one and every
  such subspace is isotropic (`isIsotropic_of_finrank_le_one`).
* `TauCeti.SymplecticForm.isLagrangian_bot_iff` and `isLagrangian_top_iff`: the zero subspace, or
  the whole space, is Lagrangian exactly when the ambient space is zero.
* `TauCeti.SymplecticForm.isLagrangian_prod_top_bot` and `isLagrangian_prod_bot_top`: the two
  coordinate factors of the standard model `V × V` are Lagrangian.

The conventions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.3.
-/

public section

namespace TauCeti

namespace SymplecticForm

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ω : SymplecticForm V} {L L' : Submodule ℝ V}

/-- The symplectic complement `L^ω = {x | ∀ y ∈ L, ω(y, x) = 0}` of a submodule `L`, namely the
orthogonal complement of `L` for the bilinear form `ω`. -/
@[expose] def orthogonal (ω : SymplecticForm V) (L : Submodule ℝ V) : Submodule ℝ V :=
  ω.toBilinForm.orthogonal L

@[simp]
lemma mem_orthogonal_iff {x : V} : x ∈ ω.orthogonal L ↔ ∀ y ∈ L, ω y x = 0 := Iff.rfl

/-- Membership in the symplectic complement, tested on the left argument of `ω`. -/
lemma mem_orthogonal_iff' {x : V} : x ∈ ω.orthogonal L ↔ ∀ y ∈ L, ω x y = 0 := by
  refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · have := h y hy
    linarith [ω.neg_eq x y]
  · have := h y hy
    linarith [ω.neg_eq y x]

/-- A submodule is **symplectic** if it meets its symplectic complement only in zero,
equivalently (`isSymplectic_iff_nondegenerate_restrict`) `ω` restricts to it nondegenerately. -/
def IsSymplectic (ω : SymplecticForm V) (L : Submodule ℝ V) : Prop :=
  Disjoint L (ω.orthogonal L)

/-- A symplectic subspace is one disjoint from its symplectic complement. -/
lemma isSymplectic_iff_disjoint : ω.IsSymplectic L ↔ Disjoint L (ω.orthogonal L) :=
  Iff.rfl

/-- A subspace invariant under an almost complex structure `J` tamed by `ω` is symplectic: a
nonzero vector `v` of it pairs positively with `J v`, which lies in it too. -/
lemma Tames.isSymplectic_of_mem_invtSubmodule {J : AlmostComplexStructure V} (hJ : ω.Tames J)
    (hL : L ∈ Module.End.invtSubmodule J.toLinearMap) : ω.IsSymplectic L := by
  rw [isSymplectic_iff_disjoint, Submodule.disjoint_def]
  intro v hv hvo
  by_contra h
  exact (hJ v h).ne' ((mem_orthogonal_iff'.1 hvo) (J v) ((Module.End.mem_invtSubmodule _).1 hL hv))

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- In finite dimension a subspace is symplectic exactly when it splits the space together with
its symplectic complement, `V = L ⊕ L^ω`. -/
lemma isSymplectic_iff_isCompl : ω.IsSymplectic L ↔ IsCompl L (ω.orthogonal L) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint ω.isRefl).symm

/-- A symplectic subspace splits the space together with its symplectic complement. -/
lemma IsSymplectic.isCompl (h : ω.IsSymplectic L) : IsCompl L (ω.orthogonal L) :=
  isSymplectic_iff_isCompl.1 h

end FiniteDimensional

end SymplecticForm

end TauCeti
