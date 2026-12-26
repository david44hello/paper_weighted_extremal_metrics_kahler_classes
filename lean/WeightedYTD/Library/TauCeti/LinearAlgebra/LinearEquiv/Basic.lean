/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.LinearEquiv.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.FreeModule.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Elementary linear-equivalence transport

Transport of submodule stability through an intertwining semilinear equivalence.
Symmetry of a linear automorphism agrees with inversion in its group structure, and commutes with
restriction of scalars.
Through a linear equivalence `L : M ≃ₗ[R] M₁ × M₂`, the vectors `L⁻¹ (0, vᵢ)` for a spanning
family `v` of `M₂` span the kernel of `u ↦ (L u).1`.
A ring isomorphism over a common target carries the kernel of one map to the kernel of the other.
Composites of rescaled linear equivalences rescale by the quotient of the factors.
Linear maps conjugate under linear equivalences have linearly equivalent kernels and cokernels,
`LinearMap.kerEquivOfComp` and `LinearMap.cokerEquivOfComp`.
Coordinate relabelling of function modules (`LinearEquiv.funCongrLeft`) is injective in the
coordinate equivalence over a nontrivial target module, and respects multiplication, identity, and
inverses of coordinate permutations (`LinearEquiv.funCongrLeft_mul_symm`,
`LinearEquiv.funCongrLeft_one_symm`, `LinearEquiv.funCongrLeft_inv_symm_cancel`,
`LinearEquiv.funCongrLeft_inv_cancel`).
Every `R`-linear automorphism of a rank-one free `R`-module `ι → R` over a commutative semiring `R`
is scalar multiplication by a unit (`LinearEquiv.exists_eq_smulOfUnit_of_unique`), specializing over
`ℤ` to `LinearMap.id` or `-LinearMap.id` (`LinearEquiv.toLinearMap_eq_id_or_neg_of_unique`).
Conjugating an algebra homomorphism into `Module.End` by `LinearEquiv.conjAlgEquiv` agrees with
pointwise intertwining (`LinearEquiv.conjAlgEquiv_toAlgHom_comp_eq_iff`).
Following the identification of equal submodules by an inclusion is the other inclusion,
`Submodule.subtype_comp_ofEq`.
Index-cast equivalences `LinearEquiv.cast` satisfy generic reflexive, symmetry, and composition
laws (`LinearEquiv.cast_refl`, `LinearEquiv.cast_refl_apply`, `LinearEquiv.cast_symm`,
`LinearEquiv.cast_trans`, `LinearEquiv.cast_cast`).
Linear maps intertwined by linear equivalences are simultaneously bijective
(`LinearEquiv.bijective_iff_of_comp_eq`).
Every vector is its image under a linear equivalence `e : M ≃ₗ[R] R` times the generator
`e.symm 1` (`LinearEquiv.apply_smul_symm_one`).
-/

public section

namespace LinearEquiv

section Cast

variable {R ι : Type*} {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

/-- Transporting along a reflexive equality is the identity linear equivalence. -/
@[simp]
theorem cast_refl {i : ι} (h : i = i) :
    LinearEquiv.cast (R := R) (M := M) h = LinearEquiv.refl R (M i) := by
  ext x; rfl

end Cast

end LinearEquiv


