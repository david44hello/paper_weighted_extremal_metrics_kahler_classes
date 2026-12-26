/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Darboux.Basis of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
import WeightedYTD.Library.TauCeti.Data.Fin.Basic
import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Lagrangian.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.RingTheory.Ideal.BigOperators

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Darboux bases of a symplectic vector space

Let `ω` be a symplectic form on a real vector space `V`. A **Darboux basis** of `(V, ω)`
(`TauCeti.SymplecticForm.IsDarbouxBasis`) is a basis `(q₁, p₁, …, qₙ, pₙ)`, indexed by
`Fin n × Fin 2` with `qᵢ = b (i, 0)` and `pᵢ = b (i, 1)`, in which

`ω(qᵢ, qⱼ) = 0`, `ω(pᵢ, pⱼ) = 0`, `ω(qᵢ, pⱼ) = δᵢⱼ`,

so that `ω = ∑ dqᵢ ∧ dpᵢ` in the dual coordinates.

The relabelling `TauCeti.SymplecticForm.darbouxIndexEquiv`, `(i, 0) ↦ inr i` and
`(i, 1) ↦ inl i`, identifies Darboux bases with the bases in which the matrix of `ω` is Mathlib's
standard symplectic matrix `Matrix.J`
(`TauCeti.SymplecticForm.isDarbouxBasis_iff_toMatrix_reindex`, and conversely
`TauCeti.SymplecticForm.isDarbouxBasis_reindex_symm_iff`). Hence Darboux bases exist on a
finite-dimensional space (`TauCeti.SymplecticForm.exists_isDarbouxBasis`), and any two of them
have relative determinant `1` (`TauCeti.SymplecticForm.IsDarbouxBasis.det_eq_one`), from the
corresponding facts `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J` and
`LinearMap.BilinForm.basis_det_eq_one_of_toMatrix_eq_J` about nondegenerate alternating forms.
Every linear symplectomorphism of `(V, ω)` has determinant `1`
(`TauCeti.SymplecticForm.IsSymplectomorphism.det_eq_one`), the specialization of
`TauCeti.BilinForm.IsIsometry.det_eq_one_of_isAlt`.

In a Darboux basis, pairing with the basis vectors reads off the coordinates of a vector:
`ω(qᵢ, v)` is its `pᵢ`-coordinate and `ω(pᵢ, v)` is minus its `qᵢ`-coordinate
(`TauCeti.SymplecticForm.IsDarbouxBasis.apply_fst`,
`TauCeti.SymplecticForm.IsDarbouxBasis.apply_snd`).
Conversely, a family satisfying the Darboux relations has Gram matrix `Matrix.J` after
relabelling (`TauCeti.SymplecticForm.apply_darbouxIndexEquiv_symm_eq_J_iff`), so it is linearly
independent (`TauCeti.SymplecticForm.linearIndependent_of_apply_fst_snd`), and `finrank V` such
vectors form a Darboux basis (`TauCeti.SymplecticForm.exists_isDarbouxBasis_coe_eq`). In
particular, pairs `(xᵢ, yᵢ)` with `ω(xᵢ, yᵢ) = 1` taken from pairwise `ω`-orthogonal subspaces
form a Darboux basis when there are `dim V / 2` of them
(`TauCeti.SymplecticForm.exists_isDarbouxBasis_of_forall_mem`), and more generally families of
pairs satisfying the Darboux relations, taken from pairwise `ω`-orthogonal subspaces, assemble to
a Darboux basis (`TauCeti.SymplecticForm.exists_isDarbouxBasis_of_blocks`).

Darboux bases are carried to Darboux bases by linear symplectomorphisms
(`TauCeti.SymplecticForm.IsDarbouxBasis.map`), and the concatenation of Darboux bases of `ω₁` and
`ω₂` is a Darboux basis of the direct sum `ω₁ ⊕ ω₂`
(`TauCeti.SymplecticForm.IsDarbouxBasis.prod`).

## Main definitions

* `TauCeti.SymplecticForm.IsDarbouxBasis ω b`: `b` is a Darboux basis of `(V, ω)`.
* `TauCeti.SymplecticForm.darbouxIndexEquiv ι`: the relabelling `ι × Fin 2 ≃ ι ⊕ ι`
  between the Darboux and the `Matrix.J` index conventions.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.1 (symplectic bases).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.1.
-/

public section

open Module

namespace TauCeti

namespace SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A **Darboux basis** of a symplectic vector space `(V, ω)`: a basis `(q₁, p₁, …, qₙ, pₙ)`,
with `qᵢ = b (i, 0)` and `pᵢ = b (i, 1)`, satisfying `ω(qᵢ, qⱼ) = 0`, `ω(pᵢ, pⱼ) = 0` and
`ω(qᵢ, pⱼ) = δᵢⱼ`. -/
structure IsDarbouxBasis (ω : SymplecticForm V) {n : ℕ} (b : Basis (Fin n × Fin 2) ℝ V) :
    Prop where
  /-- The vectors `qᵢ` pair trivially with each other. -/
  apply_fst_fst : ∀ i j, ω (b (i, 0)) (b (j, 0)) = 0
  /-- The vectors `pᵢ` pair trivially with each other. -/
  apply_snd_snd : ∀ i j, ω (b (i, 1)) (b (j, 1)) = 0
  /-- `ω(qᵢ, pⱼ) = δᵢⱼ`. -/
  apply_fst_snd : ∀ i j, ω (b (i, 0)) (b (j, 1)) = if i = j then 1 else 0

variable {ω : SymplecticForm V} {n : ℕ} {b c : Basis (Fin n × Fin 2) ℝ V}

/-- The relabelling `(i, 0) ↦ inr i`, `(i, 1) ↦ inl i`, under which a Darboux basis becomes a
basis in which `ω` has Mathlib's standard symplectic matrix `Matrix.J`
(`TauCeti.SymplecticForm.isDarbouxBasis_iff_toMatrix_reindex`). -/
def darbouxIndexEquiv (ι : Type*) : ι × Fin 2 ≃ ι ⊕ ι where
  toFun p := if p.2 = 0 then Sum.inr p.1 else Sum.inl p.1
  invFun := Sum.elim (fun i ↦ (i, 1)) (fun i ↦ (i, 0))
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases a <;> simp
  right_inv := by
    rintro (i | i) <;> simp

@[simp]
theorem darbouxIndexEquiv_symm_inl {ι : Type*} (i : ι) :
    (darbouxIndexEquiv ι).symm (Sum.inl i) = (i, 1) :=
  (darbouxIndexEquiv ι).symm_apply_eq.2 (by simp [darbouxIndexEquiv])

@[simp]
theorem darbouxIndexEquiv_symm_inr {ι : Type*} (i : ι) :
    (darbouxIndexEquiv ι).symm (Sum.inr i) = (i, 0) :=
  (darbouxIndexEquiv ι).symm_apply_eq.2 (by simp [darbouxIndexEquiv])

/-- **The Darboux relations as a Gram matrix.** A family with `qᵢ = v (i, 0)` and `pᵢ = v (i, 1)`
satisfies `ω(qᵢ, qⱼ) = 0`, `ω(pᵢ, pⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ` exactly when, relabelled by
`darbouxIndexEquiv`, its Gram matrix for `ω` is `Matrix.J`. -/
theorem apply_darbouxIndexEquiv_symm_eq_J_iff {v : Fin n × Fin 2 → V} :
    (∀ x y, ω.toBilinForm (v ((darbouxIndexEquiv (Fin n)).symm x))
        (v ((darbouxIndexEquiv (Fin n)).symm y)) = Matrix.J (Fin n) ℝ x y) ↔
      (∀ i j, ω (v (i, 0)) (v (j, 0)) = 0) ∧ (∀ i j, ω (v (i, 1)) (v (j, 1)) = 0) ∧
        ∀ i j, ω (v (i, 0)) (v (j, 1)) = if i = j then 1 else 0 := by
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa [Matrix.J] using h (.inr i) (.inr j)
    · simpa [Matrix.J] using h (.inl i) (.inl j)
    · simpa [Matrix.J, Matrix.one_apply] using h (.inr i) (.inl j)
  · rintro ⟨h₁, h₂, h₃⟩ (i | i) (j | j) <;>
      simp only [darbouxIndexEquiv_symm_inl, darbouxIndexEquiv_symm_inr, Matrix.J,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply]
    · exact h₂ i j
    · rw [← ω.isAlt.neg_eq, neg_inj]
      exact (h₃ j i).trans (by simp [eq_comm])
    · exact h₃ i j
    · exact h₁ i j

/-- A basis is a Darboux basis exactly when, relabelled by `darbouxIndexEquiv`, it is a basis in
which the matrix of `ω` is `Matrix.J`. -/
theorem isDarbouxBasis_iff_toMatrix_reindex :
    ω.IsDarbouxBasis b ↔
      LinearMap.BilinForm.toMatrix (b.reindex (darbouxIndexEquiv (Fin n))) ω.toBilinForm =
        Matrix.J (Fin n) ℝ := by
  simp only [← Matrix.ext_iff, LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply,
    apply_darbouxIndexEquiv_symm_eq_J_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A basis `d` indexed by `Fin n ⊕ Fin n`, relabelled by `darbouxIndexEquiv`, is a Darboux basis
exactly when the matrix of `ω` in `d` is `Matrix.J`. -/
theorem isDarbouxBasis_reindex_symm_iff {d : Basis (Fin n ⊕ Fin n) ℝ V} :
    ω.IsDarbouxBasis (d.reindex (darbouxIndexEquiv (Fin n)).symm) ↔
      LinearMap.BilinForm.toMatrix d ω.toBilinForm = Matrix.J (Fin n) ℝ := by
  have hd : (d.reindex (darbouxIndexEquiv (Fin n)).symm).reindex (darbouxIndexEquiv (Fin n)) = d :=
    Basis.eq_of_apply_eq fun x ↦ by
      simp only [Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [isDarbouxBasis_iff_toMatrix_reindex, hd]

/-- **Darboux bases exist**: every finite-dimensional symplectic vector space has a Darboux
basis. -/
theorem exists_isDarbouxBasis [FiniteDimensional ℝ V] (ω : SymplecticForm V) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V), ω.IsDarbouxBasis b := by
  obtain ⟨n, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  exact ⟨n, b.reindex (darbouxIndexEquiv (Fin n)).symm, isDarbouxBasis_reindex_symm_iff.2 hb⟩

/-- A Darboux basis exists for any prescribed number `n` of pairs with `finrank ℝ V = n * 2`. -/
theorem exists_isDarbouxBasis_of_finrank_eq [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (hn : finrank ℝ V = n * 2) : ∃ b : Basis (Fin n × Fin 2) ℝ V, ω.IsDarbouxBasis b := by
  obtain ⟨m, b, hb⟩ := ω.exists_isDarbouxBasis
  obtain rfl : m = n := by
    have := finrank_eq_card_basis b
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    omega
  exact ⟨b, hb⟩

/-- **Darboux bases have unit relative determinant**: the change of basis between two Darboux
bases of `(V, ω)` is a symplectic matrix, of determinant `1`. -/
theorem IsDarbouxBasis.det_eq_one (hb : ω.IsDarbouxBasis b) (hc : ω.IsDarbouxBasis c) :
    b.det c = 1 := by
  have h := LinearMap.BilinForm.basis_det_eq_one_of_toMatrix_eq_J
    (isDarbouxBasis_iff_toMatrix_reindex.1 hb) (isDarbouxBasis_iff_toMatrix_reindex.1 hc)
  rwa [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id] at h

end SymplecticForm

end TauCeti
