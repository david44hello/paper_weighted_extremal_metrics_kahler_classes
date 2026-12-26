/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Orientation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Orientation
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Darboux.Basis
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation
import WeightedYTD.Library.TauCeti.LinearAlgebra.Basis.Fin
import WeightedYTD.Library.TauCeti.LinearAlgebra.Basis.Triangular
import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.Module

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The symplectic orientation

Let `ω` be a symplectic form on a finite-dimensional real vector space `V`. Any two Darboux bases
(`TauCeti.SymplecticForm.IsDarbouxBasis`, in `TauCeti.Geometry.Symplectic.Darboux.Basis`) have
relative determinant `1` (`TauCeti.SymplecticForm.IsDarbouxBasis.det_eq_one`).

All Darboux bases, listed in the interleaved order `(q₁, p₁, q₂, p₂, …, qₙ, pₙ)` (the reindexing
by `finProdFinEquiv`), therefore induce one orientation of `V`: the **symplectic orientation**
`TauCeti.SymplecticForm.orientation` (`TauCeti.SymplecticForm.IsDarbouxBasis.orientation_reindex`).
Classically it is described as the orientation in which the top form `ωⁿ`, which takes the
value `n!` on `(q₁, p₁, …, qₙ, pₙ)`, is positive; this file characterizes it through Darboux
bases only and does not use exterior powers of `ω`.

The symplectic orientation is natural: a linear symplectomorphism carries the symplectic
orientation of its source to that of its target
(`TauCeti.SymplecticForm.IsSymplectomorphism.map_orientation`). Rescaling `ω` by `c ≠ 0` changes
it by the sign of `cⁿ` (`TauCeti.SymplecticForm.orientation_rescale`), so positive rescaling
preserves it, while `-ω` has the opposite orientation exactly when `n` is odd. The symplectic
orientation of a direct sum `ω₁ ⊕ ω₂` is the product of the symplectic orientations of the
summands (`TauCeti.SymplecticForm.orientation_prod`). On the plane `ℝ × ℝ`, the standard
symplectic form `ds ∧ dt` induces the orientation of the standard basis `(∂_s, ∂_t)`
(`TauCeti.SymplecticForm.orientation_stdSymplecticForm_real`).

The symplectic orientation is also determined by any almost complex structure `J` that `ω` tames,
`ω(v, J v) > 0` for `v ≠ 0`: every `J`-adapted basis `(v₁, J v₁, …, vₙ, J vₙ)` is positive
(`TauCeti.SymplecticForm.Tames.orientation_reindex`). The proof is the symplectic Gram–Schmidt
process: the span of the first `i` adapted pairs is `J`-invariant, hence symplectic, and projecting
the next pair onto its symplectic complement yields a Darboux basis whose matrix in the adapted
basis is triangular with positive diagonal. Hence two symplectic forms taming a common `J` have the
same orientation (`TauCeti.SymplecticForm.Tames.orientation_eq`). Since every almost complex
structure is tamed by some symplectic form (`TauCeti.AlmostComplexStructure.exists_tames`), this
defines the complex orientation of `(V, J)` (`TauCeti.AlmostComplexStructure.orientation`).
Taming a fixed `J` is an open condition on `ω`, so this is the input for the local constancy of the
tangent symplectic orientations of a symplectic manifold.

The complex orientation of a direct sum `J₁ ⊕ J₂` is the product of the complex orientations
(`TauCeti.AlmostComplexStructure.orientation_prod`). More generally, let `i : W → V` and
`q : V → Q` be complex linear with `ker q ≤ range i`, and let `l` be a section of `q` that is
only real linear. Then the splitting `(w, ν) ↦ i w + l ν` of `V` carries the product of the
complex orientations of `W` and `Q` to that of `V`
(`TauCeti.AlmostComplexStructure.map_prod_orientation_of_ker_le_range`): it differs from a
complex-linear splitting by a shear of `W × Q`. This compares the orientation of an ambient
tangent space with those of an almost complex submanifold and of its normal space.

This is the linear model for the orientation of a symplectic manifold, read on each tangent
space, and the product law computes the orientation of a product such as
`(ℝ², ds ∧ dt) × (V, ω)`.

## Main definitions

* `TauCeti.SymplecticForm.orientation ω hk`: the symplectic orientation of `V`, indexed by
  `Fin k` where `finrank ℝ V = k`.
* `TauCeti.AlmostComplexStructure.orientation J hk`: the complex orientation of `(V, J)`, in which
  the `J`-adapted bases are positive.

## Main results

* `TauCeti.SymplecticForm.orientation_rescale_of_neg_of_even`,
  `TauCeti.SymplecticForm.orientation_rescale_of_neg_of_odd`: rescaling by `c < 0` keeps the
  symplectic orientation when half the dimension is even and reverses it when it is odd.
* `TauCeti.SymplecticForm.orientation_prod`: the symplectic orientation of a direct sum is the
  product of the symplectic orientations.
* `TauCeti.SymplecticForm.orientation_stdSymplecticForm_real`: the standard symplectic form on
  `ℝ × ℝ` induces the orientation of the standard basis.
* `TauCeti.SymplecticForm.orientation_transport_prodAssoc_stdSymplecticForm_prod`: the symplectic
  orientation of `ds ∧ dt + ω` on `ℝ × (ℝ × V)` is `∂_s`, then `∂_t`, then that of `ω`.
* `TauCeti.SymplecticForm.Tames.orientation_reindex`: if `ω` tames `J`, every `J`-adapted basis is
  positive for the symplectic orientation.
* `TauCeti.SymplecticForm.Tames.orientation_eq`: symplectic forms taming a common almost complex
  structure have the same symplectic orientation.
* `TauCeti.AlmostComplexStructure.orientation_eq_of_tames`: the complex orientation of `J` is the
  symplectic orientation of any form taming `J`.
* `TauCeti.AlmostComplexStructure.orientation_eq_basis_orientation`,
  `TauCeti.AlmostComplexStructure.orientation_eq_basis_orientation_four`: a basis
  `(v₁, J v₁, …, vₙ, J vₙ)` indexed by `Fin (2 * n)` induces the complex orientation of `J`.
* `TauCeti.AlmostComplexStructure.map_orientation`: complex linear equivalences carry complex
  orientations to complex orientations.
* `TauCeti.AlmostComplexStructure.orientation_ofComplexModule`: on a complex vector space, the
  complex orientation of multiplication by `i` is the canonical orientation
  `TauCeti.complexOrientation`.
* `TauCeti.AlmostComplexStructure.orientation_prod`: the complex orientation of a direct sum
  `J₁ ⊕ J₂` is the product of the complex orientations.
* `TauCeti.AlmostComplexStructure.map_prod_orientation_of_ker_le_range`: along an exact sequence
  `W → V → Q` of complex-linear maps, every splitting `W × Q ≃ V` given by a real-linear section
  of `V → Q` carries the product of the complex orientations of `W` and `Q` to the complex
  orientation of `V`.
* `Module.Basis.orientation_eq_finTwoProd_of_apply_one_eq`: on the plane `ℝ × ℝ`, every complex
  frame `(e, (-e₂, e₁))` is positive for the orientation of the standard basis.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.1 (the symplectic volume form `ωⁿ`).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.1 and Homework 1.
-/

public section

open Module

namespace TauCeti

namespace SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {ω : SymplecticForm V} {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ V}

/-! ### The symplectic orientation -/

/-- A symplectic vector space has even dimension `k`, so `k / 2 * 2 = k`. -/
private theorem div_two_mul_two [FiniteDimensional ℝ V] (ω : SymplecticForm V) {k : ℕ}
    (hk : finrank ℝ V = k) : k / 2 * 2 = k :=
  Nat.div_two_mul_two_of_even (hk ▸ ω.isAlt.even_finrank ω.nondegenerate)

variable [FiniteDimensional ℝ V] {k : ℕ}

/-- The **symplectic orientation** of a finite-dimensional symplectic vector space `(V, ω)` with
`finrank ℝ V = k`: the orientation of the Darboux bases `(q₁, p₁, …, qₙ, pₙ)`, listed in this
interleaved order (`TauCeti.SymplecticForm.IsDarbouxBasis.orientation_reindex`). -/
noncomputable def orientation (ω : SymplecticForm V) (hk : finrank ℝ V = k) :
    Orientation ℝ V (Fin k) :=
  ((ω.exists_isDarbouxBasis_of_finrank_eq (hk.trans (ω.div_two_mul_two hk).symm)).choose.reindex
    (finProdFinEquiv.trans (finCongr (ω.div_two_mul_two hk)))).orientation

/-- **Every Darboux basis is positively oriented** for the symplectic orientation: the basis
`(q₁, p₁, …, qₙ, pₙ)`, listed in this interleaved order, induces `ω.orientation`. -/
theorem IsDarbouxBasis.orientation_reindex (hb : ω.IsDarbouxBasis b) (hk : finrank ℝ V = k)
    (h : n * 2 = k) :
    (b.reindex (finProdFinEquiv.trans (finCongr h))).orientation = ω.orientation hk := by
  obtain rfl : n = k / 2 := by omega
  have hb₀ :=
    (ω.exists_isDarbouxBasis_of_finrank_eq (hk.trans (ω.div_two_mul_two hk).symm)).choose_spec
  rw [orientation, Basis.orientation_reindex, Basis.orientation_reindex,
    (Basis.orientation_eq_iff_det_pos _ _).2 (by rw [hb.det_eq_one hb₀]; exact one_pos)]

/-! ### Tamed almost complex structures -/

variable {J : AlmostComplexStructure V}

/-- One step of the symplectic Gram–Schmidt process for a tamed almost complex structure. If `S`
is `J`-invariant and `v ∉ S`, there is a pair `(x, y)` in the symplectic complement of `S` with
`ω x y = 1`, `x ≡ v` and `y ≡ c • J v` modulo `S` for some `c > 0`. -/
private theorem Tames.exists_pair (hJ : ω.Tames J) {S : Submodule ℝ V}
    (hS : S ∈ Module.End.invtSubmodule J.toLinearMap) {v : V} (hv : v ∉ S) :
    ∃ x y : V, x ∈ ω.orthogonal S ∧ y ∈ ω.orthogonal S ∧ ω x y = 1 ∧ x - v ∈ S ∧
      ∃ c : ℝ, 0 < c ∧ y - c • J v ∈ S := by
  have hc := (hJ.isSymplectic_of_mem_invtSubmodule hS).isCompl.symm
  set π := (ω.orthogonal S).projection S hc
  -- `x` is the component of `v` in the symplectic complement, and `z` that of `J x`.
  set x := π v
  set z := π (J x)
  have hxv : v - x ∈ S := Submodule.sub_projection_mem hc v
  have hzx : J x - z ∈ S := Submodule.sub_projection_mem hc (J x)
  have hxo : x ∈ ω.orthogonal S := Submodule.projection_apply_mem hc v
  have hx0 : x ≠ 0 := by
    rintro hx
    rw [hx, sub_zero] at hxv
    exact hv hxv
  have hpos : 0 < ω x (J x) := hJ x hx0
  -- `ω x z = ω x (J x)`, because `J x - z ∈ S` and `x ∈ S^ω`.
  have hxz : ω x z = ω x (J x) := by
    have := (mem_orthogonal_iff'.1 hxo) _ hzx
    simp only [map_sub] at this
    linarith
  refine ⟨x, (ω x (J x))⁻¹ • z, hxo, Submodule.smul_mem _ _ (Submodule.projection_apply_mem hc _),
    ?_, ?_, (ω x (J x))⁻¹, inv_pos.2 hpos, ?_⟩
  · simp only [map_smul, smul_eq_mul, hxz]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [← neg_sub]
    exact neg_mem hxv
  · rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have : z - J v = -(J x - z) - J (v - x) := by
      rw [map_sub]
      abel
    rw [this]
    exact sub_mem (neg_mem hzx) ((Module.End.mem_invtSubmodule _).1 hS hxv)

/-- **A tamed almost complex structure determines the symplectic orientation.** If `ω` tames `J`,
then every `J`-adapted basis `(v₁, J v₁, …, vₙ, J vₙ)`, listed in this interleaved order, is
positive for the symplectic orientation of `ω`. -/
theorem Tames.orientation_reindex (hJ : ω.Tames J) (hb : ∀ i, b (i, 1) = J (b (i, 0)))
    (hk : finrank ℝ V = k) (h : n * 2 = k) :
    (b.reindex (finProdFinEquiv.trans (finCongr h))).orientation = ω.orientation hk := by
  -- `S i` is spanned by the first `i` adapted pairs; it is `J`-invariant.
  set S : Fin n → Submodule ℝ V := fun i ↦ Submodule.span ℝ (b '' {r | r.1 < i})
  have hbS {r : Fin n × Fin 2} {i : Fin n} (h : r.1 < i) : b r ∈ S i :=
    Submodule.subset_span ⟨r, h, rfl⟩
  have hSmono {i j : Fin n} (h : i ≤ j) : S i ≤ S j :=
    Submodule.span_mono (Set.image_mono fun _ hr ↦ lt_of_lt_of_le hr h)
  have hS (i : Fin n) : S i ∈ Module.End.invtSubmodule J.toLinearMap :=
    J.span_image_fst_lt_mem_invtSubmodule hb i
  have hv (i : Fin n) : b (i, 0) ∉ S i := fun h ↦
    lt_irrefl i ((Basis.mem_span_image b).1 h (by simp : (i, 0) ∈ (b.repr (b (i, 0))).support))
  choose x y hx hy hxy hxv c hc hyv using fun i ↦ hJ.exists_pair (hS i) (hv i)
  set d : Fin n × Fin 2 → V := fun p ↦ ![x p.1, y p.1] p.2
  -- The pairs before the `i`-th lie in `S i`, and the `i`-th pair lies in its complement.
  have hdS (p : Fin n × Fin 2) {i : Fin n} (hi : p.1 < i) : d p ∈ S i := by
    obtain ⟨j, a⟩ := p
    fin_cases a
    · simpa [d] using add_mem (hSmono hi.le (hxv j)) (hbS (r := (j, 0)) hi)
    · simpa [d, hb] using
        add_mem (hSmono hi.le (hyv j)) (Submodule.smul_mem _ (c j) (hbS (r := (j, 1)) hi))
  have hdo (p : Fin n × Fin 2) : d p ∈ ω.orthogonal (S p.1) := by
    obtain ⟨j, a⟩ := p
    fin_cases a
    · simpa [d] using hx j
    · simpa [d] using hy j
  have hcross (p q : Fin n × Fin 2) (hpq : p.1 ≠ q.1) : ω (d p) (d q) = 0 := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact (mem_orthogonal_iff.1 (hdo q)) _ (hdS p h)
    · exact (mem_orthogonal_iff'.1 (hdo p)) _ (hdS q h)
  -- In the basis `b`, the family `d` is triangular with diagonal entries `1` and `c i`.
  have hcoef (p : Fin n × Fin 2) : 0 < ![1, c p.1] p.2 := by
    obtain ⟨j, a⟩ := p
    fin_cases a <;> simp [hc j]
  have htri (p : Fin n × Fin 2) :
      d p - ![1, c p.1] p.2 • b p ∈ Submodule.span ℝ (b '' {r | r.1 < p.1}) := by
    obtain ⟨j, a⟩ := p
    fin_cases a
    · simpa [d] using hxv j
    · simpa [d, hb] using hyv j
  have hdet : 0 < b.det d := b.det_pos_of_sub_smul_mem_span_image_apply_lt Prod.fst one_pos
    (fun _ _ ↦ mul_pos) hcoef htri
  have hbasis := b.is_basis_iff_det.2 hdet.ne'.isUnit
  set D := Basis.mk hbasis.1 hbasis.2.ge
  have hDd : ⇑D = d := Basis.coe_mk _ _
  have hD : ω.IsDarbouxBasis D := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> rw [hDd] <;>
      rcases eq_or_ne i j with rfl | hij
    · simp
    · exact hcross (i, 0) (j, 0) hij
    · simp
    · exact hcross (i, 1) (j, 1) hij
    · simpa [d] using hxy i
    · simpa [hij] using hcross (i, 0) (j, 1) hij
  rw [← hD.orientation_reindex hk h, Basis.orientation_reindex, Basis.orientation_reindex,
    (b.orientation_eq_iff_det_pos D).2 (by rwa [hDd])]

end SymplecticForm

end TauCeti

