/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Complex.Orientation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.RingTheory.AlgebraTower
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Determinant
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Module
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Realification
public import Mathlib.Algebra.Star.Center
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Orientation.Basis

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# The canonical real orientation of a complex vector space

A complex basis `b` of a complex vector space `E` determines the real basis
`(b₀, I • b₀, b₁, I • b₁, …)` of `E` (`Module.Basis.complexToReal`). The real change-of-basis
determinant between two such real bases is the squared modulus of the complex one
(`Module.Basis.det_complexToReal`), so it is positive and all complex bases induce the same real
orientation. A finite-dimensional complex vector space therefore carries a canonical real
orientation `TauCeti.complexOrientation E`, which involves no choice of basis. Complex-linear
equivalences transport it, so complex-linear automorphisms preserve it. On `ℂ` itself it is
Mathlib's standard orientation `Complex.orientation`.

The canonical orientation of a product `E × F` is the ordered product `Orientation.prod` of the
canonical orientations of the factors, the first factor's directions before the second's: the
real basis underlying the complex product basis `(b, c)` is the real basis of `b` followed by that
of `c`. Exchanging two factors of real dimensions `m` and `n` multiplies a product orientation by
`(-1) ^ (m * n)`; for complex factors both real dimensions are even, so the exchange carries the
product of the canonical orientations of `E` and `F` to that of `F` and `E`. More generally, a
complex-linear equivalence `E × F ≃ G × H` carries the product of the canonical orientations of `E`
and `F` to that of `G` and `H`.

This is the linear model for the canonical orientation of a complex manifold, whose chart
transitions have complex-linear derivatives.

A conjugate-linear equivalence `f : E → F`, such as the quaternionic structure `j` of a
two-dimensional complex space or charge conjugation on the kernel and cokernel of a complex-linear
Dirac operator, is real-linear (`LinearEquiv.restrictScalarsₛₗ`). It does not preserve canonical
orientations: in the real basis `(b₀, I • b₀, …)` it sends `I • bᵢ` to `-(I • f bᵢ)`, so it
multiplies the canonical orientation by `(-1) ^ n`, where `n` is the complex dimension. In
particular the real determinant of a conjugate-linear automorphism has the sign of `(-1) ^ n`.
Applied separately to the kernel and to the cokernel of a complex-linear map, the two signs
multiply to `(-1) ^ ind`, where `ind` is its complex index. This is the contribution of the
complex Dirac factor to the sign of charge conjugation on Seiberg–Witten determinant lines, as in
[Taubes, *SW ⇒ Gr*] and [Morgan, *The Seiberg–Witten equations*]; the linear algebra itself is
standard.

The real module structure of `E` is an ambient one compatible with the complex structure
(`IsScalarTower ℝ ℂ E`), as for a complex normed space or a real space with a complex structure.

## Main definitions

* `Module.Basis.complexToReal`: the real basis `(b i, I • b i)` underlying a complex basis `b`.
* `TauCeti.complexOrientation`: the canonical real orientation of a complex vector space, indexed
  by `Fin (2 * finrank ℂ E)`.

## Main results

* `Module.Basis.det_complexToReal`: the real determinant between the real bases underlying two
  complex bases is the squared modulus of their complex determinant.
* `Module.Basis.orientation_complexToReal_eq`: all complex bases give the same real orientation.
* `Module.Basis.complexOrientation_eq`: every complex basis computes the canonical orientation.
* `LinearEquiv.map_complexOrientation`: complex-linear equivalences transport canonical
  orientations.
* `LinearEquiv.map_restrictScalarsₛₗ_complexOrientation`: conjugate-linear equivalences multiply
  canonical orientations by `(-1) ^ n`, `n` the complex dimension.
* `LinearEquiv.neg_one_pow_mul_det_restrictScalarsₛₗ_pos`: the real determinant of a
  conjugate-linear automorphism has the sign of `(-1) ^ n`.
* `TauCeti.reindex_complexOrientation_complex`: on `ℂ`, the canonical orientation is
  `Complex.orientation`.
* `Complex.map_equivRealProdLm_orientation`: the real coordinates `z ↦ (Re z, Im z)` carry
  `Complex.orientation` to the standard orientation of `ℝ × ℝ`.
* `TauCeti.prod_complexOrientation`: the product of the canonical orientations of `E` and `F` is
  the canonical orientation of `E × F`.
* `TauCeti.map_prodComm_prod_complexOrientation`: exchanging the factors carries the product of
  canonical orientations of `E` and `F` to that of `F` and `E`, with sign `1`.
* `LinearEquiv.map_prod_complexOrientation`, `LinearEquiv.map_prod_prod_complexOrientation`:
  complex-linear equivalences of products carry products of canonical orientations to products of
  canonical orientations.
* `LinearEquiv.map_complexOrientation_eq_prod_prod`: a complex-linear equivalence onto a triple
  product carries the canonical orientation to the product of the canonical orientations.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, §1.
* D. Huybrechts, *Complex Geometry: An Introduction*, §1.2.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996) (charge conjugation).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (charge conjugation).
-/

public section

open Module

namespace Module.Basis

variable {ι ι' E F : Type*}
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- The real basis underlying a complex basis `b`: its vectors are `b i` at index `(i, 0)` and
`I • b i` at index `(i, 1)`. -/
noncomputable def complexToReal (b : Basis ι ℂ E) : Basis (ι × Fin 2) ℝ E :=
  Complex.basisOneI.smulTower' b

/-- The vectors of the real basis `b.complexToReal` are `Complex.basisOneI k • b i`, that is,
`b i` and `I • b i`. -/
@[simp]
theorem complexToReal_apply (b : Basis ι ℂ E) (i : ι) (k : Fin 2) :
    b.complexToReal (i, k) = Complex.basisOneI k • b i :=
  smulTower'_apply _ _ _

/-- The real basis underlying a complex basis is natural in complex-linear equivalences. -/
theorem complexToReal_map (b : Basis ι ℂ E) (f : E ≃ₗ[ℂ] F) :
    (b.map f).complexToReal = b.complexToReal.map (f.restrictScalars ℝ) :=
  eq_of_apply_eq fun ⟨i, k⟩ ↦ by simp

/-- Reindexing a complex basis reindexes its underlying real basis. -/
theorem complexToReal_reindex (b : Basis ι ℂ E) (e : ι ≃ ι') :
    (b.reindex e).complexToReal = b.complexToReal.reindex (e.prodCongr (Equiv.refl _)) :=
  eq_of_apply_eq fun ⟨i, k⟩ ↦ by simp

variable [Fintype ι] [DecidableEq ι]

/-- The real determinant between the real bases underlying two complex bases is the squared
modulus of their complex determinant. -/
theorem det_complexToReal (b c : Basis ι ℂ E) :
    b.complexToReal.det c.complexToReal = Complex.normSq (b.det c) := by
  -- `c` is the image of `b` under the complex-linear automorphism `f` with `f (b i) = c i`.
  set f : E ≃ₗ[ℂ] E := b.equiv c (Equiv.refl ι)
  have hc : c = b.map f := by simp [f, map_equiv]
  have hcR : ⇑c.complexToReal = (f.restrictScalars ℝ : E →ₗ[ℝ] E) ∘ b.complexToReal := by
    rw [hc, complexToReal_map, coe_map, LinearEquiv.coe_toLinearMap]
  have hcC : ⇑c = (f : E →ₗ[ℂ] E) ∘ b := by
    rw [hc, coe_map, LinearEquiv.coe_toLinearMap]
  rw [hcR, hcC]
  simp only [det_comp, det_self, mul_one]
  exact LinearMap.det_restrictScalars_eq_normSq _

/-- Any two complex bases induce the same real orientation. -/
theorem orientation_complexToReal_eq (b c : Basis ι ℂ E) :
    b.complexToReal.orientation = c.complexToReal.orientation := by
  rw [orientation_eq_iff_det_pos, det_complexToReal]
  exact Complex.normSq_pos.mpr (b.isUnit_det c).ne_zero

end Module.Basis

namespace TauCeti

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- The canonical real orientation of a finite-dimensional complex vector space `E`: the
orientation of the real basis `(b₀, I • b₀, b₁, I • b₁, …)` for any complex basis `b` of `E`
(`Module.Basis.complexOrientation_eq`). -/
noncomputable def complexOrientation : Orientation ℝ E (Fin (2 * finrank ℂ E)) :=
  Orientation.reindex ℝ E (complexRealIndexEquiv _) (finBasis ℂ E).complexToReal.orientation

end TauCeti

namespace Module.Basis

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- The canonical real orientation is the orientation of the real basis
`(b₀, I • b₀, b₁, I • b₁, …)` underlying any complex basis `b`. -/
theorem complexOrientation_eq (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    TauCeti.complexOrientation E =
      Orientation.reindex ℝ E (TauCeti.complexRealIndexEquiv _) b.complexToReal.orientation := by
  rw [TauCeti.complexOrientation, orientation_complexToReal_eq (finBasis ℂ E) b]

/-- A complex basis indexed by `Fin m`, where `m` is the complex dimension, computes the canonical
real orientation after identifying the index types `Fin (2 * m)` and
`Fin (2 * finrank ℂ E)`. -/
theorem complexOrientation_eq_reindex {m : ℕ} (c : Basis (Fin m) ℂ E) (h : m = finrank ℂ E) :
    Orientation.reindex ℝ E (TauCeti.complexRealIndexEquiv m) c.complexToReal.orientation =
      Orientation.reindex ℝ E (finCongr (by rw [h])) (TauCeti.complexOrientation E) := by
  rw [(c.reindex (finCongr h)).complexOrientation_eq]
  simp only [← orientation_reindex, complexToReal_reindex]
  congr 1
  refine eq_of_apply_eq fun j ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (TauCeti.complexRealIndexEquiv _).surjective j
  simp

end Module.Basis

namespace LinearEquiv

open TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]

/-- A complex-linear equivalence transports the canonical real orientation of its source to that
of its target, after identifying the index types through the equality of complex dimensions. -/
theorem map_complexOrientation (f : E ≃ₗ[ℂ] F) :
    Orientation.map _ (f.restrictScalars ℝ) (complexOrientation E) =
      Orientation.reindex ℝ F (finCongr (by rw [f.finrank_eq])) (complexOrientation F) := by
  set b := finBasis ℂ E
  rw [b.complexOrientation_eq, Orientation.map_reindex, ← Basis.orientation_map,
    ← Basis.complexToReal_map, (b.map f).complexOrientation_eq_reindex f.finrank_eq]

/-- Complex-linear automorphisms preserve the canonical real orientation. -/
@[simp]
theorem map_complexOrientation_self (f : E ≃ₗ[ℂ] E) :
    Orientation.map _ (f.restrictScalars ℝ) (complexOrientation E) = complexOrientation E := by
  simpa using f.map_complexOrientation

end LinearEquiv

/-! ### Conjugate-linear equivalences -/


