/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Density.Orientation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.LinearAlgebra.Density.Basic
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Orientation.Basis

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# The density of an oriented top form

On an `m`-dimensional real vector space with an orientation `o`, a top-degree alternating
form `φ` determines the density `φ.toDensity o`. It agrees with `φ` on positively oriented
bases and with `-φ` on negatively oriented ones. On an arbitrary tuple `v` it is
`|b.det v| * φ b` for any positively oriented basis `b`, and when it is nonnegative it is the
absolute value `|φ|` (`AlternatingMap.toDensity_apply_eq_abs`). Reversing the orientation negates
the density, and for a fixed orientation `φ ↦ φ.toDensity o` is a linear equivalence between top
forms and densities (`Orientation.densityEquiv`).

This is the pointwise half of the passage from oriented integration of top forms to the
orientation-free integration of densities.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16,
  Densities.
-/

public section

open TauCeti Module

namespace AlternatingMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

variable [FiniteDimensional ℝ V] [Fact (finrank ℝ V = m)]

variable (V m) in
/-- The reference basis used to define densities of top forms. -/
private noncomputable def refBasis : Basis (Fin m) ℝ V :=
  finBasisOfFinrankEq ℝ V Fact.out

/-- The density of a top form `φ` with respect to an orientation `o`: on a positively oriented
basis it takes the value of `φ`, and on a negatively oriented basis the value of `-φ`. -/
noncomputable def toDensity (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ) (o : Orientation ℝ V (Fin m)) :
    Density V m :=
  (refBasis V m).density ((o.signBasis (refBasis V m) : ℝ) * φ (refBasis V m))

/-- The density of a top form on a basis is the value of the form on that basis, weighted by the
sign of the basis relative to the orientation. -/
theorem toDensity_apply_basis (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ) (o : Orientation ℝ V (Fin m))
    (b : Basis (Fin m) ℝ V) : φ.toDensity o b = (o.signBasis b : ℝ) * φ b := by
  rw [toDensity, Basis.density_apply]
  rcases (refBasis V m).orientation_eq_or_eq_neg o with rfl | rfl
  · rw [Orientation.signBasis_orientation, Units.val_one, Int.cast_one, one_mul,
      φ.signBasis_mul_apply_eq_abs_det_mul]
  · simp only [Orientation.signBasis_neg, Orientation.signBasis_orientation, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul, mul_neg,
      φ.signBasis_mul_apply_eq_abs_det_mul]

/-- On a positively oriented basis, the density of a top form is the form itself. -/
@[simp]
theorem toDensity_apply_of_orientation_eq (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ)
    {o : Orientation ℝ V (Fin m)} {b : Basis (Fin m) ℝ V} (hb : b.orientation = o) :
    φ.toDensity o b = φ b := by
  rw [toDensity_apply_basis, ← hb, Orientation.signBasis_orientation, Units.val_one, Int.cast_one,
    one_mul]

/-- On a negatively oriented basis, the density of a top form is the negated form. -/
@[simp]
theorem toDensity_apply_of_orientation_eq_neg (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ)
    {o : Orientation ℝ V (Fin m)} {b : Basis (Fin m) ℝ V} (hb : b.orientation = -o) :
    φ.toDensity o b = -φ b := by
  rw [toDensity_apply_basis, ← neg_neg o, ← hb, Orientation.signBasis_neg,
    Orientation.signBasis_orientation, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul]

/-- The density of a top form on a basis: the value of the form, negated when the basis is
negatively oriented. -/
theorem toDensity_apply (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ) (o : Orientation ℝ V (Fin m))
    (b : Basis (Fin m) ℝ V) [Decidable (b.orientation = o)] :
    φ.toDensity o b = if b.orientation = o then φ b else -φ b := by
  split_ifs with hb
  · exact toDensity_apply_of_orientation_eq φ hb
  · exact toDensity_apply_of_orientation_eq_neg φ
      (neg_eq_iff_eq_neg (a := o) (b := b.orientation) |>.2
        ((b.orientation_ne_iff_eq_neg o).1 (Ne.symm hb))).symm

/-- The density of a scalar multiple of a top form is the scalar multiple of its density. -/
@[simp]
theorem toDensity_smul (c : ℝ) (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ) (o : Orientation ℝ V (Fin m)) :
    (c • φ).toDensity o = c • φ.toDensity o := by
  apply (refBasis V m).density_ext
  rw [Density.smul_apply, toDensity_apply_basis, toDensity_apply_basis, smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

end AlternatingMap

