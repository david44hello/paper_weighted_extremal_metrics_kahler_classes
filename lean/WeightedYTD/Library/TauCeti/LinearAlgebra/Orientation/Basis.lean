/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Orientation.Basis of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.LinearAlgebra.Orientation.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The sign of a basis relative to an orientation

The relative sign takes values in the integer units and compensates the sign of a change of
basis. It is unchanged when the orientation and the basis are transported along the same linear
equivalence (`Orientation.signBasis_map`). Empty index types are included, so both
zero-dimensional orientations retain their sign. Two orientations are equal exactly when they
agree on whether they are the orientation of a fixed basis
(`Module.Basis.eq_iff_eq_orientation_iff`), and opposite when they disagree on it
(`Module.Basis.eq_neg_of_eq_orientation_iff`). In a line, the basis `(-v)` gives the orientation
opposite to that of `(v)` (`TauCeti.orientation_basisSingleton_neg`), so a nonzero vector or its
opposite is positive for any orientation (`TauCeti.exists_basis_orientation_eq_or_neg`), and two
one-vector bases define the same orientation exactly when their vectors lie on the same ray
(`Module.Basis.orientation_eq_iff_sameRay`). If a module has a basis indexed by a nonempty type,
every orientation is that of one of its bases (`Orientation.exists_basis_orientation_eq`). Over
`ℤ`, bases with the same orientation have the same determinant form
(`Module.Basis.det_eq_of_orientation_eq`), the change of basis being a positive unit. A basis
`(t)` of the line `R` itself gives `u` times the standard orientation exactly when `u t > 0`
(`Module.Basis.orientation_eq_units_smul_singleton_iff`). Moving the vector at position `i` of a
basis indexed by `Fin (n + 1)` to the front, or the first vector to position `i`, multiplies its
orientation by `(-1) ^ i` (`Module.Basis.orientation_reindex_cycleRange`,
`Module.Basis.orientation_reindex_cycleRange_symm`).
-/

public section
noncomputable section

namespace Module.Basis

variable {R E ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- Two bases have opposite orientations exactly when their change-of-basis determinant is
negative. -/
theorem orientation_eq_neg_iff_det_neg (b c : Basis ι R E) :
    b.orientation = -c.orientation ↔ b.det c < 0 := by
  rw [← c.orientation_ne_iff_eq_neg, ne_eq, b.orientation_eq_iff_det_pos,
    not_lt, le_iff_lt_or_eq]
  simp only [(b.isUnit_det c).ne_zero, or_false]

end Module.Basis

namespace Orientation

section CommRing

variable {R E ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- The sign of a basis relative to a model orientation, including empty index types. -/
def signBasis (o : Orientation R E ι) (b : Module.Basis ι R E) : ℤˣ := by
  classical
  exact if o = b.orientation then 1 else -1

/-- A basis giving the chosen orientation has positive relative sign. -/
@[simp]
theorem signBasis_orientation (b : Module.Basis ι R E) : signBasis b.orientation b = 1 := by
  simp [signBasis]

/-- Transporting both the orientation and the basis along a linear equivalence preserves their
relative sign. -/
@[simp]
theorem signBasis_map {F : Type*} [AddCommGroup F] [Module R F] (o : Orientation R E ι)
    (b : Module.Basis ι R E) (e : E ≃ₗ[R] F) :
    signBasis (Orientation.map ι e o) (b.map e) = signBasis o b := by
  unfold signBasis
  congr 1
  rw [eq_iff_iff, ← (Orientation.map ι e).injective.eq_iff]
  -- The two orientations of `b.map e` may carry different `DecidableEq` instances.
  convert Iff.rfl using 2
  simp [Module.Basis.orientation_map]

/-- Reversing the orientation reverses the relative basis sign. -/
@[simp]
theorem signBasis_neg (o : Orientation R E ι) (b : Module.Basis ι R E) :
    signBasis (-o) b = -signBasis o b := by
  rcases b.orientation_eq_or_eq_neg o with h | h
  · subst o
    simp [signBasis, (Module.Ray.ne_neg_self b.orientation).symm]
  · subst o
    rw [neg_neg b.orientation]
    simp [signBasis, (Module.Ray.ne_neg_self b.orientation).symm]

/-- The relative basis sign squares to one in the scalar ring. -/
theorem signBasis_cast_mul_self (o : Orientation R E ι) (b : Module.Basis ι R E) :
    (signBasis o b : R) * signBasis o b = 1 := by
  exact_mod_cast Int.isUnit_mul_self (signBasis o b).isUnit

/-- The relative sign depends on the basis only through its orientation. -/
theorem signBasis_eq_of_orientation_eq (o : Orientation R E ι) (b b' : Module.Basis ι R E)
    (h : b'.orientation = b.orientation) : signBasis o b' = signBasis o b := by
  simp only [signBasis]
  rw [h]

/-- Reversing the basis orientation reverses its relative sign. -/
theorem signBasis_eq_neg_of_orientation_eq_neg (o : Orientation R E ι)
    (b b' : Module.Basis ι R E) (h : b'.orientation = -b.orientation) :
    signBasis o b' = -signBasis o b := by
  rcases b.orientation_eq_or_eq_neg o with ho | ho <;>
    subst o <;> simp [signBasis, h, Module.Ray.ne_neg_self b.orientation,
      (Module.Ray.ne_neg_self b.orientation).symm]

/-- The basis signs compensate the change-of-basis determinant to give a positive product. -/
theorem signBasis_mul_det_mul_pos (o : Orientation R E ι)
    (b b' : Module.Basis ι R E) :
    0 < (signBasis o b : R) * b.det b' * (signBasis o b' : R) := by
  have hsign := signBasis_cast_mul_self o b
  rcases lt_or_gt_of_ne (b.isUnit_det b').ne_zero with hneg | hpos
  · have h := (b.orientation_ne_iff_eq_neg b'.orientation).mp fun h ↦
      (not_lt_of_gt hneg) ((b.orientation_eq_iff_det_pos b').mp h.symm)
    rw [signBasis_eq_neg_of_orientation_eq_neg o b b' h, Units.val_neg, Int.cast_neg,
      mul_neg, mul_right_comm (signBasis o b : R) (b.det b') _, hsign, one_mul]
    exact neg_pos.mpr hneg
  · have h : b.orientation = b'.orientation := (b.orientation_eq_iff_det_pos b').mpr hpos
    rw [signBasis_eq_of_orientation_eq o b b' h.symm,
      mul_right_comm (signBasis o b : R) (b.det b') _, hsign, one_mul]
    exact hpos

/-- A top-degree alternating form evaluated on a basis and weighted by that basis's sign relative
to the orientation of a reference basis is its value on the reference basis times the absolute
change-of-basis determinant. In particular, a form that is nonnegative (positive) on the bases of
one orientation has nonnegative (positive) signed value on every basis. -/
theorem _root_.AlternatingMap.signBasis_mul_apply_eq_abs_det_mul (f : E [⋀^ι]→ₗ[R] R)
    (b₀ b : Module.Basis ι R E) :
    (signBasis b₀.orientation b : R) * f b = |b₀.det b| * f b₀ := by
  have hpos := signBasis_mul_det_mul_pos b₀.orientation b₀ b
  rw [signBasis_orientation, Units.val_one, Int.cast_one, one_mul] at hpos
  have hf : f b = f b₀ * b₀.det b := by
    simpa only [_root_.smul_apply, smul_eq_mul] using
      congrArg (fun g : E [⋀^ι]→ₗ[R] R ↦ g b) (f.eq_smul_basis_det b₀)
  have habs : |b₀.det b| = b₀.det b * (signBasis b₀.orientation b : R) := by
    rw [← abs_of_pos hpos, abs_mul]
    rcases Int.units_eq_one_or (signBasis b₀.orientation b) with h | h <;> simp [h]
  rw [habs, hf]
  ring

end CommRing

section Field

variable {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- The relative basis sign compensates exactly for the signed determinant ratio. -/
theorem signBasis_mul_det_div_abs (o : Orientation R E ι) (b b' : Module.Basis ι R E) :
    (signBasis o b' : R) * (b.det b' / |b.det b'|) = (signBasis o b : R) := by
  have hp := signBasis_mul_det_mul_pos o b b'
  have hu (u : ℤˣ) : |(u : R)| = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have ha : |b.det b'| = (signBasis o b : R) * b.det b' * (signBasis o b' : R) := by
    rw [← abs_of_pos hp, abs_mul, abs_mul, hu, hu, one_mul, mul_one]
  have hs := signBasis_cast_mul_self o b
  rw [ha]
  field_simp [hp.ne']
  simpa only [pow_two, div_self (b.isUnit_det b').ne_zero] using hs.symm

end Field

end Orientation


