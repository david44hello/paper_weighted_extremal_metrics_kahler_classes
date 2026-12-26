/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.Density of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Orientation
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Density.Orientation

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The volume density of a real inner product space

A finite-dimensional real inner product space `V` of dimension `n` carries a canonical density of
degree `n`, with no choice of orientation: on an `n`-tuple `v` it is the square root of the Gram
determinant, `√(det ⟪vᵢ, vⱼ⟫)`. It is the absolute value of the volume form of either orientation
(`TauCeti.volumeDensity_apply_eq_abs_volumeForm`), it is the density of that volume form
(`TauCeti.toDensity_volumeForm`), and it takes the value `1` on every orthonormal basis
(`TauCeti.volumeDensity_apply_orthonormal`). Fibrewise on tangent spaces it gives the Riemannian
density of a Riemannian manifold.

## Main definitions

* `TauCeti.volumeDensity V n`: the density `v ↦ √(det ⟪vᵢ, vⱼ⟫)` of degree `n = dim V`.

## Main results

* `TauCeti.volumeDensity_apply_eq_abs_volumeForm`: `volumeDensity V n v = |o.volumeForm v|`.
* `TauCeti.toDensity_volumeForm`: the density of the volume form of any orientation is the volume
  density.
* `TauCeti.volumeDensity_apply_orthonormal`: the value on an orthonormal basis is `1`.
-/

public section

noncomputable section

open Module

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ)
  [Fact (finrank ℝ V = n)]

/-- The volume density of a real inner product space of dimension `n`: on an `n`-tuple `v` its
value is `√(det ⟪vᵢ, vⱼ⟫)`, the absolute value of the volume form of either orientation. -/
def volumeDensity : Density V n where
  toFun v := √(Matrix.gram ℝ v).det
  map_comp T v := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LinearMap.det_eq_one_of_finrank_eq_zero (Fact.out : finrank ℝ V = 0)]
    have : FiniteDimensional ℝ V :=
      Module.finite_of_finrank_pos ((Fact.out : finrank ℝ V = n) ▸ hn)
    let b : Basis (Fin n) ℝ V := finBasisOfFinrankEq ℝ V Fact.out
    simp only [← b.orientation.abs_volumeForm_apply_eq_sqrt_det_gram]
    rw [b.orientation.volumeForm.eq_smul_basis_det b]
    simp only [smul_apply, b.det_comp, smul_eq_mul, abs_mul]
    ring

variable {V n}

/-- The volume density of `v` is the square root of the Gram determinant of `v`. -/
theorem volumeDensity_apply (v : Fin n → V) : volumeDensity V n v = √(Matrix.gram ℝ v).det :=
  (rfl)

/-- The density of the volume form of any orientation is the volume density. -/
@[simp]
theorem toDensity_volumeForm [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin n)) :
    o.volumeForm.toDensity o = volumeDensity V n := by
  classical
  let b : Basis (Fin n) ℝ V := finBasisOfFinrankEq ℝ V Fact.out
  refine b.density_ext ?_
  rw [volumeDensity_apply, AlternatingMap.toDensity_apply]
  split_ifs with hb
  · exact o.volumeForm_apply_eq_sqrt_det_gram b hb
  · rw [o.volumeForm_apply_eq_neg_sqrt_det_gram b hb, neg_neg]

end TauCeti
