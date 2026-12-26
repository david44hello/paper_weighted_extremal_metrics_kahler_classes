/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.Gram.VolumeDensity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Sym.Card
import Mathlib.Order.Sym2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Volume density of a bilinear form in a basis

For a basis `b` of a real normed space `F` and a continuous bilinear form `g` on `F`, the volume
density of `g` in the basis `b` is the square root of the Gram determinant `det (g (b i) (b j))`.
For a metric written in coordinates it is the coefficient of the Riemannian volume with respect to
the Haar measure of `F` normalized by `b`, as for `TauCeti.chartVolumeDensity` in a chart.

The density depends smoothly on `g` wherever the Gram determinant does not vanish, in particular
near every positive definite form, and the density of the inner product in an orthonormal basis is
one.

## Main results

* `Module.Basis.metricVolumeDensity`: the square root of the Gram determinant of `g` in the
  basis `b`.
* `Module.Basis.metricVolumeDensity_innerSL_eq_sqrt_det_gram`: the volume density of the inner
  product in a basis is the square root of its Gram determinant.
* `OrthonormalBasis.metricVolumeDensity_innerSL`: the density of the inner product in an
  orthonormal basis is one.
* `Module.Basis.metricVolumeDensity_change_basis`: the density scales by the absolute
  determinant of the change-of-basis matrix.
* `Module.Basis.contDiffAt_metricVolumeDensity`: the density is smooth in the form wherever the
  Gram determinant is nonzero.
* `Module.Basis.contDiffAt_metricVolumeDensity_innerSL`: smoothness at the inner product in
  any basis.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Proposition 2.41.
-/

public section

open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Module.Basis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The volume density `√ det (g (b i) (b j))` of a bilinear form `g` in the basis `b`. -/
def metricVolumeDensity (b : Module.Basis ι ℝ F) (g : F →L[ℝ] F →L[ℝ] ℝ) : ℝ :=
  √(Matrix.det fun i j ↦ g (b i) (b j))

/-- The defining formula of the volume density. -/
theorem metricVolumeDensity_def (b : Module.Basis ι ℝ F) (g : F →L[ℝ] F →L[ℝ] ℝ) :
    metricVolumeDensity b g = √(Matrix.det fun i j ↦ g (b i) (b j)) :=
  (rfl)

/-- Under a change of basis, the volume density scales by the absolute determinant. -/
theorem metricVolumeDensity_change_basis (b c : Module.Basis ι ℝ F)
    (g : F →L[ℝ] F →L[ℝ] ℝ) :
    c.metricVolumeDensity g = |(b.toMatrix c).det| * b.metricVolumeDensity g := by
  have hmatrix (d : Module.Basis ι ℝ F) : g.toBilinForm.toMatrix d =
      (fun i j ↦ g (d i) (d j) : Matrix ι ι ℝ) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  have h := congrArg Matrix.det (g.toBilinForm.toMatrix_mul_basis_toMatrix b c)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmatrix b, hmatrix c] at h
  have hdet : Matrix.det (fun i j ↦ g (c i) (c j)) =
      (b.toMatrix c).det ^ 2 * Matrix.det (fun i j ↦ g (b i) (b j)) := by
    rw [← h]
    ring
  rw [metricVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    metricVolumeDensity_def]

/-- The volume density of the inner product in a basis `b` is the square root of the Gram
determinant of `b`. -/
theorem metricVolumeDensity_innerSL_eq_sqrt_det_gram {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : Module.Basis ι ℝ F) :
    b.metricVolumeDensity (innerSL ℝ) = √(Matrix.gram ℝ b).det := by
  have h : (fun i j ↦ innerSL ℝ (b i) (b j) : Matrix ι ι ℝ) = Matrix.gram ℝ b := by
    ext i j
    simp [Matrix.gram_apply, innerSL_apply_apply]
  rw [metricVolumeDensity_def, h]

end Module.Basis

