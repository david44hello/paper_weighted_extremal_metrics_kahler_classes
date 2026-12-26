/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.TwoDim of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Topology.Algebra.Module.Determinant
public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Oriented Euclidean planes

The quarter turn `J = o.rightAngleRotation` of an oriented Euclidean plane carries the first vector
of every positively oriented orthonormal basis `(e₀, e₁)` to the second, `J e₀ = e₁`, and hence
`J e₁ = -e₀`. So in any such basis `J` is the standard quarter turn,
`J z = ⟪z, e₀⟫ e₁ - ⟪z, e₁⟫ e₀` (`Orientation.rightAngleRotation_eq_inner_smul_sub_inner_smul`).
The area form `ω(x, y)` is nonzero exactly when `x` is nonzero and `y` is not a multiple of `x`
(`Orientation.areaForm_ne_zero_iff`).

For unit vectors `a`, `b` the inner product and the area form `ω` are the cosine and the sine of
the angle from `a` to `b`: `√(1 - ⟪a, b⟫²) = |ω(a, b)|`, so `⟪a, b⟫ ∈ (-1, 1)` whenever
`ω(a, b) ≠ 0`.

For a unit vector `e`, the pair `(e, J e)` is a positively oriented orthonormal frame. Every vector
expands in it (`Orientation.eq_inner_smul_add_inner_smul`, the quarter-turn case of the expansion
in any orthonormal pair of a plane, `Orthonormal.eq_inner_smul_add_inner_smul`, whose coordinates
satisfy Parseval's identity `Orthonormal.inner_sq_add_inner_sq_eq_norm_sq`), an operator is
determined by its matrix entries in it (`Orientation.ext_inner_frame`), and the trace is the sum
of its diagonal entries (`Orientation.trace_eq_inner_add_inner`, the quarter-turn case of the
same formula in any orthonormal pair of a plane, `Orthonormal.trace_eq_inner_add_inner`).
Products of two values of the area form satisfy the Binet–Cauchy identity
`ω(a, b) ω(u, v) = ⟪a, u⟫ ⟪b, v⟫ - ⟪a, v⟫ ⟪b, u⟫` (`Orientation.areaForm_mul_areaForm`). The
quarter turn is trace-free (`Orientation.trace_rightAngleRotation`), and every operator `A`
satisfies `J A + A† J = (trace A) J`
(`Orientation.rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation`). The
skew-adjoint part of `A` is a multiple of `J`: `A - A† = -(trace (J A)) J`
(`Orientation.sub_adjoint_eq_neg_trace_smul_rightAngleRotation`).

On the complex plane, the continuous oriented volume form is normalized on the standard complex
basis `(1, I)`. On a pair of vectors it is the area form `dx ∧ dy`, `(v, w) ↦ Im (conj v * w)`, and
every real two-form on `ℂ` is a multiple of it
(`ContinuousAlternatingMap.apply_eq_apply_one_I_mul_im`). So multiplying both vectors by `c`
scales it by `|c|²` (`ContinuousAlternatingMap.apply_mul_mul`); in particular it is invariant under
multiplication by `I` (`ContinuousAlternatingMap.apply_I_mul_I_mul`). Contracting `(dx ∧ dy) c`
with a vector `w` gives the one-form `(w.re dy - w.im dx) c`
(`Complex.orientation_volumeFormL_smulRight_curryLeft`).

An orthonormal basis `b` of a Euclidean plane identifies the plane with `ℂ` by
`Complex.isometryOfOrthonormal b`, whose inverse sends `x` to `⟪x, b₀⟫ + i ⟪x, b₁⟫`
(`Complex.isometryOfOrthonormal_symm_apply_eq_mk`), and the complex coordinate so defined carries
the orientation of `b` to the standard orientation of `ℂ`
(`Complex.map_isometryOfOrthonormal_symm_orientation`). This
is the hypothesis under which Mathlib computes the area form, the quarter turn, the Kähler form,
the oriented angle and the rotations of an oriented plane in a complex coordinate
(`Orientation.areaForm_map_complex`, `Orientation.rightAngleRotation_map_complex`,
`Orientation.kahler_map_complex`, `Orientation.oangle_map_complex`,
`Orientation.rotation_map_complex`).

Congruence by an operator `T` multiplies a skew-adjoint operator `A` of a Euclidean plane by the
determinant, `T A T⋆ = det T • A` (`ContinuousLinearMap.mul_mul_star_eq_det_smul`). In an
orthonormal basis this is the identity `M S Mᵀ = det M • S` for `2 × 2` skew-symmetric matrices
(`Matrix.mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero`). So an orthogonal
transformation commutes with every skew-adjoint operator when it preserves the orientation and
anticommutes with it when it reverses the orientation. A trace-free operator `A` of a Euclidean
plane satisfies `trace (A⋆ A A) = 0` (`ContinuousLinearMap.trace_star_mul_mul_eq_zero`), since
`A² = -(det A) • 1` by the Cayley–Hamilton theorem; in an orthonormal basis `(eᵢ)` this reads
`∑ᵢ ⟪A (A eᵢ), A eᵢ⟫ = 0` (`ContinuousLinearMap.sum_inner_apply_apply_eq_zero_of_trace_eq_zero`).
-/

public section

open ComplexConjugate

noncomputable section

namespace Complex

attribute [local instance] Complex.finrank_real_complex_fact

/-- The continuous volume form of `ℂ` is the area form `dx ∧ dy`: on a pair of vectors `(v, w)` it
is `Im (conj v * w)`. -/
theorem orientation_volumeFormL_apply (v : Fin 2 → ℂ) :
    Complex.orientation.volumeFormL v = (conj (v 0) * v 1).im := by
  rw [Orientation.volumeFormL_apply, ← Complex.areaForm, Orientation.areaForm_to_volumeForm]
  congr 1
  ext i
  fin_cases i <;> rfl

end Complex


