/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import Mathlib.Geometry.Manifold.Notation
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Module
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Trivialization
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LocalRing.Module
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.ComplexSmulI
public import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Trivialization

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Real Cauchy–Riemann operators

Let `M` be a real manifold with an almost complex structure `j`, and let `V` be a complex vector
bundle over `M`, smooth as a real vector bundle. A `(0,1)`-form with values in `V` at `x` is a real
linear map `η : T_x M → V x` which is complex antilinear for `j`: `η (j v) = -(i • η v)`, that is
`TauCeti.IsComplexAntilinear` for `j` and multiplication by `i`.

A *real Cauchy–Riemann operator* on `V` (McDuff–Salamon, Definition C.1.5) is an operator `D`
from sections of `V` to `V`-valued `(0,1)`-forms which is additive and satisfies the Leibniz rule
`D (g • ξ) = g • D ξ + (∂bar g) ⊗ ξ` for real valued functions `g`, where
`((∂bar g) ⊗ ξ) v = ½ (dg v • ξ + dg (j v) • i • ξ)`.
As for Mathlib's `IsCovariantDerivativeOn`, the operator is a map on all sections, and its
additivity and Leibniz laws are imposed at points where the sections and functions involved are
differentiable.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.zeroOnePart`: the `(0,1)`-part of a `V`-valued one-form,
  its complex antilinear part (`TauCeti.SmoothAlmostComplexStructure.toLinearMap_zeroOnePart`), a
  projection onto the `(0,1)`-forms
  (`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_eq_self_iff`).
* `TauCeti.SmoothAlmostComplexStructure.inCoordinates_zeroOnePart`,
  `TauCeti.SmoothAlmostComplexStructure.isZeroOneForm_iff_inCoordinates`: where `j` reads as
  multiplication by `i` in tangent coordinates, the `(0,1)`-part of a one-form is read as the
  complex antilinear part `ContinuousLinearMap.complexAntilinearPartL` of its reading, and a
  `(0,1)`-form is a one-form whose reading is complex antilinear.
* `TauCeti.SmoothAlmostComplexStructure.zeroOnePart_smulRight_eq_zero_iff`: for `w ≠ 0`, the
  `(0,1)`-part of `η ⊗ w` vanishes exactly when the complex valued one-form `η` is complex linear.
* `TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_mul`: on a complex curve, a
  `(0,1)`-form on a tangent plane `ℂ` is conjugate linear, so it is `w ↦ conj w • η 1`
  (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_eq_conj_smul`) and a nonzero one
  vanishes only at `0` (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_ne_zero`).
  Read in a chart it is `w ↦ conj w • η (∂/∂x)`
  (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_mfderivWithin_extChartAt_symm`).
* `TauCeti.IsRealCauchyRiemannOperator.apply_eq_of_eventuallyEq`: locality, a real Cauchy–Riemann
  operator at `x` only sees the germ at `x` of a section differentiable at `x`, and
  `TauCeti.IsRealCauchyRiemannOperator.apply_eq_zero_of_notMem_closure`: it vanishes off the
  closure of the nonzero locus of the section.
* `TauCeti.IsRealCauchyRiemannOperator.leibniz_complex`: the Leibniz rule
  `D (f • ξ) = f • D ξ + (∂bar f) ⊗ ξ` of a complex linear real Cauchy–Riemann operator for
  complex valued `f`.
* `TauCeti.IsRealCauchyRiemannOperator.difference`: two real Cauchy–Riemann operators differ by a
  zeroth-order term, a `(0,1)`-form with values in the real endomorphisms of `V`
  (`TauCeti.IsRealCauchyRiemannOperator.isZeroOneForm_difference`).
* `TauCeti.IsRealCauchyRiemannOperator.add_zeroOrder`: conversely, adding such a term to a real
  Cauchy–Riemann operator gives a real Cauchy–Riemann operator.
* `TauCeti.IsRealCauchyRiemannOperator.isRealCauchyRiemannOperator_sectionComplexLinearPart` and
  `TauCeti.IsRealCauchyRiemannOperator.isComplexLinearOperator_sectionComplexLinearPart`: the
  complex linear part `D^ℂ ξ = ½ (D ξ - i • D (i • ξ))` of a real Cauchy–Riemann operator is a
  complex linear real Cauchy–Riemann operator.
* `TauCeti.IsRealCauchyRiemannOperator.antilinearPart`: the remainder `D - D^ℂ` is a zeroth-order
  term, complex antilinear on `V`, with `D ξ = D^ℂ ξ + A (ξ x)`
  (`TauCeti.IsRealCauchyRiemannOperator.sectionComplexLinearPart_add_antilinearPart`).
* `TauCeti.sectionComplexLinearPart_eq_of_eq_add` and
  `TauCeti.IsRealCauchyRiemannOperator.antilinearPart_eq_of_eq_add`: the decomposition into a
  complex linear real Cauchy–Riemann operator and a complex antilinear zeroth-order term is unique
  (McDuff–Salamon, Exercise C.1.7).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, Definition C.1.5 and Exercise C.1.7.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)]

/-! ### Complex linear operators and the complex linear part of an operator -/

namespace SmoothAlmostComplexStructure

section OneForms

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}

/-! ### The antilinearity condition -/

/-! ### The `(0,1)`-part of a one-form -/

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]

variable (j) in
/-- The `(0,1)`-part `η^{0,1} v = ½ (η v + i • η (j v))` of a `V`-valued one-form `η`. -/
def zeroOnePart {x : M} (η : TangentSpace I x →L[ℝ] V x) : TangentSpace I x →L[ℝ] V x :=
  (2⁻¹ : ℝ) • (η + Complex.I • η.comp (j.toEndomorphism x))

theorem zeroOnePart_apply {x : M} (η : TangentSpace I x →L[ℝ] V x) (v : TangentSpace I x) :
    j.zeroOnePart η v = (2⁻¹ : ℝ) • (η v + Complex.I • η (j x v)) :=
  (rfl)

/-! ### `(0,1)`-forms in coordinates -/

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F V] [VectorBundle ℂ F V]


end OneForms

end SmoothAlmostComplexStructure

variable [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] (j : SmoothAlmostComplexStructure I M)

/-! ### The term `(∂bar g) ⊗ ξ` in the Leibniz rule -/

open SmoothAlmostComplexStructure

/-! ### Real Cauchy–Riemann operators -/

end Manifold

/-! ### `(0,1)`-forms on complex curves -/

end TauCeti
