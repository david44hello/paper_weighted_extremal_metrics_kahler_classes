/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import Mathlib.Analysis.Normed.Module.HahnBanach
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti.ComplexManifold
end TauCeti.ComplexManifold

/-!
# The operators `∂bar` and `∂` on functions over an almost complex manifold

Let `j` be a smooth almost complex structure on a manifold `M` and `F` a complex normed space.
Functions `M → F` are the sections of the trivial bundle `M × F`, and their `∂bar`,
`∂bar σ = (dσ)^{0,1}`, is the `(0,1)`-part of the canonical connection of the trivial bundle. So
it is a complex linear real Cauchy–Riemann operator: `∂bar (g σ) = g ∂bar σ + (∂bar g) ⊗ σ` for
real valued `g`. The complementary operator `∂ σ = dσ - ∂bar σ = (dσ)^{1,0}` is also defined here;
its values are `(1,0)`-forms. On a nonempty base with nontrivial tangent model and target,
it is not a real Cauchy–Riemann operator. On a complex normed space with multiplication by `i`
as its almost complex structure, `∂bar` and `∂` are the conjugate Wirtinger derivative and the
Wirtinger derivative.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction`: the operator `σ ↦ (dσ)^{0,1}` on
  `F`-valued functions.
* `TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_dbarFunction`,
  `TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_dbarFunction`: it is a complex
  linear real Cauchy–Riemann operator on the trivial bundle.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_const_smul`: it commutes with multiplication
  by a constant scalar, such as a real or complex number, with no differentiability hypothesis.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_smul`: the Leibniz rule
  `∂bar (f σ) = f ∂bar σ + (∂bar f) ⊗ σ` for a complex valued function `f`.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffCovariantDerivativeOn_dbarFunction`: it is
  smooth, sending `C^(n + 1)` functions to `C^n` one-forms.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_zero_iff`,
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_zero_iff_isPseudoholomorphicAt`,
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_eq_zero_iff`: its kernel
  at a point consists of the functions whose differential is complex linear there. Among the
  functions real differentiable at the point, these are the pseudoholomorphic functions, which on
  a complex manifold are the holomorphic ones; a function that is not differentiable there has
  zero differential and so also lies in the kernel.
* `TauCeti.SmoothAlmostComplexStructure.delFunction`: the operator `σ ↦ (dσ)^{1,0}` on
  `F`-valued functions.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_add_dbarFunction`,
  `TauCeti.SmoothAlmostComplexStructure.delFunction_apply_almostComplex`: `dσ = ∂ σ + ∂bar σ`, and
  `∂ σ` is a `(1,0)`-form.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_smul`: the Leibniz rule for `∂`.
* `TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_delFunction`,
  `TauCeti.SmoothAlmostComplexStructure.contMDiffCovariantDerivativeOn_delFunction`: `∂` is a
  complex linear operator, and it is smooth.
* `TauCeti.SmoothAlmostComplexStructure.not_isRealCauchyRiemannOperator_delFunction`: `∂` is not a
  real Cauchy–Riemann operator on a nonempty manifold of positive dimension with nonzero target.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_self_apply`,
  `TauCeti.SmoothAlmostComplexStructure.delFunction_ofComplexManifold_self_apply`: on a complex
  normed space with multiplication by `i`, `∂bar` and `∂` are the Wirtinger derivatives.

* `TauCeti.conjSMulForm`: the real-linear coefficient `ξ ↦ conj ξ • η` for a one-form `η`.
* `TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_dbarFunction_add_conjSMulForm`:
  `∂bar σ + conj σ • η` is a real Cauchy–Riemann operator for every `(0,1)`-form `η`.
* `TauCeti.SmoothAlmostComplexStructure.sectionComplexLinearPart_dbarFunction_add_conjSMulForm`,
  `TauCeti.SmoothAlmostComplexStructure.antilinearPart_dbarFunction_add_conjSMulForm`: its complex
  part is `∂bar` and its antilinear part is the conjugate coefficient.
* `TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_dbarFunction_add_conjSMulForm_iff`:
  this operator is complex linear exactly when `η` vanishes everywhere.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, Definition C.1.5 and Exercise C.1.7.
-/

public section

open Bundle
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (j : SmoothAlmostComplexStructure I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The operator `∂bar σ = (dσ)^{0,1}` on functions `σ : M → F` into a complex normed space, the
sections of the trivial bundle `M × F`:
`∂bar σ (v) = ½ (dσ (v) + i • dσ (j v))`
(`TauCeti.SmoothAlmostComplexStructure.dbarFunction_apply`). It is the `(0,1)`-part of the
canonical connection `CovariantDerivative.trivial` of the trivial bundle. -/
def dbarFunction (σ : M → F) (x : M) : TangentSpace I x →L[ℝ] F :=
  j.zeroOnePart (V := Bundle.Trivial M F) (mvfderiv I σ x)

theorem dbarFunction_apply (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.dbarFunction σ x v =
      (2⁻¹ : ℝ) • (mvfderiv I σ x v + Complex.I • mvfderiv I σ x (j x v)) :=
  j.zeroOnePart_apply (V := Bundle.Trivial M F) _ v

/-- The operator `∂ σ = (dσ)^{1,0} = dσ - ∂bar σ` on functions `σ : M → F` into a complex normed
space: `∂ σ (v) = ½ (dσ (v) - i • dσ (j v))`
(`TauCeti.SmoothAlmostComplexStructure.delFunction_apply`). -/
def delFunction (σ : M → F) (x : M) : TangentSpace I x →L[ℝ] F :=
  mvfderiv I σ x - j.dbarFunction σ x

theorem delFunction_apply (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.delFunction σ x v =
      (2⁻¹ : ℝ) • (mvfderiv I σ x v - Complex.I • mvfderiv I σ x (j x v)) :=
  ((sub_apply _ _ v).trans (congrArg (mvfderiv I σ x v - ·) (j.dbarFunction_apply σ x v))).trans
    (by module)

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

/-! ### Functions on a complex manifold -/

/-! ### Functions on a complex normed space -/

end TauCeti
