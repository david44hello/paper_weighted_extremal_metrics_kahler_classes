/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.FDeriv.RestrictScalars of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The derivative under restriction of scalars

For a map differentiable over a larger field `𝕜'`, the derivative over `𝕜` is the restriction of
scalars of the derivative over `𝕜'`, so it is `𝕜'`-linear, the two derivatives have the same
range, and one is injective exactly when the other is. For a holomorphic map, the real derivative
commutes with multiplication by `I`, the real tangent space is the complex tangent space, and the
map is a real immersion at a point exactly when it is a complex one. For a holomorphic function
of one variable, the real derivative is multiplication by the complex derivative, so the two have
the same norm. An affine automorphism of a finite-dimensional space over `𝕜'` has, over `𝕜`, the
invertible derivative given by its linear part; for instance, the automorphism `z ↦ a z + b` of
`ℂ` with `a ≠ 0` has an invertible real derivative. Conversely, a continuous `𝕜`-linear map that
commutes with `𝕜'`-scalars preserves differentiability over `𝕜'`.

## Main results

* `DifferentiableAt.fderiv_restrictScalars_smul`: the derivative over `𝕜` is `𝕜'`-linear.
* `DifferentiableAt.fderiv_restrictScalars_eq_smul_deriv`: on the line `𝕜'`, it is
  multiplication by the derivative.
* `TauCeti.deriv_slice_right_eq_fderiv_apply_zero_one`: the derivative over `𝕜'` of a
  second-variable slice is the derivative over `𝕜` applied to `(0, 1)`.
* `DifferentiableAt.norm_fderiv_restrictScalars_eq_norm_deriv`: on the line `𝕜'`, its norm is
  the norm of the derivative.
* `DifferentiableAt.range_fderiv_restrictScalars`: the range of the derivative does not depend
  on the field of scalars.
* `DifferentiableAt.injective_fderiv_restrictScalars_iff`: neither does its injectivity.
* `TauCeti.hasFDerivAtFilter_restrictScalars_iff`: a `𝕜'`-linear map is a derivative exactly when
  its scalar restriction to `𝕜` is, assuming only `LinearMap.CompatibleSMul`.
* `AffineEquiv.hasFDerivAt_restrictScalars`: the derivative over `𝕜` of an affine automorphism over
  `𝕜'` is its linear part.
* `ContinuousLinearMap.comp_differentiableOn_of_map_smul`: a continuous `𝕜`-linear map that
  commutes with `𝕜'`-scalars sends maps differentiable over `𝕜'` to maps differentiable over `𝕜'`.
* `ContinuousLinearMap.differentiableAt_comp_of_map_smul`: composing with a `𝕜`-linear map that
  commutes with the scalars of `𝕜'` preserves differentiability over `𝕜'`.
* `ContinuousLinearMap.deriv_comp_of_map_smul`: such a map commutes with derivatives over `𝕜'`.
-/

public section

namespace TauCeti

variable (𝕜 : Type*) {𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [LinearMap.CompatibleSMul E F 𝕜 𝕜']

/-- A `𝕜'`-linear map is a derivative of `f` along a filter exactly when its scalar restriction to
`𝕜` is: both are the same `o`-condition. Unlike `HasFDerivAtFilter.restrictScalars`, this needs
only the scalar compatibility `LinearMap.CompatibleSMul` that `ContinuousLinearMap.restrictScalars`
assumes, rather than a normed algebra with scalar towers, and the spaces need only be seminormed. -/
theorem hasFDerivAtFilter_restrictScalars_iff {f : E → F} {f' : E →L[𝕜'] F}
    {L : Filter (E × E)} :
    HasFDerivAtFilter f (f'.restrictScalars 𝕜) L ↔ HasFDerivAtFilter f f' L := by
  simp only [hasFDerivAtFilter_iff_isLittleO, ContinuousLinearMap.coe_restrictScalars']

end TauCeti

