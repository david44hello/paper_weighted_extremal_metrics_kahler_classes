/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Manifold derivatives of continuous-linear-map applications

This file records local-calculus facts for continuous-linear-map-valued maps on manifolds.

At a zero of a vector-valued map `u`, the derivative of a varying continuous linear map `c`
applied to `u` has no contribution from the varying operator. Since that contribution is
multiplied by `u = 0`, the operator `c` need only be continuous, not differentiable. On a normed
space, the imported theorem `HasFDerivWithinAt.clm_apply_of_eq_zero` is a variant of
`HasFDerivWithinAt.clm_apply` needing only continuity of `c`. The manifold formula
`mvfderiv_eq_comp_of_eventuallyEq_clm_apply` is its counterpart in charts, specialized to
the case used when differentiating changes of fiber coordinates at the zero of a bundle section,
and `mdifferentiableAt_of_eventuallyEq_clm_apply` gives the differentiability. Both are stated
for any map agreeing with `y ↦ c y (u y)` near the point, which is how fiber coordinates in two
trivializations are related.

For differentiable maps `A : M → F →L[𝕜] F'` and `p : M → F`, `mvfderiv_clm_apply` gives
the product rule `d(A p) = (dA) p + A (dp)`, the manifold counterpart of Mathlib's
`fderiv_clm_apply`. Its constant-vector case is `mvfderiv_clm_apply_const`, and
`TauCeti.mvfderiv_clm_apply_const₂` evaluates a differentiable family of bilinear maps at two
fixed vectors. For a family `Γ` of bilinear maps on another manifold, composed with a map `f`,
`TauCeti.mvfderiv_comp_clm_apply_apply` differentiates `y ↦ Γ (f y) (w y) (ψ y)`.

For maps on a normed space, it also records how `mvfderiv` acts on vectors given in the
model space through `NormedSpace.fromTangentSpace`: there it is the Fréchet derivative.
The precomposing continuous linear map may have any module equipped with a topology as its source.
-/

public section

open Asymptotics Filter Set
open scoped Manifold Topology

variable {𝕜 E H M F F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {x : M}

namespace TauCeti

/-- Applying a differentiable family of continuous linear maps to a fixed vector commutes with the
vector-valued manifold derivative: `d (fun z ↦ c z w) x v = (d c x v) w`. -/
theorem mvfderiv_clm_apply_const {c : M → F →L[𝕜] F'}
    (hc : MDifferentiableAt I 𝓘(𝕜, F →L[𝕜] F') c x) (w : F) (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ c z w) x v = mvfderiv I c x v w := by
  exact (ContinuousLinearMap.apply 𝕜 F' w).mvfderiv_comp_apply hc v

/-- Applying a differentiable family of continuous bilinear maps to two fixed vectors commutes with
the vector-valued manifold derivative: `d (fun z ↦ c z v w) x u = (d c x u) v w`. -/
theorem mvfderiv_clm_apply_const₂ {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
    {c : M → F →L[𝕜] F' →L[𝕜] F''}
    (hc : MDifferentiableAt I 𝓘(𝕜, F →L[𝕜] F' →L[𝕜] F'') c x)
    (v : F) (w : F') (u : TangentSpace I x) :
    mvfderiv I (fun z ↦ c z v w) x u = mvfderiv I c x u v w := by
  rw [mvfderiv_clm_apply_const (hc.clm_apply mdifferentiableAt_const),
    mvfderiv_clm_apply_const hc]

end TauCeti

end
