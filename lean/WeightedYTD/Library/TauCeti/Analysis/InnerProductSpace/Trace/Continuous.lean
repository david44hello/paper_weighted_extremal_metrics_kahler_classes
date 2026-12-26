/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.Trace.Continuous of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Trace.Basic
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.LinearMap
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Bilinear
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The metric trace of continuous bilinear maps

On a finite-dimensional real inner product space `E`, the metric trace
`LinearMap.BilinMap.metricTrace` of a continuous bilinear map `H : E →L E →L F` is bounded by
`dim E * ‖H‖`, so it is a continuous linear map `TauCeti.traceL` on the space of continuous
bilinear maps. In an orthonormal basis `eᵢ` it is `H ↦ ∑ᵢ H eᵢ eᵢ`. The Laplacian is the trace of
the second Fréchet derivative (`TauCeti.laplacian_eq_traceL`).

## Main declarations

* `TauCeti.traceL`: the trace `H ↦ ∑ᵢ H eᵢ eᵢ` of a continuous bilinear map, as a continuous
  linear map.
* `ContinuousLinearMap.traceL_apply_eq_metricTrace`: it is the metric trace
  `LinearMap.BilinMap.metricTrace` of the underlying bilinear map.
* `ContinuousLinearMap.traceL_apply`, `ContinuousLinearMap.traceL_apply_eq_sum`: in the standard
  orthonormal basis, or in any orthonormal basis, it is the sum of the diagonal values.
* `ContinuousLinearMap.norm_traceL_apply_le`: `‖traceL H‖ ≤ dim E * ‖H‖`.
* `ContinuousLinearMap.traceL_flip`, `ContinuousLinearMap.traceL_bilinearComp_linearIsometryEquiv`,
  `TauCeti.traceL_innerSL`: the trace is invariant under transposition and pullback along a linear
  isometric equivalence, and the trace of the inner product is the dimension.
* `ContinuousLinearMap.traceL_smulRight`: the trace of the rank-one map `f.smulRight A` is `A`
  evaluated at the Riesz representative of `f`.
-/

public section

