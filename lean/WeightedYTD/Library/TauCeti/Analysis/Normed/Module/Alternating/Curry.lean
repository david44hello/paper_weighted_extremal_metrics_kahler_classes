/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Normed.Module.Alternating.Curry of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Comparing normed and topological interior products

The normed `ContinuousAlternatingMap.curryLeft` agrees pointwise with the norm-free
`ContinuousAlternatingMap.curryLeftTopological`. This comparison lets normed applications use
the topological interior-product API without importing wedge constructions. Currying commutes
with subtraction (`ContinuousAlternatingMap.curryLeft_sub`), and the difference of two curried maps
`f(u, ·)` and `g(v, ·)` is bounded by `‖f - g‖ ‖u‖ + ‖g‖ ‖u - v‖`
(`ContinuousAlternatingMap.norm_curryLeft_sub_curryLeft_le`). Iterating `curryLeft` inserts a
family `u` of `N` vectors in the first `N` slots (`ContinuousAlternatingMap.curryLeftVec`), which
evaluates as the map on `u` followed by the arguments
(`ContinuousAlternatingMap.curryLeftVec_apply`) and depends continuously on the map and on `u`
(`Continuous.curryLeftVec`).

A continuous alternating map of one vector is read as a continuous linear functional by
`ContinuousAlternatingMap.toDual`. Currying a continuous alternating map of two vectors in its
first slot and reading the result as a linear map gives its **flat map** `f ↦ (v ↦ f(v, ·))`, a
continuous linear map `ContinuousAlternatingMap.flatL`, an alternating bilinear map
(`ContinuousAlternatingMap.isAlt_toLinearMap₁₂_flatL`).

The interior product `f ↦ f.curryLeft x` with a fixed vector `x`, as a continuous linear map
depending linearly on `x`, is `ContinuousAlternatingMap.curryLeftFlipL`, of norm at most `‖x‖`.
-/

public section

namespace ContinuousAlternatingMap

variable {E F₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

section flatL

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜 E F) in
/-- The **flat map** of continuous alternating maps of two vectors, `f ↦ (v ↦ f(v, ·))`: currying
in the first slot, then reading the resulting alternating map of one vector as a linear map. -/
noncomputable def flatL : (E [⋀^Fin 2]→L[𝕜] F) →L[𝕜] E →L[𝕜] E →L[𝕜] F :=
  ContinuousLinearMap.compL 𝕜 E (E [⋀^Fin 1]→L[𝕜] F) (E →L[𝕜] F)
      (ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F) (ι := Fin 1)
        0).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := 1)).toContinuousLinearMap

/-- The flat map of `f` at `v`, read back as an alternating map of one vector, is the curried
map `f(v, ·)`. -/
@[simp]
theorem ofSubsingleton_flatL_apply (f : E [⋀^Fin 2]→L[𝕜] F) (v : E) :
    ofSubsingleton 𝕜 E F (0 : Fin 1) (flatL 𝕜 E F f v) = f.curryLeft v :=
  (ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F) (ι := Fin 1) 0).apply_symm_apply _

/-- The flat map evaluates the alternating map on the pair. -/
@[simp]
theorem flatL_apply_apply (f : E [⋀^Fin 2]→L[𝕜] F) (v w : E) : flatL 𝕜 E F f v w = f ![v, w] :=
  DFunLike.congr_fun (ofSubsingleton_flatL_apply f v) ![w]

end flatL

section curryLeftFlipL

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ}

/-- The interior product `f ↦ f.curryLeft x` of continuous alternating maps of `n + 1` vectors with
a fixed vector `x`, as a continuous linear map depending linearly on `x`: the flip of
`ContinuousAlternatingMap.curryLeftLI`. -/
noncomputable def curryLeftFlipL :
    E →L[𝕜] (E [⋀^Fin (n + 1)]→L[𝕜] F) →L[𝕜] E [⋀^Fin n]→L[𝕜] F :=
  (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := n)).toContinuousLinearMap.flip

@[simp]
theorem curryLeftFlipL_apply_apply (x : E) (f : E [⋀^Fin (n + 1)]→L[𝕜] F) :
    curryLeftFlipL x f = f.curryLeft x :=
  (rfl)

end curryLeftFlipL

end ContinuousAlternatingMap
