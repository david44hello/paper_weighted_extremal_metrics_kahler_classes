/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.ContinuousAlternatingMap of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.AlmostComplex
public import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearMap.Multilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Lagrangian.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Symplectic forms from continuous alternating two-forms

`SymplecticForm.ofContinuousAlternatingMap` reads a nondegenerate continuous alternating
map in two variables as an algebraic symplectic form. Nondegeneracy need only be checked
in the left variable, since alternation supplies the corresponding right-variable condition.
The evaluation lemma identifies the resulting bilinear form with the original two-form.
Over finite-dimensional spaces, Witt's extension theorem then gives a continuous linear
automorphism of `E × N` fixing `E × {0}` and carrying one nondegenerate two-form to another with
the same restriction to `E × {0}`.
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A continuous alternating two-form with trivial left kernel gives an algebraic symplectic
form. No finite-dimensionality assumption is needed. -/
def ofContinuousAlternatingMap (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ v, (∀ w, ω ![v, w] = 0) → v = 0) : SymplecticForm V where
  toBilinForm := ω.toAlternatingMap.toMultilinearMap.toBilinMap
  isAlt := ω.toAlternatingMap.isAlt_toBilinMap
  nondegenerate := ω.toAlternatingMap.isAlt_toBilinMap.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun v hv ↦ hnd v fun w ↦ (MultilinearMap.toBilinMap_apply _ v w).symm.trans (hv w))

/-- The symplectic form constructed from a continuous two-form has the same evaluations. -/
@[simp]
theorem ofContinuousAlternatingMap_apply (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ v, (∀ w, ω ![v, w] = 0) → v = 0) (v w : V) :
    ofContinuousAlternatingMap ω hnd v w = ω ![v, w] :=
  MultilinearMap.toBilinMap_apply _ v w

end TauCeti.SymplecticForm

