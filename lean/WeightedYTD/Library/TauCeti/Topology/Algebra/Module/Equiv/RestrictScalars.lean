/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Restriction of scalars for continuous linear equivalences

Mathlib's `ContinuousLinearEquiv.restrictScalars` restricts scalars for an automorphism.
Here `ContinuousLinearEquiv.restrictScalars'` allows distinct source and target modules,
using `LinearEquiv.restrictScalars` and preserving the original continuous maps. Consequently an
invertible continuous linear map stays invertible after restricting scalars
(`ContinuousLinearMap.IsInvertible.restrictScalars`), and so does a unit of continuous linear
endomorphisms (`ContinuousLinearMap.isUnit_restrictScalars`).
-/

public section

namespace ContinuousLinearEquiv

variable (R : Type*) {S M N : Type*} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [Module S M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [Module S N] [TopologicalSpace N]
  [LinearMap.CompatibleSMul M N R S]

/-- Restrict scalars in a continuous linear equivalence between possibly distinct modules.
Both caller-provided scalar actions and both underlying continuous maps are preserved. -/
def restrictScalars' (e : M ≃L[S] N) : M ≃L[R] N where
  toLinearEquiv := e.toLinearEquiv.restrictScalars R
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

@[simp]
theorem coe_restrictScalars' (e : M ≃L[S] N) : ⇑(e.restrictScalars' R) = e :=
  (rfl)

end ContinuousLinearEquiv

