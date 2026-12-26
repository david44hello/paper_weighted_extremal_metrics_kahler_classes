/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.CastMeasure of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Transporting an `Lp` element along an equality of measures

Equal measures give *equal* (not merely isomorphic) `Lp` types, so an element of `Lp E p μ` can be
moved to `Lp E p ν` by `cast` whenever `μ = ν`. The cast is the identity on representatives, which
is what `TauCeti.coeFn_cast_Lp` records.

This is the bookkeeping a statement needs when a space is *defined* with one description of its
measure and *used* with another, for example a basis of `L²(γ)` fed to
`TauCeti.weightL2Isometry`, whose domain is spelled `L²(volume.withDensity …)`.

Bundling that cast as a linear isometric equivalence, `TauCeti.castLpₗᵢ`, is what lets an equality
of measures be *composed* with other isometries — for instance to feed
`HilbertBasis.mapₗᵢ`, which needs a genuine `≃ₗᵢ` and not a `cast`.

## Main statements

* `TauCeti.coeFn_cast_Lp`: the cast does not move representatives.
* `TauCeti.castLpₗᵢ`: the cast as a linear isometric equivalence.
-/

public section

open _root_.MeasureTheory

open scoped ENNReal

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p : ℝ≥0∞} {μ ν : Measure α}

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]

/-- **Equal measures give isometrically identical `Lp` spaces.** This is `cast` along the equality
of types `↥(Lp E p μ) = ↥(Lp E p ν)`, packaged as a linear isometric equivalence so that it can be
composed with other isometries; `TauCeti.coeFn_castLpₗᵢ` records that it still does not move
representatives. -/
noncomputable def castLpₗᵢ (h : μ = ν) : Lp E p μ ≃ₗᵢ[𝕜] Lp E p ν :=
  h.rec (motive := fun m _ => Lp E p μ ≃ₗᵢ[𝕜] Lp E p m) (LinearIsometryEquiv.refl 𝕜 _)

/-- **The isometric cast does not move representatives.** This is not itself a `simp` lemma:
`TauCeti.castLpₗᵢ_apply` followed by `TauCeti.coeFn_cast_Lp` already reduces its left-hand side,
so `simp` reaches the same normal form and marking it too would only duplicate them. -/
theorem coeFn_castLpₗᵢ (h : μ = ν) (f : Lp E p μ) (x : α) :
    ((castLpₗᵢ (𝕜 := 𝕜) h f : Lp E p ν) : α → E) x = (f : α → E) x := by
  subst h
  rfl

end TauCeti
