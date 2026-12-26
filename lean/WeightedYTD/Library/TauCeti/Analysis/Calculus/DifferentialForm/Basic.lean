/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.DifferentialForm.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Locality and linear pullback of the exterior derivative

The exterior derivative `extDerivWithin ω s x` of a differential form on a normed space is the
alternatization of `fderivWithin 𝕜 ω s x`, so, like the derivative, it only sees the set `s`
near `x`. These are the exterior-derivative versions of `fderivWithin_congr_set'` and
`fderivWithin_congr_set`; they are what makes the exterior derivative of forms on manifolds,
computed in charts, insensitive to the set away from the base point.

`ContinuousLinearMap.extDerivWithin_pullback` also proves naturality under a fixed linear map
using only within-set differentiability, with no second derivative or interior-density hypothesis.
Its global form `ContinuousLinearMap.extDeriv_pullback` holds at each point where the form is
differentiable, so pullback along a continuous linear map preserves closedness
(`ContinuousLinearMap.extDeriv_pullback_eq_zero`), and it preserves regularity on the preimage of
the domain (`TauCeti.contDiffOn_pullback_continuousLinearMap`) and at a point
(`TauCeti.contDiffAt_pullback_continuousLinearMap`,
`TauCeti.differentiableAt_pullback_continuousLinearMap`).
`ContinuousLinearMap.extDerivWithin_compContinuousAlternatingMap` is the corresponding naturality
in the coefficient space, and `TauCeti.extDerivWithin_smul_field` extends `extDerivWithin_smul` to
scalars, such as `ℂ`, that act on the coefficients but not on the domain, and
`TauCeti.extDerivWithin_function_smul` is the Leibniz rule for multiplication by a scalar
function, again with values in any normed field acting on the coefficients.
`DifferentiableAt.extDerivWithin` is the exterior-derivative version of
`DifferentiableAt.fderivWithin`, and `TauCeti.tsupport_extDeriv_subset` and
`HasCompactSupport.extDeriv` are the versions of `tsupport_fderiv_subset` and
`HasCompactSupport.fderiv`. `TauCeti.extDerivWithin_of_isOpen` is the version of
`fderivWithin_of_isOpen`. `TauCeti.extDeriv_comp_add_smul` says that precomposing the
coefficients with an affine dilation `z ↦ x₀ + c • z` multiplies the exterior derivative by `c`,
so blowing a form up to `z ↦ c • ω (x₀ + c • z)` multiplies the norm of its exterior derivative
by `‖c‖²` (`TauCeti.norm_extDeriv_comp_add_smul`).
`TauCeti.extDeriv_apply_pair`, `TauCeti.extDeriv_ofSubsingletonLIE_apply_pair`, and
`TauCeti.extDeriv_apply_triple` evaluate the exterior derivative of a one-form, a covector field,
and a two-form in terms of the derivative of the form, and
`TauCeti.extDeriv_apply_pair_eq_sum` writes the exterior derivative of a
one-form `∑ᵢ ωᵢ dxᵢ` on `ι → 𝕜` as `∑ᵢ dωᵢ ∧ dxᵢ`. By
`TauCeti.fderiv_fderiv_apply_sub_add_eq_zero`, the second derivative of a two-form that is closed
near a point satisfies the closedness relation in each direction.
-/

public section

open Filter Set
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜] F} {s t : Set E} {x : E}

/-- The alternatization of a continuous linear map into one-forms, on an ordered pair:
`alternatizeUncurryFin f (v, w) = f v (w) - f w (v)`. -/
theorem ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair
    (f : E →L[𝕜] E [⋀^Fin 1]→L[𝕜] F) (v w : E) :
    alternatizeUncurryFin f ![v, w] = f v (fun _ ↦ w) - f w (fun _ ↦ v) := by
  have h₀ : (0 : Fin 2).removeNth ![v, w] = (fun _ : Fin 1 ↦ w) := by
    funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![v, w] = (fun _ : Fin 1 ↦ v) := by
    funext i; fin_cases i; rfl
  simp [alternatizeUncurryFin_apply, h₀, h₁, sub_eq_add_neg]

namespace TauCeti

/-- The exterior derivative of a one-form on an ordered pair is the alternating part of its
Fréchet derivative. This formula also respects the derivative's junk-value convention. -/
theorem extDeriv_apply_pair {ω : E → E [⋀^Fin 1]→L[𝕜] F} (x v w : E) :
    extDeriv ω x ![v, w] = (fderiv 𝕜 ω x v) (fun _ ↦ w) -
      (fderiv 𝕜 ω x w) (fun _ ↦ v) := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]

/-- The exterior derivative of a one-form differentiable at `x`, on an ordered pair, in terms of
the derivatives of its coefficient functions `ω(w)` and `ω(v)`. This is the two-vector case of
`extDeriv_apply`; it is the curl identity that turns the divergence theorem into Stokes' formula
on a rectangle. -/
theorem extDeriv_apply_pair_of_differentiableAt {ω : E → E [⋀^Fin 1]→L[𝕜] F}
    (hω : DifferentiableAt 𝕜 ω x) (v w : E) :
    extDeriv ω x ![v, w] = fderiv 𝕜 (fun y ↦ ω y (fun _ ↦ w)) x v -
      fderiv 𝕜 (fun y ↦ ω y (fun _ ↦ v)) x w := by
  simp [extDeriv_apply_pair, fderiv_continuousAlternatingMap_apply_const_apply hω]

/-- **The exterior derivative of a covector field.** The one-form `β = ofSubsingletonLIE 0 ∘ L` of
a covector field `L : E → E →L[𝕜] F` differentiable at `x` has exterior derivative
`dβ(v, w) = dL(v)(w) - dL(w)(v)` at `x`. -/
theorem extDeriv_ofSubsingletonLIE_apply_pair {L : E → E →L[𝕜] F}
    (hL : DifferentiableAt 𝕜 L x) (v w : E) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L y)) x ![v, w] =
      fderiv 𝕜 L x v w - fderiv 𝕜 L x w v := by
  have hβ : DifferentiableAt 𝕜
      (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L y)) x :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F)
      (0 : Fin 1)).differentiableAt.comp x hL
  rw [extDeriv_apply_pair_of_differentiableAt hβ]
  simp [(hL.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv,
    (hL.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]

/-- The exterior derivative within a set does not change when the set is modified away from a
point `y`, as long as it is unchanged near the base point (punctured at `y`). -/
theorem extDerivWithin_congr_set' (y : E) (h : s =ᶠ[𝓝[{y}ᶜ] x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x := by
  rw [extDerivWithin, extDerivWithin, fderivWithin_congr_set' y h]

/-- The exterior derivative within a set only depends on the germ of the set at the base
point. -/
theorem extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x :=
  extDerivWithin_congr_set' x <| h.filter_mono inf_le_left

/-- The exterior derivative within a neighbourhood of the base point is the exterior
derivative. -/
theorem extDerivWithin_of_mem_nhds (h : s ∈ 𝓝 x) : extDerivWithin ω s x = extDeriv ω x := by
  rw [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds h]

/-- The exterior derivative within an open set containing the base point is the exterior
derivative. -/
theorem extDerivWithin_of_isOpen (hs : IsOpen s) (hx : x ∈ s) :
    extDerivWithin ω s x = extDeriv ω x :=
  extDerivWithin_of_mem_nhds (hs.mem_nhds hx)

/-- Iterating the exterior derivative within a set still depends only on the germ of that set. -/
theorem extDerivWithin_extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin (extDerivWithin ω s) s x = extDerivWithin (extDerivWithin ω t) t x := by
  rw [extDerivWithin_congr_set h]
  apply Filter.EventuallyEq.extDerivWithin_eq
  · filter_upwards [(Filter.Eventually.eventually_nhds h).filter_mono nhdsWithin_le_nhds] with y hy
    exact extDerivWithin_congr_set hy
  · exact extDerivWithin_congr_set h

/-- The exterior derivative within a set commutes with multiplication of the coefficients by a
scalar from a division semiring acting on the coefficient space, such as `ℂ` acting on a complex
space regarded over `ℝ`. No differentiability is needed. -/
theorem extDerivWithin_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) (ω : E → E [⋀^Fin n]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    extDerivWithin (c • ω) s x = c • extDerivWithin ω s x := by
  have h := fderivWithin_const_smul_field (f := ω) c hs
  rw [extDerivWithin, extDerivWithin, h]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul c _

end TauCeti

namespace ContinuousLinearMap

/-- Exterior differentiation commutes with pullback by a continuous linear map, with only
within-set differentiability of the form. -/
theorem extDerivWithin_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (L : E →L[𝕜] E') {ω : E' → E' [⋀^Fin n]→L[𝕜] F}
    {s : Set E} {t : Set E'} {x : E} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hω : DifferentiableWithinAt 𝕜 ω t (L x)) (hL : MapsTo L s t) :
    extDerivWithin (fun y ↦ (ω (L y)).compContinuousLinearMap L) s x =
      (extDerivWithin ω t (L x)).compContinuousLinearMap L := by
  let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := F) (ι := Fin n) L
  have hd := (C.hasFDerivAt.comp_hasFDerivWithinAt x
    (hω.hasFDerivWithinAt.comp x L.hasFDerivAt.hasFDerivWithinAt hL)).fderivWithin hs
  -- Express the flat pullback as a composite with the continuous-linear pullback operator.
  change fderivWithin 𝕜 (fun y ↦ (ω (L y)).compContinuousLinearMap L) s x =
    C.comp ((fderivWithin 𝕜 ω t (L x)).comp L) at hd
  rw [extDerivWithin, hd, extDerivWithin,
    ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap]

/-- Exterior differentiation commutes with a fixed continuous linear map of coefficients, for a
form differentiable within the set. -/
theorem extDerivWithin_compContinuousAlternatingMap {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (L : F →L[𝕜] G) {ω : E → E [⋀^Fin n]→L[𝕜] F} {s : Set E} {x : E}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hω : DifferentiableWithinAt 𝕜 ω s x) :
    extDerivWithin (fun y ↦ L.compContinuousAlternatingMap (ω y)) s x =
      L.compContinuousAlternatingMap (extDerivWithin ω s x) := by
  let C := compContinuousAlternatingMapCLM 𝕜 E F G (Fin n) L
  have hd : fderivWithin 𝕜 (fun y ↦ L.compContinuousAlternatingMap (ω y)) s x =
      C.comp (fderivWithin 𝕜 ω s x) :=
    (C.hasFDerivAt.comp_hasFDerivWithinAt x hω.hasFDerivWithinAt).fderivWithin hs
  ext v
  simp [extDerivWithin, hd, C, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end ContinuousLinearMap

end
