/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Iterated derivatives of compositions with linear and affine maps

If `f` is `C^k` at `g x` for a continuous affine map `g`, then
`ContinuousAffineMap.iteratedFDeriv_comp_right` computes the `k`-th derivative of
`f ∘ g` at `x` from that of `f` at `g x` by applying `g.contLinear` to each argument.
This transports higher-derivative bounds, such as self-concordance, under affine substitution.

Precomposing a function with a continuous linear map `g` multiplies the norm of its `i`-th
iterated derivative by at most `‖g‖ ^ i`. This is the norm form of Mathlib's
`ContinuousLinearMap.iteratedFDeriv_comp_right`; for a linear isometry equivalence the norm is
preserved (`LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`).

For a continuous linear map `g` with a continuous linear right inverse `s`, no differentiability of
the function is needed: precomposition with `g` acts on the iterated derivatives by precomposition
in every slot (`ContinuousLinearMap.iteratedFDeriv_comp_right_of_rightInverse`). Precomposing that
in every slot with `s` recovers the original derivative, so Mathlib's bound
`ContinuousMultilinearMap.norm_compContinuousLinearMap_le`, applied with `g` and with `s`, bounds
each of the two norms by the other times `‖g‖ ^ i` or `‖s‖ ^ i`. When `g` and `s` both have norm at
most one the norms agree (`ContinuousLinearMap.norm_iteratedFDeriv_comp_right_of_rightInverse`).
The projections of a product and the inclusions of its factors are such a pair, so reading a
function on one factor of a product preserves the norms of its iterated derivatives
(`Prod.norm_iteratedFDeriv_comp_fst`, `Prod.norm_iteratedFDeriv_comp_snd`).

For a function of one variable, postcomposition with a continuous linear map commutes with the
iterated derivative `iteratedDeriv`. This is the one-variable form of Mathlib's
`ContinuousLinearMap.iteratedFDeriv_comp_left`, used for instance to test identities between
iterated derivatives of vector-valued functions against continuous linear functionals.

A continuous linear map itself has vanishing iterated derivatives of every order at least two
(`ContinuousLinearMap.iteratedFDeriv_add_two`), and its iterated derivatives of positive order have
norm at most its own norm (`ContinuousLinearMap.norm_iteratedFDeriv_le_norm`). In particular the
projections of a product have iterated derivatives of positive order of norm at most one
(`TauCeti.norm_iteratedFDeriv_fst_le_one`, `TauCeti.norm_iteratedFDeriv_snd_le_one`).

The `k`-th derivative of a finite sum `x ↦ ∑ l ∈ u, A l (g l x)` of postcompositions with
continuous linear maps is bounded pointwise by `∑ l ∈ u, ‖A l‖ ‖Dᵏ g l x‖`
(`TauCeti.norm_iteratedFDeriv_sum_comp_left_le`).

A covector field `L : E → E →L[𝕜] F`, read on a product `E × G` as the field of one-forms
`w ↦ L w.1 ∘ pr₁`, is `Cⁿ` when `L` is (`TauCeti.contDiff_ofSubsingleton_comp_fst`), and its
iterated derivatives have norm at most those of `L`
(`TauCeti.norm_iteratedFDeriv_ofSubsingleton_comp_fst_le`), since precomposition with `pr₁` has
norm at most one.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞}

/-- A continuous linear map has vanishing iterated derivatives of every order at least two. -/
@[simp]
theorem iteratedFDeriv_add_two (g : E →L[𝕜] F) (j : ℕ) (x : E) :
    iteratedFDeriv 𝕜 (j + 2) g x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
  have h : fderiv 𝕜 g = fun _ ↦ g := funext fun _ ↦ g.fderiv
  rw [h, iteratedFDeriv_succ_const]
  simp

end ContinuousLinearMap


