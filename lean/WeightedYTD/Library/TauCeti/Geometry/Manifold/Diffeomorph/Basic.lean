/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Diffeomorph.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

-- Access the constructor only to supply its missing public characterization.

/-!
# Differentials of diffeomorphisms

The differentials of a diffeomorphism and its inverse undo each other, so the differential is
nonzero exactly where the tangent space is nontrivial, pulls back only the zero covector to zero
(`Diffeomorph.comp_mfderiv_eq_zero_iff`), pulls back covectors bijectively
(`Diffeomorph.comp_mfderiv_bijective`), and undoes the pullback of vector fields along the
diffeomorphism.
Differentiability at a point is also preserved by postcomposition with a diffeomorphism, so the
chain rule for postcomposition holds without differentiability assumptions (both for `mfderiv`
and for vector-valued maps via `Diffeomorph.mvfderiv_diffeomorph_comp`), including for maps
intertwined by diffeomorphisms near a point, injectivity of the differential is preserved by
postcomposition, and the tangent images of a map, the ranges of its differentials, are mapped by
the differential under postcomposition. (The corresponding precomposition results hold more
generally for local diffeomorphisms in `TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition`.)
These facts support inverse isometries, calibrated immersions, and transport of curve
differentiability through diffeomorphisms. The underlying equivalence and function of a
diffeomorphism viewed as a partial diffeomorphism are also characterized, for composition with
partial coordinates, and pulling back a `C^m` maximal-atlas chart along a `C^n` diffeomorphism
(`m ≤ n`) preserves membership in the maximal `C^m` atlas (`Diffeomorph.trans_mem_maximalAtlas`,
`Diffeomorph.trans_mem_maximalAtlas_iff`).
The linear map underlying the differential of a diffeomorphism viewed as a linear equivalence
(`Diffeomorph.mfderivToContinuousLinearEquiv_toLinearMap`) is the differential. A diffeomorphism
that is the `k`-th iterate of `f` has the `k`-th iterate of `f⁻¹` as its inverse
(`Diffeomorph.coe_symm_eq_iterate`).
-/

public section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- The inverse of the inverse of a diffeomorphism is the diffeomorphism itself. -/
@[simp]
theorem symm_symm (h : M ≃ₘ^n⟮I, J⟯ N) : h.symm.symm = h :=
  Diffeomorph.ext fun _ ↦ rfl

/-- Applying the tangent map of a diffeomorphism and then that of its inverse returns the
original tangent vector. -/
@[simp]
theorem tangentMap_symm_apply (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (z : TangentBundle I M) :
    tangentMap J I h.symm (tangentMap I J h z) = z := by
  rw [← tangentMap_comp_at z ((h.symm.mdifferentiable hn) (h z.proj))
    ((h.mdifferentiable hn) z.proj)]
  have hinv : (h.symm : N → M) ∘ h = id := funext h.symm_apply_apply
  rw [hinv]
  exact congrFun tangentMap_id z

/-- Applying the tangent map of the inverse of a diffeomorphism and then that of the
diffeomorphism returns the original tangent vector. -/
@[simp]
theorem tangentMap_apply_symm (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (z : TangentBundle J N) :
    tangentMap I J h (tangentMap J I h.symm z) = z := by
  have hh := tangentMap_symm_apply h.symm hn z
  rw [h.symm_symm] at hh
  exact hh

/-- The tangent map of the inverse acts on a fibre by the inverse differential. This holds
for every nonzero differentiability order, including finite orders. -/
theorem tangentMap_symm_mk (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (w : TangentSpace J (h x)) :
    tangentMap J I h.symm (Bundle.TotalSpace.mk' F (h x) w) =
      Bundle.TotalSpace.mk' E x ((mfderiv I J h x).inverse w) := by
  have hleft : Function.LeftInverse (tangentMap J I h.symm) (tangentMap I J h) :=
    h.tangentMap_symm_apply hn
  apply hleft.injective
  rw [h.tangentMap_apply_symm hn]
  exact congrArg (Bundle.TotalSpace.mk' F (h x))
    ((h.isInvertible_mfderiv hn).self_apply_inverse w).symm

end Diffeomorph

end
