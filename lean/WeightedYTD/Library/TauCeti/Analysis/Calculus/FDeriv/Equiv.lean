/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.FDeriv.Equiv of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Sets.Opens
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Determinant
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Topology.DiscreteSubset

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Derivatives under local and linear equivalences

Mathlib's `OpenPartialHomeomorph.hasFDerivAt_symm` computes the derivative of the inverse from an
invertible derivative of the map. Without assuming that invertibility, this file records that when
both the map and its inverse are differentiable at corresponding points, their derivatives compose
to the identity. It does so for open partial homeomorphisms, and for a map `Φ` differentiable on an
open set `U` and mapping it into an open set `V`, with an inverse `Ψ` differentiable on `V`
(`Φ ∘ Ψ = id` on `V` and `Ψ ∘ Φ = id` on `U`).

## Main results

* `OpenPartialHomeomorph.fderiv_symm_comp_fderiv`: the derivative of the inverse is a left inverse
  of the derivative.
* `OpenPartialHomeomorph.fderiv_comp_fderiv_symm`: the derivative of the inverse is a right
  inverse of the derivative.
* `OpenPartialHomeomorph.fderiv_symm_apply_fderiv_apply`,
  `OpenPartialHomeomorph.fderiv_apply_fderiv_symm_apply`: the same identities evaluated at a
  vector.
* `OpenPartialHomeomorph.fderiv_symm_comp_fderiv_of_mem_source`,
  `OpenPartialHomeomorph.fderiv_comp_fderiv_symm_of_mem_source` and their evaluated forms
  `OpenPartialHomeomorph.fderiv_symm_apply_fderiv_apply_of_mem_source`,
  `OpenPartialHomeomorph.fderiv_apply_fderiv_symm_apply_of_mem_source`: the identities at a point
  `p` of the source and its image `e p`.
* `OpenPartialHomeomorph.isInvertible_fderiv`, `OpenPartialHomeomorph.inverse_fderiv`: hence the
  derivative at such a point is invertible, with inverse the derivative of `e.symm` at `e p`.
* `OpenPartialHomeomorph.isInvertible_fderiv_of_contDiffOn`: for an open partial homeomorphism
  that is `C^n`, `n ≠ 0`, in both directions, the derivative is invertible on the source.
* `OpenPartialHomeomorph.det_fderiv_ne_zero`: for an open partial homeomorphism of a space to
  itself, the derivative at such a point has nonzero determinant.
* `OpenPartialHomeomorph.det_fderiv_mul_det_fderiv_symm`: for an open partial homeomorphism of a
  space to itself, `det De(e⁻¹ p) · det De⁻¹(p) = 1` at a point `p` of the target.
* `OpenPartialHomeomorph.differentiableAt_and_differentiableAt_symm_of_contDiffOn`: an open
  partial homeomorphism that is `C^n`, `n ≠ 0`, in both directions is differentiable at each point
  `x` of its source, with inverse differentiable at `e x`.
* `OpenPartialHomeomorph.det_fderiv_ne_zero_of_contDiffOn`,
  `OpenPartialHomeomorph.det_fderiv_symm_apply_of_contDiffOn`: for an open partial homeomorphism
  that is `C^n`, `n ≠ 0`, in both directions, a nonzero Jacobian determinant on the source, and
  reciprocity of the Jacobian determinants of `e` and `e.symm`.
* `OpenPartialHomeomorph.contDiffOn_abs_det_fderiv_of_contDiffOn`: for a real open partial
  homeomorphism that is `C^n` in both directions, the absolute Jacobian determinant is `C^m` on
  the source when `m + 1 ≤ n`.
* `OpenPartialHomeomorph.adjoint_fderiv_apply_adjoint_fderiv_symm_apply`,
  `OpenPartialHomeomorph.adjoint_fderiv_symm_apply_adjoint_fderiv_apply` and their
  `_of_contDiffOn` forms: between inner product spaces over `ℝ` or `ℂ`, the transposes of the
  derivative of an open partial homeomorphism at a point of its source and of the derivative of
  its inverse at the image point are mutually inverse, when both are differentiable there, in
  particular when both are `C^n`.
* `OpenPartialHomeomorph.adjoint_apply_eq_adjoint_fderiv_symm_apply_iff`: in the coordinates of
  such an open partial homeomorphism `e`, the covector identity `(A ∘ De(x))ᵀ η = ξ` reads
  `Aᵀ η = De⁻¹(e x)ᵀ ξ`.
* `OpenPartialHomeomorph.hasFDerivAt_transHomeomorph_iff`: postcomposing charts with continuous
  linear equivalences conjugates the Fréchet derivative of a map read in those charts.
* `TauCeti.fderiv_comp_fderiv_eq_id_of_invOn`: `DΦ(y) ∘ DΨ(Φ y) = id`.
* `TauCeti.fderiv_comp_fderiv_eq_id_of_eqOn_comp_id`, `TauCeti.det_fderiv_ne_zero_of_eqOn_comp_id`:
  `Dg(f y) ∘ Df(y) = id` for a left inverse `g` of `f` on a set within which derivatives are
  unique, so `Df(y)` has nonzero determinant.
* `HasFDerivWithinAt.comp_eq_id_of_leftInvOn`: `Dg(f y) ∘ Df(y) = id` within sets, for a left
  inverse `g` of `f` on a set within which derivatives at `y` are unique.
* `HasFDerivWithinAt.isInvertible_of_invOn`, `HasFDerivWithinAt.eq_inverse_of_invOn`: maps between
  sets with unique derivatives, inverse to each other and differentiable within those sets, have
  invertible derivatives, and the derivative of the inverse is the inverse of the derivative.
* `HasFDerivWithinAt.isInvertible_of_eqOn_comp`: if `f ∘ g = h` on a set with unique derivatives
  and `h` has invertible derivative, then so does `g`, between spaces of equal finite dimension.
* `TauCeti.differentiableAt_of_det_fderiv_ne_zero`: in finite dimension, a map of a space to itself
  is differentiable wherever its totalized derivative has nonzero determinant.
* `TauCeti.exists_openPartialHomeomorph_comp_affine`: an open partial homeomorphism that is `C^n`
  with invertible derivative on an open set, read through an affine map `z ↦ ε⁻¹ L (z - c)`, is
  again one, with the chain-rule derivative.
* `TauCeti.fderiv_homeomorph_symm_eq_ringInverse`: the differential of the inverse of a
  homeomorphism `e` of a space to itself is `Ring.inverse ∘ De ∘ e⁻¹` when the differential of `e`
  is invertible everywhere.
* `Homeomorph.hasFDerivAt_symm_of_det_fderiv_ne_zero`: in finite dimension, the inverse of a
  homeomorphism `e` of a space to itself has derivative `De(e⁻¹ q)⁻¹` at every point `q` where
  `De(e⁻¹ q)` has nonzero determinant.
* `Equiv.det_fderiv_symm_mul_det_fderiv`: for a bijection `φ` differentiable at `φ⁻¹ y` with its
  inverse differentiable at `y`, the Jacobian determinants are reciprocal,
  `det Dφ⁻¹(y) · det Dφ(φ⁻¹ y) = 1`, so `det Dφ⁻¹(y) ≠ 0` (`Equiv.det_fderiv_symm_ne_zero`).
* `ContinuousLinearEquiv.comp_right_fderiv_apply`, `LinearIsometryEquiv.comp_right_fderiv_apply`:
  `D(f ∘ e)(x) v = Df(e x) (e v)` for a continuous linear or linear isometry equivalence `e`.
* `ContinuousLinearEquiv.image_vanishingFDeriv_comp`: precomposition by a continuous linear
  equivalence preserves the image of the vanishing-derivative locus.
* `ContinuousLinearEquiv.det_fderiv_symm_comp_comp`: conjugation by a continuous linear
  equivalence preserves the Jacobian determinant, `det D(e⁻¹ ∘ Φ ∘ e)(x) = det DΦ(e x)`.
* `ContinuousLinearEquiv.fderiv_comp_comp_symm_sub`: transporting a map along an affine change
  of variables `x ↦ e₁ x + c` and a linear equivalence `e₂` of the target conjugates its
  derivative, `D(e₂ ∘ u ∘ e₁⁻¹(· - c))(e₁ x + c) = e₂ ∘ Du(x) ∘ e₁⁻¹`.
* `ContinuousLinearEquiv.trace_fderiv_comp_comp_symm_sub`: for a self-map, this transport
  preserves the trace of the derivative, `tr D(e ∘ u ∘ e⁻¹(· - c))(e x + c) = tr Du(x)`.
* `LinearIsometryEquiv.fderiv_rigidMotion` and `LinearIsometryEquiv.trace_fderiv_rigidMotion`:
  for a linear isometric equivalence `O` and the rigid motion `T x = O x + c`, a vector field
  transported to `y ↦ O u(O⁻¹ (y - c))` has derivative `O Du(x) O⁻¹` at `T x`, written with
  `LinearIsometryEquiv.conjStarAlgEquiv`, and the same divergence `div u (x)`.

Precomposition by a continuous linear equivalence preserves the image of the vanishing-derivative
locus, with no differentiability premise. This follows the totalized derivative calculation in
[KLS](https://github.com/human-ai-mathematics/kls-lean), commit
`65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/Basic.lean`.

A point where a map has an antilipschitz derivative, such as an invertible derivative between
finite-dimensional spaces, is isolated in its fibre (`HasFDerivAt.eventually_ne`). Hence a compact
fibre consisting of such points is finite (`IsCompact.finite_of_hasFDerivAt`); this is the
finiteness of the preimage of a regular value under a proper map. The same holds for a compact
part `s ∩ f⁻¹(y)` of a fibre (`IsCompact.finite_inter_preimage_of_hasFDerivAt`), as for the
fibre of a map defined on an open subset `s`. In particular, if `f` is continuous on a compact
set `K` and its derivative is invertible at every point of `K ∩ f⁻¹(y)`, then `K ∩ f⁻¹(y)` is
finite (`IsCompact.finite_inter_preimage_of_isInvertible_fderiv`): an invertible `fderiv` is a
genuine derivative.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of the inverse of an open partial homeomorphism at a point of its target is a
left inverse of the derivative at the corresponding point of its source. -/
theorem fderiv_symm_comp_fderiv (e : OpenPartialHomeomorph E F) {p : F} (hp : p ∈ e.target)
    (hd : DifferentiableAt 𝕜 e (e.symm p)) (hds : DifferentiableAt 𝕜 e.symm p) :
    (fderiv 𝕜 e.symm p).comp (fderiv 𝕜 e (e.symm p)) = ContinuousLinearMap.id 𝕜 E := by
  have hds' : HasFDerivAt e.symm (fderiv 𝕜 e.symm p) (e (e.symm p)) := by
    rw [e.right_inv hp]
    exact hds.hasFDerivAt
  refine (hds'.comp _ hd.hasFDerivAt).unique ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
  exact eventually_of_mem (e.open_source.mem_nhds (e.map_target hp)) fun r hr ↦ e.left_inv hr

/-- The derivative of the inverse of an open partial homeomorphism at a point of its target is a
right inverse of the derivative at the corresponding point of its source. -/
theorem fderiv_comp_fderiv_symm (e : OpenPartialHomeomorph E F) {p : F} (hp : p ∈ e.target)
    (hd : DifferentiableAt 𝕜 e (e.symm p)) (hds : DifferentiableAt 𝕜 e.symm p) :
    (fderiv 𝕜 e (e.symm p)).comp (fderiv 𝕜 e.symm p) = ContinuousLinearMap.id 𝕜 F :=
  (hd.hasFDerivAt.comp p hds.hasFDerivAt).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq
      (eventually_of_mem (e.open_target.mem_nhds hp) fun _ hr ↦ e.right_inv hr))

/-- Source-point form of `OpenPartialHomeomorph.fderiv_symm_comp_fderiv`: for `p` in the source,
`De⁻¹_{e p} ∘ De_p = id`. -/
theorem fderiv_symm_comp_fderiv_of_mem_source (e : OpenPartialHomeomorph E F) {p : E}
    (hp : p ∈ e.source) (hd : DifferentiableAt 𝕜 e p) (hds : DifferentiableAt 𝕜 e.symm (e p)) :
    (fderiv 𝕜 e.symm (e p)).comp (fderiv 𝕜 e p) = ContinuousLinearMap.id 𝕜 E := by
  have h := e.fderiv_symm_comp_fderiv (e.map_source hp) (by rwa [e.left_inv hp]) hds
  rwa [e.left_inv hp] at h

/-- Source-point form of `OpenPartialHomeomorph.fderiv_comp_fderiv_symm`: for `p` in the source,
`De_p ∘ De⁻¹_{e p} = id`. -/
theorem fderiv_comp_fderiv_symm_of_mem_source (e : OpenPartialHomeomorph E F) {p : E}
    (hp : p ∈ e.source) (hd : DifferentiableAt 𝕜 e p) (hds : DifferentiableAt 𝕜 e.symm (e p)) :
    (fderiv 𝕜 e p).comp (fderiv 𝕜 e.symm (e p)) = ContinuousLinearMap.id 𝕜 F := by
  have h := e.fderiv_comp_fderiv_symm (e.map_source hp) (by rwa [e.left_inv hp]) hds
  rwa [e.left_inv hp] at h

/-- An open partial homeomorphism which is differentiable at a point of its source, and whose
inverse is differentiable at the image point, has an invertible derivative there. -/
theorem isInvertible_fderiv (e : OpenPartialHomeomorph E F) {y : E} (hy : y ∈ e.source)
    (he : DifferentiableAt 𝕜 e y) (hes : DifferentiableAt 𝕜 e.symm (e y)) :
    (fderiv 𝕜 e y).IsInvertible :=
  .of_inverse (e.fderiv_comp_fderiv_symm_of_mem_source hy he hes)
    (e.fderiv_symm_comp_fderiv_of_mem_source hy he hes)

/-- An open partial homeomorphism of a space to itself which is differentiable at a point of its
source, and whose inverse is differentiable at the image point, has a derivative with nonzero
determinant there. -/
theorem det_fderiv_ne_zero (e : OpenPartialHomeomorph E E) {y : E} (hy : y ∈ e.source)
    (he : DifferentiableAt 𝕜 e y) (hes : DifferentiableAt 𝕜 e.symm (e y)) :
    (fderiv 𝕜 e y).det ≠ 0 := by
  obtain ⟨A, hA⟩ := e.isInvertible_fderiv hy he hes
  rw [← hA]
  exact A.toLinearEquiv.isUnit_det'.ne_zero

end OpenPartialHomeomorph


