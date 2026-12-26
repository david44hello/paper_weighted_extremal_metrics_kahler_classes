/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Normed.Module.Orientation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Orientation.Basic
import WeightedYTD.Library.TauCeti.LinearAlgebra.Orientation.Basis
public import Mathlib.RingTheory.Finiteness.Prod
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Orientation.Basis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.LocallyConvex.Polar
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Continuous families of linear maps transport orientations alike

Let `L x : E → F` be a family of continuous linear maps between real normed spaces, continuous at
`x₀`, whose value at `x₀` is a linear equivalence `f₀`. Near `x₀`, every linear equivalence equal
to `L x` transports an orientation of `E` as `f₀` does
(`Orientation.eventually_map_eq_map_of_continuousAt`): relative to `f₀`, the determinant of `L x`
is `1` at `x₀`, hence positive nearby.

This is the local constancy step behind continuous families of orientations, such as orientations
of vector bundles transported along fibrewise isomorphisms.

Likewise, bases converging to a basis `B₀` eventually have the orientation of `B₀`
(`Module.Basis.eventually_orientation_eq_of_tendsto`), and the same holds for the orientations of
kernels. Let `L x : E → F` be continuous linear maps out of a finite-dimensional space, tending
along a filter to a surjection `L₀`. They are eventually surjective
(`TauCeti.isOpen_setOf_surjective`), and orientations of `E` and `F` orient their kernels,
subspace first (`Orientation.shortExactLeft`). Read on bases of the kernels converging to a basis
of `ker L₀`, these orientations eventually agree with that of `ker L₀`
(`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`): completing the kernel
bases by a fixed family of lifts of a basis of `F` along `L₀` gives bases of `E` converging to a
basis, which lift bases of `F` of constant orientation along `L x`.

This is the input for orienting the spaces of trajectories of a Morse–Smale gradient flow
coherently: the tangent space of a space of trajectories is the kernel of a surjective comparison
map depending continuously on the trajectory, and its orientation is induced from those of the
unstable manifolds. The filter form also computes the limit of these orientations along
trajectories converging to a broken one, where the comparison maps tend to a map attached to the
broken trajectory rather than to a point of the family.

In a line, two vectors of the same norm giving the same orientation are equal
(`TauCeti.eq_of_orientation_basisSingleton_eq`).

## Main results

* `Orientation.eventually_map_eq_map_of_continuousAt`: near `x₀`, the linear equivalences given by
  a continuous family `L` transport an orientation as its value at `x₀` does.
* `Module.Basis.eventually_orientation_eq_of_tendsto`: bases converging to a basis eventually have
  its orientation.
* `Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`: the orientations of the
  kernels of a convergent family of surjections, read on convergent bases, are eventually those of
  the limit.
* `TauCeti.eq_of_orientation_basisSingleton_eq`: a unit vector of a line is determined by the
  orientation it gives.
* `TauCeti.eventually_exists_basis_orientation_eq_and_pos`: when the orientations of the
  one-dimensional kernels are read off the signs of functions `ℓ n : V → ℝ` along convergent kernel
  vectors, eventually some positive kernel vector of `ker (C n)` has `ℓ n` positive.
-/

public section

open Filter Module
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- **Orientation transport is locally constant along a continuous family.** Let `L` be a family of
continuous linear maps `E → F`, continuous at `x₀` with value the linear equivalence `f₀` there.
Near `x₀`, every linear equivalence `f` equal to `L x` transports an orientation `c` of `E` as `f₀`
does. Continuity of `L` is needed only when `E` is finite-dimensional: otherwise `ι` is empty, and
any two linear equivalences transport `c` alike. -/
theorem Orientation.eventually_map_eq_map_of_continuousAt {X : Type*} [TopologicalSpace X]
    {x₀ : X} (hι : Fintype.card ι = finrank ℝ E) (c : Orientation ℝ E ι) {f₀ : E ≃L[ℝ] F}
    {L : X → E →L[ℝ] F} (hL : FiniteDimensional ℝ E → ContinuousAt L x₀)
    (hL₀ : L x₀ = f₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ f : E ≃L[ℝ] F, (f : E →L[ℝ] F) = L x →
      Orientation.map ι f.toLinearEquiv c = Orientation.map ι f₀.toLinearEquiv c := by
  rcases isEmpty_or_nonempty ι with hι₀ | hι₀
  · -- With `ι` empty, transport along any self-equivalence of `E` fixes every orientation.
    refine Eventually.of_forall fun x f _ ↦ ?_
    have h := Orientation.map_of_isEmpty (x := c)
      (f := f.toLinearEquiv.trans f₀.toLinearEquiv.symm)
    rw [Orientation.map_trans, ← Orientation.map_symm, Equiv.symm_apply_eq] at h
    exact h
  -- Otherwise `E` is finite-dimensional, and the determinant of `f₀⁻¹ ∘ L x`, which is `1` at
  -- `x₀`, is positive near `x₀`.
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hι ▸ Fintype.card_pos)
  let K (x : X) : E →L[ℝ] E := (f₀.symm : F →L[ℝ] E).comp (L x)
  have hK₀ : (K x₀).det = 1 := by
    rw [ContinuousLinearMap.det, show K x₀ = ContinuousLinearMap.id ℝ E by ext v; simp [K, hL₀],
      ContinuousLinearMap.coe_id, LinearMap.det_id]
  have hK : ContinuousAt K x₀ := ContinuousAt.clm_comp continuousAt_const (hL this)
  filter_upwards [(ContinuousLinearMap.continuous_det.continuousAt.comp hK).eventually
    (lt_mem_nhds (hK₀ ▸ one_pos))] with x hx f hf
  refine (Orientation.map_eq_map_iff_det_pos c _ _ hι).mpr ?_
  have hKf : K x = (f.trans f₀.symm : E →L[ℝ] E) := by
    ext v
    simp [K, ← hf]
  rw [Function.comp_apply, hKf] at hx
  simpa [ContinuousLinearMap.det] using hx

/-! ### Orientations of the kernels of a continuous family of surjections -/

/-! ### Kernel vectors of convergent maps -/

