/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.FDeriv.Submodule of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Derivatives of maps into a closed subspace

For maps between topological vector spaces over a nontrivially normed field, if the increments
`f y - f x` lie in a closed subspace `S` for `y` near `x`, that is, if `f` takes its values in the
affine subspace `f x + S` near `x`, then its derivative at `x` takes values in `S`. This is what
shows that the Lie bracket of two vector fields tangent to a fixed subspace is again tangent to it.

The general form `HasFDerivWithinAt.apply_mem_of_eventually_sub_mem` only asks for the increments
to lie in `S` for `y` near `x` within a set `s`, and concludes that the derivative within `s` maps
the tangent cone of `s` at `x` into `S`. A variant asks only for the increments along a direction
`v` in which the set contains a segment through `x`.

Dually, a map vanishing on a subspace near one of its points has derivative vanishing on that
subspace.

In the normed setting, `IsClosed.differentiableAt_submodule_iff` shows that a map into a closed
submodule is differentiable at a point if and only if its composition with the subtype inclusion is
differentiable there.

Between complete inner product spaces, if `f` maps a neighbourhood of `x` into a subspace `V`,
then the adjoint of its derivative at `x` vanishes on `Vᗮ`
(`TauCeti.adjoint_fderiv_apply_eq_zero_of_eventually_mem`).
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul 𝕜 F]
  {f : E → F} {f' : E →L[𝕜] F} {x : E} {S : Submodule 𝕜 F}

/-- If `f` has derivative `f'` within `s` at `x` and its increments `f y - f x` lie in the closed
subspace `S` for `y` near `x` within `s`, then `f'` maps the tangent cone of `s` at `x` into `S`. -/
theorem _root_.HasFDerivWithinAt.apply_mem_of_eventually_sub_mem {s : Set E} {v : E}
    (hf : HasFDerivWithinAt f f' s x) (hS : IsClosed (S : Set F))
    (hfS : ∀ᶠ y in 𝓝[s] x, f y - f x ∈ S) (hv : v ∈ tangentConeAt 𝕜 s x) : f' v ∈ S := by
  obtain ⟨_, l, _, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hd : Tendsto (fun n ↦ x + d n) l (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  refine hS.mem_of_tendsto (hf.lim hd₀ hds hcd) ?_
  filter_upwards [hd.eventually hfS] with n hn
  exact S.smul_mem (c n) hn

end TauCeti

