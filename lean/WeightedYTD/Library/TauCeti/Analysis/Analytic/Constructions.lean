/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Analytic.Constructions of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Analytic constructions: products, finite sums, and one-variable Cauchy products

Mathlib's `AnalyticAt.curry_right` says that a function analytic at `p` on a product has an
analytic slice `y ↦ f (p.1, y)` at `p.2`. Since the analytic locus is open, the same holds for the
slices `y ↦ f (x, y)` with `x` near `p.1` (`AnalyticAt.eventually_analyticAt_curry_right`).

Concatenating two finite families of vectors, `p ↦ Sum.elim p.1 p.2`, is analytic
(`TauCeti.analyticAt_sumElim`, `TauCeti.analyticOnNhd_sumElim`), as is the slice
`ζ ↦ Sum.elim x (fun _ ↦ ζ)` fixing the first block (`TauCeti.analyticAt_sumElim_const`).
An updated finite family is analytic exactly when its replacement and its retained components are
analytic. The pointwise criteria are `TauCeti.analyticWithinAt_update_iff` and
`TauCeti.analyticAt_update_iff`, and the setwise criteria are `TauCeti.analyticOn_update_iff` and
`TauCeti.analyticOnNhd_update_iff`. The component replacement rules are
`AnalyticWithinAt.update`, `AnalyticAt.update`, `AnalyticOn.update`, and `AnalyticOnNhd.update`.
The restriction of a function to a fixed coordinate value is analytic at the original point if
the function is analytic at the updated point (`AnalyticAt.comp_update`).

Finite sums of functions admitting power series on a common ball admit the summed power series on
that ball (`Finset.hasFPowerSeriesOnBall_sum`, `Finset.hasFPowerSeriesWithinOnBall_sum`), and
precomposing by a linear isometry preserves the exact convergence radius `r` without dividing by an
operator norm (`HasFPowerSeriesOnBall.compLinearIsometry`,
`HasFPowerSeriesWithinOnBall.compLinearIsometry`).

In one variable, pointwise evaluation `z ↦ A z (v z)` of a continuous-linear-map-valued series on a
vector-valued series, scalar multiplication `f • g` over a normed algebra, and multiplication
`f * g` in a normed algebra admit the explicit Cauchy-product formal power series on the same ball
(`HasFPowerSeriesWithinOnBall.clm_apply`, `HasFPowerSeriesOnBall.clm_apply`,
`HasFPowerSeriesWithinOnBall.smul`, `HasFPowerSeriesOnBall.smul`,
`HasFPowerSeriesWithinOnBall.mul`, `HasFPowerSeriesOnBall.mul`).

Evaluating an analytic family of continuous linear maps on an analytic vector field preserves
analyticity (`AnalyticAt.clm_apply`).

For a fixed pole `w`, the reciprocal kernel `z ↦ (w - z)⁻¹` is analytic near `s` if and only if
`w ∉ s` (`TauCeti.analyticOnNhd_sub_inv_iff`).
-/

public section

open Filter Topology

section Update

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
  {f : E → ∀ i, G i} {x : E} {i : ι} {g : E → G i}

/-- An updated family is analytic within `s` exactly when the replacement and all retained
components are analytic within `s`. -/
theorem TauCeti.analyticWithinAt_update_iff {s : Set E} :
    AnalyticWithinAt 𝕜 (fun z ↦ Function.update (f z) i (g z)) s x ↔
      AnalyticWithinAt 𝕜 g s x ∧ ∀ j ≠ i, AnalyticWithinAt 𝕜 (fun z ↦ f z j) s x := by
  have h j : (fun z ↦ Function.update (f z) i (g z) j) =
      Function.update (fun j z ↦ f z j) i g j :=
    funext fun z ↦ (Function.apply_update (fun j (h : E → G j) ↦ h z) (fun j z ↦ f z j) i g j).symm
  simp_rw [analyticWithinAt_pi_iff, h]
  exact Function.forall_update_iff (fun j z ↦ f z j) fun _ h ↦ AnalyticWithinAt 𝕜 h s x

/-- Updating one component of a finite family analytic within `s` by a function analytic within
`s` preserves analyticity within `s`. -/
theorem AnalyticWithinAt.update {s : Set E} (hf : AnalyticWithinAt 𝕜 f s x)
    (hg : AnalyticWithinAt 𝕜 g s x) :
    AnalyticWithinAt 𝕜 (fun z ↦ Function.update (f z) i (g z)) s x :=
  TauCeti.analyticWithinAt_update_iff.2 ⟨hg, fun j _ ↦ analyticWithinAt_pi_iff.mp hf j⟩

/-- Updating one component of a finite analytic family by an analytic function is analytic. -/
@[fun_prop]
theorem AnalyticAt.update (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
    AnalyticAt 𝕜 (fun z ↦ Function.update (f z) i (g z)) x := by
  simpa only [analyticWithinAt_univ] using
    (hf.analyticWithinAt (s := Set.univ)).update hg.analyticWithinAt

/-- Fixing coordinate `i` at `a` gives an analytic restriction at `y` if the original
function is analytic at the updated point. -/
theorem AnalyticAt.comp_update {u : (∀ j, G j) → E} {y : ∀ j, G j} {a : G i}
    (hu : AnalyticAt 𝕜 u (Function.update y i a)) :
    AnalyticAt 𝕜 (fun z ↦ u (Function.update z i a)) y :=
  hu.fun_comp_of_eq (analyticAt_id.update analyticAt_const) rfl

end Update


