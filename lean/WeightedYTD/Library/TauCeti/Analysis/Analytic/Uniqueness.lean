/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Analytic.Uniqueness of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Holder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

-- Proof-only: `HasFiniteFPowerSeriesOnBall.changeOrigin`, the identity principle
-- `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`, and its analytic inputs.

/-!
# Restrictions to lines and iterated derivatives of analytic functions

A continuous homogeneous polynomial `v ↦ m (v, …, v)` over a nontrivially normed field that
vanishes on a neighbourhood of a single point vanishes everywhere
(`ContinuousMultilinearMap.apply_diag_eq_zero_of_eventuallyEq`). Over the same fields, a function
analytic at `x` that vanishes on a neighbourhood of points arbitrarily close to `x` vanishes on a
neighbourhood of `x` (`AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq`), without any
connectedness: this is the local step of the identity principle.

Over an `RCLike` field, a function analytic at `p` vanishes on a neighbourhood of `p` exactly when
its restriction `t ↦ f (p + t • v)` to every line through `p` vanishes on a neighbourhood of `0`.
The nontrivial direction is the identity principle along each line: on a ball around `p` where `f`
is analytic, the restriction to the line through `p` and a point `y` of the ball is analytic on a
disc containing `0` and `1`, so it vanishes at `1`, that is at `y`.

Over a characteristic-zero normed field and into a complete codomain,
`HasFPowerSeriesOnBall.hasSum_iteratedFDeriv` expresses a germ analytic at `p` on a ball around `p`
through the diagonal values of its iterated Fréchet derivatives at `p`. Consequently `f` vanishes
near `p` if and only if `iteratedFDeriv 𝕜 n f p = 0` for every `n : ℕ`, and Mathlib's identity
principle extends this pointwise jet condition along any preconnected set on which `f` is analytic
on neighbourhoods.

The identity principle also shows that an analytic function on a preconnected set which does not
vanish identically does not vanish on a dense subset: otherwise it would vanish on an open set.
Combined with continuity, the nonvanishing set of an entire function such as a polynomial in the
entries of a matrix is open and dense, which is how genericity statements for finitely many
polynomial conditions are proved. In the same way, if a product of two functions analytic on a
preconnected open set vanishes there, one of the factors vanishes there.

The name follows Mathlib's `Mathlib.Analysis.Analytic.Uniqueness`, where the identity principle
lives. The linear general-position corollary (generalized to finite families over any nontrivially
normed field) lives in `TauCeti.Analysis.Analytic.SingularDirection`.

## Main declarations

* `ContinuousMultilinearMap.apply_diag_eq_zero_of_eventuallyEq`: a continuous homogeneous
  polynomial vanishing near a point vanishes identically.
* `AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq`,
  `AnalyticAt.eventuallyEq_of_frequently_eventuallyEq`: over any nontrivially normed field, a
  function analytic at `x` that vanishes near points arbitrarily close to `x` vanishes near `x`,
  and likewise for two functions that agree near such points.
* `AnalyticAt.eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul`: an analytic function
  vanishes near `p` exactly when all its restrictions to lines through `p` vanish near `0`.
* `AnalyticAt.eventuallyEq_zero_iff_forall_iteratedFDeriv_eq_zero`,
  `AnalyticAt.eventuallyEq_iff_forall_iteratedFDeriv_eq`: over a characteristic-zero field and into
  a complete space, an analytic germ is determined by its iterated Fréchet derivatives at a single
  point.
* `AnalyticOnNhd.eqOn_zero_of_preconnected_of_forall_iteratedFDeriv_eq_zero`,
  `AnalyticOnNhd.eqOn_of_preconnected_of_forall_iteratedFDeriv_eq`: the corresponding identity
  principles on preconnected sets.
* `AnalyticOnNhd.iteratedFDeriv_eq_zero_of_eventuallyEq_zero`: for a function analytic on a
  preconnected space, an iterated derivative vanishing near one point vanishes everywhere, together
  with all iterated derivatives of higher order.
* `AnalyticOnNhd.subset_closure_setOf_ne_zero`: on a preconnected set, an analytic function not
  vanishing at some point does not vanish on a dense subset.
* `AnalyticOnNhd.dense_setOf_ne_zero`: the same for a function analytic on the whole space.
* `AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero`: on a preconnected open set, if a product
  of analytic functions vanishes, one factor does.
* `TauCeti.mem_interior_or_exists_eventually_frequently_ne_zero`: over an `RCLike` field, a point
  of an open set `U` either lies in the interior of the common zero set of a family of functions
  analytic on `U`, or one member of the family vanishes identically near none of the nearby points.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §6.1.
* R. C. Gunning, H. Rossi, *Analytic Functions of Several Complex Variables*, Ch. II, §B.
-/

public section

open Filter Metric Topology
open scoped ENNReal NNReal

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The identity theorem for a family of analytic functions.** A point `x` of an open set `U`
either lies in the interior of the common zero set of a family of functions analytic on `U`, or
some member of the family vanishes identically near none of the points close to `x`. -/
theorem TauCeti.mem_interior_or_exists_eventually_frequently_ne_zero {ι : Type*}
    {g : ι → E → F} {U : Set E} (hU : IsOpen U) (hg : ∀ i, AnalyticOnNhd 𝕜 (g i) U) {x : E}
    (hx : x ∈ U) :
    x ∈ interior {z | ∀ i, g i z = 0} ∨ ∃ i, ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, g i z ≠ 0 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨δ, hδ, hδU⟩ := isOpen_iff.1 hU x hx
  -- On the ball `ball x δ`, each `g i` vanishes as soon as it vanishes near one of its points.
  have hδ0 (i : ι) (y : E) (hy : y ∈ ball x δ) (hy0 : ∀ᶠ z in 𝓝 y, g i z = 0) :
      ∀ z ∈ ball x δ, g i z = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun w hw ↦ hg i w (hδU hw)) (convex_ball x δ).isPreconnected hy hy0
  by_cases hex : ∃ i, ∃ᶠ z in 𝓝 x, g i z ≠ 0
  · obtain ⟨i, hi⟩ := hex
    refine Or.inr ⟨i, ?_⟩
    filter_upwards [ball_mem_nhds x hδ] with y hy
    refine not_eventually.1 fun hy0 ↦ not_eventually.2 hi ?_
    filter_upwards [ball_mem_nhds x hδ] with z hz using hδ0 i y hy hy0 z hz
  · refine Or.inl (mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds x hδ)
      fun z hz i ↦ hδ0 i x (mem_ball_self hδ) ?_ z hz))
    exact by_contra fun h ↦ hex ⟨i, not_eventually.1 h⟩

end RCLike

section NonvanishingSet

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The nonvanishing set of an analytic function is dense.** If `f` is analytic on a
preconnected set `U` and does not vanish at some point of `U`, then every point of `U` is a limit
of points where `f` does not vanish. Otherwise `f` would vanish on a neighbourhood of a point of
`U`, hence on all of `U` by the identity principle. -/
theorem AnalyticOnNhd.subset_closure_setOf_ne_zero {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) {z₀ : E} (hz₀U : z₀ ∈ U)
    (hz₀ : f z₀ ≠ 0) : U ⊆ closure {x | f x ≠ 0} := by
  intro x hx
  by_contra hcl
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
    by_contra hfy
    exact hy (subset_closure hfy)
  exact hz₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx hzero hz₀U)

end NonvanishingSet

end
