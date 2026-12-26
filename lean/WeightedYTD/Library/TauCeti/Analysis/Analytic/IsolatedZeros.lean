/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Analytic.IsolatedZeros of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

-- Proof-only: the codiscreteness of the zero set comes from Mathlib's identity principle
-- `AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected`.

/-!
# The zero set of an analytic function

An analytic function that does not vanish identically has isolated zeros, and this file records
what that gives near a point and on a compact set: it has no zeros in a punctured neighbourhood of
any point, and only finitely many zeros lie in a compact set. It is the fact any zero
count rests on, and it mentions neither the analytic order nor any particular field, so it lives
apart from both the order calculus of `TauCeti.Analysis.Analytic.Order` and the complex-specific
estimates of `TauCeti.Analysis.Complex.IsolatedZero`. The name follows Mathlib's own
`Mathlib.Analysis.Analytic.IsolatedZeros`, where the identity principle and the codiscreteness of
the zero set live.

## Main declarations

* `AnalyticOnNhd.eventually_ne_zero_nhdsNE_of_preconnected`: an analytic function somewhere
  nonzero on a preconnected set has no zeros in a punctured neighbourhood of any point of it.
* `TauCeti.eventually_nhdsNE_forall_mem_finset_ne`: finitely many pairs of functions analytic
  at a point, no pair agreeing near it, all take different values in a punctured neighbourhood.
* `AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact`: an analytic function somewhere
  nonzero on a preconnected set has finitely many zeros in any compact subset of it.
* `AnalyticOnNhd.tendsto_norm_cofinite_atTop_of_injective_of_eq_zero`: over a proper preconnected
  field, the zeros of an analytic function on the whole field that is not identically zero,
  listed by an injective family, escape to infinity along the cofinite filter.

## References

* The AINTLIB `LeanModularForms` valence-formula development
  (`ForMathlib/ValenceFormula/PVChain/ResidueSideInfra.lean`), whose modular-form-specific
  finiteness this generalises.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

open scoped Topology in
/-- **An analytic function somewhere nonzero has isolated zeros.** If `g` is analytic on a
neighbourhood of a preconnected set `U` and nonzero at some point of `U`, then near every point `z`
of `U`, `g` vanishes nowhere except possibly at `z` itself. -/
theorem AnalyticOnNhd.eventually_ne_zero_nhdsNE_of_preconnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : 𝕜 → E} {U : Set 𝕜} {x z : 𝕜}
    (hg : AnalyticOnNhd 𝕜 g U) (hU : IsPreconnected U) (hx : x ∈ U) (hgx : g x ≠ 0)
    (hz : z ∈ U) : ∀ᶠ u in 𝓝[≠] z, g u ≠ 0 :=
  (hg z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h =>
    hgx (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz h hx)

end
