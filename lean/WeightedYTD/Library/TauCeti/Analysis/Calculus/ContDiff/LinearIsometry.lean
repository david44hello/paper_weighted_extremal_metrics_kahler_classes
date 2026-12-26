/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.ContDiff.LinearIsometry of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smoothness through a closed linear isometric inclusion

For finite orders and `∞`, smoothness can be checked after composing with a linear
isometry whose range is closed. Derivatives remain in the closed range and hence lift,
with their norms and continuity preserved. This gives the smooth alternating-map
pullback needed for differential-form coordinate changes without a characteristic
restriction. The analytic order `ω` is not covered by this criterion.

The main result `LinearIsometry.comp_contDiffOn_iff` states this criterion for `ContDiffOn` on
sets of unique differentiability, and `LinearIsometry.comp_contDiff_iff` is its global case.
`LinearIsometry.comp_contDiffWithinAt_iff` is the pointwise version at a point of a set of unique
differentiability, the form used in manifold charts, and `LinearIsometry.comp_contDiffAt_iff` is
its case on the whole space. `ContDiffOn.of_subtypeVal_comp`, `ContDiff.of_subtypeVal_comp`,
`ContDiffWithinAt.of_subtypeVal_comp` and `ContDiffAt.of_subtypeVal_comp` specialize these
criteria to maps into a closed submodule through `Subtype.val`.
-/

public section

open Filter Set
open scoped Topology ContDiff
noncomputable section
variable {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A closed linear isometric inclusion reflects finite-order and infinite-order smoothness
on sets of unique differentiability. -/
theorem LinearIsometry.comp_contDiffOn_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {s : Set D} (hs : UniqueDiffOn 𝕜 s) {n : ℕ∞} :
    ContDiffOn 𝕜 n (i ∘ f) s ↔ ContDiffOn 𝕜 n f s := by
  constructor
  · intro hf
    have hq := hf.ftaylorSeriesWithin hs
    obtain ⟨_, hp⟩ := i.exists_hasFTaylorSeriesUpToOn_of_comp hq fun m hm x hx v ↦
      hq.apply_mem_of_mapsTo (S := i.toLinearMap.range) hs hi
        (fun y _ ↦ ⟨f y, rfl⟩) m hm hx v
    exact hp.contDiffOn
  · intro hf
    exact i.contDiff.comp_contDiffOn hf

/-- For finite orders and `∞`, a closed linear isometric inclusion reflects smoothness.
No completeness assumption is needed. -/
theorem LinearIsometry.comp_contDiff_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {n : ℕ∞} :
    ContDiff 𝕜 n (i ∘ f) ↔ ContDiff 𝕜 n f := by
  simpa only [contDiffOn_univ] using
    i.comp_contDiffOn_iff (f := f) (n := n) hi uniqueDiffOn_univ


