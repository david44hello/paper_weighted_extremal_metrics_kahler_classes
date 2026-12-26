/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.EMetricSpace.Lipschitz of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Lipschitz maps from extended metric spaces

This file gives a real-valued Lipschitz estimate for the extended distance from a fixed point,
records non-expansiveness (`edist` contraction) of `ENNReal.toReal` and `ENNReal.ofReal`
(`ENNReal.edist_toReal_le`, `ENNReal.edist_ofReal_le`; stated directly in terms of `edist` because
`ℝ≥0∞` carries `WeakEMetricSpace` rather than `PseudoEMetricSpace`), shows that the inclusion of a
subset into a larger subset is `1`-Lipschitz, shows that a binary operation whose extended
distances are bounded by the sum of those of its arguments is `2`-Lipschitz on the product
(`LipschitzWith.uncurry_of_edist_le_add`), records that a map Lipschitz on a set is locally
Lipschitz on that set (`LipschitzOnWith.locallyLipschitzOn`), covers any separable set on which a
map is locally Lipschitz by countably many open sets on whose intersections with the set the map is
Lipschitz (`LocallyLipschitzOn.exists_open_cover_lipschitzOnWith`), and shows
(`LocallyLipschitzOn.comp`), also for outer maps locally Lipschitz only on a set containing the
image, that composing a function locally Lipschitz on a set with a locally Lipschitz map keeps it
locally Lipschitz on that set.

`LipschitzWith.pi` assembles maps into a finite product with the sup extended metric from a
common coordinate bound, and `LipschitzWith.piMap` applies this bound to `Pi.map`.

`LipschitzOnWith.closure_of_continuousWithinAt` extends a Lipschitz bound to the closure when
continuity is supplied only at the added points. `LipschitzOnWith.Icc_of_Ico` specializes this
to a half-open real interval. `LipschitzOnWith.edist_apply_min_le` controls a backward time clamp.

The declaration `TauCeti.lipschitzWith_toReal_edist` and its proof follow
[Mathlib pull request #41839](https://github.com/leanprover-community/mathlib4/pull/41839),
available under Apache 2.0.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-- If `f` is locally Lipschitz on a separable set `s` in an extended pseudometric space (for
instance any set in a second-countable space, by `TopologicalSpace.IsSeparable.of_separableSpace`),
then `s` can be covered by countably many open sets `U n` such that `f` is Lipschitz on each
`s ∩ U n`. -/
theorem LocallyLipschitzOn.exists_open_cover_lipschitzOnWith {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {s : Set α} {f : α → β} (hf : LocallyLipschitzOn s f) (hs : TopologicalSpace.IsSeparable s) :
    ∃ (U : ℕ → Set α) (K : ℕ → ℝ≥0),
      (∀ n, IsOpen (U n)) ∧ s ⊆ ⋃ n, U n ∧ ∀ n, LipschitzOnWith (K n) f (s ∩ U n) := by
  -- The open sets on which `f` is Lipschitz on their intersection with `s`, each with a
  -- Lipschitz constant; the empty set shows that this index type is nonempty.
  let ι := {p : Set α × ℝ≥0 // IsOpen p.1 ∧ LipschitzOnWith p.2 f (s ∩ p.1)}
  have : Nonempty ι := ⟨⟨(∅, 0), isOpen_empty, by simp⟩⟩
  have hcov : s ⊆ ⋃ i : ι, i.val.1 := fun x hx ↦ by
    obtain ⟨K, t, ht, hK⟩ := hf hx
    obtain ⟨U, hU, hxU, hUt⟩ := mem_nhdsWithin.1 ht
    exact mem_iUnion.2 ⟨⟨(U, K), hU, hK.mono fun y hy ↦ hUt ⟨hy.2, hy.1⟩⟩, hxU⟩
  -- A separable set is Lindelöf, since its subtype is second countable.
  have : SecondCountableTopology s := hs.secondCountableTopology
  obtain ⟨g, hg⟩ := (isLindelof_iff_lindelofSpace.2 inferInstance).indexed_countable_subcover
    (fun i : ι ↦ i.val.1) (fun i ↦ i.property.1) hcov
  exact ⟨fun n ↦ (g n).val.1, fun n ↦ (g n).val.2, fun n ↦ (g n).property.1, hg,
    fun n ↦ (g n).property.2⟩


