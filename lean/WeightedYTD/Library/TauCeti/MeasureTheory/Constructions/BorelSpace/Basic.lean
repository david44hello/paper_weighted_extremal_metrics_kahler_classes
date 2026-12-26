/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Constructions.BorelSpace.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.LocallyPathConnected

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Borel measurability and proper pushforwards

For an inducing map `f : α → β` between Borel spaces, the Borel σ-algebra of `α` is the
pullback of the Borel σ-algebra of `β` along `f`. Hence a map `g` into `α` is measurable exactly
when `f ∘ g` is. Unlike `MeasurableEmbedding.measurable_comp_iff`, this needs no measurability
of the range of `f`: a topological embedding with non-measurable range still detects
measurability of maps into its domain.

The units of a topological group with zero with continuous inversion embed into it, so the
measurable structure that Mathlib puts on them, pulled back along `Units.val`, is their Borel
structure. For any measurable structure with measurable singletons on a group with zero,
`Units.val` is a measurable embedding, since its range is the complement of `0`.

Pushforward along a proper map preserves finiteness on compact sets. In particular,
proper embeddings and translations can transport locally finite measures.

A local homeomorphism out of a Lindelöf space maps measurable sets to measurable sets: the image
is a countable union of images under open embeddings of chart domains. If it is surjective, a map
out of its codomain is therefore measurable exactly when its composite with it is, and it has
a measurable section, given over the target of each of countably many charts by the inverse chart.

In a monoid with zero whose units form an open subspace with continuous inversion (`IsOpenUnits`),
`Ring.inverse` is Borel measurable, being continuous on the open set of units and zero outside.

## Main results

* `ContinuousOn.measurableSet_preimage_inter`
* `Topology.IsInducing.comap_borel`
* `Topology.IsInducing.measurable_comp_iff`
* `Units.borelSpace₀`
* `Units.measurableEmbedding_val₀`
* `IsLocalHomeomorph.measurableSet_image`
* `IsLocalHomeomorph.measurable_comp_iff`
* `IsLocalHomeomorph.exists_measurable_rightInverse`
* `IsOpenUnits.measurable_ringInverse`
* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_of_isProperMap`
-/

public section

open _root_.MeasureTheory Topology

/-- The preimage of a measurable set under a map continuous on a measurable carrier is
measurable after intersecting with that carrier. -/
theorem ContinuousOn.measurableSet_preimage_inter {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} {s : Set X} {A : Set Y} (hc : ContinuousOn f s)
    (hs : MeasurableSet s) (hA : MeasurableSet A) : MeasurableSet (f ⁻¹' A ∩ s) := by
  rw [Set.inter_comm, ← Subtype.image_preimage_coe]
  apply (MeasurableEmbedding.subtypeVal hs).measurableSet_image.mpr
  rw [← Set.preimage_comp, ← Set.domRestrict_eq]
  exact hc.domRestrict.measurable hA


