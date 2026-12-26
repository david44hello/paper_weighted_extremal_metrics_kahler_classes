/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
-- Shortened copy of the module TauCeti.Dynamics.Ergodic.MeasurePreserving of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.SuccPred.IntervalSucc

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Restriction, gluing, finiteness, trimming and fixed points of measure-preserving maps

## Main results

* `MeasureTheory.MeasurePreserving.restrict_of_preimage_eq` and
  `MeasureTheory.MeasurePreserving.symm_restrict_of_preimage_eq` — a measure-preserving map, and
  the inverse of a measure-preserving measurable equivalence, preserve the measures restricted to
  `t = f ⁻¹' s` and `s`.
* `MeasureTheory.MeasurePreserving.isFiniteMeasure` — a finite source measure makes the target of
  a measure-preserving map finite.
* `MeasureTheory.MeasurePreserving.trim_comap` — a measure-preserving map preserves the measures
  trimmed to a target sub-σ-algebra and its pullback on the source.
* `MeasureTheory.MeasurePreserving.preimage_ae_eq_preimage_iff` — a measure-preserving map
  identifies almost-everywhere equality of null-measurable sets with that of their preimages.
* `MeasureTheory.MeasurePreserving.comp_ae_eq_comp_iff` — a measure-preserving measurable
  equivalence identifies almost-everywhere equality of functions with that of their compositions
  with it.
* `MeasureTheory.MeasurePreserving.piecewise` — gluing two measure-preserving maps `f` and `g`
  along a set `s` preserves the measure when both pull a measurable set back to `s`; for
  instance, swapping the coordinates of a product `μ.prod μ` exactly off a swap-invariant set.
* `MeasureTheory.MeasurePreserving.of_countable_fibers` — gluing measure-preserving maps between
  corresponding fibers of measurable countable-valued index maps preserves the measure.
* `MeasureTheory.MeasurePreserving.isFixedPt_of_strictMono` — a strictly increasing map of a
  densely ordered space preserving a locally finite measure of full support fixes every point
  between two of its fixed points.
-/

public section

namespace MeasureTheory.MeasurePreserving

variable {α β : Type*} {m : MeasurableSpace β}
  [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f g : α → β}

/-- If `t = f ⁻¹' s` for a measurable `s`, a measure-preserving `f` is measure-preserving between
the restrictions of the measures to `t` and to `s`. -/
theorem restrict_of_preimage_eq (hf : MeasurePreserving f μ ν) {s : Set β} {t : Set α}
    (hs : MeasurableSet s) (hts : t = f ⁻¹' s) :
    MeasurePreserving f (μ.restrict t) (ν.restrict s) :=
  hts ▸ hf.restrict_preimage hs

end MeasureTheory.MeasurePreserving
