/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Gluing of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Sets.Opens
public import WeightedYTD.Library.TauCeti.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Gluing functions from local pieces

Functions prescribed on a sequence of measurable sets, which agree almost everywhere on the
pairwise intersections, come from a single function. This is the step which glues local limits,
obtained on each member of a compact exhaustion, into one function, as in the diagonal argument
for sequential compactness in `Lᵖ_loc`.

When the functions need not agree on overlaps, one can still choose between them measurably: a
countable family of measurable functions, each with a measurable set, has a measurable selector on
the union of the sets, whose value at each point is that of a function whose set contains the point.

In a second-countable space, a property holding almost everywhere on each member of an open cover
of a set holds almost everywhere on that set, even if the cover is uncountable: Mathlib's
`TopologicalSpace.isOpen_iUnion_countable` extracts a countable subcover. Likewise, continuous
local representatives of one function on the neighbourhoods of a Lindelöf set agree on overlaps and
glue to one representative on the set.

Pieces that are continuous up to the boundary are determined by their almost-everywhere values:
for a measure charging every nonempty open set, two functions continuous on `closure U ∩ V`, for
open `U` and `V`, which agree almost everywhere on `U ∩ V` agree on `closure U ∩ V`
(`IsOpen.eqOn_closure_inter_of_ae_eq`). Consequently bounded Hölder functions on the balls of a
cover of a compact closure `closure U`, each agreeing almost everywhere on `U` with one function
`F`, glue along a finite subcover to a single bounded Hölder function on `closure U`. Its constant
depends only on `U`, the radii and weights of the cover and the exponent, so it is uniform over all
such families of pieces. This is the step that assembles local regularity estimates, in the
interior and up to the boundary, into global ones.

## Main results

* `TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter`: functions on a sequence of
  measurable sets which agree almost everywhere on the pairwise intersections glue to a single
  function. The functions may be dependent, such as sections of a bundle.
* `TauCeti.exists_measurable_eq_of_mem_iUnion`: a countable family of measurable functions on
  measurable sets has a measurable selector on the union of the sets, with no compatibility required
  on overlaps.
* `TauCeti.exists_ae_eq_restrict_iSup_of_local`: fields characterized by a local property on
  the members of an open cover glue to one field on the union.
* `TauCeti.ae_restrict_of_subset_iUnion_isOpen`: almost-everywhere statements on the members of an
  open cover hold almost everywhere on the covered set.
* `IsLindelof.exists_ae_eq_and_eqOn_of_forall_ae_eq_continuousOn`: continuous local
  representatives of a function near the points of a Lindelöf set glue to a single representative
  agreeing with each of them on its domain within the set.
* `IsOpen.exists_holderOnWith_closure_of_forall_ae_eq`: Hölder functions on the balls of a cover
  of a compact closure `closure U`, each agreeing almost everywhere on `U` with one function `F`,
  glue to a single Hölder function on `closure U`, with a constant uniform over all such pieces.
  This is how local regularity estimates up to the boundary assemble into a global one.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Filter Metric Set
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Continuous local representatives glue.** Let `μ` charge every nonempty open set, and let
every point `x` of a Lindelöf set `s` have an open neighbourhood `U x` on which `f` agrees
`μ`-almost everywhere with a function `g x` continuous on `U x`. Then a single function agrees
with every `g x` on `U x ∩ s`, and with `f` almost everywhere. -/
theorem _root_.IsLindelof.exists_ae_eq_and_eqOn_of_forall_ae_eq_continuousOn
    [TopologicalSpace X] [μ.IsOpenPosMeasure] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : IsLindelof s) {f : X → Y} {U : X → Set X} {g : X → X → Y}
    (hU : ∀ x ∈ s, IsOpen (U x)) (hxU : ∀ x ∈ s, x ∈ U x)
    (hg : ∀ x ∈ s, ContinuousOn (g x) (U x)) (hfg : ∀ x ∈ s, f =ᵐ[μ.restrict (U x)] g x) :
    ∃ G : X → Y, f =ᵐ[μ] G ∧ ∀ x ∈ s, EqOn G (g x) (U x ∩ s) := by
  classical
  -- Two local representatives are continuous and agree almost everywhere on the overlap of their
  -- domains, hence agree everywhere there.
  have hgg : ∀ x ∈ s, ∀ y ∈ s, EqOn (g x) (g y) (U x ∩ U y) := fun x hx y hy ↦ by
    have hfx : f =ᵐ[μ.restrict (U x ∩ U y)] g x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfg x hx)
    have hfy : f =ᵐ[μ.restrict (U x ∩ U y)] g y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfg y hy)
    exact Measure.eqOn_open_of_ae_eq (hfx.symm.trans hfy) ((hU x hx).inter (hU y hy))
      ((hg x hx).mono inter_subset_left) ((hg y hy).mono inter_subset_right)
  -- At a point of `s` take the value of its own representative; outside `s` keep `f`.
  let G : X → Y := fun y ↦ if y ∈ s then g y y else f y
  have hG : ∀ x ∈ s, EqOn G (g x) (U x ∩ s) := fun x hx y hy ↦ by
    simp only [G, hy.2, ↓reduceIte]
    exact hgg y hy.2 x hx ⟨hxU y hy.2, hy.1⟩
  refine ⟨G, ae_iff.2 ?_, hG⟩
  -- Countably many of the neighbourhoods cover `s`, where all disagreement of `f` and `G` lies.
  obtain ⟨t, htc, hts, hst⟩ :=
    hs.elim_nhds_subcover U fun x hx ↦ (hU x hx).mem_nhds (hxU x hx)
  have hsub : {y | ¬f y = G y} ⊆ ⋃ x ∈ t, {y | ¬f y = g x y} ∩ U x := fun y hy ↦ by
    have hys : y ∈ s := by
      by_contra h
      exact hy (by simp only [G, h, ↓reduceIte])
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.1 (hst hys)
    exact mem_iUnion₂.2 ⟨x, hxt, fun h ↦ hy (h.trans (hG x (hts x hxt) ⟨hyU, hys⟩).symm), hyU⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff htc).2 fun x hx ↦ ?_)
  exact nonpos_iff_eq_zero.1
    ((Measure.le_restrict_apply _ _).trans (ae_iff.1 (hfg x (hts x hx))).le)

end TauCeti
