/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Connected.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Preconnected sets: disjoint open covers and compact injective images

A preconnected set covered by a family of pairwise disjoint open sets lies in each member of the
family that it meets. This is the form in which connectedness is used to show that a region
contained in a union of disjoint open cells lies in a single cell.

A preconnected set meeting an open parametrized image lies in that image when it admits
continuous coordinates which are a left inverse of the parametrization
(`IsPreconnected.subset_image_of_leftInvOn`).

Dually, when a preconnected set is the union of a locally finite family of closed sets, any two
nonempty members are joined by a chain of members in which consecutive sets meet
(`IsPreconnected.transGen_of_iUnion_of_isClosed`). For instance, the irreducible components of a
connected Noetherian space form a connected intersection graph. Conversely, for nonempty closed
preconnected members, the union is preconnected exactly when the members form a connected
intersection graph (`TauCeti.isPreconnected_iUnion_iff_reflTransGen`). Likewise, open sets
covering a preconnected set and each meeting it are joined by chains of members overlapping inside
the set (`IsPreconnected.reflTransGen_of_subset_biUnion`). The preimage of a connected subset of
the range of a closed continuous map with preconnected fibres is connected
(`IsClosedMap.isConnected_preimage`). The fibres `V ∩ f ⁻¹' {v}` of a map in a set
`V` are all preconnected once those over points of `f '' V` are, the others being empty
(`TauCeti.isPreconnected_inter_preimage_singleton_of_forall_mem_image`).

The same principle selects a limit: a function which tends to a finite subset of a Hausdorff
space along a filter in which arbitrarily small sets have preconnected images tends to a single
point of that subset (`Filter.Tendsto.exists_mem_tendsto_nhds`). For instance, near a point
whose punctured neighbourhoods are connected, a continuous function approaching a finite set
chooses one of its points.

An open set is not preconnected exactly when it is the union of two disjoint nonempty open sets
(`IsOpen.not_isPreconnected_iff`), as for clopen sets in Mathlib.

For `f` continuously mapping a preconnected set `s` into `u`, with `x ∈ s` and
`t ∈ closure s` at which `f` is continuous within `s`, `f t` lies in the closure of
`connectedComponentIn u (f x)` (`IsPreconnected.mem_closure_connectedComponentIn`).

A continuous injection on a compact set into a Hausdorff space is a closed embedding of that set,
so preconnectedness of the image is equivalent to preconnectedness of the set
(`IsCompact.isPreconnected_image_iff_of_injOn`). An inducing map, such as the inclusion of a
subspace, reflects connectedness of images (`Topology.IsInducing.isConnected_image`).

A continuous function on a preconnected set that is locally constant near each point where it
takes a given value `f z`, for some `z` in the set, is constant
(`IsPreconnected.eqOn_const_of_eventually_eq`). This is how a strong maximum principle spreads
from a neighbourhood of a maximum point to the whole domain. In the same way, a map continuous on
a preconnected set `U` which, at each point sent into a closed set `D`, either maps a whole
neighbourhood into `D` or sends all other nearby points outside `D`, maps all of `U` into `D` as
soon as it maps a neighbourhood of one point into `D`
(`IsPreconnected.mapsTo_of_eventually_mem`); otherwise the points sent into `D` are isolated
(`IsPreconnected.eventually_notMem_of_exists_notMem`). This is the shape of the identity theorem
for the zero set of a holomorphic function.

The same open-and-closed argument gives unique continuation for a dependent function `s` on a
connected space with values in types with a zero, such as a section of a bundle: `s` vanishes
identically as soon as it vanishes near one point, provided every point has a neighbourhood `N` on
which vanishing near one point of `N` forces vanishing on all of `N`
(`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_mem_nhds`). This is the case when near every
point `s` either vanishes identically or has no zero other than that point
(`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_eventually`). No continuity is needed: the set
of points near which `s` vanishes is open and closed.

In a `T₁` space, the connected component `connectedComponentIn s x` of a point isolated in `s` is
the point itself (`TauCeti.connectedComponentIn_eq_singleton`): the component is covered by the
open sets `{x}ᶜ` and a neighbourhood of `x` meeting `s` only at `x`, whose intersection misses `s`.

A closed subset can be deleted from a preconnected set when it has an open neighborhood
inside the set with preconnected remainder (`IsPreconnected.sdiff_of_isPreconnected_sdiff`).
The finite-family form permits overlapping neighborhoods provided each avoids the other deleted
sets (`IsPreconnected.sdiff_biUnion_of_isPreconnected_sdiff`).

## Attribution

The closure lemma is adapted from `Mei/Topology/Connected/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.
-/

public section

open Filter Function Set Topology

variable {α ι : Type*} [TopologicalSpace α]

namespace TauCeti

/-- **Chains of overlaps in a connected open cover.** If the union of the open sets `V i`, `i ∈ t`,
is preconnected, every nonempty `V j` is joined to a nonempty piece `V i₀` by a chain of pairwise
overlapping pieces. -/
theorem reflTransGen_inter_nonempty_of_isOpen_cover {t : Set ι} {V : ι → Set α}
    (hU : IsPreconnected (⋃ i ∈ t, V i)) (hV : ∀ i ∈ t, IsOpen (V i))
    {i₀ : ι} (hi₀ : i₀ ∈ t) (hVi₀ : (V i₀).Nonempty) {j : ι} (hj : j ∈ t)
    (hVj : (V j).Nonempty) :
    Relation.ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (V i ∩ V j).Nonempty) i₀ j := by
  have hU' : IsPreconnected (⋃ k : t, V k) := by
    convert hU using 1
    ext
    simp
  exact (hU'.transGen_of_iUnion (fun k ↦ hV k k.property) ⟨i₀, hi₀⟩ ⟨j, hj⟩
    hVi₀ hVj).to_reflTransGen.lift Subtype.val (fun k l hkl ↦ ⟨k.property, l.property, hkl⟩)

end TauCeti

