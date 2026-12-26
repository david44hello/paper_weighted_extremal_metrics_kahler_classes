/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.ConnectedComponents of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Irreducible
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import WeightedYTD.Library.TauCeti.Topology.Compactness.Compact
import WeightedYTD.Library.TauCeti.Topology.Connected.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Subpath

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Connected components

This file records general topological properties of connected components, and of the quotient of a
space by them.

## Main declarations

* `TauCeti.preconnectedSpace_iff_subsingleton_connectedComponents`: a space is preconnected
  exactly when it has at most one connected component.
* `ConnectedComponents.carrierIn`: the ambient carrier of a connected component of a subtype,
  together with its characterization, connectedness, and partition properties.
* `TauCeti.finite_connectedComponents_iff_finite_image_connectedComponentIn`: a subspace has
  finitely many components exactly when there are finitely many distinct ambient carriers.

* `ConnectedComponents.instMulActionOfContinuousConstSMul`: an action by continuous maps descends
  to connected components.
* `ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq`: points of a set lie in the same
  connected component of the subspace exactly when they have the same component in the set.
* `IsClopen.preimage_image_connectedComponentsMk`, `IsClopen.image_connectedComponentsMk`: a clopen
  set is saturated for the connected-components equivalence relation and has clopen image in
  `ConnectedComponents X`.
* `ConnectedComponents.clopensEquiv`: the clopen subsets of the space of connected components
  correspond to the clopen subsets of the space, by taking preimages.
* `ConnectedComponents.opens`: in a locally connected space, the connected component indexed by a
  point of the quotient, as an open set; these open sets are connected and partition the space.
* `IsPreconnected.eq_connectedComponent_of_isClopen`: a preconnected clopen set is the connected
  component of each of its points.
* `Homeomorph.image_connectedComponent`: a homeomorphism maps a connected component onto
  the connected component of the image point.
* `TauCeti.frontier_connectedComponentIn_subset_compl_interior` and
  `TauCeti.frontier_connectedComponentIn_subset_compl`: in a locally connected space, a connected
  component of a set has its frontier outside the interior of that set (hence in the complement of
  an open set).
* `TauCeti.encard_range_connectedComponentIn_le`: if every component of a set meets `A`, the
  number of distinct nonempty components is at most the cardinality of `A`.
* `TauCeti.frontier_connectedComponentIn_sdiff_subset_compl_interior_union_closure`,
  `TauCeti.frontier_connectedComponentIn_sdiff_subset_closure`,
  `IsOpen.frontier_connectedComponentIn_sdiff_subset_closure`, and
  `IsClosed.frontier_connectedComponentIn_sdiff_subset`: a connected component of `Ω \ K` has its
  frontier in `(interior Ω)ᶜ ∪ closure K` (hence in `closure K`, or in `K` for closed `K`, when
  its frontier lies in `interior Ω`).
* `IsOpen.exists_subset_forall_connectedComponentIn_inter_nonempty`: in a locally connected
  space, an open set `U ⊇ K` contains an open neighbourhood `U'` of `K` all of whose
  connected components meet `K`.
* `IsOpen.joinedIn_of_mem_connectedComponentIn`: in a locally path-connected space, a point of an
  open set is joined to each point of its component by a path inside that component.
* `IsPreconnected.connectedComponentIn_eq_of_closure_inter_subset`: a preconnected set which is
  closed in a set `F` and is the part of `F` in an open set is the connected component in `F` of
  each of its points.
* `Continuous.range_eq_connectedComponentIn_of_eq_inter`: a continuous image of a compact
  preconnected space that is relatively open in a set is a connected component of that set.
* `IsPreconnected.subset_connectedComponentIn_of_inter_closure_subset`: a preconnected set through
  a point of an open set `U` lies in the component of that point in `U`, as soon as it meets the
  closure of that component only inside `U`.
* `IsPreconnected.exists_mem_inter_closure_connectedComponentIn_sdiff`: a component of `U \ S`
  that is not all of a preconnected `U` has closure meeting `S ∩ U`.
* `Set.closure_connectedComponentIn_inter_self`: a component is closed relative to its set.
* `TauCeti.connectedComponent_eq_or_eq_of_forall_isClopen`: two points meeting every nonempty
  clopen set represent all connected components.
* `IsClosed.connectedComponentIn`: a connected component of a closed set is closed.
* `TauCeti.exists_isClopen_between_connectedComponent`: in a compact Hausdorff space, a clopen set
  sits between the connected component of a point and any open set containing it.
* `IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier`: in a locally compact Hausdorff
  space, a compact connected component of a closed set `F` has an open neighbourhood with compact
  closure whose frontier misses `F`.
* `Continuous.exists_isOpen_forall_isCompact_inter_preimage_singleton`: in a locally compact
  Hausdorff space, a compact connected component of a level of a continuous map has an open
  neighbourhood meeting every level in a compact set.
* `Topology.IsInducing.image_connectedComponentIn_preimage`: a connected component of `F`
  contained in the range of an inducing map `f` is the image of the connected component of the
  preimage of `F`, for instance in a subspace containing it.
* `Topology.IsInducing.preimage_connectedComponentIn`: for an inducing map into `F` whose range
  contains the connected component of `F` through `f y`, that component pulls back to the connected
  component of `y`.
* `TauCeti.isClopen_connectedComponentIn_compl`: a component of `X \ K` that starts outside a
  neighbourhood `L` of `K` and misses its frontier is clopen.
* `TauCeti.connectedComponentIn_compl_inter_frontier_nonempty`: in a preconnected, locally
  connected Hausdorff space, a component of `X \ L` with noncompact closure crosses the frontier of
  every compact neighbourhood of a nonempty closed `L`.
* `TauCeti.exists_finset_connectedComponentIn_compl_eq`: only finitely many components of `X \ K`
  cross the frontier of a compact neighbourhood of a closed set `K`.
* `TauCeti.connectedComponentIn_eq_of_lt`: a preconnected set on which a function stays on one
  side of a value it never takes is a connected component.
* `TauCeti.connectedComponentIn_compl_Icc_eq_Ioi`, `TauCeti.connectedComponentIn_compl_Icc_eq_Iio`:
  the components of the complement of a closed interval are the two open half-lines.
* `TauCeti.isPreconnected_compl_of_isPreconnected_frontier`: in a preconnected space, an open set
  with preconnected frontier has preconnected complement.
* `TauCeti.isPreconnected_compl_of_isDiscrete`: removing from a preconnected space a closed
  discrete set, each point of which has small connected punctured neighbourhoods, leaves it
  preconnected.
* `IsPreconnected.sdiff_of_isDiscrete`: relative version for removing a relatively closed discrete
  set from a preconnected subset `U`.
* `TauCeti.instT1SpaceConnectedComponents`: the connected-components quotient of any topological
  space is a T1 space.
* `TauCeti.connectedComponentsSigmaHomeomorph`: a space whose connected components form a
  discrete space, for example a locally connected space, is homeomorphic to the disjoint union of
  its connected components.
* `TauCeti.finite_connectedComponents_of_finite_irreducibleComponents`: finiteness of the
  irreducible components implies finiteness of the connected components.
* `Continuous.finite_connectedComponents_of_surjective`: a continuous surjection preserves
  finiteness of the connected-component quotient.
* `TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover`: each member of a finite pairwise
  disjoint closed cover is clopen.
* `TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ`: a space covered by finitely many
  pairwise disjoint closed connected sets has exactly as many connected components as sets.
* `TauCeti.connectedComponentIn_eq_of_natCard_eq_two`: if a set with exactly two connected
  components is split into two disjoint nonempty open sets, these are its components.
* `IsPreconnected.connectedComponentIn_union_eq_left`: a preconnected open set `u`, separated by a
  disjoint open set `v`, is a connected component of `u ∪ v`.
* `IsPreconnected.connectedComponentIn_iUnion_eq`: a preconnected member of a pairwise disjoint
  family of open sets is a connected component of their union.
* `ConnectedComponents.equivOfIsOpenOfIsConnected`: the connected components of a union of
  pairwise disjoint open connected sets are indexed by these sets.
* `TauCeti.locallyFinite_connectedComponentIn_iff`: the distinct nonempty connected components of
  `s` are locally finite if and only if every point has a neighborhood meeting only finitely many
  components.
* `LocallyFinite.finite_image_connectedComponentIn_of_isCompact`: if the distinct nonempty
  connected components of `s` are locally finite, only finitely many meet any compact set.
* `Set.Finite.isOpen_preimage_connectedComponentIn_inter`,
  `Set.Finite.connectedComponentIn_inter_mem_nhdsWithin`: when `s ∩ U` has finitely many connected
  components, each component is relatively open in `s` (for open `U`) and belongs to `𝓝[s] x` (for
  `U ∈ 𝓝 x`).

## Attribution

The `mk_eq_mk_iff_mem_connectedComponentIn`, `carrierIn`, and `subset_carrierIn` material is
adapted from `Mei/Topology/Connected/Adjacency.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.
-/

public section

open Function Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

namespace TauCeti

/-- Let `s` be a closed set and, for each `x ∈ s`, let `V x` be a neighbourhood of `x` whose
punctured version `V x \ {x}` avoids `s`. Removing `s` from an open set `w` and adjoining the
points `x ∈ s` with `V x \ {x} ⊆ w` gives an open set. -/
private theorem isOpen_sdiff_union_setOf {s : Set X} (hs : IsClosed s) {V : X → Set X}
    (hVn : ∀ x ∈ s, V x ∈ 𝓝 x) (hVs : ∀ x ∈ s, V x \ {x} ⊆ sᶜ) {w : Set X} (hw : IsOpen w) :
    IsOpen (w \ s ∪ {x | x ∈ s ∧ V x \ {x} ⊆ w}) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  rcases hy with hy | ⟨hys, hyw⟩
  · exact Filter.mem_of_superset ((hw.inter hs.isOpen_compl).mem_nhds hy) subset_union_left
  · refine Filter.mem_of_superset (hVn y hys) fun z hz ↦ ?_
    rcases eq_or_ne z y with rfl | hzy
    · exact Or.inr ⟨hys, hyw⟩
    · exact Or.inl ⟨hyw ⟨hz, hzy⟩, hVs y hys ⟨hz, hzy⟩⟩

/-- **Removing a closed discrete set keeps a space preconnected**, provided each removed point
has arbitrarily small neighbourhoods whose punctured versions are connected.

The hypothesis on the punctured neighbourhoods is what fails in `ℝ`, where removing `0`
disconnects the line. -/
theorem isPreconnected_compl_of_isDiscrete [PreconnectedSpace X] {s : Set X} (hs : IsClosed s)
    (hd : IsDiscrete s) (h : ∀ x ∈ s, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})) :
    IsPreconnected sᶜ := by
  have hV : ∀ x ∈ s, ∃ V ∈ 𝓝 x, V \ {x} ⊆ sᶜ ∧ IsConnected (V \ {x}) := by
    intro x hx
    obtain ⟨u, hu, hus⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hd x hx
    have hxu : x ∈ u := (hus.symm ▸ mem_singleton x : x ∈ u ∩ s).1
    obtain ⟨V, hV, hVu, hc⟩ := h x hx u (hu.mem_nhds hxu)
    refine ⟨V, hV, fun y hy hys ↦ hy.2 ?_, hc⟩
    simpa [← hus] using And.intro (hVu hy.1) hys
  choose! V hVn hVs hVc using hV
  -- The punctured neighbourhood of a removed point lies on one side of a separation of `sᶜ`;
  -- putting the point on that side separates the whole space, so one side is empty.
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  have hside (x : X) (hx : x ∈ s) : V x \ {x} ⊆ u ∨ V x \ {x} ⊆ v :=
    isPreconnected_iff_subset_of_disjoint.1 (hVc x hx).isPreconnected u v hu hv
      ((hVs x hx).trans hcov) (subset_empty_iff.1 <| hdisj ▸ inter_subset_inter_left _ (hVs x hx))
  have hnot (x : X) (hx : x ∈ s) (hxu : V x \ {x} ⊆ u) (hxv : V x \ {x} ⊆ v) : False := by
    obtain ⟨z, hz⟩ := (hVc x hx).nonempty
    exact (eq_empty_iff_forall_notMem.1 hdisj) z ⟨hVs x hx hz, hxu hz, hxv hz⟩
  -- Extending each side by the removed points whose punctured neighbourhood it contains
  -- separates the whole space.
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
    (isOpen_sdiff_union_setOf hs hVn hVs hu)
    (isOpen_sdiff_union_setOf hs hVn hVs hv)
    (fun y _ ↦ by
      by_cases hys : y ∈ s
      · exact (hside y hys).imp (fun h ↦ Or.inr ⟨hys, h⟩) fun h ↦ Or.inr ⟨hys, h⟩
      · exact (hcov hys).imp (fun h ↦ Or.inl ⟨h, hys⟩) fun h ↦ Or.inl ⟨h, hys⟩)
    (by
      refine eq_empty_iff_forall_notMem.2 fun y ⟨_, hyu, hyv⟩ ↦ ?_
      rcases hyu with hyu | hyu <;> rcases hyv with hyv | hyv
      · exact (eq_empty_iff_forall_notMem.1 hdisj) y ⟨hyu.2, hyu.1, hyv.1⟩
      · exact (hyu.2 hyv.1).elim
      · exact (hyv.2 hyu.1).elim
      · exact hnot y hyu.1 hyu.2 hyv.2) with h | h
  · exact Or.inl fun y hy ↦ ((h (mem_univ y)).resolve_right fun h' ↦ hy h'.1).1
  · exact Or.inr fun y hy ↦ ((h (mem_univ y)).resolve_right fun h' ↦ hy h'.1).1

/-- **Removing a relatively closed discrete set keeps a set preconnected**, provided each removed
point of `U` has arbitrarily small neighbourhoods in `U` whose punctured versions are connected. -/
theorem _root_.IsPreconnected.sdiff_of_isDiscrete {U s : Set X} (hUc : IsPreconnected U)
    (hs : IsClosed (Subtype.val ⁻¹' s : Set U)) (hd : IsDiscrete (Subtype.val ⁻¹' s : Set U))
    (h : ∀ x : U, x.val ∈ s → ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsConnected (V \ {x})) :
    IsPreconnected (U \ s) := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUc
  have hc : IsPreconnected (Subtype.val ⁻¹' s : Set U)ᶜ :=
    isPreconnected_compl_of_isDiscrete hs hd h
  have himage : Subtype.val '' (Subtype.val ⁻¹' s : Set U)ᶜ = U \ s := by
    rw [image_compl_preimage, Subtype.range_val]
  rw [← himage]
  exact hc.image _ continuous_subtypeVal.continuousOn

end TauCeti
