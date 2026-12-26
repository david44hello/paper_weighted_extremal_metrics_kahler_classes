/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.VectorBundle.Orientation.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Orientation.Basic
import Mathlib.Topology.LocallyConstant.Basic
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Orientation
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Trivialization
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Orientations of real vector bundles

An orientation of a real vector bundle `E → B` with finite-dimensional model fibre `F` is a choice
of an orientation of every fibre `E b` that varies continuously with `b`. Continuity is read in
local trivializations: a linear trivialization `e` identifies the fibre over each point of its base
set with `F`, so it reads a family of fibre orientations as a family of orientations of the single
space `F` (`Bundle.Trivialization.mapOrientation`), and the family is continuous when these
readings are locally constant.

A `TauCeti.VectorBundleOrientation F E ι` asks for this in the preferred trivialization at every
point. When `ι` has cardinality the rank of the bundle, the coordinate changes between arbitrary
linear trivializations have continuous, nowhere-vanishing determinants, so local constancy in one
linear trivialization implies it in every other
(`Bundle.Trivialization.eventually_mapOrientation_eq_of_eventually`): in particular, an orientation
is locally constant in every trivialization of the atlas
(`TauCeti.VectorBundleOrientation.eventually_mapOrientation_eq`), and conversely it suffices to
check local constancy in any chosen trivializations of the atlas
(`TauCeti.VectorBundleOrientation.ofEventually`).

An orientation of a plane bundle (`ι = Fin 2`) is the data on which the Euler class of the bundle
in `H²(B; ℤ)` depends, the opposite orientation giving the opposite class. Over a preconnected
base an orientation is determined by its value at a single point: two orientations either agree
or are opposite (`TauCeti.VectorBundleOrientation.eq_or_eq_neg`). The trivial bundle `B × F`
carries the constant orientations (`TauCeti.VectorBundleOrientation.trivial`), and over a
preconnected base these are all of its orientations
(`TauCeti.VectorBundleOrientation.eq_trivial`).

## Main definitions

* `Bundle.Trivialization.mapOrientation`: an orientation of a fibre, read in a trivialization as
  an orientation of the model fibre.
* `TauCeti.VectorBundleOrientation F E ι`: an orientation of the vector bundle `E`.
* `TauCeti.VectorBundleOrientation.ofEventually`: an orientation from local constancy in chosen
  trivializations of the atlas.
* `TauCeti.VectorBundleOrientation.trivial`: the constant orientations of a trivial bundle.
* `TauCeti.VectorBundleOrientation.pullback`: the pullback of an orientation along a continuous
  map of bases.
* `TauCeti.VectorBundleOrientation.reindex`: an orientation reindexed along an equivalence of
  index types.
* `TauCeti.VectorBundleOrientation.positive`: the positive orientation of a bundle oriented by an
  empty index type, such as a bundle of rank zero.

## Main results

* `TauCeti.VectorBundleOrientation.eventually_mapOrientation_eq`: an orientation is locally
  constant when read in any trivialization of the atlas.
* `TauCeti.VectorBundleOrientation.mapOrientation_eq_of_isPreconnected`: on a preconnected part of
  the base set of such a trivialization, it reads as a single orientation of the model fibre.
* `TauCeti.VectorBundleOrientation.isEmpty_of_det_coordChangeL_pos_of_neg`: a bundle with two
  such trivializations over preconnected sets, whose coordinate change has positive determinant at
  one common point and negative determinant at another, is not orientable.
* `TauCeti.VectorBundleOrientation.eq_or_eq_neg`: over a preconnected base, two orientations of
  a bundle are equal or opposite.
* `TauCeti.VectorBundleOrientation.eq_trivial`: over a preconnected base, every orientation of a
  trivial bundle is constant.
* `TauCeti.VectorBundleOrientation.isClopen_setOf_eq_positiveOrientation`: an orientation indexed
  by an empty type is positive or negative at every point
  (`TauCeti.VectorBundleOrientation.eq_positiveOrientation_or_eq_neg`), and positive on a clopen
  set.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (oriented vector bundles and the Euler class).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Topology

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] (ι : Type*)

namespace Bundle.Trivialization

/-- An orientation of the fibre over a point `b` of the base set of a linear trivialization `e`,
read as an orientation of the model fibre: its transport along the linear equivalence `E b ≃ F`
given by `e`. -/
def mapOrientation (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    Orientation ℝ (E b) ι ≃ Orientation ℝ F ι :=
  Orientation.map ι (e.linearEquivAt ℝ b hb)

variable {ι}

-- Keep this lemma for explicit rewriting: a simp attribute unfolds the left-hand side of
-- `mapOrientation_neg`, making that simp lemma fail the `simpNF` linter.
theorem mapOrientation_apply (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι hb o = Orientation.map ι (e.linearEquivAt ℝ b hb) o :=
  (rfl)

@[simp]
theorem mapOrientation_neg (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι hb (-o) = -e.mapOrientation ι hb o :=
  Module.Ray.map_neg _ o

/-- Reading a fibre orientation in a second trivialization applies the coordinate change to its
reading in the first. -/
theorem mapOrientation_eq_map_coordChangeL (e e' : Trivialization F (π F E)) [e.IsLinear ℝ]
    [e'.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (o : Orientation ℝ (E b) ι) :
    e'.mapOrientation ι hb' o =
      Orientation.map ι (e.coordChangeL ℝ e' b).toLinearEquiv (e.mapOrientation ι hb o) := by
  have hcomp : (e.linearEquivAt ℝ b hb).trans (e.coordChangeL ℝ e' b).toLinearEquiv =
      e'.linearEquivAt ℝ b hb' := by
    rw [coe_coordChangeL' e e' ⟨hb, hb'⟩]
    calc
      _ = ((e.linearEquivAt ℝ b hb).trans (e.linearEquivAt ℝ b hb).symm).trans
          (e'.linearEquivAt ℝ b hb') := (LinearEquiv.trans_assoc _ _ _).symm
      _ = _ := by rw [LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]
  simp only [mapOrientation_apply, ← Orientation.map_trans, hcomp]

variable [Fintype ι]

/-- The fibre orientations read as a fixed orientation `o` of the model fibre in one linear
trivialization `e` are locally constant when read in any other linear trivialization `e'`, provided
`ι` has cardinality the rank of the bundle. -/
theorem eventually_mapOrientation_symm_eq (hι : Fintype.card ι = finrank ℝ F)
    (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) (o : Orientation ℝ F ι) :
    ∀ᶠ x in 𝓝 b, ∀ (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet),
      e'.mapOrientation ι hx' ((e.mapOrientation ι hx).symm o) =
        e'.mapOrientation ι hb' ((e.mapOrientation ι hb).symm o) := by
  have hmem : e.baseSet ∩ e'.baseSet ∈ 𝓝 b :=
    (e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hb, hb'⟩
  filter_upwards [Orientation.eventually_map_eq_map_of_continuousAt hι o
      (f₀ := e.coordChangeL ℝ e' b) (L := fun x ↦ (e.coordChangeL ℝ e' x : F →L[ℝ] F))
      (fun _ ↦ (e.continuousOn_coordChangeL ℝ e').continuousAt hmem) rfl] with x hx hxe hxe'
  rw [mapOrientation_eq_map_coordChangeL e e' hxe hxe', Equiv.apply_symm_apply,
    mapOrientation_eq_map_coordChangeL e e' hb hb', Equiv.apply_symm_apply]
  exact hx (e.coordChangeL ℝ e' x) rfl

/-- If a family of fibre orientations is locally constant near `b` when read in one linear
trivialization, then it is locally constant near `b` when read in any other, provided `ι` has
cardinality the rank of the bundle: the coordinate change has continuous nonvanishing
determinant, whose sign is therefore locally constant. -/
theorem eventually_mapOrientation_eq_of_eventually (hι : Fintype.card ι = finrank ℝ F)
    (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
    {o : ∀ b, Orientation ℝ (E b) ι} {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (h : ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e.baseSet,
      e.mapOrientation ι hx (o x) = e.mapOrientation ι hb (o b)) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e'.baseSet,
      e'.mapOrientation ι hx (o x) = e'.mapOrientation ι hb' (o b) := by
  have hmem : e.baseSet ∈ 𝓝 b := e.open_baseSet.mem_nhds hb
  filter_upwards [h, hmem, e.eventually_mapOrientation_symm_eq hι e' hb hb'
    (e.mapOrientation ι hb (o b))] with x hx hxe hsymm hx'
  have hsymm' := hsymm hxe hx'
  rw [Equiv.symm_apply_apply, ← hx hxe, Equiv.symm_apply_apply] at hsymm'
  exact hsymm'

end Bundle.Trivialization

namespace TauCeti

variable (F E) [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- An orientation of the real vector bundle `E` with model fibre `F`, indexed by `ι`: an
orientation of every fibre, such that near each point `b` the orientations of the fibres, read in
the preferred trivialization at `b`, all agree with that of the fibre over `b`. This is meaningful
when `ι` has cardinality the rank of the bundle; it is the condition that the fibre orientations
vary continuously with the base point. -/
structure VectorBundleOrientation where
  /-- The orientation of the fibre over each point. -/
  toFun : ∀ b, Orientation ℝ (E b) ι
  /-- The fibre orientations are locally constant in the preferred trivializations. -/
  eventually_mapOrientation_eq' : ∀ b, ∀ᶠ x in 𝓝 b,
    ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (toFun x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (toFun b)

namespace VectorBundleOrientation

variable {F E ι}

instance : DFunLike (VectorBundleOrientation F E ι) B (fun b ↦ Orientation ℝ (E b) ι) where
  coe := toFun
  coe_injective o o' h := by cases o; cases o'; congr

@[simp]
theorem coe_mk (o : ∀ b, Orientation ℝ (E b) ι) (ho) :
    ⇑(⟨o, ho⟩ : VectorBundleOrientation F E ι) = o :=
  rfl

@[ext]
theorem ext {o o' : VectorBundleOrientation F E ι} (h : ∀ b, o b = o' b) : o = o' :=
  DFunLike.ext _ _ h

section Fintype

variable [Fintype ι]

/-- An orientation is locally constant when read in any trivialization of the atlas. -/
theorem eventually_mapOrientation_eq (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    {b : B} (hb : b ∈ e.baseSet) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e.baseSet, e.mapOrientation ι hx (o x) = e.mapOrientation ι hb (o b) :=
  (trivializationAt F E b).eventually_mapOrientation_eq_of_eventually hι e
    (FiberBundle.mem_baseSet_trivializationAt' b) hb (o.eventually_mapOrientation_eq' b)

/-- An orientation of the bundle from fibre orientations that are locally constant near each
point `b` when read in some trivialization `e b` of the atlas whose base set contains `b`. -/
def ofEventually (hι : Fintype.card ι = finrank ℝ F) (o : ∀ b, Orientation ℝ (E b) ι)
    (e : B → Trivialization F (π F E)) [∀ b, MemTrivializationAtlas (e b)]
    (he : ∀ b, b ∈ (e b).baseSet)
    (ho : ∀ b, ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ (e b).baseSet,
      (e b).mapOrientation ι hx (o x) = (e b).mapOrientation ι (he b) (o b)) :
    VectorBundleOrientation F E ι where
  toFun := o
  eventually_mapOrientation_eq' b :=
    (e b).eventually_mapOrientation_eq_of_eventually hι (trivializationAt F E b) (he b)
      (FiberBundle.mem_baseSet_trivializationAt' b) (ho b)

@[simp]
theorem coe_ofEventually (hι : Fintype.card ι = finrank ℝ F) (o : ∀ b, Orientation ℝ (E b) ι)
    (e : B → Trivialization F (π F E)) [∀ b, MemTrivializationAtlas (e b)]
    (he : ∀ b, b ∈ (e b).baseSet) (ho) : ⇑(ofEventually hι o e he ho) = o :=
  (rfl)

end Fintype

end VectorBundleOrientation

end TauCeti
