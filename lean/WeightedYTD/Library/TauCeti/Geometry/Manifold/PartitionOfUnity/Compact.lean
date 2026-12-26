/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.PartitionOfUnity.Compact of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.PartitionOfUnity.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Monoid
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import WeightedYTD.Library.TauCeti.Geometry.Manifold.BumpFunction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smooth cutoff functions and finite partitions of unity on compact sets

On a Hausdorff manifold modelled on a finite-dimensional real space, a compact set `K` inside an
open set `W` has a smooth cutoff function: a smooth `σ : M → [0, 1]`, equal to `1` on a
neighbourhood of `K`, whose support is a compact subset of `W`
(`IsCompact.exists_contMDiff_one_nhds_tsupport_subset`), also as a bundled smooth map
(`IsCompact.exists_contMDiffMap_one_nhds_hasCompactSupport`). Applied twice around a compact subset
`K` of an open set `O`, it gives nested cutoffs: `f = 1` near `K` and `f₁ = 1` on the support of
`f`, with `f₁` supported in `O` (`IsCompact.exists_nested_contMDiffMap_cutoffs`).

Mathlib's smooth Urysohn lemma `exists_contMDiffMap_one_nhds_of_subset_interior` gives such a
function for a closed set, but assumes the manifold σ-compact and does not make the support
compact. Here neither is needed, since finitely many bump functions cover `K`. Cutoffs of this
form extend a vector field given near a compact set to a compactly supported one, and so a
complete one. For the same reason a compact set has a smooth bump covering indexed by a finite type
and subordinate to any given neighbourhoods of its points
(`IsCompact.exists_smoothBumpCovering_isSubordinate`), the input of Mathlib's Whitney embedding
`SmoothBumpCovering.embeddingPiTangent`. On a `C^n` manifold (`n ≤ ∞`), a `SmoothBumpCovering`
yields a continuous `BumpCovering` (`SmoothBumpCovering.toBumpCoveringOfIsManifold`) and hence a
finite `C^n` partition of unity, which regroups over any cover assignment
(`PartitionOfUnity.exists_finset_contMDiff_sum_eq_one`). Thus a compact set has a finite `C^n`
partition of unity subordinate to any open cover (`IsCompact.exists_finset_contMDiff_sum_eq_one`),
requiring neither σ-compactness nor `C^∞` regularity of the manifold
(`BumpCovering.contMDiff_toPartitionOfUnity_of_contMDiff`); in the smooth case finitely many
functions subordinate to the cover sum to one on `K`
(`IsCompact.exists_finite_smooth_sum_eq_one_subordinate`). Such a family splits a compactly
supported smooth cutoff `χ` near a fibre of a continuous map `f`, as `∑ ρ i χ` with pieces in given
neighbourhoods plus a remainder whose support `f` maps away from a given point
(`HasCompactSupport.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul`). Any
compactly supported `C^k` vector field decomposes into a finite sum of `C^k` vector fields
subordinate to a cover of its support (`HasCompactSupport.exists_subordinate_vectorField_sum`).

The cutoff construction, smoothing a finite sum of bump functions by `Real.smoothTransition`,
follows the bump cover in the proof of `TauCeti.exists_vectorField_mvfderiv_eq_neg_one`.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

variable (I) in
/-- **A finite smooth bump covering of a compact set.** If `K` is a compact subset of a Hausdorff
manifold modelled on a finite-dimensional space and `U x` is a neighbourhood of `x` for every
`x ∈ K`, there is a smooth bump covering of `K` indexed by a finite type and subordinate to `U`.

Mathlib's `SmoothBumpCovering.exists_isSubordinate` covers a closed set of a σ-compact manifold,
with an index type which need not be finite. -/
theorem IsCompact.exists_smoothBumpCovering_isSubordinate {K : Set M} (hK : IsCompact K)
    {U : M → Set M} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (ι : Type u) (_ : Fintype ι) (f : SmoothBumpCovering ι I M K), f.IsSubordinate U := by
  -- Bump functions at the points of `K` supported in `U`; finitely many of the open sets where
  -- one of them is `1` cover `K`.
  choose ρ hρ using fun x : K ↦
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.1 (hU x x.property)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ interior {y | ρ ⟨x, hx⟩ y = 1})
    fun x hx ↦ interior_mem_nhds.2 (ρ ⟨x, hx⟩).eventuallyEq_one
  refine ⟨t, inferInstance, ⟨fun i ↦ i.val, fun i ↦ ρ i.val, fun i ↦ i.val.property,
    locallyFinite_of_finite _, fun x hx ↦ ?_⟩, fun i ↦ (hρ i.val).2⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨⟨i, hi⟩, mem_interior_iff_mem_nhds.1 hxi⟩

namespace SmoothBumpCovering

/-- Reinterpret a `SmoothBumpCovering` on a `C^n` manifold (`n ≤ ∞`) as a continuous
`BumpCovering`. Unlike Mathlib's `SmoothBumpCovering.toBumpCovering`, this requires only `C^n`
regularity of the manifold. -/
noncomputable def toBumpCoveringOfIsManifold {ι : Type*} {K : Set M}
    (f : SmoothBumpCovering ι I M K) (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M] :
    BumpCovering ι M K where
  toFun i := ⟨f i, ((f i).contMDiff_of_isManifold (n := n)).continuous⟩
  locallyFinite' := f.locallyFinite
  nonneg' i _ := (f i).nonneg
  le_one' i _ := (f i).le_one
  eventuallyEq_one' := f.eventuallyEq_one'

end SmoothBumpCovering

variable (I) in
/-- Decompose a compactly supported `C^k` vector field `X` into a finite sum of compactly
supported `C^k` vector fields `Y i`, each supported in `U (c i)`, for any family of neighbourhoods
`U x ∈ 𝓝 x` covering `tsupport X`. -/
theorem HasCompactSupport.exists_subordinate_vectorField_sum
    {k : ℕ∞ω} [ENat.LEInfty k] [IsManifold I 1 M] [IsManifold I (k + 1) M]
    {X : (x : M) → TangentSpace I x} (hc : HasCompactSupport (β := E) X)
    (hX : ContMDiff I I.tangent k (T% X)) {U : M → Set M}
    (hU : ∀ x ∈ tsupport (α := E) X, U x ∈ 𝓝 x) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (Y : ι → (x : M) → TangentSpace I x),
      (∀ i, ContMDiff I I.tangent k (T% (Y i))) ∧
      (∀ i, HasCompactSupport (β := E) (Y i)) ∧
      (∀ i, tsupport (α := E) (Y i) ⊆ U (c i)) ∧
      (∀ x, X x = ∑ i, Y i x) := by
  classical
  have : IsManifold I k M := IsManifold.of_le (n := k + 1) le_self_add
  obtain ⟨ι, _, bc, hbc⟩ := hc.exists_smoothBumpCovering_isSubordinate I hU
  let bc' := bc.toBumpCoveringOfIsManifold k
  let ρ := bc'.toPartitionOfUnity
  have hρ_diff (i : ι) : ContMDiff I 𝓘(ℝ) k (ρ i) :=
    bc'.contMDiff_toPartitionOfUnity_of_contMDiff
      (fun j ↦ (bc j).contMDiff_of_isManifold) i
  let Y : ι → (x : M) → TangentSpace I x := fun i x ↦ ρ i x • X x
  have hY (i : ι) : ContMDiff I I.tangent k (T% (Y i)) := (hρ_diff i).smul_section hX
  have hsum (x : M) : X x = ∑ i, Y i x := by
    by_cases hx : x ∈ tsupport (α := E) X
    · have h1 : ∑ i, ρ i x = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ρ.sum_eq_one hx
      rw [← Finset.sum_smul, h1, one_smul]
    · have hx0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
      simp [Y, hx0]
  exact ⟨ι, inferInstance, bc.c, Y, hY,
    fun i ↦ hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _),
    fun i ↦ (tsupport_smul_subset_left _ _).trans <|
      (closure_mono (bc'.support_toPartitionOfUnity_subset i)).trans (hbc i),
    hsum⟩
