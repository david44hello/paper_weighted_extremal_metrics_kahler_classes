/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.PartitionOfUnity.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.PartitionOfUnity
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Topology.Compactness.LocallyFinite

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Pointwise sums and finite localization by partitions of unity

Two facts about the finite set `ρ.finsupport x` of indices whose function does not vanish at `x`,
for a partition of unity `ρ`: every such index `i` has `x ∈ U i` for any cover `U` to which `ρ` is
subordinate (`PartitionOfUnity.IsSubordinate.mem_of_mem_finsupport`), and a weighted sum
`∑ i ∈ ρ.finsupport x, ρ i x • w i` whose summands `w i` all equal `v` is `v`
(`PartitionOfUnity.sum_finsupport_smul_eq_of_forall_eq`). Together they collapse the
partition-of-unity sums that glue local constructions over the members of a cover. Over a compact
set `C`, the finitely many functions whose supports meet `C` already sum to one on `C`
(`PartitionOfUnity.sum_finite_inter_compact_eq_one`).

For a compactly supported function `f` and a partition of unity covering `tsupport f`,
`PartitionOfUnity.exists_finset_eq_sum_smul` reduces `f` to a finite sum of localized pieces
`x ↦ ρ i x • f x` with all remaining terms vanishing identically, as used to split integrals into
chart-supported terms.
-/

public section

open Set

namespace PartitionOfUnity

/-- A partition of unity covering the compact topological support of `f : X → V` localizes `f` into
finitely many terms, with all remaining terms vanishing identically. -/
theorem exists_finset_eq_sum_smul {ι X V : Type*} [TopologicalSpace X] [AddCommMonoid V]
    [Module ℝ V] {t : Set X} (ρ : PartitionOfUnity ι X t) (f : X → V)
    (hc : IsCompact (_root_.tsupport f)) (ht : _root_.tsupport f ⊆ t) :
    ∃ s : Finset ι,
      f = (fun x ↦ ∑ i ∈ s, ρ i x • f x) ∧ ∀ i ∉ s, (fun x ↦ ρ i x • f x) = 0 := by
  classical
  have hfin := ρ.locallyFinite_tsupport.finite_nonempty_inter_compact hc
  let s := hfin.toFinset
  have hmem (i : ι) (x : X) (hρ : ρ i x ≠ 0) (hf : f x ≠ 0) : i ∈ s :=
    hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ i) hρ, subset_tsupport f hf⟩
  refine ⟨s, funext fun x ↦ ?_, fun i hi ↦ funext fun x ↦ ?_⟩
  · by_cases hx : f x = 0; · simp [hx]
    have hs : ρ.finsupport x ⊆ s := fun i hi ↦
      hmem i x (by simpa only [mem_finsupport, Function.mem_support] using hi) hx
    rw [← Finset.sum_smul, ρ.sum_finsupport' (ht (subset_tsupport f hx)) hs, one_smul]
  · by_cases hf : f x = 0; · simp [hf]
    simp [by_contra fun h ↦ hi (hmem i x h hf)]

end PartitionOfUnity
