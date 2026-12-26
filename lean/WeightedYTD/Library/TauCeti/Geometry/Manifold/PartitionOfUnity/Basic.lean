/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.PartitionOfUnity.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import WeightedYTD.Library.TauCeti.Topology.PartitionOfUnity.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Pointwise sums over the finite support of a smooth partition of unity

Two facts about the finite set `ρ.finsupport x` of indices whose bump does not vanish at `x`, for a
smooth partition of unity `ρ`: every such index `i` has `x ∈ U i` for any cover `U` to which `ρ` is
subordinate (`SmoothPartitionOfUnity.IsSubordinate.mem_of_mem_finsupport`), and a weighted sum
`∑ i ∈ ρ.finsupport x, ρ i x • w i` whose summands `w i` all equal `v` is `v`
(`SmoothPartitionOfUnity.sum_finsupport_smul_eq_of_forall_eq`). Together they collapse the
partition-of-unity sums that glue local constructions over the members of a cover. Both are
derived from their counterparts for the underlying `PartitionOfUnity` in
`TauCeti.Topology.PartitionOfUnity.Basic`.
-/

public section

open Set
open scoped ContDiff Manifold

namespace BumpCovering

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {s : Set M}

/-- A `BumpCovering` whose functions are `C^k` generates a `C^k` partition of unity. -/
theorem contMDiff_toPartitionOfUnity_of_contMDiff {k : ℕ∞ω} (f : BumpCovering ι M s)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ) k (f i)) (i : ι) :
    ContMDiff I 𝓘(ℝ) k (f.toPartitionOfUnity i) :=
  (hf i).mul <| (contMDiff_finprod_cond fun j _ ↦ contMDiff_const.sub (hf j)) <| by
    simp only [Function.mulSupport_one_sub]
    exact f.locallyFinite

end BumpCovering
