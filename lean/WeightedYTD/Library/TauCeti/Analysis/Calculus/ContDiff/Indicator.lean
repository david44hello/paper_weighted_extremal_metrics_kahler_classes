/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.ContDiff.Indicator of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smoothness of an indicator function

Cutting a `Cⁿ` function `f` off along a set `s` keeps it `Cⁿ` when the cut happens where `f` is
already zero: if the topological support of `f` misses the frontier of `s`, the indicator
`s.indicator f` is `Cⁿ`. Near a point of the interior of `s` it is `f`, near a point outside the
closure of `s` it is `0`, and near a point outside `tsupport f` both `f` and the indicator vanish.
This is the smooth counterpart of Mathlib's `continuous_indicator`.

It is how a smooth compactly supported function on the whole space whose support stays away from
the frontier of an open set `Ω` is turned into a test function supported in `Ω`. Conversely, a
function that is `Cⁿ` on an open set `U` and vanishes on `U` off a closed subset of `U` extends by
zero to a `Cⁿ` function on the whole space. In particular a function that is `Cⁿ` on an open set
containing its topological support is `Cⁿ` on the whole space.

## Main declarations

* `ContDiff.indicator_of_disjoint_frontier`: the indicator of a `Cⁿ` function along a set whose
  frontier misses its support is `Cⁿ`.
* `ContDiffOn.contDiff_indicator_of_isClosed`: the extension by zero off an open set `U` of a
  function that is `Cⁿ` on `U` and vanishes on `U` off a closed subset of `U` is `Cⁿ`.
* `ContDiffOn.contDiff_of_tsupport_subset`: a function that is `Cⁿ` on an open set containing its
  topological support is `Cⁿ`.
-/

public section

open Filter Set
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞} {s : Set E} {f : E → F}

/-- **Extension by zero.** If `f` is `Cⁿ` on an open set `U` and vanishes on `U` off a closed set
`K ⊆ U`, then its extension by zero `U.indicator f` is `Cⁿ` on the whole space. -/
theorem ContDiffOn.contDiff_indicator_of_isClosed {U K : Set E} (hf : ContDiffOn 𝕜 n f U)
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (hfK : U ∩ Function.support f ⊆ K) :
    ContDiff 𝕜 n (U.indicator f) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · -- On the open set `U` the indicator is `f`.
    exact (hf.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq <|
      mem_of_superset (hU.mem_nhds hx) fun y hy => indicator_of_mem hy f
  · -- Off `U`, hence off the closed set `K`, the indicator vanishes near `x`.
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq <|
      mem_of_superset (hK.isOpen_compl.mem_nhds fun h => hx (hKU h)) fun y hy =>
        indicator_apply_eq_zero.2 fun hyU => Function.notMem_support.1 fun h => hy (hfK ⟨hyU, h⟩)

/-- **Smoothness near the support suffices.** A function that is `Cⁿ` on an open set `U`
containing its topological support is `Cⁿ` on the whole space, with no condition off `U`. -/
theorem ContDiffOn.contDiff_of_tsupport_subset {U : Set E} (hf : ContDiffOn 𝕜 n f U)
    (hU : IsOpen U) (h : tsupport f ⊆ U) : ContDiff 𝕜 n f :=
  indicator_eq_self.2 ((subset_tsupport f).trans h) ▸ hf.contDiff_indicator_of_isClosed hU
    (isClosed_tsupport f) h (inter_subset_right.trans (subset_tsupport f))
