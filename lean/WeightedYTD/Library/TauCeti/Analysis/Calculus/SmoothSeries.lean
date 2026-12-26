/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.SmoothSeries of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Series of smooth functions

This file adapts Mathlib's `contDiff_tsum` and `iteratedFDeriv_tsum` in two directions: to bounds
on the derivatives that decay geometrically, and to summable bounds that only hold near each point.
It also records that a sum which is locally a finite sum of functions smooth at a point is smooth
there.

## Geometric bounds

If the derivatives of order `m ≤ k` of a sequence of functions `Gⱼ` are bounded by `B m * q ^ j`
with `0 ≤ q < 1`, then `∑ⱼ Gⱼ` is `C^k`, its derivatives through order `k` are the sums of the
derivatives, and its `m`-th derivative is bounded by `B m / (1 - q)`.

* `TauCeti.contDiff_tsum_of_norm_iteratedFDeriv_le_geometric`: the sum is `C^k`.
* `TauCeti.iteratedFDeriv_tsum_of_norm_iteratedFDeriv_le_geometric`: its derivatives through
  order `k` are the sums of the derivatives.
* `TauCeti.norm_iteratedFDeriv_tsum_le_of_geometric`: the bound `B m / (1 - q)` on them.

## Locally summable bounds

Mathlib's `contDiff_tsum` asks for bounds on the derivatives that hold at every point. A series
whose terms are spread over the space, such as a sum of translates, often only has summable
bounds near each point. On a finite-dimensional real space this suffices: multiplying every term
by a bump function equal to `1` near a point gives a series with global summable bounds, which
agrees with the original one near that point.

* `TauCeti.contDiff_tsum_of_locally_summable`: a series of `C^N` functions whose derivatives of
  every order `k ≤ N` have summable bounds on a neighbourhood of each point is `C^N`.
* `TauCeti.iteratedFDeriv_tsum_of_locally_summable`: its derivatives through order `N` are the
  sums of the derivatives.

## Locally finite sums

* `Finset.contDiffAt_tsum_of_eventually_eq_zero`: a sum of functions smooth at `x`, all but
  finitely many of which vanish near `x`, is smooth at `x`.
-/

public section

open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] {k : ℕ} {G : ℕ → E → F} {B : ℕ → ℝ} {q : ℝ}

section Eventually

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞} {g : ι → E → F} {x : E}

/-- A sum of functions which are smooth at `x` is smooth at `x` if, on a neighbourhood of `x`,
all but finitely many of them vanish. This makes locally finite sums of smooth functions, such as
those built from a smooth partition of unity, smooth. -/
theorem _root_.Finset.contDiffAt_tsum_of_eventually_eq_zero (s : Finset ι)
    (hg : ∀ j ∈ s, ContDiffAt 𝕜 n (g j) x) (hs : ∀ᶠ y in 𝓝 x, ∀ j ∉ s, g j y = 0) :
    ContDiffAt 𝕜 n (fun y => ∑' j, g j y) x :=
  (ContDiffAt.sum hg).congr_of_eventuallyEq (hs.mono fun _ hy => tsum_eq_sum hy)

end Eventually

end TauCeti
