/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.Rademacher of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Continuous
public import WeightedYTD.Library.TauCeti.Analysis.Convex.Measure
import WeightedYTD.Library.TauCeti.Topology.EMetricSpace.Lipschitz

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Rademacher's theorem for locally Lipschitz and convex functions

Mathlib proves Rademacher's theorem for a function between finite-dimensional real normed spaces
that is Lipschitz on a set (`LipschitzOnWith.ae_differentiableWithinAt_of_mem`). This file
localises it: a function that is only *locally* Lipschitz on a set `s` is differentiable within
`s` at almost every point of `s`, and differentiable at almost every point of `s` when `s` is
open.

A convex function on a convex set `s` of a finite-dimensional real normed space is locally
Lipschitz on the interior of `s` (`ConvexOn.locallyLipschitzOn_interior`), and the frontier of a
convex set is Haar-null (`Convex.addHaar_frontier`). Together these give the classical fact that
a real convex function is differentiable at almost every point of its (convex) domain, with no
assumption that the domain be open or have nonempty interior: when the interior is empty the
domain lies in a proper affine subspace and is itself null.

## Main statements

* `LocallyLipschitzOn.ae_differentiableWithinAt_of_mem` and
  `LocallyLipschitzOn.ae_differentiableAt_of_mem` — Rademacher's theorem for locally Lipschitz
  functions;
* `Convex.ae_mem_interior` — almost every point of a convex set is an interior point;
* `ConvexOn.ae_differentiableAt_of_mem` — a convex function is differentiable at almost every
  point of its domain;
* `LipschitzOnWith.memLp_lineDeriv` — the directional derivatives of a real function Lipschitz on
  an open set are essentially bounded there.

## References

* H. Rademacher, *Über partielle und totale Differenzierbarkeit von Funktionen mehrerer
  Variabeln und über die Transformation der Doppelintegrale*, Math. Ann. 79 (1919), 340--359;
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 25.5.
-/

public section

open Filter _root_.MeasureTheory _root_.MeasureTheory.Measure Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}

namespace LocallyLipschitzOn

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

/-- **Rademacher's theorem** for locally Lipschitz functions: a function between
finite-dimensional real normed spaces which is locally Lipschitz on a set is differentiable
within that set at almost every point of it. -/
theorem ae_differentiableWithinAt_of_mem (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableWithinAt ℝ f s x := by
  obtain ⟨U, K, hU, hcov, hK⟩ := hf.exists_open_cover_lipschitzOnWith (.of_separableSpace s)
  filter_upwards [ae_all_iff.2 fun n =>
    (hK n).ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxs
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hxs)
  exact (hx n ⟨hxs, hn⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s ((hU n).mem_nhds hn))

/-- **Rademacher's theorem** for locally Lipschitz functions on an open set: a function between
finite-dimensional real normed spaces which is locally Lipschitz on an open set is differentiable
at almost every point of it. -/
theorem ae_differentiableAt_of_mem (hf : LocallyLipschitzOn s f) (hs : IsOpen s) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ f x := by
  filter_upwards [hf.ae_differentiableWithinAt_of_mem] with x hx hxs
  exact (hx hxs).differentiableAt (hs.mem_nhds hxs)

end LocallyLipschitzOn


