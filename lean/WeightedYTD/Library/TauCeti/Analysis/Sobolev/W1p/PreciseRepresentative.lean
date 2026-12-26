/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Restriction
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Classical

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti.MeasureTheory
end TauCeti.MeasureTheory

/-!
# The precise representative of a `W^{1,p}` function

A Sobolev function is locally integrable on its domain, so by the Lebesgue differentiation
theorem it agrees almost everywhere there with its precise representative
`TauCeti.MeasureTheory.preciseRepresentative`, the limit of its averages over shrinking balls.

## Main declarations

* `TauCeti.W1p.ae_eq_preciseRepresentative`: a Sobolev function agrees almost everywhere with its
  precise representative.
* `TauCeti.W1p.ae_eq_preciseRepresentative_indicator`: the same for the precise representative of
  its extension by zero.
* `TauCeti.W1p.eqOn_preciseRepresentative_gradient_restrictL`: restricting a Sobolev function to
  an open `U` does not change the precise representative of its gradient on `U`.
* `TauCeti.W1p.gradient_ae_eq_preciseRepresentative_restrict`: on `s ∩ t ⊆ Ω` with `s` open, the
  gradient of a Sobolev function agrees almost everywhere with its precise representative for the
  measure restricted to `t`.
* `TauCeti.W1p.exists_contDiffOn_one_ae_eq_of_continuousOn_preciseRepresentative`: a Sobolev
  function whose gradient has a continuous precise representative on an open set has a `C¹`
  representative there.
-/

public section

noncomputable section

open _root_.MeasureTheory TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A Sobolev function agrees almost everywhere on its domain with its precise representative. -/
theorem W1p.ae_eq_preciseRepresentative (u : W1p mu Omega p) :
    W1p.value u =ᵐ[mu.restrict Omega] preciseRepresentative mu (W1p.value u) :=
  ae_eq_restrict_preciseRepresentative Omega.isOpen (W1p.hasWeakFDerivOn u).locallyIntegrableOn

end TauCeti
