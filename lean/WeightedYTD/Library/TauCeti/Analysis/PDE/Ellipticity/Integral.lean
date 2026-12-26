/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Ellipticity.Integral of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.OpenPos
import WeightedYTD.Library.TauCeti.Analysis.Matrix.EuclideanLin
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Average

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integrability and averages of uniformly elliptic coefficient fields

A measurable coefficient field which is uniformly elliptic with constants `λ, Λ` has operators
bounded by `Λ`, so they are essentially bounded and locally integrable. Since the elliptic operators
form a closed convex set, the average of these operators over a set of positive finite measure is
again elliptic: freezing the field at this average gives a constant elliptic field, whose mean
deviation from the field is the mean oscillation of the operators.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.memLp_top_toEuclideanCLM`: the operators of a measurable field,
  uniformly elliptic on a measurable set, are essentially bounded there.
* `TauCeti.PDE.UniformlyEllipticOn.memLp_toEuclideanCLM_apply`: such a field applied to an `Lʳ`
  vector field gives an `Lʳ` vector field.
* `TauCeti.PDE.UniformlyEllipticOn.locallyIntegrable_toEuclideanCLM`: the operators of a
  measurable, uniformly elliptic field are locally integrable.
* `TauCeti.PDE.UniformlyEllipticOn.exists_uniformlyEllipticOn_const_and_setAverage_le`: freezing
  a uniformly elliptic field at the average of its operators over a set gives an elliptic constant
  matrix, whose mean deviation from the field is bounded by the mean oscillation of the operators.
* `TauCeti.PDE.UniformlyEllipticOn.of_ae_eq_of_continuousOn`: a field continuous on an open set
  and almost everywhere equal there to a uniformly elliptic field is uniformly elliptic on it, with
  the same constants. This is what lets a continuous representative of a coefficient field, such
  as the precise representative of a Sobolev field, replace the field.
-/

public section

open _root_.MeasureTheory Matrix Set
open scoped ENNReal

namespace TauCeti

namespace PDE

namespace UniformlyEllipticOn

variable {X n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace X] {μ : Measure X}
  {s : Set X} {a : X → Matrix n n ℝ} {lam Lam : ℝ}

/-- **Uniform ellipticity passes to a continuous representative.** Let `a` be uniformly elliptic
with constants `λ, Λ` on an open set `s`, and let `a'` be continuous on `s` and equal to `a`
almost everywhere on `s`, for a measure positive on nonempty open sets. Then `a'` is uniformly
elliptic on `s` with the same constants: the points of `s` where the operator of `a'` leaves the
closed set of elliptic operators form an open set, which is null, hence empty. -/
theorem of_ae_eq_of_continuousOn [TopologicalSpace X] [OpensMeasurableSpace X]
    [μ.IsOpenPosMeasure] {a' : X → Matrix n n ℝ} (hell : UniformlyEllipticOn s a lam Lam)
    (hs : IsOpen s) (ha' : ContinuousOn a' s) (h : a' =ᵐ[μ.restrict s] a) :
    UniformlyEllipticOn s a' lam Lam := by
  refine uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hell.pos hell.le fun x hx => ?_
  by_contra hx'
  -- The points of `s` where `a'` is not elliptic form a relatively open set containing `x`.
  obtain ⟨U, hU, hUs⟩ := continuousOn_iff'.1
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn ha') _
    (isClosed_ellipticCLMSet (n := n) lam Lam).isOpen_compl
  have hxU : x ∈ U ∩ s := by
    rw [← hUs]
    exact ⟨hx', hx⟩
  -- Almost every point of `s` is one where `a' = a` is elliptic, so this set is null.
  have hae : ∀ᵐ y ∂μ, y ∈ s → toEuclideanCLM (𝕜 := ℝ) (a' y) ∈ ellipticCLMSet lam Lam := by
    refine (ae_restrict_iff' hs.measurableSet).1 ?_
    filter_upwards [h, ae_restrict_mem hs.measurableSet] with y hy hys
    rw [hy]
    exact (toEuclideanCLM_mem_ellipticCLMSet_iff _).2 ((uniformlyEllipticOn_iff.1 hell).2.2 hys)
  have hnull : μ (U ∩ s) = 0 := measure_eq_zero_iff_ae_notMem.2 <| hae.mono fun y hy hyU => by
    rw [← hUs] at hyU
    exact hyU.1 (hy hyU.2)
  exact ((hU.inter hs).measure_pos μ ⟨x, hxU⟩).ne' hnull

end UniformlyEllipticOn

end PDE

end TauCeti
