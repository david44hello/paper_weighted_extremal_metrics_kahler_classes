/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.Translation
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Curry
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Trace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Tempered distributions and test functions

Two complex-linear tempered distributions agree if they agree on real-valued smooth,
compactly supported functions, embedded in complex Schwartz space. This connects the real
test functions used to define weak derivatives with the complex tests used in Fourier analysis.
On the Fourier side, they agree if they agree on the band-limited Schwartz functions, those whose
Fourier transform has compact support, since these are the inverse Fourier transforms of the
compactly supported ones.

Since test functions are Schwartz functions (`TestFunction.toSchwartzMapCLM`), a tempered
distribution `u` restricts to a distribution on every open set `Ω`, whose value on a real test
function `φ` is `u φ` (`TemperedDistribution.toDistribution`). On `Ω = E` the restriction loses
nothing (`TemperedDistribution.toDistribution_injective`), so `𝓢'(E, F)` is a space of
distributions, and the local notions defined for distributions on open sets, such as supports,
singular supports and wave front sets, apply to tempered distributions through it.

The density input is Mathlib's `SchwartzMap.dense_hasCompactSupport`.

## Main declarations

* `TemperedDistribution.ext_real`: tempered distributions are determined by their values on real
  compactly supported Schwartz functions.
* `TemperedDistribution.eq_zero_of_forall_hasCompactSupport_fourier`: dually, a tempered
  distribution vanishing on every Schwartz function whose Fourier transform has compact support is
  zero.
* `TemperedDistribution.toDistribution`: the restriction of a tempered distribution to the test
  functions on an open set, as a complex-linear map `𝓢'(E, F) →ₗ[ℂ] 𝓓'(Ω, F)`.
* `TemperedDistribution.toDistribution_injective`: the restriction to all of `E` is injective.
* `TemperedDistribution.restrictCLM_toDistribution`: restricting further to an open subset with
  `Distribution.restrictCLM` gives the restriction to that subset.
* `TemperedDistribution.dsupport_toDistribution_subset`: restriction does not enlarge the support.
* `TemperedDistribution.toDistribution_lineDerivOp`,
  `TemperedDistribution.toDistribution_toTemperedDistribution`: restriction commutes with
  directional derivatives, and sends the tempered distribution of an `Lᵖ` function to its
  distribution.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Section 7.1.
-/

public section

noncomputable section

namespace TemperedDistribution

open scoped SchwartzMap Distributions LineDeriv
open TopologicalSpace _root_.MeasureTheory

section Ext

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]

/-- Real-valued compactly supported Schwartz functions determine a complex-linear tempered
distribution with values in a Hausdorff complex module. The real functions are embedded in
complex Schwartz space by `Complex.ofRealCLM`.
-/
theorem ext_real {u v : 𝓢'(E, F)}
    (h : ∀ φ : 𝓢(E, ℝ), HasCompactSupport φ →
      u (φ.postcompCLM Complex.ofRealCLM) = v (φ.postcompCLM Complex.ofRealCLM)) : u = v := by
  have hreal : ∀ φ : 𝓢(E, ℝ),
      u (φ.postcompCLM Complex.ofRealCLM) = v (φ.postcompCLM Complex.ofRealCLM) := by
    exact (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)).induction h
      (isClosed_eq
        (u.continuous.comp (SchwartzMap.postcompCLM Complex.ofRealCLM).continuous)
        (v.continuous.comp (SchwartzMap.postcompCLM Complex.ofRealCLM).continuous))
  ext φ
  rw [← SchwartzMap.postcompCLM_re_add_I_smul_im φ]
  simp only [map_add, map_smul, hreal]

end Ext

/-! ### Tempered distributions as distributions -/

end TemperedDistribution
