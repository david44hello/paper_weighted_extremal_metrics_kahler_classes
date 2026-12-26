/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Translation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Extension
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Translation
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The `Lᵖ` translation estimate on `W^{1,p}_0`

This file transports the **translation estimate** to Sobolev test-function closures: for
`1 ≤ p ≤ ∞` and a vector `h`,

`‖u(· + h) - u‖_p ≤ ‖h‖ ‖∇u‖_p`.

It is the quantitative form of the continuity of translation in `Lᵖ`, with a modulus that is
linear in `‖h‖` and controlled by one Sobolev seminorm.  The ambient space is any
finite-dimensional real inner product space `E` carrying an arbitrary additive Haar measure `mu`,
not just `ℝⁿ` with Lebesgue measure; `ℝⁿ` is used informally below for the whole-space case
`Ω = ⊤`.  Together with the extension of a `W^{1,p}_0(Ω)` function by zero, it supplies the
*uniform smallness of translations* hypothesis of the Fréchet--Kolmogorov compactness criterion,
and so is an analytic input for Rellich--Kondrachov when `p < ∞`.

## The estimate on `W^{1,p}_0(ℝⁿ)`

`TauCeti.W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient` transports the `C¹` estimate
from `TauCeti.MeasureTheory.Function.Lp.Translation` to the Sobolev space by density. The set of
jets satisfying it is closed — the translation increment is a continuous function of the `Lᵖ`
class, being the difference of the identity and the isometry induced by a measure-preserving map
— and it contains every test-function jet, so
`TauCeti.w1p0Submodule_subset_of_isClosed` gives it on all of `W^{1,p}_0(ℝⁿ)`.  Note that the
whole space is where a translation estimate can be stated without further data: translating a
function defined on a proper open `Ω` moves it off `Ω`, so the general case is this statement
composed with an extension of `W^{1,p}_0(Ω)` by zero.

The theorem assumes membership in `W^{1,p}_0(ℝⁿ)`, the closure of the test functions, because
test-function density is the available route to the whole-space estimate. For `p < ∞`, this
closure is all of `W^{1,p}(ℝⁿ)`. At `p = ∞` the closure condition remains part of the statement.
For a proper `Ω`, transferring the estimate by zero extension requires `W^{1,p}_0(Ω)`:
the extension of a general Sobolev function by zero need not be weakly differentiable across
`∂Ω`. A local form on `W^{1,p}(Ω)` survives on compactly contained subsets for translations
smaller than their distance to the boundary.

## Translation after extension by zero

For an arbitrary open domain `Ω`, the translation estimate is applied after extending by zero to
the whole space. `TauCeti.W1p0.eLpNorm_value_extendByZeroL_comp_add_sub_le_mul_enorm_gradient`
records the result directly in terms of the original gradient:

`‖\tilde{u}(· + h) - \tilde{u}‖_p ≤ ‖h‖ ‖∇u‖_p`,

where `\tilde{u}` is the zero extension of `u`. The zero extension vanishes almost everywhere
off `Ω`, as recorded by `TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl`, so its support is
contained in `Ω` up to a null set. When `Ω` is bounded, this containment and the translation
estimate give the fixed-bounded-support and translation inputs for Fréchet--Kolmogorov.

## Main declarations

* `TauCeti.W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient`: the translation estimate
  on `W^{1,p}_0(ℝⁿ)`.
* `TauCeti.W1p0.eLpNorm_value_extendByZeroL_comp_add_sub_le_mul_enorm_gradient`: the translation
  estimate for the zero extension of a function in `W^{1,p}_0(Ω)`.
* `TauCeti.W1p0.exists_pos_forall_eLpNorm_value_extendByZeroL_comp_add_sub_le_of_gradient_le`:
  zero extensions of a gradient-bounded family have uniformly small translation increments.
* `TauCeti.W1p0.exists_pos_forall_eLpNorm_value_extendByZeroL_comp_add_sub_le_of_norm_le`:
  zero extensions of a norm-bounded family have uniformly small translation increments.
* `TauCeti.Sobolev1JetLp.value_translateLp`, `TauCeti.Sobolev1JetLp.gradient_translateLp`:
  translating a whole-space jet translates its value and gradient components.
* `TauCeti.Sobolev1JetLp.translateLp_mem_w1pSubmodule`: translation preserves `W^{1,p}(ℝⁿ)`,
  since on the whole space the weak-derivative identities are translation invariant.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Proposition 9.3, for the estimate, and Theorem 4.26 for the
Fréchet--Kolmogorov criterion it feeds; L. C. Evans, *Partial Differential Equations*,
Chapter 5, for the difference-quotient form of the same bound.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

section Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ENNReal} [Fact (1 ≤ p)]

/-! ### Translation after extension by zero -/

/-! ### Translation preserves `W^{1,p}(ℝⁿ)` -/

section TranslateJet

/-- The whole-space restriction of an additive Haar measure is the measure itself. -/
local instance : (mu.restrict ((⊤ : Opens E) : Set E)).IsAddHaarMeasure := by
  rw [Opens.coe_top, Measure.restrict_univ]
  infer_instance

omit [FiniteDimensional ℝ E] in
/-- **Translation preserves `W^{1,p}(ℝⁿ)`.**  On the whole space the weak-derivative identities
are invariant under translation: testing the translated jet against `φ` is testing the original
jet against the translate of `φ`. -/
theorem Sobolev1JetLp.translateLp_mem_w1pSubmodule (h : E) {J : Sobolev1JetLp mu ⊤ p}
    (hJ : J ∈ w1pSubmodule mu ⊤ p) :
    (mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h J ∈ w1pSubmodule mu ⊤ p := by
  set nu := mu.restrict ((⊤ : Opens E) : Set E)
  rw [mem_w1pSubmodule_iff] at hJ ⊢
  intro phi v
  have htop : MapsTo (· + h) (⊤ : Opens E) (⊤ : Opens E) := fun _ _ => by simp
  let f : E → ℝ := fun y =>
    lineDeriv ℝ (translateTestFunction htop phi : E → ℝ) y v * Sobolev1JetLp.value J y +
      translateTestFunction htop phi y * Sobolev1JetLp.candidateWeakFDeriv J y v
  have hq : Filter.Tendsto (· + h) (ae nu) (ae nu) :=
    (measurePreserving_add_right nu h).quasiMeasurePreserving.tendsto_ae
  calc
    ∫ x in (⊤ : Opens E), (lineDeriv ℝ (phi : E → ℝ) x v *
        Sobolev1JetLp.value (nu.translateLp p h J) x +
        phi x * Sobolev1JetLp.candidateWeakFDeriv (nu.translateLp p h J) x v) ∂mu
        = ∫ x in (⊤ : Opens E), f (x + h) ∂mu := by
      apply integral_congr_ae
      filter_upwards [Sobolev1JetLp.value_apply_ae (nu.translateLp p h J),
        Sobolev1JetLp.gradient_apply_ae (nu.translateLp p h J),
        Measure.coeFn_translateLp (mu := nu) h J,
        hq.eventually (Sobolev1JetLp.value_apply_ae J),
        hq.eventually (Sobolev1JetLp.gradient_apply_ae J)] with x hvK hgK hK hvJ hgJ
      simp only [f, Sobolev1JetLp.candidateWeakFDeriv_apply, lineDeriv_translateTestFunction,
        translateTestFunction_apply, add_sub_cancel_right, hvK, hgK, hK, Function.comp_apply,
        hvJ, hgJ]
    _ = ∫ x in (⊤ : Opens E), f x ∂mu := integral_add_right_eq_self f h
    _ = 0 := hJ (translateTestFunction htop phi) v

end TranslateJet

end Sobolev

end TauCeti
