/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Sums, linear combinations, semilinear compositions, and `RCLike` coordinates in `Lᵖ`

Mathlib provides `MeasureTheory.MemLp.toLp_zero`, `MeasureTheory.MemLp.toLp_add`, and
`MeasureTheory.Lp.coeFn_finsetSum`, as well as `MeasureTheory.memLp_finsetSum` and
`MeasureTheory.memLp_finsetSum'`. This file records the companion identities identifying the `Lp`
class of a finite sum of `Lᵖ` functions with the sum of their `Lp` classes, for any `MemLp`
witness on the sum, and registers `Unique (Lp E p (0 : Measure α))` on the zero measure. More
generally, for `p < ∞`, `Lp E p μ` is zero exactly when `E` is zero or every measurable set of
finite measure is null; the nontriviality criterion adapts Mathlib's
`MeasureTheory.nontrivial_Lp_real_of_nontrivial_Lp`.

Mathlib describes the representatives of sums, negatives and scalar multiples in `Lᵖ` almost
everywhere (`MeasureTheory.Lp.coeFn_add` and its siblings); this file records the forms that
transport almost-everywhere descriptions `⇑u =ᵐ[μ] g` of the summands, which compute the
representatives of linear combinations.

Mathlib composes `f : Lp E p μ` with `L : E →SL[σ] F` both as an element `L.compLp f` and through
the bundled continuous semilinear map `L.compLpL p μ`; this file records that the two agree, their
composition and identity laws, and that for `1 ≤ p` the postcomposition
`LinearIsometry.compLpₗᵢ` by a semilinear isometry underlies `ContinuousLinearMap.compLpL`.
Specializing `compLpₗᵢ` and `compLpL` to `RCLike.ofRealLI`, `RCLike.reCLM`, and `RCLike.imCLM`
defines the scalar inclusion `MeasureTheory.Lp.ofRealLI` and the real and imaginary coordinate
operators `MeasureTheory.Lp.reCLM` and `MeasureTheory.Lp.imCLM` between `Lp ℝ p μ` and `Lp 𝕜 p μ`.

## Main declarations

* `MeasureTheory.MemLp.toLp_count_apply`: over counting measure, `MemLp.toLp` evaluates
  pointwise.
* `MeasureTheory.MemLp.toLp_finsetSum'`: `hsum.toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i)`.
* `MeasureTheory.MemLp.toLp_finsetSum`:
  `hsum.toLp (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, (hf i).toLp (f i)`.
* `MeasureTheory.Lp.coeFn_add_ae_eq_of_ae_eq`, `MeasureTheory.Lp.coeFn_sub_ae_eq_of_ae_eq`,
  `MeasureTheory.Lp.coeFn_neg_ae_eq_of_ae_eq`, `MeasureTheory.Lp.coeFn_smul_ae_eq_of_ae_eq`: if
  `⇑u =ᵐ[μ] g` and `⇑v =ᵐ[μ] h`, then `⇑(u + v) =ᵐ[μ] g + h`, and similarly for `-` and `•`.
* `MeasureTheory.Lp.coeFn_finsetSum_smul_toLp`: the finite linear combination
  `∑ i ∈ s, c i • (hf i).toLp (f i)` is almost everywhere `fun x ↦ ∑ i ∈ s, c i • f i x`.
* `MeasureTheory.Lp.eLpNorm_smul_add_smul_coeFn`: the `Lᵖ` seminorm of
  `fun x ↦ a • u x + b • v x` is the extended norm of `a • u + b • v`.
* `MeasureTheory.Lp.eNorm_sum_smul_eq_eLpNorm`, `MeasureTheory.Lp.norm_sum_smul_eq_toReal_eLpNorm`:
  the norm of `∑ i ∈ s, c i • g i` in `Lᵖ` is the `Lᵖ` seminorm of the pointwise linear
  combination.
* `MeasureTheory.Lp.aestronglyMeasurable_sqrt_sum_sq`: the square function
  `(∑ i, ‖φ i‖ ^ 2)^{1/2}` of a finite family in `Lᵖ` is almost everywhere strongly measurable.
* `MeasureTheory.Lp.coeFn_sub_ae_eq_zero_iff`: `⇑(u - v)` vanishes almost everywhere on `s`
  exactly when `⇑u` and `⇑v` agree almost everywhere on `s`.
* `ContinuousLinearMap.compLp_comp_linear`, `ContinuousLinearMap.compLp_comp_toSpanSingleton`:
  simplification laws for linear composition and scalar-functional reconstruction at every
  exponent.
* `ContinuousLinearMap.compLpL_toSpanSingleton`: a scalar functional after rank-one
  reconstruction is scalar multiplication.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_smul_const`: the `Lᵖ` seminorm of `t ↦ f t • x` is
  `eLpNorm f p μ * ‖x‖ₑ`.
* `MeasureTheory.Lp.eLpNorm_toSpanSingleton_compLp`, `MeasureTheory.Lp.norm_toSpanSingleton_compLp`:
  the seminorms and the norm of the elementary tensor `φ ⊗ x`, the class of `s ↦ φ(s) x`.
* `ContinuousLinearMap.compLpL_apply`: the bundled composition applied to `f` is `L.compLp f`.
* `ContinuousLinearMap.zero_compLp`: composing an `Lp` class with the zero map gives zero.
* `ContinuousLinearMap.compLp_zero`, `ContinuousLinearMap.compLp_add`,
  `ContinuousLinearMap.compLp_smul`: composition with a continuous semilinear map is semilinear
  on `Lp` classes.
* `ContinuousLinearMap.compLp_compLp`, `ContinuousLinearMap.compLpL_comp_compLpL`,
  `ContinuousLinearMap.compLpL_compLpL`: composition laws for `compLp` and `compLpL`.
* `ContinuousLinearMap.compLpL_comp_compLpL_eq`: two composites of `compLpL` operators agree when
  the composites of the underlying maps do.
* `ContinuousLinearMap.id_compLp`, `ContinuousLinearMap.id_compLpL`: identity laws for `compLp` and
  `compLpL`.
* `TauCeti.coeFn_sum_compLp`: a finite sum `∑ᵢ Mᵢ ∘ W` of postcompositions with continuous
  semilinear maps is represented by the pointwise sum `x ↦ ∑ᵢ Mᵢ (W x)`.
* `TauCeti.enorm_compLp_apply_le`: the column `x ↦ D x e` of an `Lᵖ` field `D` of continuous
  linear maps, along a vector `e` of norm at most one, has `Lᵖ` norm at most that of `D`.
* `LinearIsometry.toContinuousLinearMap_compLpₗᵢ`: postcomposition of `Lp` classes by a
  semilinear isometry (`LinearIsometry.compLpₗᵢ`) underlies `ContinuousLinearMap.compLpL`.
* `LinearIsometry.toContinuousLinearMap_compLp`: postcomposition with a semilinear isometry `L`,
  regarded as a continuous semilinear map, is `L.compLpₗᵢ p μ`.
* `MeasureTheory.Lp.instUniqueZero`: `Unique (Lp E p (0 : Measure α))`.
* `TauCeti.subsingleton_Lp_restrict_of_measure_eq_zero`: `Lᵖ` on a null set, such as `∅`, is the
  zero space.
* `TauCeti.nontrivial_Lp_iff`, `TauCeti.subsingleton_Lp_iff`: for `p < ∞`, `Lp E p μ` is
  nonzero exactly when `E` is nonzero and some measurable set has finite positive measure.
* `MeasureTheory.MemLp.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top`: for `p < ∞`,
  an `Lᵖ` function vanishes almost everywhere on a set whose measurable subsets all have measure
  `0` or `∞`.
* `MeasureTheory.Lp.ofRealLI`, `MeasureTheory.Lp.reCLM`, `MeasureTheory.Lp.imCLM`: scalar inclusion
  and real/imaginary parts on `Lp 𝕜 p μ` for an `RCLike` field `𝕜`.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

open _root_.MeasureTheory

section Comp

variable {α E F G 𝕜₁ 𝕜₂ 𝕜₃ : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₃]
  [RingHomIsometric σ₁₃]

/-- Composing `Lp` pushforwards of continuous semilinear maps agrees with the pushforward of their
composition. -/
theorem compLp_compLp (L : F →SL[σ₂₃] G) (M : E →SL[σ₁₂] F) (f : Lp E p μ) :
    L.compLp (M.compLp f) = (L.comp M).compLp f := by
  ext1
  filter_upwards [L.coeFn_compLp (M.compLp f), M.coeFn_compLp f, (L.comp M).coeFn_compLp f] with
    x hx1 hx2 hx3
  rw [hx1, hx2, hx3, comp_apply]

end Comp

end ContinuousLinearMap


