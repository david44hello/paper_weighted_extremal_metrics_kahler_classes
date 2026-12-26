/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.L1Space.Integrable of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integrability criteria

Taking the absolute value of an almost everywhere measurable real coefficient does not change
integrability of its scalar product with a real normed-space-valued function, even when that
function is not measurable by itself. The equivalence permits signed Jacobians in oriented
change of variables for arbitrary rough-form coefficients.

An integrable function weights singletons summably by the norms of its values
(`MeasureTheory.summable_measureReal_mul_norm_of_integrable`), and a measure carrying an
integrable function whose norm is almost everywhere at least one is finite
(`MeasureTheory.Integrable.isFiniteMeasure_of_one_le_norm`).

For absolute moments, a real function in `Lᵖ` of positive real order has an integrable `p`-th
power (`MeasureTheory.MemLp.integrable_rpow`); against a finite measure, the `p`-th power of the
distance of an `Lᵖ` function from any constant is integrable
(`MeasureTheory.MemLp.integrable_norm_sub_const_rpow`). When the function is almost everywhere
nonnegative both its extended `p`-th moment and the `p`-th power of its `eLpNorm` agree with
`ENNReal.ofReal` of its Bochner `p`-th moment
(`MeasureTheory.MemLp.lintegral_ofReal_rpow_eq_ofReal_integral`,
`MeasureTheory.MemLp.eLpNorm_rpow_eq_ofReal_integral`), converting `eLpNorm` bounds between almost
everywhere nonnegative functions into Bochner `p`-th moment inequalities
(`MeasureTheory.integral_rpow_le_mul_integral_rpow_of_eLpNorm_le`). Without a sign condition, the
`L¹` seminorm of an integrable function is `ENNReal.ofReal` of the integral of its norm
(`MeasureTheory.Integrable.eLpNorm_one_eq_ofReal_integral_norm`). Membership of the identity in
`Lᵖ` gives integrability of its norm power even on a seminormed group. For a positive real order
`r`, an almost everywhere strongly measurable function lies in `Lʳ` exactly when the `r`-th power
of its norm is integrable (`TauCeti.memLp_ofReal_iff_integrable_norm_rpow`); on the real line this
makes positive-order `Lᵖ` membership of the identity equivalent to integrability of the
corresponding absolute power (`TauCeti.memLp_id_ofReal_iff_integrable_abs_rpow`).
Under a finite measure on `ℕ`, every nonpositive real power of the cast count is integrable
(`MeasureTheory.integrable_natCast_rpow_of_nonpos`).
By Hölder's inequality, a finite product of functions, the `i`th in `L^(p i)`, is integrable when
`∑ i, (p i)⁻¹ = 1` (`TauCeti.integrable_fun_prod_of_memLp`); in particular a product of `k`
functions in `Lᵏ` is integrable when `k ≠ 0`
(`TauCeti.integrable_fun_prod_of_memLp_card_of_nonempty`), and on a finite measure space for
every `k` (`TauCeti.integrable_fun_prod_of_memLp_card`). In the same situation, the integral of
the product of the norms is at most the product of the `L^(p i)` norms
(`TauCeti.integral_prod_norm_le_prod_eLpNorm`). Against a finite measure, every power of
an almost everywhere strongly measurable, almost everywhere bounded function into a normed ring is
integrable (`TauCeti.integrable_pow_of_ae_norm_le`); in particular, a finite measure on `ℝ`
concentrated on `[-R, R]` has finite moments of every order (`TauCeti.integrable_pow_of_ae_abs_le`).

The pointwise supremum of finitely many integrable lattice-valued functions is integrable
(`MeasureTheory.integrable_finset_sup'`). A function nonzero at an atom of infinite mass is not
integrable (`MeasureTheory.not_integrable_of_measure_singleton_eq_top`). A multiplier bounded on
a set containing the support of an integrable function keeps it integrable
(`MeasureTheory.Integrable.smul_of_support_subset`), and so does an operator-valued function
bounded on a set outside which the integrable function vanishes
(`MeasureTheory.Integrable.apply_of_norm_le`). Along an integrable function, the distance to a set
containing `0`, such as a pointed cone, is integrable
(`MeasureTheory.Integrable.infDist_of_zero_mem`). An `Lᵖ` function with `1 ≤ p` vanishing outside
a set of finite measure is integrable (`MeasureTheory.MemLp.integrable_of_ae_notMem_eq_zero`), and
so is a function vanishing outside a measurable set and dominated on it by a function integrable
there (`MeasureTheory.integrable_of_forall_notMem_eq_zero_of_norm_le`). For a finite measure, a
function approximated almost everywhere to within every `ε > 0` by integrable functions is
integrable (`MeasureTheory.integrable_of_forall_exists_norm_sub_le`).
Scalar multiplication by a finite product of multiplicative indicators, each constant on a
null-measurable set and equal to `1` off it, preserves integrability
(`MeasureTheory.Integrable.prod_mulIndicator_const_smul`). Against an almost everywhere
nonnegative weight, the positive part of a function inherits integrability from the signed
weighted function (`MeasureTheory.Integrable.pos_part_mul`). A function integrable for the
measure `μ` weighted by `‖h‖ₑ` has an integrable scalar product with `h`
(`MeasureTheory.integrable_smul_of_integrable_withDensity_enorm`).
For a countable family of a.e. strongly measurable functions whose norm supremum `⨆ i, ‖f i‖ₑ`
has finite lower integral, the real supremum is an integrable majorant
(`MeasureTheory.integrable_toReal_iSup_eNorm`) dominating every member almost everywhere
(`MeasureTheory.ae_norm_le_toReal_iSup_eNorm`).
An integrable product with a multiplier bounded away from zero has an integrable
unweighted factor (`MeasureTheory.Integrable.of_mul_lower_bound`). A weight fixing a nonzero
vector `v` under an integrated family of linear isometries, `∫ k x • A x v = v`, is integrable
when the orbit `x ↦ A x v` is a.e. strongly measurable
(`TauCeti.integrable_kernel_of_integral_smul_eq_self`).

The reciprocal of a density over a finite base measure is integrable under the weighted measure,
even when that measure is infinite (`AEMeasurable.integrable_inv_toReal_withDensity`).
An almost everywhere measurable real variable lies in `L²` if and only if its extended second
moment is finite (`AEMeasurable.memLp_two_iff_lintegral_ofReal_sq_ne_top`). An almost everywhere
measurable extended-real function sandwiched almost everywhere between coercions of two
integrable real functions has integrable `.toReal`
(`AEMeasurable.integrable_ereal_toReal_of_le_of_le`).

Mathlib's real-linear isometry `MeasureTheory.withDensitySMulLI`, multiplication by a weight
`w : α → ℝ≥0` from `L¹(w μ)` to `L¹(μ)`, is `w • u` almost everywhere
(`MeasureTheory.coeFn_withDensitySMulLI`) and commutes with every bounded scalar action on the
values (`MeasureTheory.withDensitySMulLI_smul`); such an action automatically commutes with that of
`ℝ`. When `w` vanishes only on a `μ`-null set, it is onto
(`MeasureTheory.withDensitySMulLI_surjective`), and `MeasureTheory.withDensitySMulLIE` packages it
as a linear isometric equivalence, which simplifies to `withDensitySMulLI`
(`MeasureTheory.coe_withDensitySMulLIE`) and whose inverse is division by `w`
(`MeasureTheory.coeFn_withDensitySMulLIE_symm`). This transports statements about
`L¹` of a finite measure to `L¹` of a σ-finite one.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- Multiplication by an almost everywhere measurable real coefficient preserves integrability
exactly when its absolute value does, without assuming measurability of the vector-valued `f`. -/
theorem integrable_smul_iff_abs_smul {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {d : X → ℝ} {f : X → F} (hd : AEStronglyMeasurable d μ) :
    Integrable (fun x ↦ d x • f x) μ ↔ Integrable (fun x ↦ |d x| • f x) μ := by
  -- Multiplying by the measurable sign `u` of `d` exchanges `d • f` and `|d| • f`.
  let u : X → ℝ := fun x ↦ if 0 ≤ d x then 1 else -1
  have hu : AEStronglyMeasurable u μ :=
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
      hd.aemeasurable).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := .of_forall fun x ↦ by unfold u; split_ifs <;> norm_num
  constructor <;> refine fun h ↦ (h.bdd_smul 1 hu hb).congr (.of_forall fun x ↦ ?_) <;>
    by_cases hx : 0 ≤ d x <;> simp [u, hx, smul_smul, abs_of_nonneg, abs_of_neg, lt_of_not_ge]

/-- An `Lᵖ` function, `1 ≤ p`, vanishing almost everywhere outside a set of finite measure is
integrable. -/
theorem MemLp.integrable_of_ae_notMem_eq_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {p : ENNReal} (hf : MemLp f p μ) (hp : 1 ≤ p) {s : Set α}
    (hs : μ s ≠ ⊤) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) : Integrable f μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero ((hf.restrict s).integrable hp) hfs

/-! ### Multiplication by a weight between `L¹` spaces -/

end MeasureTheory

open _root_.MeasureTheory

