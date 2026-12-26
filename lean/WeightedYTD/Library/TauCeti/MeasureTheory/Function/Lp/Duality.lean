/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.Duality of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.ExtremalRpow
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.RCLike.Rpow
import WeightedYTD.Library.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.Support
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.StronglyMeasurable.SpanningSets
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Holder
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Topology.Semicontinuity.Lindelof

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Norming `Lᵖ` functions by test functions

For Hölder conjugate exponents `1 / q + 1 / q' = 1`, the `L^q` norm of a function `h` is the
supremum of the pairings `|∫ h g|` over simple functions `g` of `L^{q'}` norm at most one. This
file proves the half of that duality which is used to bound a norm: if
`‖∫ h g‖ ≤ C ‖g‖_{q'}` for every simple `g ∈ L^{q'}`, then `‖h‖_q ≤ C`.

For `q < ∞` this holds for every `h ∈ L^q`, on any measure space. The test function is the
extremal one `conj g * |g| ^ (q - 2)` of a simple approximation `g` of `h`; the scalar statement
is the case `H = 𝕜` of the inner product version below, applied to `conj h`. For `q = ∞` it
needs the measure to be semifinite, for instance σ-finite: every measurable set of nonzero measure
must contain one of finite nonzero measure (on a measure with an atom of infinite measure every
integrable `g` vanishes on the atom). It then reduces to the case `q = 1` on a set of finite
positive measure where `‖h‖` is close to its essential supremum.

Testing against simple functions only, rather than against all of `L^{q'}`, is what makes the
statement usable when the pairings can only be computed on simple functions, as in the
Riesz–Thorin theorem. Together with Hölder's inequality, the duality bound shows that the
integral pairing `g ↦ (f ↦ ∫ g f dμ)` is a linear isometry from `L^q(μ)` to the continuous dual
of `L^q'(μ)` on a σ-finite measure space.

For functions with values in an inner product space, paired by `∫ ⟪h, g⟫`, the file proves the
duality bound for `q < ∞` against integrable simple test functions, as needed for the complex
interpolation spaces of the Lebesgue couple, where the pairings can only be computed on those:
first for `h ∈ L^q`, then, on a σ-finite measure space, for an arbitrary `h`, by applying the
first version to the truncations of `h` to the sets where it is bounded inside a spanning set.
As a corollary, for every `1 ≤ q ≤ ∞` the same bound holds against bounded test functions that
vanish off a set of finite measure, again without assuming `h ∈ L^q` in advance; the case `q = ∞`
tests `‖h‖` through `g • (h / ‖h‖)`. This is the form needed to prove that an operator defined on
`L²` maps `L² ∩ Lᵖ` into `L^q` by duality.

For functions `h` with values in a normed space `X`, paired with `X⋆`-valued test functions by
`∫ g x (h x)`, the same duality bound holds against simple test functions with values in any
linear subspace `Y ⊆ X⋆` that norms `X`: for `q < ∞` on any measure space, and for every
`1 ≤ q ≤ ∞` on a σ-finite one. For `q < ∞`, a simple approximation `φ` of `h` is tested against
functionals of `Y` that almost norm its finitely many values, which reduces the bound to the
scalar case; for `q = ∞` the case `q = 1` is applied on the sets where `h` is bounded. On an
arbitrary measure space the bound holds for every `q` when `h` is almost everywhere finitely
strongly measurable, by restricting to a set off which `h` vanishes and on which the measure is
σ-finite. With `Y = X⋆` this says that the integral pairing of `L^{q'}(μ; X⋆)` with `L^q(μ; X)` is
norming. The arbitrary-measure statement follows MatyMal (Tau Ceti PR
[#55120](https://github.com/TauCetiProject/TauCeti/pull/55120)).

For `h ∈ L²` and every `1 ≤ q ≤ ∞`, the `L^q` norm of `h` is the supremum of the real parts
of the `L²` pairings `⟪h, g⟫` over the `g ∈ L²` in the unit ball of `L^{q'}`, the form used to
norm mixed norms `L^p_t L^q_x`.

For `1 ≤ p < ∞` and `u ∈ Lᵖ(μ)` with values in an inner product space, the extremal function
`|u| ^ (p - 2) u` of `L^{p'}`, read with the convention `0 ^ s = 0` for `s ≠ 0` so that it vanishes
where `u` does, gives an explicit element of the duality set `J(u) = {f | f u = ‖u‖², ‖f‖ = ‖u‖}`:
the functional `v ↦ ‖u‖_p ^ (2 - p) ∫ ⟪|u| ^ (p - 2) u, v⟫ dμ`. For `1 < p < ∞` it is the only
element of `J(u)`; for `p = 1` the duality set is in general larger. This is the element through
which dissipativity of concrete operators on `Lᵖ` is verified: an operator `A` is dissipative
when `∫ ⟪|u| ^ (p - 2) u, A u⟫ ≤ 0` on its domain.

The integral Hölder bounds apply to arbitrary functions, using the convention that `eLpNorm`
is `∞` outside the almost everywhere strongly measurable functions.

## Main declarations

* `TauCeti.enorm_integral_mul_le`: Hölder's inequality `‖∫ u v‖ ≤ ‖u‖_p ‖v‖_q` for an integral.
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top`: the duality bound
  for `q < ∞`.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_semifinite`
  and `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le`: the
  duality bound for `q = ∞` on a semifinite and on a σ-finite measure space, without assuming
  `h ∈ L^∞` in advance.
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`: the duality bound for every
  `1 ≤ q ≤ ∞` on a σ-finite measure space.
* `MeasureTheory.Lp.enorm_integral_mul_le_of_apply_eq`: a continuous linear functional on
  `L^q'` that is integration against `h` satisfies the hypothesis of these duality bounds.
* `MeasureTheory.Lp.toDual`: on a σ-finite measure space, the integral pairing is a linear
  isometry `L^q(μ) → L^q'(μ)*`.
* `MeasureTheory.Lp.toDual_indicatorConstLp`: the value of the pairing at an indicator function.
* `MeasureTheory.Lp.exists_norm_le_one_integral_mul_eq`,
  `MeasureTheory.Lp.exists_ae_sum_norm_sq_le_one_sum_integral_mul_eq`: exact norming of elements
  and finite `ℓ²(L¹)` families in `L¹(μ)` by `L∞(μ)` test functions on any measure space.
* `TauCeti.enorm_integral_inner_le`: Hölder's inequality `‖∫ ⟪u, v⟫‖ ≤ ‖u‖_p ‖v‖_q`.
* `TauCeti.enorm_integral_inner_comm`: `‖∫ ⟪u, v⟫‖ = ‖∫ ⟪v, u⟫‖`.
* `TauCeti.two_mul_abs_integral_inner_le_of_sq_le_mul`: an `L²` pairing `∫ ⟪f, g⟫` with
  `‖f‖₂² ≤ A ‖g‖₂` absorbed into `ν ‖g‖₂²`, as in parabolic energy estimates.
* `TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub`: if `Gᵢ → F` in `Lᵖ` then
  `∫ ⟪Gᵢ, g⟫ → ∫ ⟪F, g⟫` for every `g ∈ L^q`.
* `TauCeti.aestronglyMeasurable_integral_inner_of_tendsto_eLpNorm_sub`: the pairing
  `b ↦ ∫ ⟪χ, U(b)⟫` of an almost everywhere limit `U(b)` in `Lˢ` of a family `uᵢ(b)` is almost
  everywhere strongly measurable when those of the `uᵢ` are.
* `TauCeti.tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub`: the same for
  families converging in a mixed norm `L^q_b Lˢ_x` and almost everywhere in `b`, tested against
  `θ(b) χ(x)`.
* `TauCeti.tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub`: the same for
  `L²`-valued families, with the pairings written as `L²` inner products.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_inner_le`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`: the duality
  bound for `q = ∞` and for every `1 ≤ q ≤ ∞`, on a σ-finite measure space, for inner product
  space valued functions, against bounded test functions of finite-measure support, without
  assuming `h ∈ L^q`.
* `AEMeasurable.eLpNorm_le_of_forall_lintegral_mul_le`: on a σ-finite measure space, an
  `ℝ≥0∞`-valued `U` with `∫⁻ U f ≤ K ‖f‖_p` for every `f` of finite `L^p` norm has
  `‖U‖_{p'} ≤ K`.
* `MeasureTheory.MemLp.innerLpCLM`: integration against `G ∈ L^q`, `f ↦ ∫ ⟪G, f⟫`, as a
  continuous linear functional on `L^{q'}` of norm at most `‖G‖_q`.
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le`:
  the duality bound for `q < ∞` for inner product space valued functions, against integrable
  simple test functions, for `h ∈ L^q` and, on a σ-finite measure space, without assuming
  `h ∈ L^q`.
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_apply_le`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le`,
  `MeasureTheory.AEFinStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le`: the duality
  bound for functions with values in a normed space `X`, against simple test functions with values
  in a norming subspace of `X⋆`, for `h ∈ L^q` with `q < ∞` on any measure space, on a σ-finite
  measure space for `q = ∞` and for every `1 ≤ q ≤ ∞` without assuming `h ∈ L^q`, and for every
  `1 ≤ q ≤ ∞` on any measure space when `h` is almost everywhere finitely strongly measurable.
* `MeasureTheory.MemLp.exists_simpleFunc_lt_enorm_integral_apply_of_lt_eLpNorm`: on any measure
  space, the `Y`-valued integrable simple functions of essential norm at most one norm
  `L¹(μ; X)`.
* `MeasureTheory.Lp.exists_eLpNorm_le_one_and_lt_re_inner`: for `1 ≤ q ≤ ∞`, the `L^q` norm of
  `h ∈ L²`, finite or not, is the supremum of `re ⟪h, g⟫` over the `g ∈ L²` in the unit ball of
  `L^{q'}`.
* `TopologicalSpace.IsSeparable.exists_seq_eLpNorm_eq_iSup_ofReal_re_inner`: a countable family
  of such `g` norms every element of a separable subset of `L²` in `L^q`.
* `MeasureTheory.Lp.exists_norm_le_rpow_and_ae_eq_rpow_sub_two_smul`: the extremal function
  `|u| ^ (p - 2) u` of `u ∈ Lᵖ` as an element of `L^{p'}` of norm at most `‖u‖_p ^ (p - 1)`.
* `MeasureTheory.Lp.exists_mem_dualitySet_apply_eq_integral`: integration against
  `‖u‖_p ^ (2 - p) |u| ^ (p - 2) u` lies in the duality set of `u ∈ Lᵖ`.

## References

* G. B. Folland, *Real Analysis*, second edition, Theorem 6.14.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Proposition 1.3.1 (the norming property of the duality pairing of Bochner spaces).
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Example II.3.26 (the duality set of an `Lᵖ` function).
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Chapter 7, §7.3 (the duality map of `Lᵖ`).
-/

public section

open _root_.MeasureTheory
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace TauCeti

variable {α E F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Hölder's inequality** for the integral of an inner product: `‖∫ ⟪u, v⟫‖ ≤ ‖u‖_p ‖v‖_q` for
Hölder conjugate exponents `p` and `q`. -/
theorem enorm_integral_inner_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {p q : ℝ≥0∞} [p.HolderConjugate q] {u v : α → H} :
    ‖∫ x, ⟪u x, v x⟫_𝕜 ∂μ‖ₑ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  calc ‖∫ x, ⟪u x, v x⟫_𝕜 ∂μ‖ₑ ≤ eLpNorm (fun x => ⟪u x, v x⟫_𝕜) 1 μ :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm u p μ * eLpNorm v q μ := by
        simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun a b => ⟪a, b⟫_𝕜) 1
          continuous_inner (ae_of_all _ fun x => by simpa using norm_inner_le_norm (u x) (v x))
          zero_lt_one

end TauCeti

namespace MeasureTheory

variable {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

open TauCeti

/-- The extremal test function of a simple function `φ ∈ L^q`, `q < ∞`: the integrable simple
function `g = |φ| ^ (q - 2) φ`, with `⟪φ, g⟫ = |φ| ^ q` and `‖g‖_{q'} ≤ ‖φ‖_q ^ (q - 1)`. -/
private theorem exists_simpleFunc_inner_eq_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q'] (hq : q ≠ ∞)
    {φ : SimpleFunc α H} (hφ : MemLp φ q μ) :
    ∃ g : SimpleFunc α H, Integrable g μ ∧ MemLp g q' μ ∧
      eLpNorm g q' μ ≤ eLpNorm φ q μ ^ (q.toReal - 1) ∧
      ∀ x, ⟪φ x, g x⟫_𝕜 = ((‖φ x‖ ^ q.toReal : ℝ) : 𝕜) := by
  have hr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hqq.one_le
  set g : SimpleFunc α H := φ.map fun c => ((‖c‖ ^ (q.toReal - 2) : ℝ) : 𝕜) • c
  have hg : ⇑g = fun x ↦ ((‖φ x‖ ^ (q.toReal - 2) : ℝ) : 𝕜) • φ x := by
    ext x
    simp [g]
  -- The extremal function vanishes where `φ` does, so it has finite-measure support.
  refine ⟨g, SimpleFunc.FinMeasSupp.integrable ?_,
    by rw [hg]; exact hφ.ofReal_rpow_sub_two_smul 𝕜 hq,
    by rw [hg]; exact hφ.eLpNorm_ofReal_rpow_sub_two_smul_le 𝕜 hq, fun x => ?_⟩
  · exact ((SimpleFunc.memLp_iff_finMeasSupp hq).1 hφ).map (by simp)
  · simpa [g] using inner_ofReal_rpow_sub_two_smul (𝕜 := 𝕜) (by linarith : q.toReal ≠ 0) (φ x)

/-- **Norming by simple functions, inner product version, `q < ∞`.** Let `q < ∞` and `q'` be
Hölder conjugate. If `h ∈ L^q` with values in an inner product space satisfies
`‖∫ ⟪h, g⟫‖ ≤ C ‖g‖_{q'}` for every integrable simple function `g`, then `‖h‖_q ≤ C`. -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    {h : α → H} (hh : MemLp h q μ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α H, Integrable g μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  -- Approximate `h` by a simple function `φ` and test against the extremal function of `φ`.
  obtain ⟨φ, hφ, hφmem⟩ := hh.exists_simpleFunc_eLpNorm_sub_lt hq hε2
  obtain ⟨g, hgint, hgmem, hgX, hφg⟩ := exists_simpleFunc_inner_eq_rpow (𝕜 := 𝕜) (q' := q') hq hφmem
  set X := eLpNorm φ q μ
  have hX : X ≠ ∞ := hφmem.eLpNorm_lt_top.ne
  -- The pairing of `φ` with its extremal function is `‖φ‖_q ^ q`.
  have hXr : X ^ q.toReal ≤ ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ := by
    simp_rw [hφg]
    exact (hφmem.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := 𝕜) hqq.ne_zero hq).le
  -- Replacing `φ` by `h` costs at most `‖h - φ‖_q ‖g‖_{q'}`.
  have hsplit : ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ ≤ (C + ε / 2) * X ^ (q.toReal - 1) := by
    have heq : ∫ x, ⟪φ x, g x⟫_𝕜 ∂μ =
        ∫ x, ⟪h x, g x⟫_𝕜 ∂μ - ∫ x, ⟪h x - φ x, g x⟫_𝕜 ∂μ := by
      rw [← integral_sub (hh.integrable_inner_of_holderConjugate hgmem)
        ((hh.sub hφmem).integrable_inner_of_holderConjugate hgmem)]
      congr 1 with x
      rw [inner_sub_left, sub_sub_cancel]
    calc ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ
        ≤ ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ + ‖∫ x, ⟪h x - φ x, g x⟫_𝕜 ∂μ‖ₑ := by
          rw [heq]
          exact eNorm_sub_le
      _ ≤ C * eLpNorm g q' μ + eLpNorm (h - ⇑φ) q μ * eLpNorm g q' μ :=
          add_le_add (hC g hgint) (TauCeti.enorm_integral_inner_le (u := h - ⇑φ))
      _ ≤ (C + ε / 2) * X ^ (q.toReal - 1) := by
          rw [← add_mul]
          gcongr
  -- Hence `‖φ‖_q ≤ C + ε / 2`, and `‖h‖_q ≤ ‖φ‖_q + ε / 2`.
  have hXle : X ≤ C + ε / 2 := ENNReal.le_of_rpow_le_mul_rpow_sub_one hX (hXr.trans hsplit)
  calc eLpNorm h q μ = eLpNorm ((h - ⇑φ) + ⇑φ) q μ := by simp
    _ ≤ eLpNorm (h - ⇑φ) q μ + X := eLpNorm_add_le hqq.one_le
    _ ≤ ε / 2 + (C + ε / 2) := by gcongr
    _ = C + ε := by rw [add_comm, add_assoc, ENNReal.add_halves]

/-- **Norming by simple functions, inner product version.** On a σ-finite measure space, let
`q < ∞` and `q'` be Hölder conjugate. If an almost everywhere strongly measurable `h` with values
in an inner product space satisfies `‖∫ ⟪h, g⟫‖ ≤ C ‖g‖_{q'}` for every integrable simple function
`g`, then `‖h‖_q ≤ C`.

Unlike `MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top`, `h` is not assumed to lie
in `L^q`: the bound is first proved for the truncations of `h` to the sets where it is bounded
inside a spanning set of the measure, which lie in `L^q`. -/
theorem AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [SigmaFinite μ] {q q' : ℝ≥0∞}
    [hqq : q.HolderConjugate q'] (hq : q ≠ ∞) {h : α → H} (hh : AEStronglyMeasurable h μ)
    {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α H, Integrable g μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  set h' := hh.mk h
  have hh' : StronglyMeasurable h' := hh.stronglyMeasurable_mk
  rw [eLpNorm_congr_ae hh.ae_eq_mk]
  refine Lp.eLpNorm_le_of_ae_tendsto (u := Filter.atTop)
    (f := fun N => (spanningSets μ N ∩ {x | ‖h' x‖ ≤ N}).indicator h')
    (Filter.Eventually.of_forall fun N => ?_)
    (fun N => (hh'.indicator (measurableSet_spanningSets_inter_norm_le hh' N)).aestronglyMeasurable)
    hh'.aestronglyMeasurable
    (ae_of_all _ fun x => tendsto_indicator_spanningSets_inter_norm_le h' x)
  -- The truncation `1_S h` lies in `L^q`; testing it against `g` tests `h` against `1_S g`.
  set S := spanningSets μ N ∩ {x | ‖h' x‖ ≤ N}
  have hS : MeasurableSet S := measurableSet_spanningSets_inter_norm_le hh' N
  have hmem : MemLp (S.indicator h') q μ :=
    memLp_indicator_of_forall_norm_le hh'.aestronglyMeasurable hS
      ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ N)).ne
      (fun _ hx => hx.2) q
  refine hmem.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top (𝕜 := 𝕜) (q' := q') hq
    fun g hg => ?_
  calc ‖∫ x, ⟪S.indicator h' x, g x⟫_𝕜 ∂μ‖ₑ = ‖∫ x, ⟪h x, g.restrict S x⟫_𝕜 ∂μ‖ₑ := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hh.ae_eq_mk] with x hx
        rw [g.restrict_apply hS]
        by_cases hxS : x ∈ S <;> simp [hxS, hx, h']
    _ ≤ C * eLpNorm (g.restrict S) q' μ :=
        hC _ (by rw [g.coe_restrict hS]; exact hg.indicator hS)
    _ ≤ C * eLpNorm g q' μ := by
        rw [g.coe_restrict hS]
        gcongr
        exact eLpNorm_indicator_le _ hS.nullMeasurableSet

/-- **Norming by simple functions, `q < ∞`.** Let `q < ∞` and `q'` be Hölder conjugate. If
`h ∈ L^q` satisfies `‖∫ h g‖ ≤ C ‖g‖_{q'}` for every simple function `g ∈ L^{q'}`, then
`‖h‖_q ≤ C`. -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {h : α → 𝕜} (hh : MemLp h q μ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g q' μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  -- This is the inner product version for `H = 𝕜`, applied to `conj h`.
  rw [← eLpNorm_star]
  refine hh.star.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top (𝕜 := 𝕜) (q' := q') hq
    fun g hg => ?_
  simpa [RCLike.inner_apply', mul_comm] using
    hC g (SimpleFunc.memLp_of_finite_measure_preimage _ (SimpleFunc.integrable_iff.1 hg))

/-- The finite-measure step of the `q = ∞` norming lemmas: if `h` is normed against simple
functions in `L¹` with the constant `C`, then for a measurable set `F` of finite measure with
`1_F h ∈ L¹`, testing `1_F h` against simple functions in `L∞` gives `‖1_F h‖₁ ≤ C μ(F)`. -/
private theorem eLpNorm_indicator_le_mul_measure_of_forall_enorm_integral_mul_le {h : α → 𝕜}
    {F : Set α} (hFm : MeasurableSet F) (hFtop : μ F < ∞) (hk : MemLp (F.indicator h) 1 μ)
    {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g 1 μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm (F.indicator h) 1 μ ≤ C * μ F := by
  refine hk.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := ∞) ENNReal.one_ne_top
    fun g _ => ?_
  have hgF : eLpNorm (g.restrict F) 1 μ ≤ μ F * eLpNorm g ∞ μ := by
    rw [SimpleFunc.coe_restrict _ hFm]
    refine (eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top (f := g)
      (g.aestronglyMeasurable.indicator hFm) 1).trans ?_
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    gcongr
    exact Measure.restrict_le_self
  have hgmem : MemLp (g.restrict F) 1 μ :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      (hgF.trans_lt (ENNReal.mul_lt_top hFtop (g.memLp_top μ).eLpNorm_lt_top))
  calc ‖∫ x, F.indicator h x * g x ∂μ‖ₑ = ‖∫ x, h x * g.restrict F x ∂μ‖ₑ := by
        congr 2 with x
        rw [SimpleFunc.restrict_apply _ hFm]
        by_cases hx : x ∈ F <;> simp [hx]
    _ ≤ C * eLpNorm (g.restrict F) 1 μ := hC _ hgmem
    _ ≤ C * (μ F * eLpNorm g ∞ μ) := by gcongr
    _ = C * μ F * eLpNorm g ∞ μ := (mul_assoc _ _ _).symm

/-- **Norming by simple functions, `q = ∞`, on a semifinite measure space.** Let `μ` be
semifinite, in the sense that every measurable set of nonzero measure contains a measurable
subset of finite nonzero measure, and let `h` be almost everywhere strongly measurable. If `h`
satisfies `‖∫ h g‖ ≤ C ‖g‖₁` for every simple function `g ∈ L¹`, then `‖h‖_∞ ≤ C`. In particular
`h ∈ L^∞` as soon as `C < ∞`.

Some hypothesis on `μ` is needed: if `μ` takes only the values `0` and `∞`, then every simple
function in `L¹` vanishes almost everywhere, so the hypothesis on `h` holds with `C = 0` for every
`h`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_semifinite
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    {h : α → 𝕜} (hmeas : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g 1 μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  by_contra! hlt
  obtain ⟨t, hCt, htN⟩ := exists_between hlt
  set h' := hmeas.mk h
  have hhh' : h =ᵐ[μ] h' := hmeas.ae_eq_mk
  -- The set `{t < ‖h‖}` has positive measure, so by semifiniteness it contains a set of finite
  -- positive measure; we first cut it down to a set on which `h` is bounded.
  have hE : MeasurableSet {x | t < ‖h' x‖ₑ} :=
    measurableSet_lt measurable_const hmeas.stronglyMeasurable_mk.measurable.eNorm
  have hG (N : ℕ) : MeasurableSet {x | ‖h' x‖ₑ ≤ N} :=
    measurableSet_le hmeas.stronglyMeasurable_mk.measurable.eNorm measurable_const
  have hpos : 0 < μ {x | t < ‖h' x‖ₑ} := by
    refine pos_iff_ne_zero.2 fun hnull => htN.not_ge ?_
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hhh', measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
    rw [hx]
    simpa using hx'
  -- some bounded slice `{t < ‖h' x‖ₑ} ∩ {‖h' x‖ₑ ≤ N}` has positive measure
  have hcover : {x | t < ‖h' x‖ₑ} ⊆ ⋃ N : ℕ, {x | t < ‖h' x‖ₑ} ∩ {x | ‖h' x‖ₑ ≤ N} := fun x hx ↦ by
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (eNorm_ne_top (x := h' x))
    exact Set.mem_iUnion.2 ⟨N, hx, hN.le⟩
  obtain ⟨N, hNpos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (hpos.trans_le (measure_mono hcover)).ne'
  obtain ⟨F, hFE, hFm, hF0, hFtop⟩ := hμ _ (hE.inter (hG N)) hNpos.ne'
  -- The case `q = 1`, applied to `1_F h`, bounds `∫_F ‖h‖` by `C μ(F)`.
  have hk : MemLp (F.indicator h) 1 μ := by
    rw [memLp_indicator_iff_restrict hFm.nullMeasurableSet, memLp_one_iff_integrable]
    refine Measure.integrableOn_of_bounded (M := N) hFtop.ne hmeas ?_
    filter_upwards [ae_restrict_of_ae hhh', ae_restrict_mem hFm] with x hx hxF
    have h2 : ‖h' x‖ₑ ≤ (N : ℝ≥0∞) := (hFE hxF).2
    rw [hx]
    simpa [← ofReal_norm] using h2
  have hkC := eLpNorm_indicator_le_mul_measure_of_forall_enorm_integral_mul_le hFm hFtop hk hC
  -- On the other hand `‖h‖ > t` on `F`, so `t μ(F) ≤ C μ(F)`, contradicting `C < t`.
  have hlow : t * μ F ≤ eLpNorm (F.indicator h) 1 μ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hFm.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm hmeas.restrict, ← setLIntegral_const]
    refine setLIntegral_mono_ae hmeas.eNorm.restrict ?_
    filter_upwards [hhh'] with x hx hxF
    rw [hx]
    exact (hFE hxF).1.le
  exact ((ENNReal.mul_le_mul_iff_left hF0 hFtop.ne).1 (hlow.trans hkC)).not_gt hCt

/-- **Norming by simple functions, `q = ∞`.** On a σ-finite measure space, let `h` be almost
everywhere strongly measurable. If `h` satisfies
`‖∫ h g‖ ≤ C ‖g‖₁` for every simple function `g ∈ L¹`, then `‖h‖_∞ ≤ C`. In particular `h ∈ L^∞`
as soon as `C < ∞`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le [SigmaFinite μ]
    {h : α → 𝕜} (hmeas : AEStronglyMeasurable h μ)
    {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g 1 μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  refine hmeas.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_semifinite (fun s hs hs0 ↦ ?_) hC
  obtain ⟨t, ht, hts, ht0, htop⟩ :=
    Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.2 hs0)
  exact ⟨t, hts, ht, ht0.ne', htop⟩

/-- **Norming by bounded functions of finite-measure support, `q = ∞`.** On a σ-finite measure
space, if an almost everywhere strongly measurable `h` with values in an inner product space
satisfies `‖∫ ⟪h, g⟫‖ ≤ C ‖g‖₁` for every bounded `g` vanishing off a set of finite measure, then
`‖h‖_∞ ≤ C`. Test `‖h‖` against simple functions `g ∈ L¹` through `g • (h / ‖h‖)`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_inner_le
    [SigmaFinite μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {h : α → H}
    (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ (g : α → H) (s : Set α), μ s ≠ ∞ → (∀ x, x ∉ s → g x = 0) → MemLp g ∞ μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  have hn : AEStronglyMeasurable (fun x ↦ ((‖h x‖ : ℝ) : 𝕜)) μ :=
    (RCLike.continuous_ofReal.comp continuous_norm).comp_aestronglyMeasurable hh
  rw [← eLpNorm_congr_norm_ae hn hh (ae_of_all _ fun x ↦ by simp)]
  refine hn.eLpNorm_top_le_of_forall_enorm_integral_mul_le fun g hg ↦ ?_
  set g₁ : α → H := fun x ↦ g x • ((‖h x‖⁻¹ : ℝ) : 𝕜) • h x
  -- `‖h x‖⁻¹ • h x` is the extremal vector `‖h x‖ ^ (r - 2) • h x` of the case `r = 1`.
  have hext : ∀ x, ((‖h x‖⁻¹ : ℝ) : 𝕜) • h x = ((‖h x‖ ^ ((1 : ℝ) - 2) : ℝ) : 𝕜) • h x :=
    fun x ↦ by norm_num [Real.rpow_neg_one]
  have hg₁ : ∀ x, ‖g₁ x‖ ≤ ‖g x‖ := fun x ↦ by
    dsimp only [g₁]
    rw [norm_smul, hext]
    refine mul_le_of_le_one_right (norm_nonneg _)
      ((norm_ofReal_rpow_sub_two_smul_le (𝕜 := 𝕜) 1 (h x)).trans ?_)
    norm_num
  have hinv : AEStronglyMeasurable (fun x ↦ ((‖h x‖⁻¹ : ℝ) : 𝕜)) μ :=
    (RCLike.continuous_ofReal.measurable.comp_aemeasurable
      hh.norm.aemeasurable.inv).aestronglyMeasurable
  have hg₁m : AEStronglyMeasurable g₁ μ := g.aestronglyMeasurable.smul (hinv.smul hh)
  have hint : ∫ x, ⟪h x, g₁ x⟫_𝕜 ∂μ = ∫ x, ((‖h x‖ : ℝ) : 𝕜) * g x ∂μ := by
    congr 1 with x
    dsimp only [g₁]
    rw [hext, inner_smul_right, inner_ofReal_rpow_sub_two_smul one_ne_zero, Real.rpow_one,
      mul_comm]
  calc ‖∫ x, ((‖h x‖ : ℝ) : 𝕜) * g x ∂μ‖ₑ = ‖∫ x, ⟪h x, g₁ x⟫_𝕜 ∂μ‖ₑ := by rw [hint]
    _ ≤ C * eLpNorm g₁ 1 μ :=
        hC g₁ _ (g.measure_support_lt_top_of_memLp hg ENNReal.one_ne_top).ne
          (fun x hx ↦ by simp [g₁, Function.notMem_support.1 hx])
          ((g.memLp_top μ).of_le hg₁m (ae_of_all _ hg₁))
    _ ≤ C * eLpNorm g 1 μ := by gcongr; exact eLpNorm_mono hg₁m hg₁

/-- **Norming by bounded functions of finite-measure support.** On a σ-finite measure space, let
`q` and `q'` be Hölder conjugate. If an almost everywhere strongly measurable `h` with values in
an inner product space satisfies `‖∫ ⟪h, g⟫‖ ≤ C ‖g‖_{q'}` for every bounded `g` vanishing off a
set of finite measure, then `‖h‖_q ≤ C`.

Unlike `MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`, `h` is not assumed to lie in `L^q`:
when `C < ∞`, membership in `L^q` follows from the conclusion. The test functions lie in every
`Lˢ`, so the hypothesis only involves pairings that are defined, for instance, for every
`h ∈ L²`. -/
theorem AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {h : α → H} (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ (g : α → H) (s : Set α), μ s ≠ ∞ → (∀ x, x ∉ s → g x = 0) → MemLp g ∞ μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').1 rfl
    exact hh.eLpNorm_top_le_of_forall_enorm_integral_inner_le hC
  · exact hh.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le hq fun g hg =>
      hC g (Function.support g)
        (SimpleFunc.finMeasSupp_iff_support.1 (SimpleFunc.integrable_iff_finMeasSupp.1 hg)).ne
        (fun _ => Function.notMem_support.1) (g.memLp_top μ)

end MeasureTheory


