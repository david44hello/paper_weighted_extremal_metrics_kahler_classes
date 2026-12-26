/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.BumpFunction.Cutoff of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Geometry.Manifold.PartitionOfUnity
import WeightedYTD.Library.TauCeti.Analysis.Calculus.ContDiff.Cutoff
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
import WeightedYTD.Library.TauCeti.Analysis.Calculus.SmoothSeries
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Average
import WeightedYTD.Library.TauCeti.Topology.EMetricSpace.Lipschitz

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smooth cutoffs for compact subsets

This module provides smooth, compactly supported cutoffs for compact subsets of a
finite-dimensional real normed space. The cutoff is equal to one on a neighborhood of the compact
set and has topological support in a prescribed open set, which is the localization step used for
compact exhaustions in domain arguments; between the sublevel sets `{ν ≤ a}` and `{ν ≥ b}` of a
continuous function with compact sublevel set `{ν ≤ a}` it gives a cutoff whose derivative vanishes
where `ν > b` (`IsCompact.exists_contDiff_cutoff_sublevel`), and its complement `1 - ψ` is a
cutoff onto `{ν ≥ b}` vanishing near `{ν ≤ a}` (`IsCompact.exists_contDiff_cutoff_superlevel`).
A compact set covered by open sets
carries a finite smooth partition of unity by nonnegative compactly supported functions, each with
topological support in a member of the cover, whose sum is at most one everywhere and one on the
compact set (`IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one`). Taking differences of
consecutive cutoffs along a compact exhaustion gives a nonnegative decomposition of unity of an
open set by compactly supported smooth functions, with partial sums at most one, together with
cutoffs equal to one on their supports which are locally finite in the open set
(`IsOpen.exists_contDiff_decomposition_cutoff`); this is the gluing device for global
approximation on a domain. Multiplying by a cutoff turns a
function which is `C^k` on an open set containing its support into a `C^k` function on the whole
space (`ContDiffOn.contDiff_smul_of_tsupport_subset`). In particular a function `C^k` on `U × G`
agrees, at positions near a compact subset of `U`, with a function `C^k` on the whole product
which keeps its periods in the second coordinate
(`ContDiffOn.exists_contDiff_eventually_eq_prod_univ`). On a set where the cutoff is one nearby the
`Lᵖ` norm of the derivative of a function is at most that of its cut-off version
(`TauCeti.eLpNorm_fderiv_restrict_le_of_subset_interior`), and a `C¹` cutoff supported in `P`
multiplies a map dominated with its derivative by a jet `J` into a map whose derivative is bounded
in `Lᵖ` by `J` on `P` (`TauCeti.eLpNorm_fderiv_smul_le_of_tsupport_subset`). Locally finite sums
of smooth functions are smooth (`Finset.contDiffAt_tsum_of_eventually_eq_zero`). In particular the
integer translates `(x, t) ↦ f (x, t + n)` of a compactly supported map are locally finite
(`TauCeti.exists_finset_eventually_eq_zero_add_intCast`), so its periodization `Σₙ f (x, t + n)`
is `C^k` when `f` is (`TauCeti.contDiff_tsum_add_intCast`); it has period one in `t`
(`TauCeti.periodic_tsum_add_intCast`), and when `f` is supported in `E × (0, 1)` it vanishes for
`x` outside a compact set and agrees with `f` near `E × (0, 1)`
(`TauCeti.exists_contDiff_periodic_eventuallyEq`). A compactly supported `C¹`
function is bounded and Hölder continuous with every exponent at most one
(`ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport`); for a `C³` function one constant
bounds it, its first two derivatives and their Hölder constants uniformly over all translates
(`ContDiff.exists_forall_holderWith_translate_and_norm_le_of_hasCompactSupport`). In particular,
for radii `ρ < R` the translates of one cutoff give cutoffs between `closedBall x₀ ρ` and
`ball x₀ R` about every centre `x₀` with such a common constant
(`TauCeti.exists_forall_contDiff_cutoff_holderWith_and_norm_le`).

The cutoff of a compact set also comes in a form that is eventually equal to one near every point
of the set (`IsCompact.exists_contDiff_cutoff_eventuallyEq_one`) and in a form whose value and
gradient are bounded by a common constant (`IsCompact.exists_contDiff_cutoff_with_bounds`; for a
given compactly supported `C¹` function, `ContDiff.exists_abs_le_and_norm_gradient_le`). Through a
continuous map `κ`, a compactly supported `φ` has such a cutoff `θ` with `θ ∘ κ = 1` near the
support of `φ` (`HasCompactSupport.exists_contDiff_eventually_comp_eq_one`). A bilinear
product `L (f x) (g x)` is globally `C^k` when `g` is supported inside an open set on which `f` and
`g` are `C^k` (`ContinuousLinearMap.contDiff_of_tsupport_subset_right`), and satisfies the usual
derivative rule when `g` is differentiable and `f` is differentiable on that set
(`ContinuousLinearMap.fderiv_of_tsupport_subset_right`). A compact set disjoint from a closed set
has a smooth compactly supported Urysohn function, equal to one exactly on the compact set and
vanishing on the closed one (`IsCompact.exists_contDiff_hasCompactSupport_eq_one_iff`).

It also provides radial cutoffs between two concentric closed balls of radii `r < R` whose gradient
is at most `c / (R - r)` and whose second derivative is at most `c / (R - r)²` for a universal
constant `c`, the quantitative form needed by iteration arguments over families of balls with
shrinking gaps; on a proper space the outer closed ball can be replaced by an open one, with compact
support (`TauCeti.exists_forall_contDiff_cutoff_ball`). With such a cutoff of small gradient, an
angle `θ` rising from `0` to `π / 2` across an annulus gives the IMS-type partition
`cos² θ + sin² θ = 1` with gradients at most a prescribed `ε`
(`TauCeti.exists_contDiff_angle_cutoff`). On the line, a smooth cutoff of the identity equals `s` on
`[-r, r]` and vanishes outside `(-R, R)` (`TauCeti.exists_contDiff_cutoff_id`); in any normed space
with smooth bumps, a smooth map into `ball x ε` is the identity on `closedBall x r` and constant
outside `ball x ε` (`TauCeti.exists_contDiff_cutoff_self`). On an inner product
space, a smooth, even, compactly supported cutoff equals one on the annulus `r ≤ ‖ξ‖ ≤ R` and
vanishes on the ball of radius `r / 2` (`TauCeti.exists_contDiff_cutoff_annulus`). Smooth plateaus
supported in `[c - r - 1, c + r + 1]` have `L²` mass at least `2 r` and derivative energy bounded
independently of `c` and `r` (`TauCeti.exists_forall_contDiff_plateau`). The squared gradient of a
function supported in a closed ball with bounded gradient there has integral at most the squared
bound times the volume of the ball
(`TauCeti.setIntegral_norm_gradient_sq_le_of_tsupport_subset_closedBall`).

On a finite-dimensional real normed space, for a constant `C` depending only on the space, every
ball of radius `r` has a cutoff that is one on it and zero beyond radius `2 r`, with derivative of
norm at most `C r⁻¹` (`TauCeti.exists_cutoff_fderiv_bound`); on the balls of radius `n + 1` these
form smooth compactly supported cutoffs tending to one pointwise with derivatives of norm
`O(1 / n)` (`TauCeti.exists_expanding_cutoff`). For a cutoff `χ` equal to one on the
closed ball of radius `R` and zero beyond radius `2 R`, with `‖Dχ‖ ≤ A` everywhere, and data `u`
with `‖x‖ ‖u x‖ ≤ M` for `R ≤ ‖x‖ ≤ 2 R` and `0 ≤ M`, the product `‖Dχ x‖ ‖u x‖` is at most
`A (M / R)` on the closed ball of radius `2 R` and vanishes outside it
(`TauCeti.norm_fderiv_mul_norm_le_indicator`).

Finally, the space-time cut-offs `(t, x) ↦ χ (s • x) * φ (t, x)` of a function `φ` vanishing outside
a time interval, for a bump `χ` and a small scale `s`, have compact support
(`ContDiffBump.hasCompactSupport_cutoff_mul`). Where `φ` is differentiable at `q`, the derivative
at `q` applied to `(1, w)` is `χ (s • q.2) * φ' (1, w) + φ q * χ' (s • w)`
(`ContDiffBump.fderiv_cutoff_mul_apply`), where `φ'` and `χ'` are the derivatives at `q` and at
`s • q.2`. For `‖s‖ ≤ 1` and bounds `C`, `B`, `D` on `‖φ'‖`, `‖φ q‖` and `‖χ'‖`, this expression,
which is defined without any differentiability, has norm at most `(C + B * D) * (1 + ‖w‖)`
(`ContDiffBump.norm_cutoff_fderiv_le`). With `φ' (1, w)` and `φ q` replaced by arbitrary reals
`c` and `d`, it tends to `c` as `s → 0` (`ContDiffBump.tendsto_cutoff_fderiv_add`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- A compact set contained in an open set admits a smooth cutoff equal to one on a neighborhood
of the compact set.

The cutoff takes values in `[0, 1]`, has compact support, and its topological support is contained
in the prescribed open set. -/
theorem _root_.IsCompact.exists_contDiff_cutoff [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        K ⊆ interior (ψ ⁻¹' {1}) ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U := by
  obtain ⟨L, hL, hL_closed, hKL, hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨f, hfK, hfL, hf_range⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (modelWithCornersSelf ℝ E)
      hK.isClosed hKL (n := (⊤ : ℕ∞))
  let ψ : E → ℝ := f
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact f.contMDiff.contDiff
  have hψ_eq_one_nhds : K ⊆ interior (ψ ⁻¹' {1}) := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_nhdsSet_iff_forall.mp hfK x hx
  have hψ_support : support ψ ⊆ L := by
    intro x hx
    by_contra hnot
    exact hx (hfL x hnot)
  have hψ_compact : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hL hψ_support
  have hψ_tsupp : tsupport ψ ⊆ U := by
    rw [tsupport]
    exact (closure_minimal hψ_support hL_closed).trans hLU
  have hψ_range : range ψ ⊆ Icc 0 1 := by
    rintro y ⟨x, rfl⟩
    exact hf_range x
  exact ⟨ψ, hψ_smooth, hψ_range, hψ_eq_one_nhds, hψ_compact, hψ_tsupp⟩

/-- A compact set contained in an open set admits a smooth cutoff that is eventually equal to one
near every point of the compact set: the form of `IsCompact.exists_contDiff_cutoff` that is used
pointwise.

The cutoff takes values in `[0, 1]`, has compact support, and its topological support is contained
in the prescribed open set. -/
theorem _root_.IsCompact.exists_contDiff_cutoff_eventuallyEq_one [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U := by
  obtain ⟨ψ, hψ, hr, h1, hc, hs⟩ := hK.exists_contDiff_cutoff hU hKU
  exact ⟨ψ, hψ, hr, fun x hx => mem_interior_iff_mem_nhds.1 (h1 hx), hc, hs⟩

/-- A compact set contained in an open set admits a smooth cutoff whose value and gradient are
bounded by a common nonnegative constant. -/
theorem _root_.IsCompact.exists_contDiff_cutoff_with_bounds [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ, ∃ M : ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        K ⊆ interior (ψ ⁻¹' {1}) ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
          0 ≤ M ∧ (∀ x, |ψ x| ≤ M) ∧ ∀ x, ‖∇ ψ x‖ ≤ M := by
  obtain ⟨ψ, hψ, hψ_range, hψ_one_nhds, hψ_cpt, hψ_ts⟩ :=
    hK.exists_contDiff_cutoff hU hKU
  have hψ_mem : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x => hψ_range (mem_range_self x)
  obtain ⟨C, hC⟩ := (hψ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    ((hψ_cpt.fderiv ℝ).norm)
  let M : ℝ := max 1 C
  have hM0 : (0 : ℝ) ≤ M := zero_le_one.trans (le_max_left _ _)
  have hψM : ∀ x, |ψ x| ≤ M := fun x => by
    rw [abs_of_nonneg (hψ_mem x).1]
    exact (hψ_mem x).2.trans (le_max_left _ _)
  have hgradψM : ∀ x, ‖∇ ψ x‖ ≤ M := fun x => by
    rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact (hC ⟨x, rfl⟩).trans (le_max_right _ _)
  exact ⟨ψ, M, hψ, hψ_range, hψ_one_nhds, hψ_cpt, hψ_ts, hM0, hψM, hgradψM⟩

/-- A compactly supported `C¹` function and its gradient are bounded by a common nonnegative
constant. -/
theorem _root_.ContDiff.exists_abs_le_and_norm_gradient_le [InnerProductSpace ℝ E]
    [CompleteSpace E] {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcpt : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |ψ x| ≤ M) ∧ ∀ x, ‖∇ ψ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt.norm
  obtain ⟨D, hD⟩ := (hψ.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hcpt.fderiv ℝ).norm
  refine ⟨max 0 (max C D), le_max_left _ _, fun x => ?_, fun x => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hC ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact (hD ⟨x, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A bilinear product is globally `C^k` when both factors are locally `C^k` on an open set
containing the topological support of the second factor. The first factor is unrestricted
outside that open set. -/
theorem _root_.ContinuousLinearMap.contDiff_of_tsupport_subset_right {𝕜 A B G : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {k : WithTop ℕ∞}
    (L : A →L[𝕜] B →L[𝕜] G) {f : E → A} {g : E → B} {s : Set E}
    (hf : ContDiffOn 𝕜 k f s) (hg : ContDiffOn 𝕜 k g s) (hs : IsOpen s)
    (hgs : tsupport g ⊆ s) : ContDiff 𝕜 k (fun x => L (f x) (g x)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ s
  · exact L.isBoundedBilinearMap.contDiff.contDiffAt.comp x
      ((hf.contDiffAt (hs.mem_nhds hx)).prodMk (hg.contDiffAt (hs.mem_nhds hx)))
  · have h0 : (fun x => L (f x) (g x)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hgs h)] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- A product `ψ • g` is `C^k` on the whole space when `ψ` and `g` are `C^k` on an open set `s`
containing the topological support of `ψ`: this is how a cutoff `ψ` globalizes a function given
on `s`. -/
theorem _root_.ContDiffOn.contDiff_smul_of_tsupport_subset {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : WithTop ℕ∞} {ψ : E → 𝕜} {g : E → F} {s : Set E}
    (hg : ContDiffOn 𝕜 k g s) (hs : IsOpen s) (hψ : ContDiffOn 𝕜 k ψ s)
    (hψs : tsupport ψ ⊆ s) : ContDiff 𝕜 k (fun x => ψ x • g x) :=
  contDiffOn_univ.1 <| TauCeti.contDiffOn_smul_of_tsupport_subset hψ
    (hg.mono Set.inter_subset_right) hs hψs

/-- A compactly supported `C¹` function is bounded, and Hölder continuous with every exponent
`α ≤ 1`, with one constant `C` for both: it is Lipschitz and of bounded oscillation. -/
theorem _root_.ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderWith C α φ ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hB' (x : E) : ‖φ x‖ ≤ (2 * B.toNNReal : ℝ≥0) := by
    push_cast
    linarith [hB x, Real.le_coe_toNNReal B, B.toNNReal.coe_nonneg]
  have h₀ : HolderWith (2 * B.toNNReal) 0 φ := fun x y => by
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal]
    push_cast
    linarith [dist_le_norm_add_norm (φ x) (φ y), hB x, hB y, Real.le_coe_toNNReal B]
  exact ⟨_, h₀.of_le_of_le (holderWith_one.2 hK) zero_le hα,
    fun x => (hB' x).trans (by exact_mod_cast le_max_left _ _)⟩

/-- A compact-exhaustion term in an open set admits a smooth cutoff supported in the interior of
the next term. In infinite dimension compact sets have empty interior (Riesz), so every term of
the exhaustion is empty and the zero function is such a cutoff. -/
theorem _root_.CompactExhaustion.exists_contDiff_cutoff [NormedSpace ℝ E]
    {Omega : Opens E} (K : CompactExhaustion Omega) (n : ℕ) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        (Subtype.val : Omega → E) '' K n ⊆ interior (ψ ⁻¹' {1}) ∧
        HasCompactSupport ψ ∧
          tsupport ψ ⊆ (Subtype.val : Omega → E) '' interior (K (n + 1)) := by
  have hK : IsCompact ((Subtype.val : Omega → E) '' K n) :=
    (K.isCompact n).image continuous_subtypeVal
  have hU : IsOpen ((Subtype.val : Omega → E) '' interior (K (n + 1))) :=
    Omega.isOpen.isOpenMap_subtypeVal _ isOpen_interior
  have hKU :
      (Subtype.val : Omega → E) '' K n ⊆ (Subtype.val : Omega → E) '' interior (K (n + 1)) :=
    image_mono (K.subset_interior_succ n)
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- A point of `K n` would have the compact neighbourhood `K (n + 1)` in `E`.
    refine ⟨0, contDiff_const, by simp, fun _ hx => absurd ?_ hE,
      HasCompactSupport.zero, by simp⟩
    exact FiniteDimensional.of_totallyBounded_nhds ℝ (hU.mem_nhds (hKU hx))
      (((K.isCompact (n + 1)).image continuous_subtypeVal).totallyBounded.subset
        (image_mono interior_subset))
  exact hK.exists_contDiff_cutoff hU hKU

/-- Prepending the zero function to a sequence of cutoffs `eta n`, where `eta n` is one near `L n`
and supported in `V (n + 1)`, gives cutoffs `eta' n` that are one near `L m` for every `m < n` and
supported in `V n`. -/
private theorem exists_cutoffs_shift [NormedSpace ℝ E] {L V : ℕ → Set E} {eta : ℕ → E → ℝ}
    (heta : ∀ n, ContDiff ℝ ∞ (eta n)) (heta_range : ∀ n, range (eta n) ⊆ Icc 0 1)
    (heta_one : ∀ n, L n ⊆ interior (eta n ⁻¹' {1})) (heta_cpt : ∀ n, HasCompactSupport (eta n))
    (heta_ts : ∀ n, tsupport (eta n) ⊆ V (n + 1)) (hLmono : Monotone L) :
    ∃ eta' : ℕ → E → ℝ, eta' 0 = 0 ∧ (∀ n, ContDiff ℝ ∞ (eta' n)) ∧
      (∀ n, HasCompactSupport (eta' n)) ∧ (∀ n x, eta' n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, tsupport (eta' n) ⊆ V n) ∧ ∀ m n, m < n → L m ⊆ interior (eta' n ⁻¹' {1}) := by
  refine ⟨fun n => Nat.casesOn n 0 eta, rfl, fun n => ?_, fun n => ?_, fun n x => ?_,
    fun n => ?_, fun m n hmn => ?_⟩
  · cases n
    exacts [contDiff_const, heta _]
  · cases n
    exacts [HasCompactSupport.zero, heta_cpt _]
  · cases n
    exacts [by simp, heta_range _ (mem_range_self x)]
  · cases n
    · simp
    · exact heta_ts _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    exact (hLmono (by omega)).trans (heta_one (m + k))

/-- A point in the interior of the preimage of `{1}` is mapped to `1`. -/
private theorem eq_one_of_mem_interior {X : Type*} [TopologicalSpace X] {f : X → ℝ} {y : X}
    (h : y ∈ interior (f ⁻¹' {1})) : f y = 1 := by
  simpa only [mem_preimage, mem_singleton_iff] using interior_subset h

/-- Differences `zeta j = eta' (j + 1) - eta' j` of cutoffs `eta' n`, where `eta' 0 = 0` and
`eta' n` is one near `L m` for `m < n` and supported in `V n`, are smooth, compactly supported and
nonnegative, telescope to `eta' N`, and have support in `V (j + 1)` away from `L (j - 1)`. -/
private theorem exists_telescoping_cutoff_differences [NormedSpace ℝ E] {L V : ℕ → Set E}
    {eta' : ℕ → E → ℝ}
    (hL0 : L 0 = ∅) (hVL : ∀ n, V n ⊆ L n)
    (heta'0 : eta' 0 = 0) (heta'_smooth : ∀ n, ContDiff ℝ ∞ (eta' n))
    (heta'_cpt : ∀ n, HasCompactSupport (eta' n)) (heta'_range : ∀ n x, eta' n x ∈ Icc (0 : ℝ) 1)
    (heta'_ts : ∀ n, tsupport (eta' n) ⊆ V n)
    (heta'_one : ∀ m n, m < n → L m ⊆ interior (eta' n ⁻¹' {1})) :
    ∃ zeta : ℕ → E → ℝ, (∀ j, ContDiff ℝ ∞ (zeta j)) ∧ (∀ j, HasCompactSupport (zeta j)) ∧
      (∀ j, tsupport (zeta j) ⊆ V (j + 1) \ L (j - 1)) ∧ (∀ j x, 0 ≤ zeta j x) ∧
      ∀ N y, ∑ j ∈ Finset.range N, zeta j y = eta' N y := by
  let zeta : ℕ → E → ℝ := fun j x => eta' (j + 1) x - eta' j x
  -- `eta' (j + 1) = 1` on `V j ⊆ L j`, so `tsupport (eta' j) ⊆ tsupport (eta' (j + 1))`
  have hzeta_ts : ∀ j, tsupport (zeta j) ⊆ V (j + 1) := fun j =>
    (tsupport_sub _ _).trans <| union_subset (heta'_ts (j + 1)) fun x hx =>
      heta'_ts (j + 1) <| subset_tsupport _ <| by
        rw [mem_support,
          eq_one_of_mem_interior (heta'_one j (j + 1) j.lt_succ_self (hVL j (heta'_ts j hx)))]
        exact one_ne_zero
  -- `zeta j` vanishes near `L (j - 1)`, where both cutoffs equal one
  have hzeta_L : ∀ j, ∀ x ∈ L (j - 1), x ∉ tsupport (zeta j) := fun j x hx => by
    cases j with
    | zero => simp [hL0] at hx
    | succ k =>
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1
          (heta'_one k (k + 1) k.lt_succ_self hx)),
        interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1
          (heta'_one k (k + 2) (by omega) hx))] with y hy₁ hy₂
      have h₁ : eta' (k + 1) y = 1 := eq_one_of_mem_interior hy₁
      have h₂ : eta' (k + 1 + 1) y = 1 := eq_one_of_mem_interior hy₂
      simp only [zeta, Pi.zero_apply, h₁, h₂, sub_self]
  refine ⟨zeta, fun j => (heta'_smooth (j + 1)).sub (heta'_smooth j),
    fun j => (heta'_cpt (j + 1)).sub (heta'_cpt j),
    fun j x hx => ⟨hzeta_ts j hx, fun hxL => hzeta_L j x hxL hx⟩, fun j x => ?_,
    fun N y => by simpa [zeta, heta'0] using Finset.sum_range_sub (fun n => eta' n y) N⟩
  -- `eta' (j + 1) = 1` on the support of `eta' j`, so the differences are nonnegative
  by_cases hx : x ∈ tsupport (eta' j)
  · have h₁ : eta' (j + 1) x = 1 :=
      eq_one_of_mem_interior
        (heta'_one j (j + 1) j.lt_succ_self (hVL j (heta'_ts j hx)))
    simp only [zeta, h₁, sub_nonneg]
    exact (heta'_range j x).2
  · simp only [zeta, image_eq_zero_of_notMem_tsupport hx, sub_zero]
    exact (heta'_range (j + 1) x).1

/-- The data of a compact exhaustion of an open set `U` of a finite-dimensional space, as sets `L n`
(compact) and `V n ⊆ L n` (open), together with cutoffs `eta' n` with `eta' 0 = 0` that are one
near `L m` for `m < n` and supported in `V n`. -/
private theorem exists_exhaustion_cutoffs [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) :
    ∃ (L V : ℕ → Set E) (eta' : ℕ → E → ℝ), L 0 = ∅ ∧ (∀ n, IsCompact (L n)) ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, V n ⊆ L n) ∧ Monotone L ∧ (∀ n, V n ⊆ U) ∧
      (∀ x ∈ U, ∃ n, x ∈ V n) ∧ eta' 0 = 0 ∧ (∀ n, ContDiff ℝ ∞ (eta' n)) ∧
      (∀ n, HasCompactSupport (eta' n)) ∧ (∀ n x, eta' n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, tsupport (eta' n) ⊆ V n) ∧ ∀ m n, m < n → L m ⊆ interior (eta' n ⁻¹' {1}) := by
  let Omega : Opens E := ⟨U, hU⟩
  have : LocallyCompactSpace Omega := hU.locallyCompactSpace
  let K : CompactExhaustion Omega := (CompactExhaustion.choice Omega).shiftr
  -- `L n` is the `n`-th compact set of the exhaustion, `V n` the image of its interior
  let L : ℕ → Set E := fun n => (Subtype.val : Omega → E) '' K n
  let V : ℕ → Set E := fun n => (Subtype.val : Omega → E) '' interior (K n)
  have hK0 : K 0 = ∅ := rfl
  have hL0 : L 0 = ∅ := by simp only [L, hK0, image_empty]
  have hLcpt : ∀ n, IsCompact (L n) := fun n => (K.isCompact n).image continuous_subtypeVal
  have hVopen : ∀ n, IsOpen (V n) := fun n => hU.isOpenMap_subtypeVal _ isOpen_interior
  have hVL : ∀ n, V n ⊆ L n := fun n => image_mono interior_subset
  have hLmono : Monotone L := fun m n hmn => image_mono (K.subset hmn)
  have hVsub : ∀ n, V n ⊆ U := fun n => by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hcover : ∀ x ∈ U, ∃ n, x ∈ V n := fun x hx => by
    obtain ⟨n, hn⟩ := K.exists_mem ⟨x, hx⟩
    exact ⟨n + 1, ⟨x, hx⟩, K.subset_interior_succ n hn, rfl⟩
  choose eta heta heta_range heta_one heta_cpt heta_ts using K.exists_contDiff_cutoff
  -- `eta' (n + 1) = eta n` is a cutoff for `L n`; prepending `eta' 0 = 0` makes the
  -- differences `zeta j = eta' (j + 1) - eta' j` telescope to `eta' N`.
  obtain ⟨eta', heta'0, heta'_smooth, heta'_cpt, heta'_range, heta'_ts, heta'_one⟩ :=
    exists_cutoffs_shift (L := L) (V := V) heta heta_range heta_one heta_cpt heta_ts hLmono
  exact ⟨L, V, eta', hL0, hLcpt, hVopen, hVL, hLmono, hVsub, hcover, heta'0, heta'_smooth,
    heta'_cpt, heta'_range, heta'_ts, heta'_one⟩

/-- **A smooth decomposition of unity of an open set, with cutoffs.** Every open set `U` of a
finite-dimensional real normed space carries smooth compactly supported functions `ζ j` and
`χ j`, `j : ℕ`, with topological supports in `U`, such that `χ j = 1` on the topological support
of `ζ j`, and every point of `U` has a neighbourhood on which `χ j` vanishes and
`∑ j ∈ Finset.range N, ζ j = 1` for all large `j` and `N`. The functions `ζ j` are nonnegative
and every partial sum `∑ j ∈ Finset.range N, ζ j` is at most one.

So `(ζ j)` is a decomposition of unity of `U` by test functions on `U`, and the cutoffs `χ j` form
a family which is locally finite in `U`. Neither family is locally finite at the frontier of `U`.
The functions `ζ j` are differences of consecutive cutoffs along a compact exhaustion of `U`. -/
theorem _root_.IsOpen.exists_contDiff_decomposition_cutoff [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) :
    ∃ ζ χ : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (ζ j) ∧ HasCompactSupport (ζ j) ∧ tsupport (ζ j) ⊆ U) ∧
      (∀ j x, 0 ≤ ζ j x) ∧ (∀ N x, ∑ j ∈ Finset.range N, ζ j x ≤ 1) ∧
      (∀ j, ContDiff ℝ ∞ (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U) ∧
      (∀ j, EqOn (χ j) 1 (tsupport (ζ j))) ∧
      ∀ x ∈ U, ∃ m, ∀ᶠ y in 𝓝 x, (∀ j, m ≤ j → χ j y = 0) ∧
        ∀ N, m ≤ N → ∑ j ∈ Finset.range N, ζ j y = 1 := by
  obtain ⟨L, V, eta', hL0, hLcpt, hVopen, hVL, hLmono, hVsub, hcover, heta'0, heta'_smooth,
    heta'_cpt, heta'_range, heta'_ts, heta'_one⟩ :=
    exists_exhaustion_cutoffs hU
  obtain ⟨zeta, hzeta_smooth, hzeta_cpt, hU, hzeta_nonneg, hsum⟩ :=
    exists_telescoping_cutoff_differences hL0 hVL heta'0 heta'_smooth heta'_cpt
      heta'_range heta'_ts heta'_one
  -- cutoffs equal to one on `tsupport (zeta j)` and supported away from `L (j - 1)`
  choose chi hchi_smooth _ hchi_one hchi_cpt hchi_ts using fun j =>
    (hzeta_cpt j).exists_contDiff_cutoff ((hVopen (j + 1)).sdiff (hLcpt (j - 1)).isClosed) (hU j)
  refine ⟨zeta, chi,
    fun j => ⟨hzeta_smooth j, hzeta_cpt j, ((hU j).trans sdiff_subset).trans (hVsub _)⟩,
    hzeta_nonneg, fun N x => (hsum N x).trans_le (heta'_range N x).2,
    fun j => ⟨hchi_smooth j, hchi_cpt j, (hchi_ts j).trans (sdiff_subset.trans (hVsub _))⟩,
    fun j x hx => eq_one_of_mem_interior (hchi_one j hx), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hcover x hx
  refine ⟨n + 1, ?_⟩
  filter_upwards [(hVopen n).mem_nhds hn] with y hy
  refine ⟨fun j hj => image_eq_zero_of_notMem_tsupport fun hyj => (hchi_ts j hyj).2 ?_,
    fun N hN => ?_⟩
  · exact hLmono (by omega) (hVL n hy)
  · rw [hsum]
    exact eq_one_of_mem_interior (heta'_one n N (by omega) (hVL n hy))

end TauCeti

