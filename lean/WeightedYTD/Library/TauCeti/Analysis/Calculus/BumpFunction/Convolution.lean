/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.BumpFunction.Convolution of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Integral
import WeightedYTD.Library.TauCeti.Analysis.Calculus.BumpFunction.Normed
import WeightedYTD.Library.TauCeti.Analysis.Calculus.ContDiff.Convolution
import WeightedYTD.Library.TauCeti.Analysis.Convolution.Holder
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.Bochner.Convergence
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.Unimodular
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Uniform approximation by normalized bumps

Convolution with normalized smooth bumps whose radii tend to zero approximates uniformly
continuous Banach-valued functions uniformly. On a set `s`, uniform continuity on a fixed
thickening of `s` suffices, with no measurability assumption elsewhere. On a compact set,
continuity on a neighbourhood suffices
(`ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn`).
For uniformly continuous functions, this upgrades the pointwise convergence of Mathlib's
`ContDiffBump.convolution_tendsto_right_of_continuous` to uniform convergence, and allows
simultaneous approximation of the derivatives of a compactly supported smooth function.
For translation-invariant measures, mollifying a locally integrable function gives a smooth one
(`ContDiffBump.contDiff_normed_convolution`).
Normalized-bump convolution also preserves an almost-everywhere bound on a function
(`ContDiffBump.norm_normed_convolution_le`), almost-everywhere membership in a closed convex set
(`ContDiffBump.normed_convolution_mem_of_convex`), and its Lipschitz constant, since it averages
the differences of translates (`ContDiffBump.dist_normed_convolution_le_of_dist_sub_le`).
For `K`-Lipschitz data, the pointwise approximation error is at most `K * ρ.rOut`
(`LipschitzWith.dist_normed_convolution_le`).
The convolution at a point only reads the function on the ball of radius `ρ.rOut` around it
(`ContDiffBump.normed_convolution_eq_of_eqOn`), so it commutes with every available derivative
of a `C^N` function whenever open sets are measurable, with no support or growth condition
(`ContDiffBump.iteratedFDeriv_normed_convolution`).

Integrals against the mollifications of a uniformly continuous function converge, along any filter
of bump indices with radii tending to zero, to the integral against the function
(`ContDiffBump.tendsto_integral_normed_convolution_smul`).

Along an arbitrary filter of bump indices, convolution with normalized bumps also converges
uniformly on a neighbourhood filter of a point of continuity of the function, and averages
`∫ ρ_i (c - t) • g t dt` of an almost-everywhere strongly measurable function `g` tend to `g c`
at every point `c` of continuity (`ContDiffBump.tendsto_integral_normed_sub_smul`). Integrating
a function `H` on a product `X × G` against normalized bumps in the second variable tends to the
integral of `H (·, 0)` when `H` is continuous on `X × ball 0 δ` for some `δ > 0` and, on that
tube, vanishes outside `K × G` for a compact set `K` of finite measure
(`ContDiffBump.tendsto_integral_prod_normed_smul`).

The file also bounds the topological support of `ρ.normed μ ⋆ g` by the Minkowski sum
`closedBall 0 ρ.rOut + tsupport g`, and provides the standard shrinking sequence of bumps
`ContDiffBump.shrinking`, of radii `R / (n + 1)` and `R / (2 * (n + 1))`. These bumps are all
rescalings of the first one (`ContDiffBump.shrinking_apply_eq`), so integrals against their
normalized forms reduce to one kernel (`ContDiffBump.integral_shrinking_normed_smul`).
For a compactly supported function, the entire sequence of convolutions can be supported in
one compact subset of any prescribed neighbourhood of its support
(`HasCompactSupport.exists_shrinking_normed_convolution_tsupport_subset`).
Mollifying a continuous function `h` with `‖h‖ ≤ M` along these bumps approximates it in `L¹` of
any finite measure by smooth functions with `‖ψ‖ ≤ M`, supported in a given closed thickening of
the support of `h` (`Continuous.exists_contDiff_norm_le_lintegral_sub_le`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open ContinuousLinearMap _root_.MeasureTheory Filter Metric
open scoped Convolution Topology Pointwise NNReal ENNReal ContDiff

namespace ContDiffBump

section Shrinking

variable {X : Type*} {c : X} {R : ℝ}

/-- The bumps of outer radius `R / (n + 1)` and inner radius half of that. Their radii shrink to
zero while the outer radius stays twice the inner one, as Lebesgue differentiation along
normalized bump convolutions requires. -/
noncomputable def shrinking (hR : 0 < R) (n : ℕ) : ContDiffBump c where
  rIn := R / (2 * (n + 1))
  rOut := R / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hR (by positivity) (by linarith)

/-- The inner radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rIn_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rIn = R / (2 * (n + 1)) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rOut_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = R / (n + 1) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking` is at most `R`. -/
theorem rOut_shrinking_le (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut ≤ R := by
  rw [rOut_shrinking]
  exact div_le_self hR.le (by simp)

/-- The outer radius of `ContDiffBump.shrinking` is twice its inner radius. -/
theorem rOut_shrinking_eq_two_mul_rIn (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = 2 * (shrinking hR n : ContDiffBump c).rIn := by
  simp only [rOut_shrinking, rIn_shrinking]
  field_simp

/-- The radii of `ContDiffBump.shrinking` tend to zero. -/
theorem tendsto_rOut_shrinking (hR : 0 < R) :
    Tendsto (fun n : ℕ => (shrinking hR n : ContDiffBump c).rOut) atTop (𝓝 0) := by
  simp only [rOut_shrinking]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end Shrinking

section Local

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump G]
  [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized-bump convolution of `g` at `x` only depends on the values of `g` on the ball
of radius `ρ.rOut` around `x`. -/
theorem normed_convolution_eq_of_eqOn (ρ : ContDiffBump (0 : G)) {g₁ g₂ : G → F} {x : G}
    (h : Set.EqOn g₁ g₂ (ball x ρ.rOut)) :
    (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g₁) x = (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g₂) x := by
  simp only [convolution_def]
  congr 1 with t
  by_cases ht : ρ.normed μ t = 0
  · simp [ht]
  · rw [h (by simpa [dist_eq_norm] using ρ.support_normed_subset μ ht)]

end Local

section FiniteDim

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] {μ : Measure G}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : G → F}

/-- The support of a normalized-bump convolution lies in the closed radius-neighborhood
of the support of the other factor, expressed as a Minkowski sum. -/
theorem tsupport_normed_convolution_subset (ρ : ContDiffBump (0 : G)) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ closedBall 0 ρ.rOut + tsupport g := by
  apply closure_minimal
  · exact (support_convolution_subset _).trans
      (Set.add_subset_add ((ρ.support_normed_subset μ).trans ball_subset_closedBall) subset_closure)
  · exact (isClosed_tsupport g).add_left_of_isCompact (isCompact_closedBall _ _)

/-- Every available Fréchet derivative of a `C^N` function commutes with normalized-bump
convolution: `Dᵏ (ρ ⋆ f) = ρ ⋆ Dᵏ f` for `k ≤ N`. The kernel has compact support, so this
holds whenever open sets are measurable, without a support or growth condition on `f`. -/
theorem iteratedFDeriv_normed_convolution [OpensMeasurableSpace G]
    {f : G → F} {N : WithTop ℕ∞} {k : ℕ} (hf : ContDiff ℝ N f) (ρ : ContDiffBump (0 : G))
    (hk : (k : WithTop ℕ∞) ≤ N) :
    iteratedFDeriv ℝ k (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f) =
      ρ.normed μ ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ k f := by
  have hL : (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ G) F F).comp
      (lsmul ℝ ℝ) = lsmul ℝ ℝ := by
    ext a m
    simp
  rw [← hL]
  exact (ρ.hasCompactSupport_normed' μ).iteratedFDeriv_convolution_right_of_integrable
    (lsmul ℝ ℝ) (ρ.integrable_normed' μ) (hf.of_le hk : ContDiff ℝ (k : ℕ∞) f) le_rfl

variable [BorelSpace G]

/-- For translation-invariant measures, mollification smooths locally integrable functions. -/
theorem contDiff_normed_convolution [μ.IsAddLeftInvariant] (ρ : ContDiffBump (0 : G))
    (hg : LocallyIntegrable g μ) {n : ℕ∞} : ContDiff ℝ n (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) := by
  by_cases h : ∫ t, ρ t ∂μ = 0
  · rw [ρ.normed_eq_zero_of_integral_eq_zero h, zero_convolution]
    exact contDiff_const
  -- The bump is one on its inner ball, so integrability gives a finite open neighbourhood.
  have hfin := (Integrable.of_integral_ne_zero h).measure_ge_lt_top one_pos
  have : IsLocallyFiniteMeasure μ := by
    refine isLocallyFiniteMeasure_of_vaddInvariant G isOpen_ball ⟨0, mem_ball_self ρ.rIn_pos⟩ ?_
    exact ((measure_mono fun t ht ↦ (ρ.one_of_mem_closedBall
      (ball_subset_closedBall ht)).ge).trans_lt hfin).ne
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  exact (ρ.hasCompactSupport_normed' μ).contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed hg

variable [μ.IsAddHaarMeasure]

/-- Convolution with a nonnegative normalized bump preserves an almost-everywhere bound on the
norm. -/
theorem norm_normed_convolution_le (ρ : ContDiffBump (0 : G)) {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖g x‖ ≤ M)
    (x : G) : ‖(ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x‖ ≤ M := by
  simpa only [convolution_def, lsmul_apply, Real.norm_of_nonneg (ρ.nonneg_normed _),
    ρ.integral_normed, one_mul] using
    TauCeti.norm_integral_kernel_smul_sub_le (μ := μ) ρ.integrable_normed
      ((μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hM)

variable [CompleteSpace F]

/-- Normalized bumps of shrinking radius approximate a function uniformly on a set `s` when the
function is uniformly continuous on a `δ`-neighbourhood of `s`. Only the values on that
neighbourhood matter, so the function need not be continuous or measurable elsewhere. -/
theorem tendstoUniformlyOn_normed_convolution {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {s : Set G}
    {δ : ℝ} (hδ : 0 < δ) (hg : UniformContinuousOn g (thickening δ s)) :
    TendstoUniformlyOn (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l s := by
  set g' : G → F := (thickening δ s).indicator g
  have hmg' : AEStronglyMeasurable g' μ :=
    (aestronglyMeasurable_indicator_iff isOpen_thickening.measurableSet).2
      (hg.continuousOn.aestronglyMeasurable isOpen_thickening.measurableSet)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuousOn_iff.1 hg (ε / 2) (by positivity)
  filter_upwards [hρ.eventually (gt_mem_nhds (lt_min hη hδ))] with i hi x hx
  have heq : Set.EqOn g g' (ball x (ρ i).rOut) := fun y hy =>
    (Set.indicator_of_mem
      (mem_thickening_iff.2 ⟨x, hx, (mem_ball.1 hy).trans (hi.trans_le (min_le_right _ _))⟩)
      g).symm
  have hgx : g x = g' x := (Set.indicator_of_mem (self_subset_thickening hδ s hx) g).symm
  rw [dist_comm, (ρ i).normed_convolution_eq_of_eqOn heq, hgx]
  refine ((ρ i).dist_normed_convolution_le (μ := μ) hmg' fun y hy => ?_).trans_lt
    (half_lt_self hε)
  have hyx : dist y x < min η δ := (mem_ball.1 hy).trans hi
  rw [← heq hy, ← hgx]
  exact (hgη y (mem_thickening_iff.2 ⟨x, hx, hyx.trans_le (min_le_right _ _)⟩) x
    (self_subset_thickening hδ s hx) (hyx.trans_le (min_le_left _ _))).le

/-- Normalized bumps of shrinking radius approximate a uniformly continuous function
uniformly on the whole space. -/
theorem tendstoUniformly_normed_convolution {ι : Type*} {l : Filter ι}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0))
    (hg : UniformContinuous g) :
    TendstoUniformly (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l :=
  tendstoUniformlyOn_univ.1 <| tendstoUniformlyOn_normed_convolution hρ one_pos
    hg.uniformContinuousOn

/-- As normalized bumps shrink to `0`, integrals against the mollifications of a uniformly
continuous function `g` converge to the integral against `g`: `∫ (ρᵢ ⋆ g) w → ∫ g w` whenever `w`
is integrable. -/
theorem tendsto_integral_normed_convolution_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [SMul F H] [IsBoundedSMul F H] (hg : UniformContinuous g) {ι : Type*}
    {l : Filter ι} {ρ : ι → ContDiffBump (0 : G)}
    (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) {w : G → H} (hw : Integrable w μ) :
    Tendsto (fun i => ∫ x, ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x • w x ∂μ) l
      (𝓝 (∫ x, g x • w x ∂μ)) := by
  by_cases hgw : Integrable (fun x => g x • w x) μ
  · exact (tendstoUniformly_normed_convolution (μ := μ) hρ hg).tendsto_integral_smul_of_integrable
      (Eventually.of_forall fun i =>
        ((ρ i).contDiff_normed_convolution hg.continuous.locallyIntegrable
          (n := ⊤)).continuous.aestronglyMeasurable.smul hw.1)
      hw hgw
  · rw [integral_undef hgw]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendstoUniformly_iff.1
      (tendstoUniformly_normed_convolution (μ := μ) hρ hg) 1 one_pos] with i hi
    symm
    refine integral_undef fun hgi => hgw ?_
    refine integrable_of_norm_sub_le (hg.continuous.aestronglyMeasurable.smul hw.1) hgi
      hw.norm (.of_forall fun x => ?_)
    rw [← dist_eq_norm, dist_comm]
    have h := dist_pair_smul (g x) (((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x) (w x)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (hi x).le)

/-- Normalized bumps of radius tending to zero along a filter approximate a function that is
continuous at `x` uniformly on a neighbourhood filter of `x`. This upgrades Mathlib's joint
convergence `ContDiffBump.convolution_tendsto_right` to the form needed for limit theorems of
derivatives such as `hasFDerivAt_of_tendstoUniformlyOnFilter`. -/
theorem tendstoUniformlyOnFilter_normed_convolution {ι : Type*} {l : Filter ι} {x : G}
    {ρ : ι → ContDiffBump (0 : G)} (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0))
    (hgm : AEStronglyMeasurable g μ) (hgx : ContinuousAt g x) :
    TendstoUniformlyOnFilter (fun i => (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) g l (𝓝 x) := by
  have hconv : Tendsto (fun p : ι × G => ((ρ p.1).normed μ ⋆[lsmul ℝ ℝ, μ] g) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (g x)) :=
    ContDiffBump.convolution_tendsto_right (hρ.comp tendsto_fst)
      (Eventually.of_forall fun _ => hgm) (hgx.tendsto.comp tendsto_snd) tendsto_snd
  have hdist : Tendsto (fun p : ι × G =>
      dist (((ρ p.1).normed μ ⋆[lsmul ℝ ℝ, μ] g) p.2) (g p.2)) (l ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using hconv.dist (hgx.tendsto.comp tendsto_snd)
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  simpa only [dist_comm] using (tendsto_order.1 hdist).2 ε hε

end FiniteDim

end ContDiffBump


