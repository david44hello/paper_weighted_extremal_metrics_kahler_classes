/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.W1p.Convex of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Restriction
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Mollification.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.BumpFunction.Convolution
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.Analysis.Calculus.MeanValue
import WeightedYTD.Library.TauCeti.Analysis.Convex.Topology
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import WeightedYTD.Library.TauCeti.Analysis.Convex.Measure
import WeightedYTD.Library.TauCeti.Data.ENNReal.Inv
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import WeightedYTD.Library.TauCeti.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti.MeasureTheory
end TauCeti.MeasureTheory

/-!
# Lipschitz and Hölder representatives on convex domains

The precise representative of a real `W^{1,p}` function, for any exponent `1 ≤ p ≤ ∞`, whose weak
gradient is essentially bounded by `M` on an open subset `V` of its domain is `M`-Lipschitz on each
convex subset of `V` (`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le`).
The value need not be bounded, and neither boundedness of the domain nor boundary regularity is
needed. For a `W^{1,∞}` function this gives a Lipschitz bound on each convex subset of the domain,
with the essential supremum of the weak gradient over the whole domain as a uniform constant; when
the domain itself is convex, no smaller constant works on all of it. In particular the whole-space
representative has this bound. On an arbitrary open domain the representative is therefore locally
Lipschitz, and by Rademacher's theorem its classical directional derivatives, which exist almost
everywhere, are the components of the weak gradient.

The proof mollifies on a neighborhood of each segment, without assuming that smooth functions are
dense in the `W^{1,∞}` norm. On an open convex set, for each fixed segment the mollifications with
a sufficiently small bump radius change by at most `M` times its length between its endpoints, and
the mollifications converge almost everywhere, so there the precise representative agrees almost
everywhere with an `M`-Lipschitz function, and hence equals it. Every segment of a convex subset of
`V` has an open convex neighborhood in `V`, which gives the general case. This is how a weak
solution of an elliptic equation whose gradient is known to be locally bounded, for instance Hölder
continuous, is shown to be locally Lipschitz. If the weak gradient is essentially bounded on the
`ρ`-thickening of a set `S` inside the domain, then the precise representative of the value is
Hölder on the `ρ / 2`-thickening with every exponent at most one
(`TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_ae_norm_gradient_le`). Boundedness on the
`ρ / 2`-thickening is derived in the proof from `u ∈ Lᵖ` and the local Lipschitz estimate.
On a convex domain, bounded or not, a weak gradient essentially bounded by `M` gives `u` a
representative that is `M`-Lipschitz on the closure
(`TauCeti.W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le`). If the domain is also
bounded, this representative is `α`-Hölder on the closure for every `α ≤ 1`
(`TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_ae_norm_gradient_le`); so does a weak gradient
continuous up to the boundary (`TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_gradient_ae_eq`).

For `p` above the dimension `n`, **Morrey's inequality holds up to the boundary of a bounded
convex domain** `Ω`: the precise representative of `u ∈ W^{1,p}(Ω)` is Hölder continuous
on all of `Ω` with exponent `1 - n / p` and constant `C ‖∇u‖_{Lᵖ(Ω)}`, and it extends to a Hölder
function on `closure Ω`. The constant `C = TauCeti.W1p.convexMorreyConst μ p (diam Ω / ρ)` is
explicit: if `Ω` contains a ball of radius `ρ`, it depends only on `n`, `p`, the measure of the unit
ball and the ratio `diam Ω / ρ`. Averaging the Hölder bound over `Ω` bounds the representative by
`|Ω| ^ (-1 / p) ‖u‖_{Lᵖ(Ω)} + C (diam Ω) ^ (1 - n / p) ‖∇u‖_{Lᵖ(Ω)}`, so Morrey's embedding
`W^{1,p}(Ω) → C^{0,1-n/p}(closure Ω)` is a bounded linear map with an explicit bound, obtained
without an extension operator. For `p = ∞` the Lipschitz bound above has the sharp constant. The
proof is Campanato's. A convex set
containing a ball `B(z, ρ)` fills a fixed fraction of every ball `B(x, r)` centred in it with
`r ≤ 2 diam Ω` (`Convex.ofReal_div_pow_mul_addHaar_closedBall_le_addHaar_closedBall_inter`), and
`B(x, r) ∩ Ω` is convex, so the Poincaré–Wirtinger inequality
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex` together with Hölder's inequality bounds
the mean oscillation of `u` there by a multiple of `r ^ (1 - n / p)`. Campanato's theorem on sets
with the measure density property,
`TauCeti.MeasureTheory.holderOnWith_preciseRepresentative_restrict_of_setAverage_norm_sub_le`,
then gives the Hölder bound.

## Main declarations

* `TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le`: the Lipschitz
  bound for `W^{1,p}` functions on convex subsets of an open set where the gradient is essentially
  bounded.
* `TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`: the Lipschitz bound for
  `W^{1,∞}` on convex subsets of the domain, with the essential supremum of the weak gradient as a
  uniform constant.
* `TauCeti.W1p.dist_preciseRepresentative_le_of_segment_subset`: along a path of three segments
  in the domain, the representative varies by at most `M` times the length of the path.
* `TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`,
  `TauCeti.W1p.lineDeriv_preciseRepresentative_ae_eq`: on any open domain the `W^{1,∞}`
  representative is locally Lipschitz, with classical directional derivatives a.e. equal to the
  components of the weak gradient.
* `TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_ae_norm_gradient_le`: Hölder bounds
  on thickenings from an essential bound on the weak gradient.
* `TauCeti.W1p.exists_lipschitzOnWith_closure_ae_eq_of_ae_norm_gradient_le`: on a convex domain, a
  gradient essentially bounded by `M` gives a representative `M`-Lipschitz up to the boundary.
* `TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_ae_norm_gradient_le`: on a bounded convex
  domain, an essentially bounded gradient gives a representative Hölder up to the boundary.
* `TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_gradient_ae_eq`: the same when the gradient
  agrees almost everywhere with a field continuous up to the boundary.
* `TauCeti.W1p.convexMorreyConst`: the constant of Morrey's inequality on a bounded convex domain.
* `TauCeti.W1p.holderOnWith_preciseRepresentative_of_convex`: Morrey's inequality on a bounded
  convex domain, for the precise representative.
* `TauCeti.W1p.exists_holderOnWith_closure_ae_eq_of_convex`: a representative Hölder continuous
  on the closure of a bounded convex domain.
* `TauCeti.W1p.abs_preciseRepresentative_le_of_convex`: the supremum bound.
* `TauCeti.W1p.exists_morreyEmbeddingL_of_convex`: Morrey's embedding
  `W^{1,p}(Ω) →L[ℝ] C^{0,1-n/p}(closure Ω)` with its norm bound.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 7.17 and Lemma 7.16.
* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
-/

public section

noncomputable section

open _root_.MeasureTheory TopologicalSpace Set Metric Filter TauCeti.MeasureTheory
open scoped Topology Convolution ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem W1p.memLp_indicator_preciseRepresentative {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p μ Ω p) :
    MemLp ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u))) p μ := by
  apply (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
  exact (Lp.memLp (W1p.value u)).ae_eq (W1p.ae_eq_preciseRepresentative u)

private theorem W1p.norm_fderiv_convolution_indicator_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p μ Ω p) {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M)
    (ρ : ContDiffBump (0 : E)) {z : E}
    (hz : ∀ y ∈ tsupport (ρ.normed μ), z - y ∈ Ω) :
    ‖fderiv ℝ (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u)))) z‖ ≤ M := by
  let f := (Ω : Set E).indicator (preciseRepresentative μ (W1p.value u))
  let G := (Ω : Set E).indicator (fun x ↦ innerSL ℝ (W1p.gradient u x))
  have hf := W1p.memLp_indicator_preciseRepresentative u
  have hG₀ : MemLp (fun x ↦ innerSL ℝ (W1p.gradient u x)) p (μ.restrict Ω) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' (Lp.memLp (W1p.gradient u))
  have hG : MemLp G p μ := by
    exact (memLp_indicator_iff_restrict (f := fun x ↦ innerSL ℝ (W1p.gradient u x))
      Ω.isOpen.measurableSet.nullMeasurableSet).2 hG₀
  have hweak : HasWeakFDerivOn μ Ω f G := by
    exact ((W1p.hasWeakFDerivOn u).congr_ae (W1p.ae_eq_preciseRepresentative u)).indicator
  have hbound : ∀ᵐ x ∂μ, ‖G x‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hM] with x hx
    by_cases hxΩ : x ∈ Ω
    · simpa [G, hxΩ] using hx hxΩ
    · simp [G, hxΩ]
  rw [← convolution_flip, hweak.fderiv_convolution_right (hf.locallyIntegrable Fact.out)
    (hG.locallyIntegrable Fact.out) _ ρ.contDiff_normed ρ.hasCompactSupport_normed z hz,
    convolution_flip]
  exact ρ.norm_normed_convolution_le hbound z

/-- Mollifying with a bump of radius at most `δ`, where the closed `δ`-thickening of the segment
`[x, y]` lies in the domain, gives values at `x` and `y` at distance at most `M * dist x y`, where
`M` bounds the weak gradient almost everywhere. -/
private theorem W1p.dist_convolution_indicator_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p μ Ω p)
    {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) {x y : E} {δ : ℝ}
    (hδ : cthickening δ (segment ℝ x y) ⊆ Ω) (ρ : ContDiffBump (0 : E)) (hρ : ρ.rOut ≤ δ) :
    dist ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u)))) x)
      ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        ((Ω : Set E).indicator (preciseRepresentative μ (W1p.value u)))) y) ≤ M * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
  · intro z _
    exact (ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed ((W1p.memLp_indicator_preciseRepresentative u).locallyIntegrable Fact.out)
        (n := ⊤)).differentiable (by simp) z
  · intro z hz
    refine W1p.norm_fderiv_convolution_indicator_le u hM ρ fun v hv ↦ hδ ?_
    apply mem_cthickening_of_dist_le _ z δ _ hz
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    rw [ρ.tsupport_normed_eq, mem_closedBall, dist_zero_right] at hv
    exact hv.trans hρ
  · exact right_mem_segment ℝ x y
  · exact left_mem_segment ℝ x y

/-- The case of `W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le` where the
convex set is the open set `V` itself. -/
private theorem W1p.lipschitzOnWith_preciseRepresentative_of_isOpen_convex {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : W1p μ Ω p) {V : Opens E} (hV : V ≤ Ω) (hVc : Convex ℝ (V : Set E))
    {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict V, ‖W1p.gradient u x‖ ≤ M) :
    LipschitzOnWith M (preciseRepresentative μ (W1p.value u)) V := by
  -- Pass to the restriction `w` of `u` to `V`, and mollify it.
  set w := W1p.restrictL hV u
  have hgM : ∀ᵐ x ∂μ.restrict V, ‖W1p.gradient w x‖ ≤ M := by
    filter_upwards [W1p.gradient_restrictL_ae hV u, hM] with x hx hxM
    rwa [hx]
  let f := (V : Set E).indicator (preciseRepresentative μ (W1p.value w))
  have hf : LocallyIntegrable f μ :=
    (W1p.memLp_indicator_preciseRepresentative w).locallyIntegrable Fact.out
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos
  let T := {x | Tendsto (fun n ↦ ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x)
    atTop (𝓝 (f x))}
  have hT : ∀ᵐ x ∂μ, x ∈ T :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hρ
      (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le) hf
  -- At the points of `V` where the mollifications converge, `f` is `M`-Lipschitz.
  have hfT : LipschitzOnWith M f ((V : Set E) ∩ T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    obtain ⟨δ, hδ, hδV⟩ := (isCompact_segment ℝ x y).exists_cthickening_subset_open V.isOpen
      (hVc.segment_subset hx.1 hy.1)
    have hle : ∀ᶠ n in atTop,
        dist (((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x)
          (((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) y) ≤ M * dist x y := by
      filter_upwards [hρ.eventually (ge_mem_nhds hδ)] with n hn
      exact W1p.dist_convolution_indicator_le w hgM hδV (ρ n) hn
    exact le_of_tendsto (hx.2.dist hy.2) hle
  -- So `u` agrees almost everywhere on `V` with an `M`-Lipschitz function `g`.
  obtain ⟨g, hg, hfg⟩ := hfT.extend_real
  have hug : W1p.value u =ᵐ[μ.restrict V] g := by
    filter_upwards [W1p.value_restrictL_ae hV u, W1p.ae_eq_preciseRepresentative w,
      ae_restrict_mem V.isOpen.measurableSet, ae_restrict_of_ae hT] with x h₁ h₂ hxV hxT
    rw [← h₁, h₂, ← hfg ⟨hxV, hxT⟩]
    exact (indicator_of_mem hxV _).symm
  have heq := eqOn_preciseRepresentative_of_continuousOn V.isOpen
    ((W1p.hasWeakFDerivOn u).locallyIntegrableOn.mono_set hV) hug hg.continuous.continuousOn
  intro x hx y hy
  rw [heq hx, heq hy]
  exact hg.edist_le_mul x y

/-- A Sobolev function whose weak gradient is essentially bounded by `M` on an open subset `V` of
its domain has a precise representative that is `M`-Lipschitz on each convex subset of `V`. Here
`1 ≤ p ≤ ∞` is any exponent of the Sobolev space, and the value need not be bounded. -/
theorem W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : W1p μ Ω p) {V : Opens E} (hV : V ≤ Ω) {s : Set E} (hs : Convex ℝ s)
    (hsV : s ⊆ V) {M : ℝ≥0} (hM : ∀ᵐ x ∂μ.restrict V, ‖W1p.gradient u x‖ ≤ M) :
    LipschitzOnWith M (preciseRepresentative μ (W1p.value u)) s := by
  -- Apply the open convex case on a thickening of each segment of `s` inside `V`.
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_segment ℝ x y).exists_cthickening_subset_open V.isOpen
    ((hs.segment_subset hx hy).trans hsV)
  let W : Opens E := ⟨thickening δ (segment ℝ x y), isOpen_thickening⟩
  have hWV : (W : Set E) ⊆ V := (thickening_subset_cthickening _ _).trans hδV
  have hxy : segment ℝ x y ⊆ W := self_subset_thickening hδ _
  exact (W1p.lipschitzOnWith_preciseRepresentative_of_isOpen_convex u (hWV.trans hV)
    ((convex_segment x y).thickening δ) (ae_restrict_of_ae_restrict_of_subset hWV hM)).dist_le_mul
    x (hxy (left_mem_segment ℝ x y)) y (hxy (right_mem_segment ℝ x y))

/-- On any convex subset of its open domain the precise representative of a `W^{1,∞}`
class is Lipschitz, with constant the essential supremum of its weak gradient over the whole
domain. -/
theorem W1p.lipschitzOnWith_preciseRepresentative_of_convex (u : W1p μ Ω ∞)
    {s : Set E} (hs : Convex ℝ s) (hsΩ : s ⊆ Ω) :
    LipschitzOnWith ‖W1p.gradient u‖₊ (preciseRepresentative μ (W1p.value u)) s :=
  W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le u le_rfl hs hsΩ
    (Lp.ae_norm_le_norm_top _)

/-- The precise representative of a `W^{1,∞}` class is locally Lipschitz on its open domain: it
is Lipschitz on every ball contained in the domain. -/
theorem W1p.locallyLipschitzOn_preciseRepresentative (u : W1p μ Ω ∞) :
    LocallyLipschitzOn (Ω : Set E) (preciseRepresentative μ (W1p.value u)) := fun x hx ↦ by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  exact ⟨_, ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
    W1p.lipschitzOnWith_preciseRepresentative_of_convex u (convex_ball x r) hrΩ⟩

/-- Almost everywhere on its domain, the classical directional derivative of the precise
representative of a `W^{1,∞}` class is the corresponding component of the weak gradient. -/
theorem W1p.lineDeriv_preciseRepresentative_ae_eq (u : W1p μ Ω ∞) (v : E) :
    (fun x ↦ lineDeriv ℝ (preciseRepresentative μ (W1p.value u)) x v) =ᵐ[μ.restrict Ω]
      fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ := by
  have hll := W1p.locallyLipschitzOn_preciseRepresentative u
  -- Both functions are weak derivatives of the precise representative.
  have h₁ : HasWeakLineDerivOn μ Ω (preciseRepresentative μ (W1p.value u))
      (fun x ↦ lineDeriv ℝ (preciseRepresentative μ (W1p.value u)) x v) v :=
    hll.hasWeakLineDerivOn ((hll.ae_differentiableAt_of_mem Ω.isOpen).mono fun _ hx hxΩ ↦
      (hx hxΩ).lineDifferentiableAt.hasLineDerivAt)
  have h₂ := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v).congr_ae
    (W1p.ae_eq_preciseRepresentative u)
  filter_upwards [h₁.ae_eq h₂] with x hx
  rw [hx, innerSL_apply_apply]

/-! ### Morrey's inequality on bounded convex domains -/

end TauCeti
