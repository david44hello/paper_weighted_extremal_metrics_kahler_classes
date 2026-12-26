/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.PreciseRepresentative of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Convex.Integral
import WeightedYTD.Library.TauCeti.Topology.LimUnder
import WeightedYTD.Library.TauCeti.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Covering.Besicovitch

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The precise representative of a function

For a function `f` on a metric measure space, the *precise representative* is the limit of the
averages of `f` over the closed balls `closedBall x r` as `r → 0⁺`, taken at every point where
this limit exists (and a junk value elsewhere). It depends only on the almost-everywhere class of
`f`, and by the Lebesgue differentiation theorem it agrees almost everywhere with `f` when `f` is
locally integrable and the measure is doubling, or is any locally finite measure on a
finite-dimensional real normed space. It is therefore a canonical pointwise choice of
representative of an `L¹_loc` class, and the natural candidate for a continuous representative.

The second half of the file turns bounds on the essential oscillation of `f` on small balls into
continuity and Hölder estimates for the precise representative. If `f` takes values almost
everywhere on `ball x r` in a closed convex set `S`, then the averages over the closed balls
around `x` lie in `S` once their radius is below `r`, and so does their limit. This gives:

* if the essential oscillation of `f` on `ball x r` tends to `0` with `r`, the averages converge
  at `x`, and the precise representative is their limit there;
* if the essential oscillation of `f` on `ball x r` is at most `C r^α` for the points `x` of a set
  `s` and all radii `r ≤ ρ`, and `f` is essentially bounded near `s`, then the precise
  representative is Hölder continuous on `s` with exponent `α`;
* if `f` is bounded, decays like `(r / R)^α` on the balls `ball z r` centred outside a set `U`, and
  satisfies an interior oscillation estimate on the balls inside `U`, then the precise
  representative is Hölder continuous on the whole space with exponent `α`.

The second statement is how an a-priori estimate on the decay of the oscillation, such as the one
for solutions of elliptic equations in De Giorgi's theorem, becomes Hölder continuity of a
representative.

## Main declarations

* `TauCeti.MeasureTheory.preciseRepresentative`: the limit of the averages over shrinking closed
  balls.
* `TauCeti.MeasureTheory.preciseRepresentative_restrict_of_mem_nhds`: restricting the measure to a
  neighbourhood of a point does not change the precise representative there.
* `TauCeti.MeasureTheory.preciseRepresentative_congr_ae`: the precise representative depends only
  on the almost-everywhere class.
* `TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative`: a function locally integrable on
  an open set agrees almost everywhere there with its precise representative.
* `TauCeti.MeasureTheory.ae_eq_preciseRepresentative_of_hasBesicovitchCovering`: for any locally
  finite measure on a space with the Besicovitch covering property, a locally integrable function
  agrees almost everywhere with its precise representative.
* `TauCeti.MeasureTheory.ae_eq_restrict_inter_preciseRepresentative_restrict`: the same on
  `s ∩ t`, `s` open, for the precise representative with respect to the restriction to `t`.
* `TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt`: the precise representative at
  `x` of a function equal almost everywhere near `x` to a function `g` continuous at `x` is `g x`;
  `TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt_of_measure_closedBall_ne_zero`
  asks only that the closed balls around `x` have positive measure, as at a boundary point of an
  open set `Ω` for the restricted measure `μ.restrict Ω`.
* `TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative`: the averages
  converge at points where the essential oscillation vanishes.
* `TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative_of_rpow`: the
  averages converge at points where the essential oscillation decays like a power of the radius.
* `TauCeti.MeasureTheory.dist_preciseRepresentative_le`: two points of a ball on which `f` takes
  values in a closed ball of radius `L` have precise representatives at distance at most `2 L`.
* `TauCeti.MeasureTheory.holderOnWith_preciseRepresentative`: oscillation decaying like `r^α`
  makes the precise representative Hölder continuous.
* `TauCeti.MeasureTheory.holderWith_preciseRepresentative_of_forall_notMem`: interior oscillation
  estimates in `U` and decay at the points outside `U` combine into a global Hölder bound.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §1.7 and §4.8
  (Lebesgue points and the precise representative).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, proof
  of Theorem 8.29 (combining interior and boundary estimates into a global Hölder estimate).
-/

public section

noncomputable section

open Filter Metric Set Topology _root_.MeasureTheory
open scoped NNReal

namespace TauCeti

namespace MeasureTheory

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E} {x : X}

variable (μ f) in
/-- The precise representative of `f` with respect to `μ`: at each point `x`, the limit of the
averages of `f` over `closedBall x r` as `r → 0⁺`. Where this limit does not exist, the value is
the junk value of `limUnder`. -/
def preciseRepresentative (x : X) : E :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => ⨍ y in closedBall x r, f y ∂μ

/-- The precise representative is the limit of the averages over shrinking closed balls, whenever
this limit exists. -/
theorem preciseRepresentative_eq_of_tendsto {v : E}
    (h : Tendsto (fun r => ⨍ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 v)) :
    preciseRepresentative μ f x = v :=
  h.limUnder_eq

/-- Two precise representatives agree at `x` when the averages over `closedBall x r` agree for all
small `r > 0`. -/
theorem preciseRepresentative_eq_of_eventuallyEq {ν : Measure X}
    (h : (fun r => ⨍ y in closedBall x r, f y ∂μ) =ᶠ[𝓝[>] 0]
      fun r => ⨍ y in closedBall x r, g y ∂ν) :
    preciseRepresentative μ f x = preciseRepresentative ν g x :=
  Filter.limUnder_congr h

/-- The precise representative at `x` only depends on the almost-everywhere class of `f` on a
neighbourhood of `x`. -/
theorem preciseRepresentative_congr_ae_nhds {V : Set X} (hV : V ∈ 𝓝 x)
    (h : f =ᵐ[μ.restrict V] g) : preciseRepresentative μ f x = preciseRepresentative μ g x := by
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hV
  refine preciseRepresentative_eq_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact average_congr (ae_restrict_of_ae_restrict_of_subset
    ((closedBall_subset_closedBall hr.2.le).trans hsub) h)

/-- **Lebesgue differentiation for the precise representative.** For a uniformly locally doubling
measure, a function which is locally integrable on an open set `U` agrees almost everywhere on `U`
with its precise representative. -/
theorem ae_eq_restrict_preciseRepresentative [SecondCountableTopology X] [BorelSpace X]
    [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] [CompleteSpace E] {U : Set X}
    (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ) :
    f =ᵐ[μ.restrict U] preciseRepresentative μ f := by
  obtain ⟨u, hu, hUu, hint⟩ := hf.exists_nat_integrableOn
  -- On each piece `u n ∩ U`, apply the Lebesgue differentiation theorem to the integrable
  -- function `f` cut off outside the piece, which has the same precise representative there.
  have key : ∀ n, ∀ᵐ x ∂μ, x ∈ u n ∩ U → f x = preciseRepresentative μ f x := by
    intro n
    have hV : IsOpen (u n ∩ U) := (hu n).inter hU
    have hli : LocallyIntegrable ((u n ∩ U).indicator f) μ :=
      ((integrable_indicator_iff hV.measurableSet).2 (hint n)).locallyIntegrable
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hli 1] with x hx hxV
    have hlim := hx (fun _ => x) id tendsto_id
      (by filter_upwards [self_mem_nhdsWithin] with r hr using by simpa using (le_of_lt hr))
    rw [indicator_of_mem hxV] at hlim
    rw [preciseRepresentative_congr_ae_nhds (hV.mem_nhds hxV)
      (g := (u n ∩ U).indicator f) ?_, preciseRepresentative_eq_of_tendsto hlim]
    filter_upwards [self_mem_ae_restrict hV.measurableSet] with y hy
    rw [indicator_of_mem hy]
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [ae_all_iff.2 key] with x hx hxU
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hUu hxU)
  exact hx n ⟨hn, hxU⟩

section PositiveBalls

variable [CompleteSpace E]

/-- If `f` takes values almost everywhere on `ball x r` in a closed convex set `S`, and the closed
balls around `x` have positive measure, then the averages of `f` over the closed balls around `x`
of small radius lie in `S`. The positivity holds at every point for a measure positive on open
sets, and at the points of the closure of an open set `Ω` for the restriction `μ.restrict Ω` of
such a measure when `Ω` is not too thin there. -/
theorem eventually_setAverage_closedBall_mem_of_measure_closedBall_ne_zero
    (hμ : ∀ ε > 0, μ (closedBall x ε) ≠ 0) {S : Set E} (hSc : Convex ℝ S) (hS : IsClosed S)
    {r : ℝ} (hr : 0 < r) (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hfS : ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⨍ y in closedBall x ε, f y ∂μ ∈ S := by
  obtain ⟨t, ht, hint⟩ := hf
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem ht (ball_mem_nhds x hr))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hε' : closedBall x ε ⊆ t ∩ ball x r :=
    (closedBall_subset_closedBall hε.2.le).trans hsub
  have hfS' : ∀ᵐ y ∂μ.restrict (closedBall x ε), f y ∈ S :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hy => (hε' hy).2) hfS
  have hint' : IntegrableOn f (closedBall x ε) μ := hint.mono_set fun _ hy => (hε' hy).1
  by_cases hfin : μ (closedBall x ε) = ⊤
  · -- A ball of infinite measure has average `0`, and `0 ∈ S`, for otherwise `f` is bounded below
    -- in norm on a set of infinite measure and is not integrable.
    rw [setAverage_eq, Measure.real, hfin]
    simp only [ENNReal.toReal_top, inv_zero, zero_smul]
    by_contra h0S
    obtain ⟨d, hd, hdS⟩ := Metric.isOpen_iff.1 hS.isOpen_compl 0 h0S
    have hlow : ∀ᵐ y ∂μ.restrict (closedBall x ε), ENNReal.ofReal d ≤ ‖f y‖ₑ :=
      hfS'.mono fun y hy => by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (not_lt.1 fun h => hdS ?_ hy)
        simpa using h
    have h1 := lintegral_mono_ae hlow
    rw [lintegral_const, Measure.restrict_apply_univ, hfin,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hd).ne'] at h1
    exact hint'.2.ne (top_le_iff.1 h1)
  · exact hSc.set_average_mem hS (hμ ε hε.1) hfin hfS' hint'

/-- **The precise representative reproduces continuous representatives, at a point whose closed
balls have positive measure.** If `f` agrees almost everywhere near `x` with a function `g` which
is continuous at `x`, and every closed ball around `x` has positive measure, then the precise
representative of `f` at `x` is `g x`. -/
theorem preciseRepresentative_eq_of_continuousAt_of_measure_closedBall_ne_zero
    [OpensMeasurableSpace X] (hμ : ∀ ε > 0, μ (closedBall x ε) ≠ 0) {V : Set X}
    (hV : V ∈ 𝓝 x) (hf : IntegrableAtFilter f (𝓝 x) μ) (h : f =ᵐ[μ.restrict V] g)
    (hg : ContinuousAt g x) : preciseRepresentative μ f x = g x := by
  refine preciseRepresentative_eq_of_tendsto (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem hV (hg.preimage_mem_nhds (closedBall_mem_nhds (g x) (half_pos hε))))
  have hfg : ∀ᵐ y ∂μ.restrict (ball x δ), f y ∈ closedBall (g x) (ε / 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hy => (hsub hy).1) h,
      self_mem_ae_restrict measurableSet_ball] with y hy hyδ
    exact hy ▸ (hsub hyδ).2
  filter_upwards [eventually_setAverage_closedBall_mem_of_measure_closedBall_ne_zero hμ
    (convex_closedBall _ _) isClosed_closedBall hδ hf hfg] with r hr
  exact (mem_closedBall.1 hr).trans_lt (half_lt_self hε)

end PositiveBalls

section Oscillation

variable [CompleteSpace E] [μ.IsOpenPosMeasure]

/-- **The precise representative reproduces continuous representatives.** If `f` agrees almost
everywhere near `x` with a function `g` which is continuous at `x`, then the precise
representative of `f` at `x` is `g x`. -/
theorem preciseRepresentative_eq_of_continuousAt [OpensMeasurableSpace X] {V : Set X}
    (hV : V ∈ 𝓝 x) (hf : IntegrableAtFilter f (𝓝 x) μ) (h : f =ᵐ[μ.restrict V] g)
    (hg : ContinuousAt g x) : preciseRepresentative μ f x = g x :=
  preciseRepresentative_eq_of_continuousAt_of_measure_closedBall_ne_zero
    (fun _ hε => (measure_closedBall_pos μ x hε).ne') hV hf h hg

/-- The precise representative of a function agrees on an open set `U` with any function `g`
continuous on `U` which equals it almost everywhere on `U`. -/
theorem eqOn_preciseRepresentative_of_continuousOn [OpensMeasurableSpace X] {U : Set X}
    (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ) (h : f =ᵐ[μ.restrict U] g)
    (hg : ContinuousOn g U) :
    EqOn (preciseRepresentative μ f) g U := fun x hx =>
  preciseRepresentative_eq_of_continuousAt (hU.mem_nhds hx)
    (by simpa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] using hf x hx) h (hg.continuousAt
      (hU.mem_nhds hx))

end Oscillation

/-! ### Hölder continuity up to the boundary -/

end MeasureTheory

end TauCeti
