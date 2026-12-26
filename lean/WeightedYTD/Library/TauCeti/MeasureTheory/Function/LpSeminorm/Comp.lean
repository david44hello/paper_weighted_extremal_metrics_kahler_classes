/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.LpSeminorm.Comp of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.AEStronglyMeasurable

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Precomposition by a map with dominated pushforward

Let `f : α → β` be almost everywhere measurable for `μ`. If `μ.map f ≤ C • ν`, then
`eLpNorm (g ∘ f) p μ ≤ C ^ (1/p) * eLpNorm g p ν` for every `p`
(`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`). The codomain only needs a continuous
extended norm. For a normed vector space codomain, `C < ⊤`, and `1 ≤ p`, this estimate gives
boundedness of precomposition from `Lᵖ(ν)` to `Lᵖ(μ)`, with norm at most `C ^ (1/p)`.

For a measure-preserving measurable embedding the bound is an equality, also after restricting to
the preimage of an arbitrary set (`MeasureTheory.MeasurePreserving.eLpNorm_comp_restrict_preimage`).

The same domination pushes integrals over balls forward along a Lipschitz map:
`∫_{B(c, s)} g ∘ Φ dμ ≤ K ∫_{B(Φ c, L s)} g dν` when `Φ` is `L`-Lipschitz and `μ.map Φ ≤ K • ν`
(`LipschitzWith.setLIntegral_ball_comp_le_of_map_le`). If moreover the ball `B(Φ c, L s)` has
`ν`-measure at most `D` times the `μ`-measure of `B(c, s)`, the averages satisfy
`⨍_{B(c, s)} g ∘ Φ dμ ≤ K D ⨍_{B(Φ c, L s)} g dν`
(`LipschitzWith.setLAverage_ball_comp_le_of_map_le`).

For `p = ∞` no bound on the pushforward is needed: precomposition with a quasi-measure-preserving
map, such as the projection `Prod.fst` from a product of σ-finite measures, preserves `L^∞`
(`MeasureTheory.MemLp.comp_quasiMeasurePreserving_top`). For an arbitrary measure on a product, a
bounded function of the first coordinate is still in `L^∞` (`MeasureTheory.memLp_top_comp_fst`).
Conversely, pushing forward along `f ∈ Lᵖ(μ)` makes the identity lie in `Lᵖ(μ.map f)` on any Borel
pseudometrizable codomain, with no separability assumption (`MeasureTheory.MemLp.id_map`).

## Main declarations

* `MeasureTheory.eLpNorm_comp_le_of_map_le_smul`: the `eLpNorm` bound for precomposition.
* `LipschitzWith.setLIntegral_ball_comp_le_of_map_le`,
  `LipschitzWith.setLAverage_ball_comp_le_of_map_le`: pushing a ball integral, respectively a ball
  average, forward along a Lipschitz map with dominated pushforward.
* `MeasureTheory.MeasurePreserving.eLpNorm_comp_restrict_preimage`,
  `MeasureTheory.MeasurePreserving.memLp_comp_restrict_preimage_iff`: a measure-preserving
  measurable embedding `f` identifies the `Lᵖ` seminorm of `g ∘ f` on `f ⁻¹' s` with that of `g`
  on `s`.
* `MeasureTheory.MeasurePreserving.eLpNorm_comp_restrict_le_of_mapsTo`: a measure-preserving map
  sending `s` into a measurable set `t` satisfies `‖g ∘ f‖_{Lᵖ(s)} ≤ ‖g‖_{Lᵖ(t)}`.
* `MeasureTheory.MemLp.comp_quasiMeasurePreserving_top`: precomposition with a
  quasi-measure-preserving map preserves `L^∞`.
* `MeasureTheory.memLp_top_comp_fst`: for any measure on a product, a bounded function of the
  first coordinate is in `L^∞`.
* `MeasureTheory.MemLp.id_map`: if `f ∈ Lᵖ(μ)` takes values in a Borel pseudometrizable space,
  then `id ∈ Lᵖ(μ.map f)`.
* `ContinuousLinearMap.eLpNorm_comp_le`: postcomposition with a continuous semilinear map scales
  `eLpNorm` by at most its operator norm, with no measurability assumption.
* `MeasureTheory.MemLp.comp_of_norm_le_mul_one_add`: over a finite measure, postcomposition with a
  strongly measurable map of linear growth preserves `Lᵖ`.
* `LipschitzWith.comp_memLp_of_isFiniteMeasure`: over a finite measure, postcomposition with a
  Lipschitz map preserves `Lᵖ`.
* `MeasureTheory.MeasurePreserving.eLpNorm_clm_comp_restrict_le_of_mapsTo`: for a
  measure-preserving map sending `s` into a measurable set `t` and a continuous semilinear map `L`
  of norm at most `κ`, `‖L ∘ g ∘ f‖_{Lᵖ(s)} ≤ κ ‖g‖_{Lᵖ(t)}`.
* `Isometry.eLpNorm_comp_of_map_zero`, `LinearIsometry.eLpNorm_comp`,
  `LinearIsometryEquiv.eLpNorm_comp`: postcomposition with an isometry fixing zero, such as a
  linear isometry, preserves `eLpNorm`.
* `Homeomorph.memLp_comp_restrict_of_forall_isCompact`: precomposition with a measure-preserving
  homeomorphism preserves `Lᵖ` integrability on compact subsets.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε]
  [ContinuousENorm ε] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ε}

/-- **`eLpNorm` bound for precomposition.** If `f` pushes `μ` forward to at most `C • ν`, then
`eLpNorm (g ∘ f) p μ ≤ C ^ (1/p) * eLpNorm g p ν`. No measurability assumption on `g` is
needed: its `eLpNorm` is infinite when it is not almost everywhere strongly measurable. -/
theorem eLpNorm_comp_le_of_map_le_smul {C : ℝ≥0∞} (hf : AEMeasurable f μ) (hmap : μ.map f ≤ C • ν)
    (p : ℝ≥0∞) :
    eLpNorm (g ∘ f) p μ ≤ C ^ (1 / p).toReal * eLpNorm g p ν := by
  by_cases hg : AEStronglyMeasurable g ν
  · rw [← eLpNorm_map_measure (hg.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap)) hf]
    exact eLpNorm_le_of_measure_le_smul hmap
  rcases eq_or_ne C 0 with rfl | hC
  · -- `μ.map f ≤ 0` forces `μ = 0`.
    have hμ : μ = 0 := (Measure.map_eq_zero_iff hf).1 (le_antisymm (by simpa using hmap) bot_le)
    simp [hμ]
  simp [eLpNorm_of_not_aestronglyMeasurable hg, hC]

end MeasureTheory

open _root_.MeasureTheory Set

/-- **`eLpNorm` is invariant under postcomposition with an isometry fixing zero.** No measurability
assumption is needed: `u` and `f ∘ u` are almost everywhere strongly measurable together, since `f`
is an embedding. -/
theorem Isometry.eLpNorm_comp_of_map_zero {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [SeminormedAddCommGroup G] {f : F → G} (hf : Isometry f)
    (hf0 : f 0 = 0) (u : α → F) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => f (u x)) p μ = eLpNorm u p μ := by
  have hm : AEStronglyMeasurable (fun x => f (u x)) μ ↔ AEStronglyMeasurable u μ :=
    hf.isEmbedding.aestronglyMeasurable_comp_iff
  by_cases hu : AEStronglyMeasurable u μ
  · refine eLpNorm_congr_eNorm_ae (hm.2 hu) hu (ae_of_all _ fun x => ?_)
    rw [← ofReal_norm, ← ofReal_norm, hf.norm_map_of_map_zero hf0]
  · rw [eLpNorm_of_not_aestronglyMeasurable hu, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 hu)]

variable {α R R₂ F G : Type*} [MeasurableSpace α] [Semiring R] [Semiring R₂] {σ : R →+* R₂}
  {σ' : R₂ →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [NormedAddCommGroup F] [Module R F] [SeminormedAddCommGroup G] [Module R₂ G]

/-- **`eLpNorm` is invariant under postcomposition with a linear isometry.** -/
@[simp]
theorem LinearIsometry.eLpNorm_comp (L : F →ₛₗᵢ[σ] G) (u : α → F) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => L (u x)) p μ = eLpNorm u p μ :=
  L.isometry.eLpNorm_comp_of_map_zero L.map_zero u p μ

/-- **`eLpNorm` is invariant under postcomposition with a linear isometric equivalence.** -/
@[simp]
theorem LinearIsometryEquiv.eLpNorm_comp (L : F ≃ₛₗᵢ[σ] G) (u : α → F) (p : ℝ≥0∞)
    (μ : Measure α) : eLpNorm (fun x => L (u x)) p μ = eLpNorm u p μ :=
  L.toLinearIsometry.eLpNorm_comp u p μ

