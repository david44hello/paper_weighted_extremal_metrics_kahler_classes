/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.Precomposition of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LpSeminorm.Comp
public import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Precomposition on `Lᵖ` by a map with dominated pushforward

Let `f : α → β` be almost everywhere measurable for `μ` and suppose that it pushes `μ` forward to
at most `C • ν` for a finite constant `C`. Then precomposition `g ↦ g ∘ f` is well defined on
almost-everywhere classes and is a bounded linear operator `Lᵖ(ν) → Lᵖ(μ)` of norm at most
`C ^ (1/p)` (`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`). This generalizes Mathlib's
`MeasureTheory.Lp.compMeasurePreserving`, the case `μ.map f = ν`, to maps such as
diffeomorphisms or maps defined only on a measurable domain, which change measures only up to a
bounded density. When `μ.map f = C • ν` with `0 < C < ∞`, such as a finite covering map
multiplying volume by its degree, the norm is multiplied by exactly `C ^ (1/p)`, so
`g ↦ C ^ (-1/p) • g ∘ f` is a linear isometry.

When `f` and `g : β → α` are mutually inverse and both have dominated pushforward, the two
precompositions are mutually inverse, giving a continuous linear equivalence
`Lᵖ(ν) ≃L Lᵖ(μ)`.

## Main declarations

* `MeasureTheory.AEEqFun.compQuasiMeasurePreserving_mem_Lp`: precomposition with a map of
  dominated pushforward preserves membership in `Lᵖ`.
* `MeasureTheory.Lp.compOfMapLeSmul`: precomposition with `f`, as a continuous linear map
  `Lp E p ν →L[𝕜] Lp E p μ`.
* `MeasureTheory.Lp.coeFn_compOfMapLeSmul` and `MeasureTheory.Lp.norm_compOfMapLeSmul_le`: it is
  `g ↦ g ∘ f` almost everywhere, with norm at most `C ^ (1/p)`.
* `MeasureTheory.Lp.norm_compOfMapLeSmul`: when `μ.map f = C • ν`, the norm is multiplied by
  exactly `C ^ (1/p)`.
* `MeasureTheory.Lp.mem_range_compOfMapLeSmul_iff`: in that case the range consists of the
  classes of the functions `u ∘ f` with `u` strongly measurable.
* `MeasureTheory.Lp.normalizedCompOfMapEqSmul`: when `μ.map f = C • ν` with `0 < C < ∞`, the
  normalized precomposition `g ↦ C ^ (-1/p) • g ∘ f`, as a linear isometry
  `Lp E p ν →ₗᵢ[𝕜] Lp E p μ`, with the same range
  (`MeasureTheory.Lp.mem_range_normalizedCompOfMapEqSmul_iff`).
* `MeasureTheory.Lp.compOfMapLeSmul_comp`: precomposition is contravariant in `f`.
* `MeasureTheory.Lp.compEquivOfMapLeSmul`: the continuous linear equivalence attached to a pair of
  mutually inverse maps with dominated pushforwards.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory

variable {α β γ E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [NormedAddCommGroup E] {p : ℝ≥0∞}
  {f : α → β} {C : ℝ≥0∞}

/-- Precomposition with a map whose pushforward is dominated by a finite multiple of `ν` preserves
membership in `Lᵖ`, for every exponent `p`. This generalizes Mathlib's
`MeasureTheory.AEEqFun.compMeasurePreserving_mem_Lp`. -/
theorem AEEqFun.compQuasiMeasurePreserving_mem_Lp {g : β →ₘ[ν] E} (hg : g ∈ Lp E p ν)
    (hf : QuasiMeasurePreserving f μ ν) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν) :
    g.compQuasiMeasurePreserving f hf ∈ Lp E p μ := by
  rw [Lp.mem_Lp_iff_memLp] at hg ⊢
  have h := (memLp_map_measure_iff (hg.aestronglyMeasurable.mono_ac hf.absolutelyContinuous)
    hf.aemeasurable).1 (hg.of_measure_le_smul hC hmap)
  exact h.ae_eq (AEEqFun.coeFn_compQuasiMeasurePreserving g hf).symm

namespace Lp

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- Precomposition with `f`, as a linear map `Lᵖ(ν) → Lᵖ(μ)`, when `f` pushes `μ` forward to at
most `C • ν` with `C` finite. -/
private def compOfMapLeSmulₗ (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν) :
    Lp E p ν →ₗ[𝕜] Lp E p μ where
  toFun g := ⟨_, AEEqFun.compQuasiMeasurePreserving_mem_Lp g.property
    (QuasiMeasurePreserving.of_map_le_smul hf hmap) hC hmap⟩
  map_add' g h := by
    have hqmp := QuasiMeasurePreserving.of_map_le_smul hf hmap
    refine Lp.ext <| (AEEqFun.coeFn_compQuasiMeasurePreserving _ hqmp).trans <|
      .trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [hqmp.ae_eq_comp (Lp.coeFn_add g h),
      AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E) hqmp,
      AEEqFun.coeFn_compQuasiMeasurePreserving (h : β →ₘ[ν] E) hqmp] with x hx hgx hhx
    exact hx.trans (congr_arg₂ (· + ·) hgx.symm hhx.symm)
  map_smul' c g := by
    have hqmp := QuasiMeasurePreserving.of_map_le_smul hf hmap
    refine Lp.ext <| (AEEqFun.coeFn_compQuasiMeasurePreserving _ hqmp).trans <|
      .trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [hqmp.ae_eq_comp (Lp.coeFn_smul c g),
      AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E) hqmp] with x hx hgx
    exact hx.trans (congr_arg (c • ·) hgx.symm)

private theorem coeFn_compOfMapLeSmulₗ (hf : AEMeasurable f μ) (hC : C ≠ ∞)
    (hmap : μ.map f ≤ C • ν) (g : Lp E p ν) :
    compOfMapLeSmulₗ 𝕜 hf hC hmap g =ᵐ[μ] g ∘ f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E)
    (QuasiMeasurePreserving.of_map_le_smul hf hmap)

private theorem norm_compOfMapLeSmulₗ_le (hf : AEMeasurable f μ) (hC : C ≠ ∞)
    (hmap : μ.map f ≤ C • ν) (g : Lp E p ν) :
    ‖compOfMapLeSmulₗ 𝕜 hf hC hmap g‖ ≤ (C ^ (1 / p).toReal).toReal * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_compOfMapLeSmulₗ 𝕜 hf hC hmap g),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC)
      (Lp.eLpNorm_ne_top g))
    (eLpNorm_comp_le_of_map_le_smul hf hmap p)

variable [Fact (1 ≤ p)]

/-- **Precomposition with a map of dominated pushforward.** If `f` is almost everywhere measurable
for `μ` and `μ.map f ≤ C • ν` with `C < ∞`, then `g ↦ g ∘ f` is a continuous linear map
`Lᵖ(ν) → Lᵖ(μ)`. -/
def compOfMapLeSmul (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν) :
    Lp E p ν →L[𝕜] Lp E p μ :=
  (compOfMapLeSmulₗ 𝕜 hf hC hmap).mkContinuous (C ^ (1 / p).toReal).toReal
    (norm_compOfMapLeSmulₗ_le 𝕜 hf hC hmap)

variable {𝕜}

/-- Precomposition with `f` is `g ↦ g ∘ f` almost everywhere. -/
theorem coeFn_compOfMapLeSmul (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν)
    (g : Lp E p ν) : compOfMapLeSmul 𝕜 hf hC hmap g =ᵐ[μ] g ∘ f :=
  coeFn_compOfMapLeSmulₗ 𝕜 hf hC hmap g

end Lp

end MeasureTheory
