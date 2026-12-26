/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Quasi-measure-preserving maps

An almost everywhere measurable map `f` with `μ.map f ≤ C • ν` is quasi-measure preserving from `μ`
to `ν`, since domination by a multiple implies absolute continuity.

An almost-everywhere property holds on a measurable conull set that is forward invariant under a
countable family of quasi-measure-preserving maps `φ : ι → X → X`: replace each `φ i` by its
measurable version `φ' i`, take a measurable null superset `N` of the points where the property
fails or some `φ i x ≠ φ' i x`, and intersect the preimages of `Nᶜ` under all finite compositions
of the `φ' i`. Neither measurability of the `φ i` nor any monoid structure on `ι` is required.

Maps `f : α → β` and `g : β → α` that are mutually inverse almost everywhere are inverse on
measurable conull sets mapped into each other: take a conull set `X₁` on which `g ∘ f = id` and a
conull set `Y₀` on which `f ∘ g = id` and which `g` maps into `X₁`; then `X₁ ∩ f ⁻¹' Y₀` and `Y₀`
work.

## Main declarations

* `MeasureTheory.QuasiMeasurePreserving.of_map_le_smul`: an almost everywhere measurable map whose
  pushforward is dominated by a multiple of `ν` is quasi-measure preserving.
* `MeasureTheory.QuasiMeasurePreserving.measure_compl_inter_preimage_eq_zero`: `A ∩ f ⁻¹' B` is
  conull when `A` and `B` are.
* `MeasureTheory.QuasiMeasurePreserving.comp_iterate_ae_eq`: an almost-everywhere intertwining
  `π ∘ T =ᵐ[μ] S ∘ π` by a quasi-measure-preserving `T` passes to all iterates.
* `MeasureTheory.exists_measurableSet_forall_mapsTo_of_ae`: for a countable family of
  quasi-measure-preserving maps, an almost-everywhere property holds on a measurable conull set
  that is forward invariant under every map in the family.
* `MeasureTheory.QuasiMeasurePreserving.exists_measurableSet_mapsTo_of_ae`: the same for a single
  quasi-measure-preserving map.
* `MeasureTheory.QuasiMeasurePreserving.exists_measurableSet_invOn`: the common conull set
  `X₁ ∩ f ⁻¹' Y₀` of an almost-everywhere inverse pair, forward invariant under the maps that
  preserve `X₁` and that `f` intertwines on `X₁` with maps preserving `Y₀`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β}

/-- An almost everywhere measurable map whose pushforward is dominated by a multiple of `ν` is
quasi-measure preserving. -/
theorem QuasiMeasurePreserving.of_map_le_smul {R : Type*} [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] {C : R} (hf : AEMeasurable f μ) (hmap : μ.map f ≤ C • ν) :
    QuasiMeasurePreserving f μ ν :=
  ⟨hf, (Measure.absolutelyContinuous_of_le hmap).trans (.smul_left .rfl C)⟩

end MeasureTheory
