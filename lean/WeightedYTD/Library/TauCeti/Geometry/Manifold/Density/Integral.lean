/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Density.Integral of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Density.Chart
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt.Integral
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Measure
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Order.Disjointed

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integration of densities on manifolds

A rough density `μ` of degree `m` is read in a preferred chart through a model basis `b` via
`TauCeti.RoughDensity.inChartAt`. On a chart overlap two coefficients differ by the absolute
determinant of the transition derivative, and two bases change the coefficient by their absolute
change-of-basis determinant. The absolute Jacobian change-of-variables formula therefore makes the
chartwise integrals independent of chart, basis and cover, with no orientation.

`TauCeti.integralDensity μ` is the integral of a compactly supported integrable rough density:
the sum of its chart integrals over the disjointed pieces of a finite open chart cover of its
support. `TauCeti.integralDensity_eq_sum_disjointed_chart_integrals` computes it with any
finite chart-measurable chart cover of the points where the density is nonzero, and any model
basis.

As for top forms, the manifold needs no Hausdorff assumption or measurable structure, and may
have boundary or corners: only the model carries its Borel measurable structure.

## Main definitions

* `TauCeti.IntegrableDensity`: compact support and integrable coefficients in every chart.
* `TauCeti.integralDensity`: the integral of a rough density.

## Main results

* `TauCeti.integralDensity_eq_sum_disjointed_chart_integrals`: independence of chart, basis and
  cover.
* `TauCeti.integralDensity_modelSpace`: on the model space the integral is the Lebesgue integral
  of the value on a model basis.
* `TauCeti.integralDensity_eq_sum_chooseChartCover`,
  `TauCeti.integralDensity_eq_integral_inChartAt_of_ae_support`: chosen-cover and almost-everywhere
  single-chart formulas.
* `TauCeti.integralDensity_real_eq_integral`: real-line specialization.
* `TauCeti.integral_eq_integralDensity_of_forall_setIntegral_eq`: a measure on the manifold given
  in charts by a density integrates continuous compactly supported functions as that density does.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open _root_.MeasureTheory Set Module
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

namespace RoughDensity

variable [MeasurableSpace E] [BorelSpace E]

/-- Chart integrals of a density, and their integrability, agree on an actual chart overlap,
by the absolute Jacobian change-of-variables formula. No orientation or sign data enter. -/
theorem setIntegral_inChartAt_changeChart [IsManifold I 1 M] (μ : RoughDensity I M m)
    (b : Basis (Fin m) ℝ E) (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source)
    (hs : MeasurableSet ((extChartAt I α) '' s)) (ν : Measure E) [ν.IsAddHaarMeasure] :
    (∫ y in (extChartAt I α) '' s, μ.inChartAt b α y ∂ν) =
        (∫ y in (extChartAt I β) '' s, μ.inChartAt b β y ∂ν) ∧
      (IntegrableOn (μ.inChartAt b α) ((extChartAt I α) '' s) ν ↔
        IntegrableOn (μ.inChartAt b β) ((extChartAt I β) '' s) ν) := by
  have := Module.Finite.of_basis b
  exact TauCeti.setIntegral_image_extChartAt_changeChart α β hsub hs
    (fun x hx ↦ by
      rw [smul_eq_mul]
      exact (inChartAt_changeChart μ b (hsub hx).1 (hsub hx).2).symm) ν

/-- Chart integrals of a density over a set do not depend on the model basis, each basis
carrying its normalized Haar measure. -/
theorem setIntegral_inChartAt_basis_eq (μ : RoughDensity I M m) (b b' : Basis (Fin m) ℝ E)
    (α : M) (s : Set E) :
    (∫ y in s, μ.inChartAt b' α y ∂b'.addHaar) = ∫ y in s, μ.inChartAt b α y ∂b.addHaar := by
  have hd : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  rw [b.addHaar_eq_smul_of_basis b', Measure.restrict_smul, integral_smul_measure]
  simp_rw [inChartAt_basis_change μ b b']
  rw [integral_const_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hd), one_mul]

/-- Integrability of the chart coefficients of a density does not depend on the model basis. -/
theorem integrable_inChartAt_basis_iff (μ : RoughDensity I M m) (b b' : Basis (Fin m) ℝ E)
    (α : M) :
    Integrable (μ.inChartAt b' α) b'.addHaar ↔ Integrable (μ.inChartAt b α) b.addHaar := by
  have hd : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  rw [b.addHaar_eq_smul_of_basis b', integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hd))) ENNReal.ofReal_ne_top]
  have heq : μ.inChartAt b' α = fun y ↦ |b.det b'| * μ.inChartAt b α y :=
    funext (inChartAt_basis_change μ b b' α)
  rw [heq]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (abs_ne_zero.mpr hd)) _

end RoughDensity

/-- A rough density is integrable when it has compact support and its coefficients are
integrable in every preferred chart and every model basis. The model uses its Borel measurable
structure. In degrees other than the dimension of the model there is no model basis, and no
density is integrable. -/
def IntegrableDensity (μ : RoughDensity I M m) : Prop := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact IsCompact (_root_.tsupport (α := Density E m) μ) ∧ Nonempty (Basis (Fin m) ℝ E) ∧
    ∀ (b : Basis (Fin m) ℝ E) (α : M), Integrable (μ.inChartAt b α) b.addHaar

section WithMeasure

variable [MeasurableSpace E] [BorelSpace E]

/-- The coordinate characterization of integrability, with any Borel measurable structure on
the model. -/
theorem integrableDensity_iff (μ : RoughDensity I M m) :
    IntegrableDensity μ ↔ IsCompact (_root_.tsupport (α := Density E m) μ) ∧
      Nonempty (Basis (Fin m) ℝ E) ∧
      ∀ (b : Basis (Fin m) ℝ E) (α : M), Integrable (μ.inChartAt b α) b.addHaar := by
  have hm : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  cases hm
  rfl

/-- One model basis suffices to check integrability of a compactly supported density. -/
theorem integrableDensity_of_basis {μ : RoughDensity I M m}
    (hc : IsCompact (_root_.tsupport (α := Density E m) μ)) (b : Basis (Fin m) ℝ E)
    (hi : ∀ α : M, Integrable (μ.inChartAt b α) b.addHaar) : IntegrableDensity μ :=
  (integrableDensity_iff μ).mpr ⟨hc, ⟨b⟩, fun b' α ↦
    (μ.integrable_inChartAt_basis_iff b b' α).mpr (hi α)⟩

section OpenCover

variable [IsManifold I 1 M]

/-- Integrability on an open chart cover of the support introduces integrability of a compactly
supported density. One model basis suffices. -/
theorem RoughDensity.integrableDensity_of_open_cover {J : Type*} (μ : RoughDensity I M m)
    (hc : IsCompact (_root_.tsupport (α := Density E m) μ)) (b : Basis (Fin m) ℝ E)
    (β : J → M) (u : J → Set M) (hu : ∀ i, IsOpen (u i))
    (hsource : ∀ i, u i ⊆ (chartAt H (β i)).source)
    (hcover : _root_.tsupport (α := Density E m) μ ⊆ ⋃ i, u i)
    (hlocal : ∀ i, IntegrableOn (μ.inChartAt b (β i)) ((extChartAt I (β i)) '' u i) b.addHaar) :
    IntegrableDensity μ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine integrableDensity_of_basis hc b fun α ↦
    integrable_of_isCompact_of_open_cover_extChartAt (I := I) α hc u hu hcover (fun i ↦ ?_)
      fun y hy ↦ ?_
  · have hsub : (extChartAt I α).source ∩ u i ⊆
        (extChartAt I α).source ∩ (extChartAt I (β i)).source := fun x hx ↦
      ⟨hx.1, by simpa only [extChartAt_source] using hsource i hx.2⟩
    apply (μ.setIntegral_inChartAt_changeChart b α (β i) hsub
      ((hu i).measurableSet_image_extChartAt_source_inter α) b.addHaar).2.mpr
    exact (hlocal i).mono_set (image_mono inter_subset_right)
  · by_cases hyt : y ∈ (extChartAt I α).target
    · have hne : μ ((extChartAt I α).symm y) ≠ 0 := fun hz ↦ hy (by
        rw [RoughDensity.inChartAt_of_mem_target μ b α hyt, hz, Density.zero_apply])
      exact ⟨hyt, subset_tsupport (α := Density E m) μ hne⟩
    · exact absurd (RoughDensity.inChartAt_of_notMem_target μ b α hyt) hy

end OpenCover

end WithMeasure

/-- Integrable densities have compact topological support. -/
theorem IntegrableDensity.isCompact {μ : RoughDensity I M m} (hi : IntegrableDensity μ) :
    IsCompact (_root_.tsupport (α := Density E m) μ) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact ((integrableDensity_iff μ).mp hi).1

/-- The coefficients of an integrable density are integrable in every preferred chart and every
model basis. -/
theorem IntegrableDensity.integrable_inChartAt [MeasurableSpace E] [BorelSpace E]
    {μ : RoughDensity I M m} (hi : IntegrableDensity μ) (b : Basis (Fin m) ℝ E) (α : M) :
    Integrable (μ.inChartAt b α) b.addHaar :=
  ((integrableDensity_iff μ).mp hi).2.2 b α

/-- The sum of the chart integrals of a density over the disjointed pieces of a finite chart
cover. -/
private def coverSum [MeasurableSpace E] [BorelSpace E] (μ : RoughDensity I M m)
    (b : Basis (Fin m) ℝ E)
    {n : ℕ} (α : Fin n → M) (u : Fin n → Set M) : ℝ :=
  ∑ i, ∫ y in (extChartAt I (α i)) '' disjointed u i, μ.inChartAt b (α i) y ∂b.addHaar

/-- `coverSum` for the chosen finite open chart cover of a compact set `K`. -/
private def chosenCoverSum [MeasurableSpace E] [BorelSpace E] (μ : RoughDensity I M m)
    (b : Basis (Fin m) ℝ E) (K : Set M) (hK : IsCompact K) : ℝ :=
  let c := chooseChartCover (I := I) K hK
  coverSum μ b c.center c.domain

/-- The integral of a rough density. It is zero unless the density is integrable, in particular
unless its degree is the dimension of the model. The sum of chart integrals over the disjointed
pieces of a chosen finite open chart cover of the support defines it; by
`integralDensity_eq_sum_disjointed_chart_integrals` it does not depend on that cover or on the
model basis. -/
def integralDensity (μ : RoughDensity I M m) : ℝ := by
  classical
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  exact if hi : IntegrableDensity μ then
    chosenCoverSum μ (Classical.choice ((integrableDensity_iff μ).mp hi).2.1)
      (_root_.tsupport (α := Density E m) μ) hi.isCompact
  else 0

/-- A nonintegrable density has zero integral. -/
theorem integralDensity_eq_zero_of_not_integrable {μ : RoughDensity I M m}
    (hi : ¬IntegrableDensity μ) : integralDensity μ = 0 := by
  rw [integralDensity, dite_eq_right hi]

/-- The integral of an integrable density is the sum of its chart integrals over the disjointed
pieces of any finite chart-measurable chart cover of the points where it is nonzero, in any model
basis. -/
theorem integralDensity_eq_sum_disjointed_chart_integrals [IsManifold I 1 M]
    [MeasurableSpace E] [BorelSpace E] {μ : RoughDensity I M m} (hi : IntegrableDensity μ)
    (b : Basis (Fin m) ℝ E) {n : ℕ} (α : Fin n → M) (u : Fin n → Set M)
    (hu : ∀ i, IsChartMeasurable I (u i)) (hs : ∀ i, u i ⊆ (extChartAt I (α i)).source)
    (hc : {x | μ x ≠ 0} ⊆ ⋃ i, u i) :
    integralDensity μ =
      ∑ i, ∫ y in (extChartAt I (α i)) '' disjointed u i, μ.inChartAt b (α i) y ∂b.addHaar := by
  classical
  have hm : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  cases hm
  let : MeasurableSpace E := borel E
  rw [integralDensity, dite_eq_left hi]
  unfold chosenCoverSum coverSum
  let c := chooseChartCover (I := I) _ hi.isCompact
  simp_rw [μ.setIntegral_inChartAt_basis_eq b]
  have hint (β : M) (t : Set E) : IntegrableOn (μ.inChartAt b β) t b.addHaar :=
    (hi.integrable_inChartAt b β).integrableOn
  -- The coefficient of a density vanishes at the coordinates of the points where it vanishes.
  have hz (β : M) (x : M) (hx : x ∈ (extChartAt I β).source) (hx0 : x ∉ {x | μ x ≠ 0}) :
      μ.inChartAt b β (extChartAt I β x) = 0 := by
    have hμ : μ ((extChartAt I β).symm (extChartAt I β x)) = 0 := by
      rw [(extChartAt I β).left_inv hx]
      exact of_not_not hx0
    rw [RoughDensity.inChartAt_of_mem_target μ b β ((extChartAt I β).map_source hx), hμ,
      Density.zero_apply]
  exact sum_setIntegral_image_extChartAt_disjointed_eq hz
    (fun β γ _ hsub hm ↦ (μ.setIntegral_inChartAt_changeChart b β γ hsub
      (hm.image_extChartAt β (hsub.trans inter_subset_left)) b.addHaar).1)
    c.center c.domain (fun i ↦ (c.isOpen_domain i).isChartMeasurable) c.domain_subset
    (fun x hx ↦ c.covers (subset_closure hx)) (fun _ ↦ hint _ _)
    α u hu hs hc (fun _ ↦ hint _ _)

/-- **Integration against a measure given in charts by a density.** Let `ν` be a measure on `M`
which, over every measurable subset of a preferred chart source, integrates a continuous compactly
supported function `f` as the coordinate integral of `f` weighted by the chart coefficient of a
density `μ`. Then the integral of `f` against `ν` is the integral of the density `f μ`. -/
theorem integral_eq_integralDensity_of_forall_setIntegral_eq [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] {ν : Measure M}
    [IsFiniteMeasureOnCompacts ν] {μ : RoughDensity I M m} (b : Basis (Fin m) ℝ E) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hi : IntegrableDensity fun x ↦ f x • μ x)
    (hν : ∀ (α : M) (s : Set M), MeasurableSet s → s ⊆ (extChartAt I α).source →
      ∫ x in s, f x ∂ν =
        ∫ y in extChartAt I α '' s, f ((extChartAt I α).symm y) * μ.inChartAt b α y ∂b.addHaar) :
    ∫ x, f x ∂ν = integralDensity fun x ↦ f x • μ x := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have : LocallyCompactSpace H := I.locallyCompactSpace
  -- Compute both integrals on the disjointed pieces of a chart cover of the support of `f`.
  obtain ⟨n, α, u, _, hu, hcover⟩ := exists_finite_precompact_chart_cover (I := I) hc
  have hpiece (i : Fin n) : disjointed u i ⊆ (extChartAt I (α i)).source :=
    (disjointed_subset u i).trans (hu i).2.1
  have hmeas (i : Fin n) : MeasurableSet (disjointed u i) := by
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hu j).1.measurableSet)
  have hsupp : {x | f x • μ x ≠ 0} ⊆ ⋃ i, u i := fun x hx ↦
    hcover (subset_tsupport _ fun h ↦ hx (by simp [h]))
  rw [integralDensity_eq_sum_disjointed_chart_integrals hi b α u
      (fun i ↦ (hu i).1.isChartMeasurable) (fun i ↦ (hu i).2.1) hsupp,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i, disjointed u i) fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (by rw [iUnion_disjointed]; exact hcover h),
    integral_iUnion_fintype hmeas (disjoint_disjointed u)
      fun i ↦ (hf.integrable_of_hasCompactSupport hc).integrableOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hν (α i) _ (hmeas i) (hpiece i), RoughDensity.inChartAt_fun_smul]

end TauCeti
