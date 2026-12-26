/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Density
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Density.Integral
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Density.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The Riemannian density

A Riemannian metric on a manifold of dimension `m` determines, with no orientation, a rough
density of degree `m`: at each point it is the volume density of the tangent space,
`v ↦ √(det ⟪vᵢ, vⱼ⟫)`, which takes the value `1` on every orthonormal basis. This is the Riemannian
density `ρ_g`, `TauCeti.riemannianDensity`. On an oriented manifold it is the density of the
Riemannian volume form (`TauCeti.toDensity_riemannianVolumeForm`).

In the chart at `α`, read in the reindexed standard model basis, the coefficient of `ρ_g` is the
chart volume density `√(det g)` (`TauCeti.inChartAt_riemannianDensity`). For a `C^n` metric this
coefficient is `C^n`, so `ρ_g` is a `C^n` section of the density line
(`TauCeti.contMDiff_riemannianDensity`) that vanishes nowhere
(`TauCeti.riemannianDensity_ne_zero`); for a smooth metric it is a smooth density section
`TauCeti.riemannianDensitySection`. Consequently, for a continuous Riemannian metric and a
continuous compactly supported function `f`, the density `f ρ_g` is integrable and its integral is
the integral of `f` against the Riemannian volume measure
(`TauCeti.integral_riemannianVolume_eq_integralDensity`): `∫ f d(vol_g) = ∫ f ρ_g`. This holds
without an orientation and on manifolds with boundary.

## Main definitions

* `TauCeti.riemannianDensity I M m`: the Riemannian density of degree `m = dim M`.
* `TauCeti.riemannianDensitySection I M`: for a smooth metric, the Riemannian density as a smooth
  section of the density line.

## Main results

* `TauCeti.riemannianDensity_apply`, `TauCeti.riemannianDensity_apply_orthonormal`: the value
  `√(det ⟪vᵢ, vⱼ⟫)`, which is `1` on orthonormal bases.
* `TauCeti.toDensity_riemannianVolumeForm`: `ρ_g` is the density of the volume form of any
  orientation.
* `TauCeti.inChartAt_riemannianDensity`: in a chart, the coefficient of `ρ_g` is `√(det g)`.
* `TauCeti.integral_riemannianVolume_eq_integralDensity`: `∫ f d(vol_g) = ∫ f ρ_g` for continuous
  compactly supported `f`; for a smooth metric, with the smooth section `ρ_g`, this is
  `TauCeti.integral_riemannianVolume_eq_integralDensity_riemannianDensitySection`.
* `TauCeti.riemannianDensity_ne_zero`: `ρ_g` vanishes nowhere.
* `TauCeti.contMDiff_riemannianDensity`: for a `C^n` metric, `ρ_g` is a `C^n` section of the
  density line `TauCeti.DensityBundle I M`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (densities and the Riemannian density).
-/

public section

noncomputable section

open Bundle _root_.MeasureTheory Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {m : ℕ} [Fact (finrank ℝ E = m)]

variable (I M m) in
/-- The Riemannian density: at each point, the volume density `v ↦ √(det ⟪vᵢ, vⱼ⟫)` of the tangent
space, which takes the value `1` on every orthonormal basis. -/
def riemannianDensity : RoughDensity I M m := fun x ↦
  haveI := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  volumeDensity (TangentSpace I x) m

/-- The Riemannian density of `v` is the square root of the Gram determinant of `v`. -/
theorem riemannianDensity_apply (x : M) (v : Fin m → TangentSpace I x) :
    riemannianDensity I M m x v = √(Matrix.gram ℝ v).det :=
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  volumeDensity_apply v

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- On an oriented manifold the Riemannian density is the density of the Riemannian volume
form. -/
@[simp]
theorem toDensity_riemannianVolumeForm (o : Manifold.Orientation I M (Fin m)) :
    (riemannianVolumeForm o).toDensity o = riemannianDensity I M m := by
  funext x
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  -- At `x` this is `toDensity_volumeForm` for the tangent orientation, compared on a basis.
  refine (finBasisOfFinrankEq ℝ (TangentSpace I x) Fact.out).density_ext ?_
  rw [RoughForm.toDensity_apply_basis, riemannianVolumeForm_apply,
    ← AlternatingMap.toDensity_apply_basis, toDensity_volumeForm, volumeDensity_apply,
    riemannianDensity_apply]

/-- **The Riemannian density in a chart.** In the chart at `α` and the reindexed standard model
basis, the coefficient of the Riemannian density is the chart volume density `√(det g)`. -/
theorem inChartAt_riemannianDensity (σ : Fin (finrank ℝ E) ≃ Fin m) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    (riemannianDensity I M m).inChartAt ((finBasis ℝ E).reindex σ) α y =
      chartVolumeDensity (I := I) α ((extChartAt I α).symm y) := by
  have hx : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  have hx' : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hframe := funext
    (Riemannian.Tensor.mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame σ α hy)
  have hbasis : (fun i ↦
        Riemannian.Tensor.chartLocalFrame (I := I) α (σ.symm i) ((extChartAt I α).symm y)) =
      (trivializationAt E (TangentSpace I) α).basisAt ((finBasis ℝ E).reindex σ) hx' :=
    (Riemannian.Tensor.coe_basisAt_reindex_eq_chartLocalFrame σ α hx').symm
  rw [RoughDensity.inChartAt_of_mem_target _ _ α hy, hframe, hbasis, riemannianDensity_apply,
    Riemannian.Tensor.gram_basisAt_finBasis_reindex σ α hx', Matrix.det_submatrix_equiv_self,
    chartVolumeDensity_def]

section Integral

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For a continuous metric, `f ρ_g` is an integrable density for every continuous compactly
supported function `f`. -/
theorem integrableDensity_smul_riemannianDensity {f : M → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    IntegrableDensity (fun x ↦ f x • riemannianDensity I M m x) := by
  let σ : Fin (finrank ℝ E) ≃ Fin m := finCongr Fact.out
  refine RoughDensity.integrableDensity_of_continuousOn_inChartAt ((finBasis ℝ E).reindex σ)
    (fun α ↦ ?_) (hc.of_isClosed_subset (isClosed_tsupport _) ?_)
  · refine ((hf.comp_continuousOn (continuousOn_extChartAt_symm α)).mul
      (continuousOn_chartVolumeDensity_extChartAt_symm α)).congr fun y hy ↦ ?_
    rw [RoughDensity.inChartAt_fun_smul, inChartAt_riemannianDensity σ α hy,
      Pi.mul_apply, Function.comp_apply]
  · -- `simp` leaves the zero of the fibre at `x` against the value at `x` of the zero density.
    exact closure_mono fun x hx ↦ Function.mem_support.2 fun h ↦ hx (by simp [h]; rfl)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Integration against the Riemannian measure is integration of the Riemannian density.** On a
manifold of any dimension, possibly with boundary and with no orientation, with a continuous
Riemannian metric, the integral of a continuous compactly supported function `f` against the
Riemannian volume measure is the integral of the density `f ρ_g`: `∫ f d(vol_g) = ∫ f ρ_g`. -/
theorem integral_riemannianVolume_eq_integralDensity {f : M → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∫ x, f x ∂riemannianVolume I M =
      integralDensity (fun x ↦ f x • riemannianDensity I M m x) := by
  let σ : Fin (finrank ℝ E) ≃ Fin m := finCongr Fact.out
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine integral_eq_integralDensity_of_forall_setIntegral_eq ((finBasis ℝ E).reindex σ) hf hc
    (integrableDensity_smul_riemannianDensity hf hc) fun α s hs hsub ↦ ?_
  rw [setIntegral_riemannianVolume_of_subset (by simpa only [extChartAt_source] using hsub) hs,
    Basis.addHaar_reindex]
  refine setIntegral_congr_fun (hs.image_extChartAt α hsub) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [inChartAt_riemannianDensity σ α ((extChartAt I α).map_source (hsub hx))]
  exact mul_comm _ _

end Integral

end TauCeti
