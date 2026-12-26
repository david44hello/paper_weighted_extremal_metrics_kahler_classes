/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.ChartCutoff of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

namespace TauCeti.Manifold
end TauCeti.Manifold

/-!
# Chart cutoffs on a Riemannian manifold

To localize an integral estimate from the model space to a manifold with a continuous Riemannian
metric, one reads a function `u` in a chart around a point `c` and cuts it off with a bump function
`b` centred at the chart image of `c`. This file supplies the comparisons that such a localization
needs:

* near the chart image of `c` there is a coordinate ball on which the coordinate derivative of
  every function is bounded by a fixed multiple of the length of its gradient, and the chart volume
  density is comparable to its value at `c`
  (`TauCeti.Manifold.exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo`);
* on such a ball, `∫ ‖D(b · u)‖ ^ p` with respect to Lebesgue measure on the model space is bounded
  by a constant multiple of `C₁ ^ p ∫ |∇u| ^ p dV + G ^ p ∫ |u| ^ p dV`, where `C₁` is the
  derivative comparison constant and `G` bounds the derivative of the bump
  (`ContDiffBump.lintegral_enorm_fderiv_mul_comp_extChartAt_symm_rpow_le`), so its `Lᵖ` norm
  is at most a constant times `‖∇u‖_{Lᵖ} + ‖u‖_{Lᵖ}`
  (`ContDiffBump.eLpNorm_fderiv_mul_comp_extChartAt_symm_le`);
* where the bump is `1` and the chart density is at most `m`, an integral of `F ∘ u` over the
  chart preimage of a ball is bounded by `m` times the integral of `F (b · u)` over the ball
  (`ContDiffBump.setLIntegral_inter_preimage_le_mul_setLIntegral_mul_comp_extChartAt_symm`), so
  the `L^{p'}` norm of `u` over that chart preimage is at most `m ^ (1 / p')` times the flat
  `L^{p'}` norm of `b · u ∘ φ.symm`
  (`ContDiffBump.eLpNorm_restrict_inter_preimage_ball_le_mul_eLpNorm_mul_comp_extChartAt_symm`).

When `L` carries the coordinate measure at `c` to `(ρ c)⁻¹` times the volume of a Euclidean space,
where `ρ` is the chart density (as coordinates orthonormal for the metric at `c` do), a function
`w` supported in a coordinate ball can be compared with its Euclidean transplant `v`, given by
`v (L (y - φ c)) = w (φ⁻¹ y)`:

* where the chart density is at most `(1 + δ) ρ c`, the integral `∫ |w| ^ q dV` is at most
  `1 + δ` times `∫ |v| ^ q`
  (`TauCeti.Manifold.integral_abs_rpow_le_mul_integral_abs_rpow_of_eq_comp_extChartAt_symm`);
* where the chart density is at least `(1 - δ) ρ c` and coordinate differentials are at most
  `1 + δ` times gradients, `(1 - δ) ∫ |dv|²` is at most `(1 + δ)² ∫ |∇w|² dV`
  (`TauCeti.Manifold.mul_integral_norm_fderiv_sq_le_mul_integral_norm_mgradient_sq`), using that
  the operator norm of a functional read through `L` is its norm in the metric at `c`
  (`TauCeti.Manifold.norm_comp_symm_eq_norm_comp_continuousLinearMapAt`).

They are used for the Trudinger and Sobolev inequalities on a closed Riemannian manifold, and for
the sharp Sobolev inequality up to `ε` of the Yamabe problem.
-/

public section

open Bundle Filter _root_.MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
open scoped ENNReal NNReal Manifold Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace TauCeti.Manifold

/-- Around the chart image of `c` there is a coordinate ball inside the chart target on which the
coordinate derivative of every function is bounded by a fixed multiple of the length of its
gradient, and the chart density lies between half and twice its value at `c`. -/
theorem exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (c : M) :
    ∃ C₁ > 0, ∃ r > 0, ball (extChartAt I c c) r ⊆ (extChartAt I c).target ∧
      ∀ y ∈ ball (extChartAt I c c) r, (∀ f : M → ℝ,
        ‖fderiv ℝ (f ∘ (extChartAt I c).symm) y‖ ≤
          C₁ * ‖mgradient I f ((extChartAt I c).symm y)‖) ∧
        chartVolumeDensity (I := I) c ((extChartAt I c).symm y) ∈
          Ioo (chartVolumeDensity (I := I) c c / 2) (2 * chartVolumeDensity (I := I) c c) := by
  obtain ⟨C₁, hC₁, hcmp⟩ :=
    eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) (M := M) c
  set φ := extChartAt I c
  set ρ := chartVolumeDensity (I := I) c
  have hρc : 0 < ρ c := chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  have hρcont : ContinuousAt ρ c := by
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    exact ((contMDiffOn_chartVolumeDensity (I := I) (n := 0) c).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) c).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' c)))
  have hρev : ∀ᶠ x in 𝓝 c, ρ x ∈ Ioo (ρ c / 2) (2 * ρ c) :=
    hρcont.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  -- Read both neighbourhoods of `c` in the chart.
  have hsymm : Tendsto φ.symm (𝓝 (φ c)) (𝓝 c) := by
    have h := continuousAt_extChartAt_symm (I := I) c
    rwa [ContinuousAt, extChartAt_to_inv] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (extChartAt_target_mem_nhds (I := I) c) (hsymm.eventually (hcmp.and hρev)))
  refine ⟨C₁, hC₁, r, hr, fun y hy ↦ (hball hy).1, fun y hy ↦ ⟨fun f ↦ ?_, (hball hy).2.2⟩⟩
  have h := (hball hy).2.1 f
  rwa [φ.right_inv (hball hy).1] at h

end TauCeti.Manifold


