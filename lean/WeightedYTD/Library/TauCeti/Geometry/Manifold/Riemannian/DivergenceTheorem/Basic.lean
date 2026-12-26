/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Integration
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Integral
import WeightedYTD.Library.TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The divergence theorem on a manifold without boundary

On a `C²` manifold without boundary with a `C¹` Riemannian metric, the divergence of a
compactly supported `C¹` vector field has integral zero against the Riemannian volume:

`∫ div X dV = 0`.

Integrating the product rule `div (f X) = f div X + df(X)` then gives the integration-by-parts
formulas for the divergence and the Laplace–Beltrami operator `Δ = div ∘ grad`:

`∫ f div X dV = -∫ df(X) dV`, `∫ f Δg dV = -∫ ⟪grad f, grad g⟫ dV`, `∫ f Δg dV = ∫ (Δf) g dV`.

These identities underlie the energy (weak) formulation of second-order operators on closed
manifolds. No orientation is used: the measure is the orientation-free `TauCeti.riemannianVolume`.

## Main results

* `TauCeti.Manifold.integral_divergence_eq_zero`: the divergence theorem `∫ div X dV = 0`.
* `TauCeti.Manifold.integral_laplaceBeltrami_eq_zero`: `∫ Δf dV = 0` for a compactly supported
  `C²` function `f`.
* `TauCeti.Manifold.integral_le_integral_of_neg_laplaceBeltrami_div_two_add_le`: if
  `-Δu / 2 + D ≤ f` for a compactly supported `C²` function `u`, then `∫ D dV ≤ ∫ f dV`.
* `TauCeti.Manifold.integral_mul_divergence`,
  `TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right`:
  `∫ f div X dV = -∫ df(X) dV` when `f` or `X` has compact support.
* `TauCeti.Manifold.integral_mvfderiv_mul`: integration by parts along a vector field,
  `∫ df(X) g dV = -∫ f (dg(X) + (div X) g) dV` when `f` or `g` has compact support.
* `TauCeti.Manifold.integral_mul_laplaceBeltrami`,
  `TauCeti.Manifold.integral_mul_laplaceBeltrami_of_hasCompactSupport_right`: Green's first
  identity `∫ f Δg dV = -∫ ⟪grad f, grad g⟫ dV` when `f` or `g` has compact support.
* `TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left`: Green's second identity
  `∫ f Δg dV = ∫ (Δf) g dV`.
* `TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul`: `L²`-orthogonality of
  `C²` Laplace–Beltrami eigenfunctions with distinct eigenvalues.

## Implementation notes

The proof is chart by chart. In the chart at `α`, with chart frame `e₁, …, eₙ`, volume density `ρ`
and frame coefficients `Xᵏ`, the coordinate formula `ρ div X = ∑ₖ ∂ₖ (ρ Xᵏ)`
(`TauCeti.chartVolumeDensity_mul_divergence`) turns the integral of the divergence of a field
supported in the chart into a sum of integrals of partial derivatives of compactly supported `C¹`
functions on the model space, each of which vanishes. A finite partition of unity built from
`HasCompactSupport.exists_subordinate_vectorField_sum` reduces a general compactly supported field
to finitely many such fields on any `C²` Hausdorff Lindelöf manifold with a `C¹` metric.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Chapter 16 (the divergence theorem, Theorem 16.32, and Green's identities).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (the divergence and the Riemannian density).
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Riemannian.Tensor Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Chart

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {α : M} {X : (x : M) → TangentSpace I x}

private abbrev finChartFlux (α : M) (X : (x : M) → TangentSpace I x)
    (k : Fin (Module.finrank ℝ E)) : E → ℝ :=
  (Module.finBasis ℝ E).chartFlux (chartVolumeDensity (I := I) α) α X k

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The divergence theorem for a compactly supported field whose support lies in one chart. -/
private theorem integral_divergence_eq_zero_of_tsupport_subset
    (hX : ContMDiff I I.tangent 1 (T% X)) (hK : IsCompact (tsupport (α := E) X))
    (hKs : tsupport (α := E) X ⊆ (chartAt H α).source) :
    ∫ x, divergence I X x ∂riemannianVolume I M = 0 := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hρ : ContMDiffOn I 𝓘(ℝ) 1 (chartVolumeDensity (I := I) α) (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartVolumeDensity (I := I) (n := 1) α
  have hflux_data := (Module.finBasis ℝ E).contDiffOn_hasCompactSupport_chartFlux
    hρ hX.contMDiffOn hK hKs
  have hflux (k : Fin (Module.finrank ℝ E)) : ContDiff ℝ 1 (finChartFlux α X k) :=
    contDiffOn_univ.1 <| I.range_eq_univ ▸ (hflux_data k).1
  have hfluxc (k : Fin (Module.finrank ℝ E)) : HasCompactSupport (finChartFlux α X k) :=
    (hflux_data k).2.1
  have hKs' : tsupport (α := E) X ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have himage := ((extChartAt I α).mapsTo.mono_left hKs').image_subset
  have hint (k : Fin (Module.finrank ℝ E)) :
      Integrable (fun z ↦ fderiv ℝ (finChartFlux α X k) z (Module.finBasis ℝ E k))
        (Module.finBasis ℝ E).addHaar :=
    ((hflux k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport ((hfluxc k).fderiv_apply ℝ _)
  -- Move the integral to the chart target, where the integrand is the coordinate divergence of
  -- the fluxes, and then to the whole model space, off whose target the fluxes vanish nearby.
  rw [integral_riemannianVolume_eq_setIntegral_of_support_subset
    (Function.support_subset_iff'.2 fun x hx ↦
      divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hKs h))]
  simp_rw [smul_eq_mul]
  rw [setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet fun z hz ↦
      (sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence α hz
        ((hX _).mdifferentiableAt one_ne_zero)).symm,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [fderiv_of_notMem_tsupport ℝ (f := finChartFlux α X k)
        (fun h ↦ hz (himage ((hflux_data k).2.2 h))), zero_apply],
    integral_finsetSum _ fun k _ ↦ hint k]
  -- Each partial derivative of a compactly supported `C¹` function integrates to zero.
  exact Finset.sum_eq_zero fun k _ ↦ integral_apply_eq_zero_of_hasFDerivAt_off_countable
    countable_empty (hflux k).continuous (hfluxc k)
    (fun z _ ↦ ((hflux k).differentiable one_ne_zero z).hasFDerivAt) _

end Chart

variable [IsManifold I 2 M] [T2Space M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {X : (x : M) → TangentSpace I x}

/-- **The divergence theorem** on a manifold without boundary: the divergence of a compactly
supported `C¹` vector field has integral zero against the Riemannian volume. -/
theorem integral_divergence_eq_zero (hX : ContMDiff I I.tangent 1 (T% X))
    (hc : HasCompactSupport (β := E) X) :
    ∫ x, divergence I X x ∂riemannianVolume I M = 0 := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  obtain ⟨ι, _, c, Y, hY, hK, hsub, hsum⟩ :=
    hc.exists_subordinate_vectorField_sum I hX fun x _ ↦ chart_source_mem_nhds H x
  have hdiv (x : M) : divergence I X x = ∑ i, divergence I (Y i) x := by
    rw [← divergence_finsetSum I Finset.univ Y x fun i _ ↦ (hY i x).mdifferentiableAt one_ne_zero]
    exact congrArg (divergence I · x) (funext hsum)
  rw [integral_congr_ae (Filter.Eventually.of_forall hdiv),
    integral_finsetSum _ fun i _ ↦ integrable_divergence (hY i) (hK i)]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_divergence_eq_zero_of_tsupport_subset (hY i) (hK i) (hsub i)

/-- **Integration by parts for the divergence**: for a compactly supported `C¹` function `f` and a
`C¹` vector field `X` on a manifold without boundary, `∫ f div X dV = -∫ df(X) dV`. -/
theorem integral_mul_divergence {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hfc : HasCompactSupport f) (hX : ContMDiff I I.tangent 1 (T% X)) :
    ∫ x, f x * divergence I X x ∂riemannianVolume I M =
      -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M := by
  rw [integral_mul_divergence_eq_integral_divergence_smul_sub_of_hasCompactSupport_left hf hfc hX,
    integral_divergence_eq_zero (X := fun x ↦ f x • X x) (hf.smul_section hX)
      (hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)),
    zero_sub]

/-- **Green's first identity** on a manifold without boundary: for a compactly supported `C¹`
function `f` and a `C²` function `g`, `∫ f Δg dV = -∫ ⟪grad f, grad g⟫ dV`. -/
theorem integral_mul_laplaceBeltrami {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hfc : HasCompactSupport f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    ∫ x, f x * laplaceBeltrami I g x ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simp only [laplaceBeltrami_def, inner_mgradient]
  exact integral_mul_divergence hf hfc (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))

end TauCeti.Manifold
