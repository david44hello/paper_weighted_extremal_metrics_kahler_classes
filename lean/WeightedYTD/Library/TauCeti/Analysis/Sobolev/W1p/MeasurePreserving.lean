/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.W1p.MeasurePreserving of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Restriction
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Zero
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.CompactSupport
import WeightedYTD.Library.TauCeti.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Transvection.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Measure-preserving Lipschitz changes of variables in `W^{1,p}`

Let `Φ : E → E'` be a measure-preserving map between finite-dimensional real inner product spaces
carrying additive Haar measures, and let `U = Φ⁻¹(V)` for open sets `U ⊆ E`, `V ⊆ E'`. If `Φ` is
locally Lipschitz on `U` with `‖fderiv ℝ Φ x‖ ≤ M` there, precomposition with `Φ` is a bounded
linear operator

`TauCeti.W1p.compMeasurePreservingL : W^{1,p}(V) →L[ℝ] W^{1,p}(U)`,

of norm at most `max 1 M`. The value of `u ∘ Φ` is `u ∘ Φ` and its weak gradient is
`x ↦ (fderiv ℝ Φ x)† (∇u (Φ x))`, the weak chain rule
`TauCeti.HasWeakFDerivOn.comp_measurePreserving` read through the Riesz representation. For
`p < ∞` and `Φ` proper (for instance a homeomorphism) the operator maps `W^{1,p}_0(V)` into
`W^{1,p}_0(U)`: a test function on `V` composed with `Φ` is supported in the compact set
`Φ⁻¹(tsupport φ) ⊆ U`.

Such changes of variables are the local charts of the boundary theory: a shear of a product
flattens the region above the graph of a Lipschitz function onto a half-space, and transports the
half-space trace to that region. Since `fderiv ℝ Φ` vanishes where `Φ` is not differentiable, a
`K`-Lipschitz `Φ` satisfies the derivative bound with `M = K` (`norm_fderiv_le_of_lipschitz`).

## Main declarations

* `TauCeti.W1p.compMeasurePreservingL`: the composition operator.
* `TauCeti.W1p.value_compMeasurePreservingL_ae`, `TauCeti.W1p.gradient_compMeasurePreservingL_ae`:
  its value and weak gradient.
* `TauCeti.W1p.norm_compMeasurePreservingL_le`: the bound `‖u ∘ Φ‖ ≤ max 1 M ‖u‖`.
* `TauCeti.W1p.value_compMeasurePreservingL_ae_nonneg`: almost-everywhere nonnegativity of the
  value is preserved.
* `TauCeti.W1p.restrictL_compMeasurePreservingL`: the operator commutes with restriction to
  smaller open sets.
* `TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule`: zero boundary values are preserved.
* `TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff`: the same for smooth proper
  `Φ` and every exponent, without mollification.
* `TauCeti.W1p.compAffineIsometryEquivL`: precomposition with an affine isometry `g`, the rigid
  change of coordinates of a boundary chart. Its weak gradient at `x` is the inverse of the linear
  part of `g` applied to `∇u (g x)`, so the `Lᵖ` norm of the gradient is unchanged
  (`TauCeti.W1p.norm_gradient_compAffineIsometryEquivL`), and it does not increase the norm. It
  preserves and reflects zero boundary values
  (`TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff`), and it commutes with restriction
  to smaller open sets (`TauCeti.W1p.restrictL_compAffineIsometryEquivL`).
* `TauCeti.W1p.eLpNorm_value_compAffineIsometryEquivL_sub` and
  `TauCeti.W1p.setAverage_value_compAffineIsometryEquivL`: precomposition with an affine isometry
  preserves the `Lᵖ` distance of the value from a constant, and the mean over a subset of the
  domain.
* `TauCeti.W1p.isCompactOperator_value_of_affineIsometryEquiv`: compactness of the value map
  `W^{1,p} → Lᵖ` transfers along an affine isometry.
* `TauCeti.W1p.eLpNorm_value_le_of_affineIsometryEquiv`: a bound `‖u‖_{Lˢ} ≤ C ‖u‖_{W^{1,p}}`
  transfers along an affine isometry, with the same constant.
* `TauCeti.W1p.setIntegral_inner_gradient_compAffineIsometryEquivL`: the Dirichlet pairing
  `∫ ⟪∇u, ∇φ⟫` of `u` against a test function `φ` is invariant under a linear isometric change of
  coordinates.
* `TauCeti.W1p.setIntegral_inner_gradient_compAffineIsometryEquivL_eq_setIntegral_mul`: a weak
  solution of `-Δu = f` stays a weak solution, of `-Δ(u ∘ e) = f ∘ e`, after a linear isometric
  change of coordinates `e`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {V : Opens E'} {Φ : E → E'} {M : ℝ}

omit [μ.IsAddHaarMeasure] in
/-- The transported gradient `x ↦ (fderiv ℝ Φ x)† (∇u (Φ x))` lies in `Lᵖ(U)`. -/
private theorem memLp_adjoint_gradient (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    MemLp (fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x))) p
      (μ.restrict U) := by
  have hg := (Lp.memLp (W1p.gradient u)).comp_measurePreserving
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)
  refine hg.of_le_mul (c := M) ?_ ((ae_restrict_iff' U.isOpen.measurableSet).2 <|
    Filter.Eventually.of_forall fun x hx => ?_)
  · exact (ContinuousLinearMap.apply ℝ E).aestronglyMeasurable_comp₂ hg.aestronglyMeasurable
      (ContinuousLinearMap.adjoint.continuous.measurable.comp
        (measurable_fderiv ℝ Φ)).aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun x => rfl)
  · exact ((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)).le_opNorm _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

/-- The element `u ∘ Φ` of `W^{1,p}(U)`, before linearity and boundedness are proved. -/
private def compAux (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p μ U p :=
  W1p.mk (Lp.compMeasurePreserving Φ (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)
      (W1p.value u))
    ((memLp_adjoint_gradient hΦ hUV hM u).toLp _) <| by
      have hmaps : MapsTo Φ U V := fun x hx => by rwa [hUV] at hx
      refine (((W1p.hasWeakFDerivOn u).comp_measurePreserving hΦ hΦl
        hmaps).congr_ae (Lp.coeFn_compMeasurePreserving _ _).symm).congr_ae_deriv ?_
      filter_upwards [(memLp_adjoint_gradient hΦ hUV hM u).coeFn_toLp] with x hx
      ext v
      simp [hx, ContinuousLinearMap.adjoint_inner_left]

private theorem value_compAux_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.value (compAux hΦ hUV hΦl hM u) =ᵐ[μ.restrict U] fun x => W1p.value u (Φ x) := by
  rw [compAux, W1p.value_mk]
  exact Lp.coeFn_compMeasurePreserving _ _

private theorem gradient_compAux_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.gradient (compAux hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x)) := by
  rw [compAux, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- The pointwise bound behind `TauCeti.W1p.norm_compMeasurePreservingL_le`. -/
private theorem norm_compAux_le (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    ‖compAux hΦ hUV hΦl hM u‖ ≤ max 1 M * ‖u‖ := by
  have hres := hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  rw [← Submodule.norm_coe, ← Submodule.norm_coe u,
    ← Lp.norm_compMeasurePreserving (u : Sobolev1JetLp ν V p) hres]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (compAux hΦ hUV hΦl hM u),
    value_compAux_ae hΦ hUV hΦl hM u, gradient_compAux_ae hΦ hUV hΦl hM u,
    hres.quasiMeasurePreserving.ae (W1p.coe_ae_eq_toLp_value_gradient u),
    Lp.coeFn_compMeasurePreserving (u : Sobolev1JetLp ν V p) hres,
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 h3 h4 h5 hx
  rw [h1, h5, Function.comp_apply, h4, h2, h3]
  exact Sobolev1Jet.norm_toLp_le_max_one_mul _
    (((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)).le_opNorm _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))

/-- **Precomposition with a measure-preserving Lipschitz map on `W^{1,p}`.** If
`U = Φ⁻¹(V)` and `Φ` is locally Lipschitz on `U` with `‖fderiv ℝ Φ‖ ≤ M` there, then
`u ↦ u ∘ Φ` maps `W^{1,p}(V)` to `W^{1,p}(U)`, with weak gradient `x ↦ (fderiv ℝ Φ x)† (∇u (Φ x))`
(`TauCeti.W1p.value_compMeasurePreservingL_ae`, `TauCeti.W1p.gradient_compMeasurePreservingL_ae`).
-/
def W1p.compMeasurePreservingL (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) :
    W1p ν V p →L[ℝ] W1p μ U p :=
  LinearMap.mkContinuous
    { toFun := compAux hΦ hUV hΦl hM
      map_add' u v := W1p.ext_value <| by
        have h := map_add (W1p.value : W1p μ U p →L[ℝ] _) (compAux hΦ hUV hΦl hM u)
          (compAux hΦ hUV hΦl hM v)
        rw [h]
        simp only [compAux, W1p.value_mk]
        simp only [map_add]
      map_smul' c u := W1p.ext_value <| by
        have h := map_smul (W1p.value : W1p μ U p →L[ℝ] _) c (compAux hΦ hUV hΦl hM u)
        rw [RingHom.id_apply, h]
        simp only [compAux, W1p.value_mk]
        rw [map_smul]
        -- `Lp.compMeasurePreservingₗ` bundles `Lp.compMeasurePreserving` as a linear map.
        exact (Lp.compMeasurePreservingₗ (E := ℝ) (p := p) ℝ Φ
          (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)).map_smul c _ }
    (max 1 M) (norm_compAux_le hΦ hUV hΦl hM)

/-- The value of `u ∘ Φ` is the composition of the value of `u` with `Φ`. -/
theorem W1p.value_compMeasurePreservingL_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.value (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => W1p.value u (Φ x) :=
  value_compAux_ae hΦ hUV hΦl hM u

open scoped ContDiff Distributions in
/-- **Zero boundary values are preserved by smooth proper changes of variables.** If `Φ` is smooth
and proper, precomposition with `Φ` maps `W^{1,p}_0(V)` into `W^{1,p}_0(U)`, for every exponent:
the composite `φ ∘ Φ` of a test function is again a test function, so no mollification is needed
(compare `TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule`, which needs `p < ∞`). -/
theorem W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff (hΦc : ContDiff ℝ ∞ Φ)
    (hΦp : IsProperMap Φ) (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : u ∈ w1p0Submodule ν V p) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1p0Submodule μ U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule μ U p).isClosed.preimage
      (W1p.compMeasurePreservingL hΦ hUV hΦl hM).continuous)
    (fun φ => ?_) hu
  let ψ : 𝓓(U, ℝ) := φ.compOfIsProperMap hΦc.contDiffOn hΦp hUV.ge
  have heq : W1p.compMeasurePreservingL hΦ hUV hΦl hM (W1p.ofTestFunctionₗ ν V p φ) =
      W1p.ofTestFunctionₗ μ U p ψ := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
      (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
        (testFunctionLp_apply_ae (mu := ν) p φ),
      testFunctionLp_apply_ae (mu := μ) p ψ] with x h1 h2 h3
    rw [h1, W1p.value_ofTestFunctionₗ, h2, W1p.value_ofTestFunctionₗ, h3,
      TestFunction.compOfIsProperMap_apply, Function.comp_apply]
  rw [Set.mem_preimage, heq]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

/-! ### Affine isometries -/

end TauCeti
