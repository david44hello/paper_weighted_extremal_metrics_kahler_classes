/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Prod
import WeightedYTD.Library.TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The homotopy operator on forms on a cylinder `M × [0, 1]`

Let `M` be a manifold over a model with corners `I`, possibly with boundary or corners, and let
`φ` be a differential `(k + 1)`-form on the cylinder `M × [0, 1]`, whose model is
`I.prod (𝓡∂ 1)`. The *homotopy operator* (`TauCeti.homotopyOperator`) contracts `φ` with the unit
time vector `∂ₜ = (0, 1)` and integrates over the time interval:

`(h φ)(x)(v₁, …, vₖ) = ∫₀¹ φ(x, t)(∂ₜ, (v₁, 0), …, (vₖ, 0)) dt`.

Here `1 : TangentSpace (𝓡∂ 1) t` is Mathlib's unit tangent vector of the interval, the image of
`1` under the projection `ℝ → [0, 1]`; its coordinate in the preferred chart at the endpoint `1`,
which reverses orientation, is `-1`. Thus `h φ = ∫₀¹ ιₜ^*(∂ₜ ⌟ φ) dt`, where `ιₜ x = (x, t)`.

On a `C^(r + 1)` manifold, `h` sends `C^r` forms to `C^r` forms
(`TauCeti.IsSmoothForm.homotopyOperator`), and on a `C¹` manifold it is additive on continuous
forms (`TauCeti.homotopyOperator_add`). For a `C¹` form with values in a Banach space on a `C²`
manifold, it satisfies the cochain-homotopy identity
(`TauCeti.mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv`)

`d (h φ) + h (d φ) = ι₁^* φ - ι₀^* φ`.

In particular, for a closed form `ι₁^* φ - ι₀^* φ = d (h φ)` is exact
(`TauCeti.mextDeriv_homotopyOperator`); this is the analytic input for homotopy invariance of de
Rham cohomology. In degree zero the identity is the fundamental theorem of calculus
`h (d φ) = ι₁^* φ - ι₀^* φ` for a `C¹` function `φ` (`TauCeti.homotopyOperator_mextDeriv_eq_sub`).
On smooth forms, `h` is a linear map `TauCeti.homotopyOperatorₗ`.

The identity is proved in the preferred chart at each point `x₀`, directly and without Stokes'
theorem on the manifold with corners `M × [0, 1]`, so `M` may have boundary. On the intersection
`s` of a small ball with `range I`, which is convex with unique derivatives but need not be open,
the form `φ` is pulled back along `(y, t) ↦ ((extChartAt I x₀).symm y, projIcc 0 1 t)` to a flat
form on the cylinder `s ×ˢ Icc 0 1`. The chart expression of `h φ` is the flat cylinder homotopy
operator `TauCeti.cylinderHomotopy` of this pullback, the pullback commutes with exterior
differentiation (`TauCeti.extDerivWithin_mpullbackWithin`), and the flat identity
`Convex.extDerivWithin_cylinderHomotopy_add_cylinderHomotopy_extDerivWithin` concludes. The
projection `projIcc` hides the two charts of `[0, 1]`: its derivative within `[0, 1]` sends `1` to
the unit tangent vector at every time.

## Main declarations

* `TauCeti.homotopyOperator`: the homotopy operator `h`.
* `TauCeti.homotopyOperator_apply_apply`: for a continuous form with values in a Banach space,
  `h φ` evaluated on tangent vectors is the displayed integral.
* `TauCeti.inChartAt_homotopyOperator`: in the chart at `x₀`, `h φ` is the flat cylinder homotopy
  operator of the pullback of `φ` along `TauCeti.cylinderChart`.
* `TauCeti.IsSmoothForm.homotopyOperator`: `h` preserves `C^r` regularity.
* `TauCeti.homotopyOperator_add`, `TauCeti.homotopyOperator_sub`: `h` is additive on continuous
  forms.
* `TauCeti.homotopyOperator_mpullback_apply_eq_zero`: `h (f^* σ)` vanishes over every point at
  which `f` is stationary in time.
* `TauCeti.homotopyOperator_mpullback_fst`: `h` kills forms pulled back from `M`.
* `TauCeti.homotopyOperator_mpullback_prodMap_id`: `h` commutes with pullback along `g × id` for
  a map `g` with invertible derivatives.
* `TauCeti.homotopyOperator_mpullback_prodMap_id_of_isSmoothForm`: the same for a continuous form
  and an arbitrary differentiable map `g`.
* `TauCeti.mpullback_homotopyOperator_mpullback_of_comp_eq`: if `Φ : M × [0, 1] → N` intertwines
  maps `g` of `M` and `ψ` of `N`, and `ψ` preserves `θ`, then `g` preserves `h (Φ^* θ)`.
* `TauCeti.mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv`: the cochain-homotopy
  identity `d (h φ) + h (d φ) = ι₁^* φ - ι₀^* φ`.
* `TauCeti.mextDeriv_homotopyOperator`: for a closed form, `d (h φ) = ι₁^* φ - ι₀^* φ`.
* `TauCeti.homotopyOperator_mextDeriv_eq_sub`: in degree zero, `h (d φ) = ι₁^* φ - ι₀^* φ`.
* `TauCeti.mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv`: the
  homotopy formula `d (h (Φ^* θ)) + h (Φ^* (d θ)) = Φ (·, 1)^* θ - Φ (·, 0)^* θ` for a `C²` map
  `Φ : M × [0, 1] → N`.
* `TauCeti.mextDeriv_homotopyOperator_mpullback`: for a closed form `θ`,
  `d (h (Φ^* θ)) = Φ (·, 1)^* θ - Φ (·, 0)^* θ`.
* `TauCeti.homotopyOperator_mpullback_mextDeriv_eq_sub`: in degree zero,
  `h (Φ^* (d θ)) = Φ (·, 1)^* θ - Φ (·, 0)^* θ`.
* `TauCeti.homotopyOperator_mextDeriv_of_mpullback_eq_zero`: for a form whose end slices vanish,
  `h (d φ) = -d (h φ)`.
* `TauCeti.mextDeriv_homotopyOperator_homotopyOperator`: for a closed form `φ` on the double
  cylinder `(M × [0, 1]) × [0, 1]`, with `h_s` and `h_t` the homotopy operators in the outer and
  inner time coordinates, `d (h_t (h_s φ)) = (ι₁^* (h_s φ) - ι₀^* (h_s φ)) - (h_t (j₁^* φ) -
  h_t (j₀^* φ))`, where `ι_c x = (x, c)` and `j_c p = (p, c)`. No condition on `φ` at the ends of
  the inner cylinder is needed; when `h_s φ` vanishes over both of them, this is the
  homotopy-rel-ends invariance of the homotopy operator.
* `TauCeti.homotopyOperatorₗ`: `h` as a linear map on smooth forms.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, section Homotopy
  Invariance, whose homotopy operator on `M × I` this is.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4.
-/

public section

noncomputable section

open Set Filter Bundle _root_.MeasureTheory Metric
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The integrand of the homotopy operator at `x` and time `t`: the contraction of `φ(x, t)` with
the unit time vector `∂ₜ = (0, 1)`, evaluated on tangent vectors of `M` included by
`ContinuousLinearMap.inl`. -/
private def homotopyIntegrand (φ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1))
    (x : M) (t : ℝ) : E [⋀^Fin k]→L[ℝ] F :=
  (ContinuousAlternatingMap.curryLeft (E := E × EuclideanSpace ℝ (Fin 1))
    (φ (x, projIcc 0 1 zero_le_one t))
    ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t)))).compContinuousLinearMap
      (.inl ℝ E (EuclideanSpace ℝ (Fin 1)))

/-- The **homotopy operator** on forms on the cylinder `M × [0, 1]`: the `k`-form
`x ↦ ∫₀¹ φ(x, t)(∂ₜ, (·, 0)) dt` on `M` built from a `(k + 1)`-form `φ` on `M × [0, 1]`, where
`∂ₜ = (0, 1)` is the unit time vector and tangent vectors of `M` enter through
`ContinuousLinearMap.inl`. Equivalently `h φ = ∫₀¹ ιₜ^*(∂ₜ ⌟ φ) dt` for the slices
`ιₜ x = (x, t)`. For a `C¹` form with values in a Banach space on a `C²` manifold,
`d (h φ) + h (d φ) = ι₁^* φ - ι₀^* φ`
(`TauCeti.mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv`). -/
def homotopyOperator
    (φ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1)) : RoughForm I M F k :=
  fun x ↦ intervalIntegral (E := E [⋀^Fin k]→L[ℝ] F) (homotopyIntegrand φ x) 0 1 volume

/-- The homotopy operator of the zero form is zero. -/
@[simp]
theorem homotopyOperator_zero :
    homotopyOperator (0 : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1)) = 0 := by
  funext _
  -- The integrand of the zero form is the zero function.
  exact intervalIntegral.integral_zero (E := E [⋀^Fin k]→L[ℝ] F) (a := 0) (b := 1)

/-! ### The chart expression of the homotopy operator -/

/-- The map `(y, t) ↦ ((extChartAt I x₀).symm y, projIcc 0 1 t)` from a flat cylinder into
`M × [0, 1]`, along which forms on `M × [0, 1]` are read in the chart at `x₀`. -/
def cylinderChart (I : ModelWithCorners ℝ E H) (x₀ : M) : E × ℝ → M × Icc (0 : ℝ) 1 :=
  Prod.map (extChartAt I x₀).symm (projIcc 0 1 zero_le_one)

/-- The cylinder chart sends `(y, t)` to `((extChartAt I x₀).symm y, projIcc 0 1 t)`. -/
@[simp]
theorem cylinderChart_apply (x₀ : M) (p : E × ℝ) :
    cylinderChart I x₀ p = ((extChartAt I x₀).symm p.1, projIcc 0 1 zero_le_one p.2) :=
  (rfl)

/-- The derivative of the cylinder chart `(y, t) ↦ ((extChartAt I x₀).symm y, projIcc 0 1 t)`. -/
private theorem mfderivWithin_cylinderChart_apply [IsManifold I 1 M] (x₀ : M) {s : Set E}
    (hs : s ⊆ (extChartAt I x₀).target)
    (hsu : UniqueDiffOn ℝ s) {p : E × ℝ} (hp : p ∈ s ×ˢ Icc (0 : ℝ) 1) (w : E) (c : ℝ) :
    mfderivWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (s ×ˢ Icc 0 1) p (w, c) =
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm s p.1 w,
        c • (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one p.2))) := by
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x₀).symm s p.1 :=
    ((contMDiffOn_extChartAt_symm (n := 1) x₀).mono hs p.1 hp.1).mdifferentiableWithinAt one_ne_zero
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) p.2 :=
    (contMDiffOn_projIcc (n := 1) p.2 hp.2).mdifferentiableWithinAt one_ne_zero
  rw [cylinderChart, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    mfderivWithin_prodMap h1 h2 (hsu _ hp.1).uniqueMDiffWithinAt
      (uniqueDiffOn_Icc_zero_one _ hp.2).uniqueMDiffWithinAt]
  rw [← mfderivWithin_projIcc_one hp.2, ← map_smul]
  -- `ContinuousLinearMap.prodMap` acts componentwise, and `c • 1` in `TangentSpace 𝓘(ℝ, ℝ) _`
  -- is the product `c * 1` in `ℝ`, both by definition.
  exact Prod.ext_iff.2 ⟨rfl, congrArg
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) p.2) (mul_one c).symm⟩

/-- Contracting the flat pullback of a form on the cylinder with the time vector `(0, 1)` gives
the integrand of the homotopy operator, read in the chart. -/
private theorem curryLeft_mpullbackWithin_cylinder [IsManifold I 1 M] (x₀ : M) {s : Set E}
    (hs : s ⊆ (extChartAt I x₀).target) (hsu : UniqueDiffOn ℝ s)
    (ψ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1)) {y : E} {t : ℝ} (hy : y ∈ s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (ContinuousAlternatingMap.curryLeft (E := E × ℝ) (mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1))
      (cylinderChart I x₀) (s ×ˢ Icc 0 1) ψ (y, t)) (0, 1)).compContinuousLinearMap
        (.inl ℝ E ℝ) =
      (homotopyIntegrand ψ ((extChartAt I x₀).symm y) t).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm s y) := by
  ext v
  -- Both sides evaluate the forms on explicit tuples; only Mathlib's currying and
  -- `homotopyIntegrand` are unfolded.
  calc _ = mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (s ×ˢ Icc 0 1) ψ
          (y, t) (Matrix.vecCons ((0 : E), (1 : ℝ)) fun i ↦ ((v i : E), (0 : ℝ))) :=
        rfl
    _ = ψ ((extChartAt I x₀).symm y, projIcc 0 1 zero_le_one t)
          (Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t)))
            fun i ↦ ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm s y (v i) : E),
              (0 : EuclideanSpace ℝ (Fin 1)))) := by
        refine (mpullbackWithin_apply _ _ ψ (y, t) _).trans (congrArg _ (funext fun i ↦ ?_))
        cases i using Fin.cases with
        | zero =>
          refine (mfderivWithin_cylinderChart_apply x₀ hs hsu ⟨hy, ht⟩ 0 1).trans ?_
          exact Prod.ext_iff.2 ⟨(mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm s y).map_zero,
            one_smul ℝ _⟩
        | succ j =>
          refine (mfderivWithin_cylinderChart_apply x₀ hs hsu ⟨hy, ht⟩ (v j) 0).trans ?_
          exact Prod.ext_iff.2 ⟨rfl, zero_smul ℝ _⟩
    _ = _ := rfl

/-- Read in the chart at `x₀`, through the chart derivative `D`, the integrand of the homotopy
operator is the integrand of the flat cylinder homotopy operator of the pullback of the form to the
flat cylinder over `s`. -/
private theorem continuousAlternatingMapCongrLeft_homotopyIntegrand [IsManifold I 1 M] (x₀ : M)
    {s : Set E} (hs : s ⊆ (extChartAt I x₀).target) (hsu : UniqueDiffOn ℝ s)
    (ψ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1)) {y : E} (hy : y ∈ s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {D : E ≃L[ℝ] E}
    (hD : (D : E →L[ℝ] E) = mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) y) :
    D.symm.continuousAlternatingMapCongrLeft (homotopyIntegrand ψ ((extChartAt I x₀).symm y) t) =
      (ContinuousAlternatingMap.curryLeft (E := E × ℝ) (mpullbackWithin 𝓘(ℝ, E × ℝ)
        (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (s ×ˢ Icc 0 1) ψ (y, t))
          (0, 1)).compContinuousLinearMap (.inl ℝ E ℝ) := by
  rw [ContinuousLinearEquiv.continuousAlternatingMapCongrLeft_apply,
    ContinuousLinearEquiv.symm_symm, hD, curryLeft_mpullbackWithin_cylinder x₀ hs hsu ψ hy ht]
  exact congrArg _ (mfderivWithin_extChartAt_symm_of_subset x₀ hs hy (hsu _ hy)).symm

/-- In the chart at `x₀`, the homotopy operator is the flat cylinder homotopy operator of the
pullback of the form to the flat cylinder over `s`. -/
theorem inChartAt_homotopyOperator [IsManifold I 1 M] (x₀ : M) {s : Set E}
    (hs : s ⊆ (extChartAt I x₀).target) (hsu : UniqueDiffOn ℝ s)
    (ψ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1)) {y : E} (hy : y ∈ s) :
    (homotopyOperator ψ).inChartAt x₀ y =
      cylinderHomotopy (mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀)
        (s ×ˢ Icc 0 1) ψ) y := by
  obtain ⟨D, hD⟩ := isInvertible_mfderivWithin_extChartAt_symm (hs hy)
  -- The chart derivative, with the model-space tangent identifications made explicit.
  let Dm : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) y
  let D' : E ≃L[ℝ] E := D
  have hD' : (D' : E →L[ℝ] E) = Dm := hD
  have hL (g : E [⋀^Fin k]→L[ℝ] F) :
      D'.symm.continuousAlternatingMapCongrLeft g = g.compContinuousLinearMap Dm := by
    rw [ContinuousLinearEquiv.continuousAlternatingMapCongrLeft_apply,
      ContinuousLinearEquiv.symm_symm, hD']
  calc (homotopyOperator ψ).inChartAt x₀ y
      = D'.symm.continuousAlternatingMapCongrLeft
          (∫ t in (0 : ℝ)..1, homotopyIntegrand ψ ((extChartAt I x₀).symm y) t) := by
        rw [hL]
        ext v
        exact RoughForm.inChartAt_apply _ x₀ y v
    _ = ∫ t in (0 : ℝ)..1, D'.symm.continuousAlternatingMapCongrLeft
          (homotopyIntegrand ψ ((extChartAt I x₀).symm y) t) :=
        (ContinuousLinearEquiv.intervalIntegral_comp_comm _ _).symm
    _ = _ := by
        refine Eq.trans ?_ (cylinderHomotopy_apply _ y).symm
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact continuousAlternatingMapCongrLeft_homotopyIntegrand x₀ hs hsu ψ hy ht hD'

/-- The cylinder chart over a subset of the chart target is as smooth as the manifold. -/
theorem contMDiffOn_cylinderChart {n : WithTop ℕ∞} [IsManifold I n M] (x₀ : M) {s : Set E}
    (hs : s ⊆ (extChartAt I x₀).target) :
    ContMDiffOn 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) n (cylinderChart I x₀) (s ×ˢ Icc 0 1) := by
  rw [cylinderChart, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact ((contMDiffOn_extChartAt_symm x₀).mono hs).prodMap contMDiffOn_projIcc

/-- The pullback of a `C^r` form on `M × [0, 1]` to the flat cylinder over a subset of a chart
target is `C^r`. -/
private theorem contDiffOn_mpullbackWithin_cylinder {r : ℕ∞} [IsManifold I 1 M]
    [IsManifold I (r + 1) M] (x₀ : M) {s : Set E} (hs : s ⊆ (extChartAt I x₀).target)
    (hsu : UniqueDiffOn ℝ s) {m : ℕ}
    {φ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F m}
    (hφ : IsSmoothForm (I.prod (𝓡∂ 1)) r φ) :
    ContDiffOn (F := (E × ℝ) [⋀^Fin m]→L[ℝ] F) ℝ r
      (mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (s ×ˢ Icc 0 1) φ)
      (s ×ˢ Icc 0 1) := by
  have h := ContMDiffOn.mpullbackWithin_form (hφ.contMDiff.contMDiffOn (s := univ))
    (contMDiffOn_cylinderChart (n := r + 1) x₀ hs) le_rfl
    (mapsTo_univ _ _) (hsu.prod uniqueDiffOn_Icc_zero_one).uniqueMDiffOn
  intro p hp
  exact RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (h p hp)

/-- At the chart point, the slice at time `t` of the flat pullback of `φ` is the pullback of `φ`
along the slice inclusion `x ↦ (x, t)`. -/
private theorem compContinuousLinearMap_inl_mpullbackWithin_cylinder [IsManifold I 1 M]
    (x₀ : M) {s : Set E} (hs : s ⊆ (extChartAt I x₀).target) (hsu : UniqueDiffOn ℝ s)
    (hx : extChartAt I x₀ x₀ ∈ s) {m : ℕ}
    (φ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F m) (t : Icc (0 : ℝ) 1) :
    (mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (s ×ˢ Icc 0 1) φ
      (extChartAt I x₀ x₀, t)).compContinuousLinearMap (.inl ℝ E ℝ) =
      mpullback I (I.prod (𝓡∂ 1)) (fun x ↦ (x, t)) φ x₀ := by
  have hD : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm s (extChartAt I x₀ x₀) =
      ContinuousLinearMap.id ℝ E :=
    (mfderivWithin_extChartAt_symm_of_subset x₀ hs hx (hsu _ hx)).trans
      (mfderivWithin_range_extChartAt_symm (I := I) (x := x₀))
  have hpt : cylinderChart I x₀ (extChartAt I x₀ x₀, (t : ℝ)) = (x₀, t) := by
    rw [cylinderChart_apply, extChartAt_to_inv, projIcc_val]
  have hl (w : E) : mfderivWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀)
      (s ×ˢ Icc 0 1) (extChartAt I x₀ x₀, (t : ℝ)) (ContinuousLinearMap.inl ℝ E ℝ w) =
        (w, (0 : EuclideanSpace ℝ (Fin 1))) := by
    rw [ContinuousLinearMap.inl_apply, mfderivWithin_cylinderChart_apply x₀ hs hsu ⟨hx, t.property⟩,
      hD, zero_smul]
    -- `ContinuousLinearMap.id ℝ E w` is `w`, and `0 : TangentSpace (𝓡∂ 1) t` is
    -- `0 : EuclideanSpace ℝ (Fin 1)`, both by definition.
    rfl
  have hr (w : E) : mfderiv I (I.prod (𝓡∂ 1)) (fun x ↦ (x, t)) x₀ w =
      (w, (0 : EuclideanSpace ℝ (Fin 1))) := by
    rw [mfderiv_prod_left]
    -- `ContinuousLinearMap.inl` sends `w` to `(w, 0)`, and `0 : TangentSpace (𝓡∂ 1) t` is
    -- `0 : EuclideanSpace ℝ (Fin 1)`, both by definition.
    rfl
  ext v
  refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans
    ((mpullbackWithin_apply _ _ φ _ _).trans (Eq.trans ?_ (mpullback_apply _ φ x₀ v).symm))
  simp only [Function.comp_apply, hr]
  rw [hpt]
  exact congrArg _ (funext fun i ↦ hl (v i))

/-! ### Regularity and the cochain-homotopy identity -/

/-- The homotopy operator preserves `C^r` regularity of forms, for every `r`, on a `C^(r + 1)`
manifold, possibly with boundary or corners. -/
theorem IsSmoothForm.homotopyOperator {r : ℕ∞} [IsManifold I 1 M] [IsManifold I (r + 1) M]
    {φ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1)}
    (hφ : IsSmoothForm (I.prod (𝓡∂ 1)) r φ) : IsSmoothForm I r (homotopyOperator φ) := by
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x₀ ↦ ?_
  obtain ⟨s, hsub, hsu, hconv, hsn, hxs, -⟩ :=
    exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt (I := I) x₀
  have heq : (TauCeti.homotopyOperator φ).inChartAt x₀ =ᶠ[𝓝[range I] extChartAt I x₀ x₀]
      cylinderHomotopy (mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀)
        (s ×ˢ Icc 0 1) φ) := by
    filter_upwards [hsn] with y hy
    exact inChartAt_homotopyOperator x₀ hsub hsu φ hy
  exact ((hconv.contDiffOn_cylinderHomotopy hsu (contDiffOn_mpullbackWithin_cylinder x₀ hsub hsu
    hφ) _ hxs).mono_of_mem_nhdsWithin hsn).congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)))

/-- In a chart at `x₀`, over a set `s` as in `exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt`,
`h (d φ)` at `x₀` is the flat cylinder homotopy operator of the flat exterior derivative of the
pullback of `φ` to the cylinder `s ×ˢ [0, 1]`. -/
private theorem homotopyOperator_mextDeriv_apply_eq_cylinderHomotopy [IsManifold I 2 M] {m : ℕ}
    {φ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F m}
    (hφ : IsSmoothForm (I.prod (𝓡∂ 1)) 1 φ) {x₀ : M} {s : Set E}
    (hsub : s ⊆ (extChartAt I x₀).target) (hsu : UniqueDiffOn ℝ s) (hxs : extChartAt I x₀ x₀ ∈ s)
    (hxc : extChartAt I x₀ x₀ ∈ closure (interior s)) :
    homotopyOperator (mextDeriv φ) x₀ = cylinderHomotopy
      (extDerivWithin (mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀)
        (s ×ˢ Icc 0 1) φ) (s ×ˢ Icc 0 1)) (extChartAt I x₀ x₀) := by
  refine (RoughForm.inChartAt_extChartAt_self _ x₀).symm.trans ?_
  refine (inChartAt_homotopyOperator x₀ hsub hsu (mextDeriv φ) hxs).trans ?_
  refine cylinderHomotopy_congr fun t ht ↦ ?_
  have hcl : (extChartAt I x₀ x₀, t) ∈ closure (interior (s ×ˢ Icc (0 : ℝ) 1)) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo zero_ne_one]
    exact ⟨hxc, ht⟩
  exact (extDerivWithin_mpullbackWithin (contMDiffOn_cylinderChart (n := 2) x₀ hsub _ ⟨hxs, ht⟩)
    (hsu.prod uniqueDiffOn_Icc_zero_one) hcl ⟨hxs, ht⟩
    ((hφ.contMDiff _).mdifferentiableAt one_ne_zero)).symm

/-- **The cochain-homotopy identity** for the homotopy operator on the cylinder `M × [0, 1]`:
for a `C¹` form `φ` with values in a Banach space on a `C²` manifold, possibly with boundary or
corners, `d (h φ) + h (d φ) = ι₁^* φ - ι₀^* φ`, where `ιₜ x = (x, t)`. -/
theorem mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv [IsManifold I 2 M]
    [CompleteSpace F] {φ : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F (k + 1)}
    (hφ : IsSmoothForm (I.prod (𝓡∂ 1)) 1 φ) (x₀ : M) :
    mextDeriv (homotopyOperator φ) x₀ + homotopyOperator (mextDeriv φ) x₀ =
      mpullback I (I.prod (𝓡∂ 1)) (fun x ↦ (x, 1)) φ x₀ -
        mpullback I (I.prod (𝓡∂ 1)) (fun x ↦ (x, 0)) φ x₀ := by
  have : IsManifold I ((1 : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)
  obtain ⟨s, hsub, hsu, hconv, hsn, hxs, hxc⟩ :=
    exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt (I := I) x₀
  -- The flat pullback of `φ` to the cylinder over `s`, and its cylinder homotopy identity.
  set η := mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (s ×ˢ Icc 0 1) φ
  have key := hconv.extDerivWithin_cylinderHomotopy_add_cylinderHomotopy_extDerivWithin
    («ω» := η) hsu (contDiffOn_mpullbackWithin_cylinder (r := 1) x₀ hsub hsu hφ) hxs
  -- `d (h φ)` at `x₀` is the flat exterior derivative of the chart expression of `h φ`.
  have h₁ : mextDeriv (homotopyOperator φ) x₀ =
      extDerivWithin (cylinderHomotopy η) s (extChartAt I x₀ x₀) := by
    have heq : (homotopyOperator φ).inChartAt x₀ =ᶠ[𝓝[s] extChartAt I x₀ x₀]
        cylinderHomotopy η :=
      eventually_of_mem self_mem_nhdsWithin fun y hy ↦ inChartAt_homotopyOperator x₀ hsub hsu φ hy
    have hset : s =ᶠ[𝓝 (extChartAt I x₀ x₀)] range I := by
      filter_upwards [mem_nhdsWithin_iff_eventually.1 hsn] with y hy
      exact ⟨fun h ↦ extChartAt_target_subset_range x₀ (hsub h), hy⟩
    rw [mextDeriv_def, ← extDerivWithin_congr_set hset]
    exact heq.extDerivWithin_eq (heq.self_of_nhdsWithin hxs)
  rw [h₁, homotopyOperator_mextDeriv_apply_eq_cylinderHomotopy hφ hsub hsu hxs hxc]
  refine key.trans ?_
  congr 1
  · exact compContinuousLinearMap_inl_mpullbackWithin_cylinder x₀ hsub hsu hxs φ 1
  · exact compContinuousLinearMap_inl_mpullbackWithin_cylinder x₀ hsub hsu hxs φ 0

/-- **The homotopy formula.** Let `Φ : M × [0, 1] → N` be a `C²` map, a homotopy from
`Φ (·, 0)` to `Φ (·, 1)`, between `C²` manifolds possibly with boundary or corners. For a `C¹`
form `θ` on `N` with values in a Banach space, the operator `θ ↦ h (Φ^* θ)` is a cochain homotopy
between the pullbacks along the ends of `Φ`:
`d (h (Φ^* θ)) + h (Φ^* (d θ)) = Φ (·, 1)^* θ - Φ (·, 0)^* θ`. -/
theorem mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I 2 M] [IsManifold I' 2 N] [CompleteSpace F] {Φ : M × Icc (0 : ℝ) 1 → N}
    (hΦ : ContMDiff (I.prod (𝓡∂ 1)) I' 2 Φ) {θ : RoughForm I' N F (k + 1)}
    (hθ : IsSmoothForm I' 1 θ) :
    mextDeriv (homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' Φ θ)) +
        homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' Φ (mextDeriv θ)) =
      mpullback I I' (fun x ↦ Φ (x, 1)) θ - mpullback I I' (fun x ↦ Φ (x, 0)) θ := by
  -- Pullback along `Φ` commutes with `d`, and the slices of `Φ^* θ` are the pullbacks along the
  -- ends of `Φ`; the cochain-homotopy identity for `Φ^* θ` concludes.
  rw [mpullback_mextDeriv hΦ ((isSmoothBundleForm_def 1 θ).mpr hθ.contMDiff)]
  funext x
  rw [Pi.add_apply, mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv
    (hθ.mpullback (hΦ.of_le (by norm_num))) x, Pi.sub_apply,
    mpullback_slice_mpullback (hΦ.mdifferentiable two_ne_zero),
    mpullback_slice_mpullback (hΦ.mdifferentiable two_ne_zero)]

/-- **The homotopy formula for closed forms.** Let `Φ : M × [0, 1] → N` be a `C²` map between
`C²` manifolds possibly with boundary or corners. For a closed `C¹` form `θ` on `N` with values in a
Banach space, the difference of the pullbacks along the ends of `Φ` is exact:
`d (h (Φ^* θ)) = Φ (·, 1)^* θ - Φ (·, 0)^* θ`. -/
theorem mextDeriv_homotopyOperator_mpullback {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I 2 M] [IsManifold I' 2 N] [CompleteSpace F]
    {Φ : M × Icc (0 : ℝ) 1 → N} (hΦ : ContMDiff (I.prod (𝓡∂ 1)) I' 2 Φ)
    {θ : RoughForm I' N F (k + 1)} (hθ : IsSmoothForm I' 1 θ) (hclosed : mextDeriv θ = 0) :
    mextDeriv (homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' Φ θ)) =
      mpullback I I' (fun x ↦ Φ (x, 1)) θ - mpullback I I' (fun x ↦ Φ (x, 0)) θ := by
  rw [← mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv hΦ hθ,
    hclosed, map_zero, homotopyOperator_zero, add_zero]

/-! ### Forms vanishing at the ends of the cylinder, and the double cylinder -/

/-! ### The homotopy operator on smooth forms -/

end TauCeti
