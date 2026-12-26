/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Trivialization
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Module
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Coordinates
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Normed.Module.Ray
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Equiv

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Finite almost complex structures in charts and reconstruction

Let `J` be a finite-regularity almost complex structure on a smooth manifold `M` modelled on `E`.
Read in the
trivialization of the tangent bundle at `x`, along the inverse of the extended chart at `x`, the
structure becomes a map `E → (E →L[ℝ] E)`. It squares to `-1` on the chart target and equals
`J x` at the chart point. For smooth structures the coordinate field is differentiable there,
and its derivative at the chart point anticommutes with `J x`. More generally, along a chart `ψ`
of `M` with values in a normed space, `J` reads as the field `dψ ∘ J ∘ dψ⁻¹`.

The finite field is C^n on the full extended target, with ordinary pointwise C^n regularity in
boundaryless models. `ContMDiffAlmostComplexStructure.chartEquiv` reconstructs an actual structure
on the intrinsic open chart source from a C^n model-endomorphism field on the open target in H.
For models with corners that target need not be open in E. Both reconstruction round trips are
part of the equivalence; native tangent-frame transitions give coordinate conjugation.

## Main declarations

* `ContMDiffAlmostComplexStructure.inChart`, `contDiffOn_inChart`: the full finite coordinate field.
* `ContMDiffAlmostComplexStructure.chartEquiv`: chart-source reconstruction and both round trips.
* `ContMDiffAlmostComplexStructure.inChart_extChartAt_eq_conj`: derivative conjugation on overlaps,
  with the intertwining form `ContMDiffAlmostComplexStructure.tangentCoordChange_comp_inChart` and,
  on a boundaryless manifold, its ordinary-derivative form
  `ContMDiffAlmostComplexStructure.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart`.
* `ContMDiffAlmostComplexStructure.inChart_modelWithCornersSelf`: on a model space the chart
  expression is the structure's own endomorphism field.
* `ContMDiffAlmostComplexStructure.chartPushforward`: the structure read in the coordinates of a
  chart with values in a normed space; `chartPushforward_apply_chartPushforward_apply`,
  `chartPushforward_mul_self`, `chartPushforward_mul_self_of_contMDiffOn`,
  `mfderiv_comp_toEndomorphism` and
  `chartPushforward_eq_pullbackEnd_inChart`: it squares to `-1`,
  the chart derivative intertwines it with `J`, and it is a pullback of `J` read in the extended
  chart.
* `ContMDiffAlmostComplexStructure.chartPushforward_symm_trans_comp_fderiv`: the derivative of a
  transition `ψ₂ ∘ ψ₁⁻¹` between two such charts intertwines the structures read in them.
* `ContMDiffAlmostComplexStructure.fderiv_chart_comp_add_eq_zero_iff`: for a map from the plane,
  the coordinate Cauchy–Riemann equation `∂ₛ(ψ ∘ g) + ψ_* J ∂ₜ(ψ ∘ g) = 0` at a point says that
  the derivative of `g` there intertwines multiplication by `i` with `J`;
  `ContMDiffAlmostComplexStructure.fderivWithin_chart_comp_add_eq_zero_iff` is the same for
  derivatives within a set, such as the closed upper half-plane at a boundary point.
* `ContMDiffAlmostComplexStructure.contDiffOn_chartPushforward`,
  `SmoothAlmostComplexStructure.contDiffOn_chartPushforward`: on a boundaryless manifold, the
  structure pushed forward along a chart with values in a normed space, of class `C^r` with
  inverse of class `C^r` for some `r ≥ n + 1`, is `C^n` on the chart target.

* `TauCeti.SmoothAlmostComplexStructure.inChart`: the almost complex structure read in a chart.
* `TauCeti.SmoothAlmostComplexStructure.contDiffAt_inChart`: on a boundaryless model it is
  smooth at each point of the chart target.
* `SmoothAlmostComplexStructure.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart`:
  on a boundaryless model, the derivative of a chart transition intertwines it with the field in
  the other chart.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward`: the smooth structure pushed forward
  along a chart with values in a normed space.
* `TauCeti.SmoothAlmostComplexStructure.inChart_apply_eq_mfderiv`,
  `TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt_apply_eq_mfderiv`: it is `J`
  conjugated by the derivatives of the chart and of its inverse.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_extChartAt_symm_inChart_apply`: on a
  boundaryless model, the derivative of the inverse chart carries it to `J`.
* `TauCeti.SmoothAlmostComplexStructure.fderiv_extChartAt_comp_apply_eq_inChart`,
  `TauCeti.SmoothAlmostComplexStructure.fderiv_comp_extChartAt_symm_inChart_apply`: relations
  between derivatives of maps into and out of `M` involving `J` read in the chart.
* `TauCeti.SmoothAlmostComplexStructure.inChart_inChart`,
  `TauCeti.SmoothAlmostComplexStructure.inChart_comp_inChart`: it squares to `-1` on the chart
  target, pointwise and as a composite of continuous linear maps.
* `TauCeti.SmoothAlmostComplexStructure.eventually_inChart_inChart_writtenInExtChartAt`: for a
  boundaryless model, it squares to `-1` near the chart image of `u p`, for any map `u`.
* `TauCeti.SmoothAlmostComplexStructure.differentiableAt_inChart_writtenInExtChartAt`: for a
  boundaryless model, it is differentiable at the chart image of `u p`, for any map `u`.
* `TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt_self`: it is `J x` at the chart point.
* `TauCeti.SmoothAlmostComplexStructure.inChart_modelWithCornersSelf`: on a model space it is the
  structure's own endomorphism field.
* `TauCeti.SmoothAlmostComplexStructure.fderivWithin_inChart_apply_apply`: its derivative at the
  chart point anticommutes with `J x`.
-/

public section

noncomputable section

open Bundle Bundle.Trivialization
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ContMDiffAlmostComplexStructure

variable {n m : ℕ∞} (J : ContMDiffAlmostComplexStructure I n M) (x : M)

/-- Read a finite-regularity structure through the inverse extended chart and its tangent frame.
The formula is total; the square and regularity assertions concern the actual chart target. -/
def inChart (z : E) : E →L[ℝ] E :=
  almostComplexCoordinates (trivializationAt E (TangentSpace I) x) J ((extChartAt I x).symm z)

/-- The finite chart field is the native Hom-bundle coordinate expression. -/
theorem inChart_def (z : E) :
    J.inChart x z = ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
      ((extChartAt I x).symm z) x ((extChartAt I x).symm z)
        (J.toEndomorphism ((extChartAt I x).symm z)) := by
  unfold inChart
  ext v
  rw [almostComplexCoordinates_apply]
  -- `inCoordinates` is by definition the same composite `continuousLinearMapAt ∘ J ∘ symmL`.
  rfl

/-- On the actual chart target the model endomorphism squares to minus the identity. -/
theorem inChart_inChart {z : E} (hz : z ∈ (extChartAt I x).target) (v : E) :
    J.inChart x z (J.inChart x z v) = -v :=
  almostComplexCoordinates_apply_apply _ J
    (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz) v

/-- At the chart center the model field agrees with the original fibre endomorphism. -/
theorem inChart_extChartAt_self : J.inChart x (extChartAt I x x) = J.toEndomorphism x := by
  rw [inChart_def, extChartAt_to_inv]
  ext w
  simp only [ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x),
    TangentBundle.symmL_trivializationAt (mem_chart_source H x), mfderiv_extChartAt_self,
    mfderivWithin_range_extChartAt_symm]
  -- Both chart derivatives are the identities on the native model tangent spaces.
  rfl

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) (x : M)

/-- The almost complex structure read in the trivialization of the tangent bundle at `x`, along
the inverse of the extended chart at `x`. -/
def inChart (z : E) : E →L[ℝ] E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
    ((extChartAt I x).symm z) x ((extChartAt I x).symm z)
      (J.toEndomorphism ((extChartAt I x).symm z))

/-- The defining formula of `inChart`: `J` at `(extChartAt I x).symm z`, written in the
coordinates of the trivialization of the tangent bundle at `x`. -/
theorem inChart_def (z : E) :
    J.inChart x z = ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
      ((extChartAt I x).symm z) x ((extChartAt I x).symm z)
        (J.toEndomorphism ((extChartAt I x).symm z)) :=
  (rfl)

/-- Reading a smooth structure in a chart agrees with every finite-regularity specialization. -/
@[simp]
theorem toContMDiff_inChart (n : ℕ∞) : (J.toContMDiff n).inChart x = J.inChart x := by
  funext z
  rw [ContMDiffAlmostComplexStructure.inChart_def, toContMDiff_toEndomorphism_apply, inChart_def]

/-- In the chart, the almost complex structure still squares to `-1`. -/
theorem inChart_inChart {z : E} (hz : z ∈ (extChartAt I x).target) (w : E) :
    J.inChart x z (J.inChart x z w) = -w := by
  simpa only [toContMDiff_inChart] using (J.toContMDiff ⊤).inChart_inChart x hz w

/-- At the chart point, the almost complex structure read in the chart is `J x`. -/
theorem inChart_extChartAt_self : J.inChart x (extChartAt I x x) = J.toEndomorphism x := by
  simpa only [toContMDiff_inChart, toContMDiff_toEndomorphism_apply] using
    (J.toContMDiff ⊤).inChart_extChartAt_self x

/-- The almost complex structure read in the chart at `x` is differentiable at the chart point. -/
theorem differentiableWithinAt_inChart :
    DifferentiableWithinAt ℝ (J.inChart x) (Set.range I) (extChartAt I x x) := by
  have h := ((contMDiffAt_hom_bundle _).1 (J.toEndomorphism.contMDiff x)).2
  have h' := h.comp_contMDiffWithinAt_of_eq (contMDiffWithinAt_extChartAt_symm_range_self x)
    (extChartAt_to_inv x)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h').differentiableWithinAt (by simp)

/-- Differentiating `J² = -1` in the chart at `x`: the derivative of the almost complex structure
read in the chart anticommutes with its value at the chart point. -/
theorem fderivWithin_inChart_apply_apply (v w : E) :
    fderivWithin ℝ (J.inChart x) (Set.range I) (extChartAt I x x) v
        (J.inChart x (extChartAt I x x) w) =
      -J.inChart x (extChartAt I x x)
        (fderivWithin ℝ (J.inChart x) (Set.range I) (extChartAt I x x) v w) := by
  have hd := (J.differentiableWithinAt_inChart x).hasFDerivWithinAt
  have heq : (fun z ↦ J.inChart x z ∘L J.inChart x z) =ᶠ[𝓝[Set.range I] extChartAt I x x]
      fun _ ↦ -ContinuousLinearMap.id ℝ E := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    ext w
    simp [J.inChart_inChart x hz]
  have h := (I.uniqueDiffOn.uniqueDiffWithinAt (Set.mem_range_self _)).eq
    ((hd.clm_comp hd).congr_of_eventuallyEq heq.symm
      (heq.symm.eq_of_nhdsWithin (Set.mem_range_self _))) (hasFDerivWithinAt_const _ _ _)
  have hvw := congrArg (fun L ↦ L v w) h
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    zero_apply] at hvw
  exact eq_neg_of_add_eq_zero_right hvw

end SmoothAlmostComplexStructure

/-! ### Regularity of pushforwards along charts -/

/-! ### Pushforward along the identity chart of a normed space -/

end TauCeti

end
