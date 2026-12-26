/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Continuity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Trivialization

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Coordinate continuity of regular differential forms

The coordinate expression of a differential form is the fiber coordinate of its section in the
existing alternating tangent-bundle trivialization. Consequently even `C⁰` section regularity
implies coordinate continuity on the extended chart target, including boundary and corner points,
and hence boundedness of the coordinate expression on a ball around the chart centre
(`TauCeti.IsSmoothForm.exists_ball_norm_inChartAt_le`).
The zero set of a regular form is closed, as can be checked in local bundle trivializations. A
`C⁰` form evaluated on tangent vectors that converge in the tangent bundle converges to the value
on the limit vectors (`TauCeti.IsSmoothForm.tendsto_apply`), as can likewise be read off in the
trivialization at the limit point.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- On an extended chart target, the form's coordinate expression is exactly its section's
fiber coordinate in the preferred alternating-bundle trivialization. -/
theorem RoughForm.inChartAt_eq_trivializationAt (φ : RoughForm I M F k) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    φ.inChartAt α z =
      (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
          ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2 := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp only [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization]
  have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, (extChartAt I α).right_inv hz]
  ext v
  rw [RoughForm.inChartAt_apply]
  rfl

/-- Within the model range near the image of the chart centre, the section's fiber coordinate in
the preferred alternating-bundle trivialization is the form's coordinate expression. -/
theorem RoughForm.trivializationAt_snd_eventuallyEq_inChartAt (φ : RoughForm I M F k) (α : M) :
    (fun z ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
        ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2) =ᶠ[
          𝓝[range I] (extChartAt I α α)] φ.inChartAt α := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) α] with z hz
  exact (φ.inChartAt_eq_trivializationAt α hz).symm

/-- Every regular fixed-coefficient form, including a `C⁰` form, has continuous coordinate
coefficients on each preferred extended chart target. -/
theorem IsSmoothForm.continuousOn_inChartAt {n : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I n φ) (α : M) :
    ContinuousOn (φ.inChartAt α) (extChartAt I α).target := by
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
  have hmap : MapsTo (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x))
      (extChartAt I α).source e.source := by
    intro x hx
    rw [e.mem_source]
    -- The section projects to x; reduce that projection before using the base-set formula.
    change x ∈ e.baseSet
    dsimp only [e]
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
      TangentBundle.trivializationAt_baseSet]
    refine ⟨?_, by simp⟩
    simpa only [extChartAt_source] using hx
  have hc : ContinuousOn (fun x ↦ (e ⟨x, φ x⟩).2) (extChartAt I α).source :=
    (e.continuousOn.comp hφ.contMDiff.continuous.continuousOn hmap).snd
  apply (hc.comp (continuousOn_extChartAt_symm α) (extChartAt I α).mapsTo_symm).congr
  intro z hz
  exact φ.inChartAt_eq_trivializationAt α hz

end TauCeti
