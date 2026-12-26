/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Density.Regularity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Density.Integral
public import Mathlib.Topology.PartitionOfUnity
import WeightedYTD.Library.TauCeti.Topology.Algebra.Support
import WeightedYTD.Library.TauCeti.Topology.PartitionOfUnity.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Regularity and partitions of unity for density integration

Provides bundle-continuity lemmas for `RoughDensity.inChartAt`, the change of the preferred frame
of the density line between two charts (`DensityBundle.trivializationAt_apply_eq_abs_det_mul`),
integrability under continuous scalar multiplication (`IntegrableDensity.fun_smul`) and for
continuous or `C^n` sections of `TauCeti.DensityBundle`
(`RoughDensity.integrableDensity_of_continuous_section`,
`RoughDensity.integrableDensity_of_contMDiff_section`), and partition-of-unity decompositions
(`integralDensity_eq_finsum_partitionOfUnity`).
-/

public section

noncomputable section

open Bundle _root_.MeasureTheory Set Module
open scoped Manifold ContDiff Topology

namespace TauCeti

section Regularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- A compactly supported rough density whose chart coefficient in one model basis is continuous on
every preferred chart target is integrable. -/
theorem RoughDensity.integrableDensity_of_continuousOn_inChartAt [IsManifold I 1 M]
    {μ : RoughDensity I M m} (b : Basis (Fin m) ℝ E)
    (hμ : ∀ α, ContinuousOn (μ.inChartAt b α) (extChartAt I α).target)
    (hc : IsCompact (_root_.tsupport (α := Density E m) μ)) :
    IntegrableDensity μ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨c, hc'⟩ := exists_chartCover_integrableOn (I := I) hc (ν := b.addHaar) hμ
  exact μ.integrableDensity_of_open_cover hc b c.center c.domain c.isOpen_domain
    (fun i ↦ by simpa only [extChartAt_source] using c.domain_subset i) c.covers hc'

end Regularity

end TauCeti
