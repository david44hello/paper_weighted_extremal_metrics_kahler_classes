/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Trivialization of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.VectorBundle.FiniteDimensional
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Coordinates
import WeightedYTD.Library.TauCeti.Topology.VectorBundle.Trivialization

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Finite almost complex structures in a tangent trivialization

Reading a native finite-regularity almost complex structure in an atlas trivialization gives a
field of model endomorphisms of the same order. When the trivialization covers the base, the
construction is reversible. Both directions use the existing Hom-bundle trivialization and
its native section-regularity equivalence.

The ambient manifold is smooth, as required by the canonical carrier; the field order includes
zero and infinity. No finite-dimensionality or completeness assumption is required.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle.Trivialization

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n m : ℕ∞}
  (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
  [MemTrivializationAtlas e]

/-- Read an almost complex structure in a specified tangent-bundle trivialization. -/
def almostComplexCoordinates (J : ContMDiffAlmostComplexStructure I n M) (x : M) : E →L[ℝ] E :=
  (e.continuousLinearMapAt ℝ x).comp ((J.toEndomorphism x).comp (e.symmL ℝ x))

/-- The coordinate field evaluates by conjugating through the chosen tangent frame. -/
theorem almostComplexCoordinates_apply (J : ContMDiffAlmostComplexStructure I n M) (x : M) (v : E) :
    almostComplexCoordinates e J x v =
      e.continuousLinearMapAt ℝ x (J x (e.symmL ℝ x v)) := by
  simp [almostComplexCoordinates]

/-- Coordinates preserve the square identity at every point of the trivialization domain. -/
theorem almostComplexCoordinates_apply_apply (J : ContMDiffAlmostComplexStructure I n M)
    {x : M} (hx : x ∈ e.baseSet) (v : E) :
    almostComplexCoordinates e J x (almostComplexCoordinates e J x v) = -v := by
  rw [almostComplexCoordinates_apply, almostComplexCoordinates_apply,
    e.symmL_continuousLinearMapAt hx, J.apply_apply, map_neg,
    e.continuousLinearMapAt_symmL hx]

end Bundle.Trivialization
