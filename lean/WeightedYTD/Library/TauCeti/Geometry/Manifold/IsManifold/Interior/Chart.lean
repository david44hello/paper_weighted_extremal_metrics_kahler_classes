/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.IsManifold.Interior.Chart of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The model with corners over the interior of its range

A model with corners `I : H → E` need not have open range, so it is in general not an open partial
homeomorphism onto a subset of `E`. Restricting `I` to the preimage of the interior of its range
repairs this. Its inverse then converts a `C^n` map from a manifold onto an open subset of `E` lying
in the interior of the range of `I`, with `C^n` inverse, into a chart of the `C^n` maximal atlas. So
coordinates found on an open subset of `E` are charts around interior points of a manifold, even
when the model `I` itself has a boundary.

## Main definitions

* `ModelWithCorners.interiorChart`: the restriction of `I` to the preimage of the interior of its
  range, as an open partial homeomorphism.

## Main results

* `OpenPartialHomeomorph.isOpen_extend_target_of_mem_atlas`: atlas charts of a boundaryless
  C¹ manifold have open extended targets in the model vector space.

* `OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas`: an open partial homeomorphism
  from a manifold to `E` that is `C^n` with `C^n` inverse, followed by the inverse of
  `I.interiorChart`, is a chart of the `C^n` maximal atlas.
* `PartialDiffeomorph.trans_trans_interiorChart_symm_mem_maximalAtlas`: a partial diffeomorphism
  from a manifold to `E`, followed by a chart of the maximal atlas of `E` and by the inverse of
  `I.interiorChart`, is a chart of the `C^n` maximal atlas.
* `OpenPartialHomeomorph.trans_interiorChart_trans_trans_interiorChart_symm_mem_maximalAtlas`: a
  chart of the maximal atlas read in `E`, followed by a chart of the maximal atlas of `E` and by the
  inverse of `I.interiorChart`, is a chart of the `C^n` maximal atlas.
* `OpenPartialHomeomorph.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas`: for a boundaryless
  model, an open partial homeomorphism from a manifold to `E` that is `C^n` with `C^n` inverse,
  read in `H` through `I.toHomeomorph.symm`, is a chart of the `C^n` maximal atlas; extending it
  along `I` recovers the original map
  (`OpenPartialHomeomorph.extend_transHomeomorph_toHomeomorph_symm`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Chapter 1 (Smooth Manifolds), section Smooth Structures, Proposition 1.17, pp.13–14.

-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

section Boundaryless

/-! ### Vector-space-valued charts for a boundaryless model

When `I` is boundaryless, `I.toHomeomorph : H ≃ₜ E` identifies the model space with the model
vector space, so a chart with values in `E` can be read in `H` directly. -/

variable [I.Boundaryless]

namespace OpenPartialHomeomorph

omit [ChartedSpace H M] in
/-- Reading a vector-space-valued chart in the model space `H` of a boundaryless model and
extending it back along `I` recovers the chart. -/
theorem extend_transHomeomorph_toHomeomorph_symm (φ : OpenPartialHomeomorph M E) :
    (φ.transHomeomorph I.toHomeomorph.symm).extend I = φ.toPartialEquiv := by
  have hI : ∀ v, I (I.symm v) = v := fun v ↦ I.right_inv (by simp [I.range_eq_univ])
  apply PartialEquiv.ext
  · intro y
    simp [hI]
  · intro v
    simp [hI]
  · simp

/-- A vector-space-valued chart of a manifold with boundaryless model, `C^n` with `C^n` inverse,
read in the model space `H`, is a chart of the `C^n` maximal atlas. -/
theorem transHomeomorph_toHomeomorph_symm_mem_maximalAtlas {n : ℕ∞ω} [IsManifold I n M]
    (φ : OpenPartialHomeomorph M E) (hφ : ContMDiffOn I 𝓘(𝕜, E) n φ φ.source)
    (hφi : ContMDiffOn 𝓘(𝕜, E) I n φ.symm φ.target) :
    φ.transHomeomorph I.toHomeomorph.symm ∈ IsManifold.maximalAtlas I n M := by
  have hIsymm : ContMDiff 𝓘(𝕜, E) I n I.symm :=
    contMDiffOn_univ.1 (I.range_eq_univ ▸ I.contMDiffOn_symm)
  apply mem_maximalAtlas_of_contMDiffOn
  · exact hIsymm.comp_contMDiffOn hφ
  · exact hφi.comp I.contMDiff.contMDiffOn fun _ hy ↦ hy

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [J.Boundaryless] [TopologicalSpace N] {f : M → N}

end OpenPartialHomeomorph

end Boundaryless
