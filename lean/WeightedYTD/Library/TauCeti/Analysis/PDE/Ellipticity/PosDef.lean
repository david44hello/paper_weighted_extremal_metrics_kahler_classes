/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Ellipticity.PosDef of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.BilinearForm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Uniform ellipticity of continuous positive-definite matrix fields on compact sets

A continuous matrix field `a : X → Matrix ι ι ℝ` on a compact set `K` whose quadratic form is
pointwise strictly positive on nonzero vectors is uniformly elliptic on `K`: there is a constant
`λ > 0` with `λ ‖ξ‖² ≤ ξᵀ a(x) ξ` for all `x ∈ K`, and the operator norms of
`matrixBilinearForm (a x)` are bounded on `K`. When `K` is nonempty these come from the positive
minimum of the quadratic form on the compact product `K × Sⁿ⁻¹` and boundedness of the
continuous bilinear-form field on `K`. No symmetry of `a` is required
(`TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact`); the lower bound is the matrix case of
`IsCompact.exists_pos_forall_mul_norm_sq_le`. In particular, every continuous field of
positive-definite matrices on a compact set is uniformly elliptic
(`TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef`).

## Main results

* `TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact`: a continuous matrix field on a compact set
  whose quadratic form is strictly positive away from zero is uniformly elliptic there.
* `TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef`: the symmetric specialization to
  positive-definite matrices (`Matrix.PosDef`).

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Chapter 3.

## Attribution

Adapted from the positive-definite ellipticity lemma of
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Matrix Set

namespace TauCeti.PDE

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Uniform ellipticity on a compact set.** Let `a : X → Matrix ι ι ℝ` be continuous on a compact
set `K`, and suppose `ξᵀ a(x) ξ > 0` for every `x ∈ K` and every nonzero `ξ`. Then there exist
constants `0 < λ ≤ Λ` such that `a` is uniformly elliptic on `K`. No symmetry of `a` is assumed. -/
theorem exists_uniformlyEllipticOn_of_isCompact {K : Set X} (hK : IsCompact K)
    {a : X → Matrix ι ι ℝ} (ha : ContinuousOn a K)
    (hpos : ∀ x ∈ K, ∀ ξ : EuclideanSpace ℝ ι, ξ ≠ 0 → 0 < (a x).toQuadraticForm' ξ) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K a lam Lam := by
  obtain ⟨lam, hlam, hlow⟩ := hK.exists_pos_forall_mul_norm_sq_le
    (b := fun x ↦ matrixBilinearForm (a x)) (continuous_matrixBilinearForm.comp_continuousOn ha)
    fun x hx ξ hξ ↦ by simpa only [matrixBilinearForm_self] using hpos x hx ξ hξ
  simp only [matrixBilinearForm_self] at hlow
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (E := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) ha.matrixBilinearForm
  refine ⟨lam, max lam M, UniformlyEllipticOn.of_bounds hlam (le_max_left _ _) hlow ?_⟩
  intro x hx η ξ
  simpa only [matrixBilinearForm_apply, Real.norm_eq_abs] using
    (matrixBilinearForm (a x)).le_of_opNorm₂_le_of_le
      ((hM x hx).trans (le_max_right lam M)) (le_refl ‖η‖) (le_refl ‖ξ‖)

/-- **Continuous positive-definite matrix fields on compact sets are uniformly elliptic.** -/
theorem exists_uniformlyEllipticOn_of_isCompact_of_posDef {K : Set X} (hK : IsCompact K)
    {a : X → Matrix ι ι ℝ} (ha : ContinuousOn a K) (hpos : ∀ x ∈ K, (a x).PosDef) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K a lam Lam := by
  refine exists_uniformlyEllipticOn_of_isCompact hK ha fun x hx ξ hξ ↦ ?_
  have hξ' : ξ.ofLp ≠ 0 := fun h ↦ hξ (by simpa using congrArg (WithLp.toLp 2) h)
  simpa only [Matrix.toQuadraticForm'_apply, star_trivial] using
    (hpos x hx).dotProduct_mulVec_pos hξ'

end TauCeti.PDE
