/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.BilinearForm.End of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Trace
public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Trace.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearMap.Multilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Metric index raising of bilinear forms to endomorphisms

On a finite-dimensional real inner product space `E`, `TauCeti.bilinFormToEnd` is the linear
equivalence `BilinForm ℝ E ≃ₗ[ℝ] Module.End ℝ E` identifying each bilinear form `B` with the
endomorphism `B♯` satisfying `⟪B♯ u, v⟫ = B u v`, inverse to metric lowering
`A ↦ (innerₗ E).comp A`. It carries `innerₗ E` to `LinearMap.id`, converts `B.IsSymm` to
`(B♯).IsSymmetric`, restricts to a linear equivalence `TauCeti.symmBilinEquivSelfAdjoint`
between `LinearMap.BilinForm.symmSubmodule ℝ E` and `selfAdjoint.submodule ℝ (Module.End ℝ E)`,
identifies `LinearMap.trace` with `LinearMap.BilinMap.metricTrace` and the trace of a composite
`h♯ ∘ k♯` with the full contraction of `h` and `k`, pulls back `B.compl₁₂ f g` via
`LinearMap.adjoint g`, and is equivariant under linear isometric equivalences. For a continuous
metric `g` equal to the inner product, `B♯` is `g⁻¹ ∘ B`, the composition of `B` with the inverse
of `g` regarded as a map to the dual.

## Main definitions

* `TauCeti.bilinFormToEnd`: the Riesz index-raising equivalence
  `BilinForm ℝ E ≃ₗ[ℝ] Module.End ℝ E`.
* `TauCeti.symmBilinEquivSelfAdjoint`: restriction of `bilinFormToEnd` to
  `LinearMap.BilinForm.symmSubmodule ℝ E ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Module.End ℝ E)`.

## Main results

* `LinearMap.BilinForm.inner_bilinFormToEnd_left`, `LinearMap.BilinForm.inner_bilinFormToEnd_right`,
  `LinearMap.bilinFormToEnd_symm_apply`,
  `LinearMap.BilinForm.innerₗ_comp_bilinFormToEnd`, `LinearMap.bilinFormToEnd_innerₗ_comp`, and
  `TauCeti.bilinFormToEnd_innerₗ`: pairing and inverse laws.
* `TauCeti.isSymmetric_bilinFormToEnd_iff`, `TauCeti.coe_symmBilinEquivSelfAdjoint`,
  `TauCeti.coe_symmBilinEquivSelfAdjoint_symm`, `LinearMap.BilinForm.trace_bilinFormToEnd`,
  `LinearMap.BilinForm.trace_bilinFormToEnd_comp_bilinFormToEnd`,
  `LinearMap.BilinForm.bilinFormToEnd_compl₁₂`, `LinearIsometryEquiv.comp_bilinFormToEnd_compl₁₂`,
  and `LinearIsometryEquiv.comp_bilinFormToEnd_of_eq`: symmetry, trace, pullback, and equivariance.
* `ContinuousLinearMap.toLinearMap_inverse_comp_eq_bilinFormToEnd`: raising an index with the
  inverse of a continuous bilinear form `g` equal to the inner product is `bilinFormToEnd`.
-/

public section

open LinearMap (BilinForm)
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace TauCeti

/-- Metric index raising `BilinForm ℝ E ≃ₗ[ℝ] Module.End ℝ E`, sending `B` to `B♯` with
`⟪B♯ u, v⟫ = B u v`. -/
def bilinFormToEnd : BilinForm ℝ E ≃ₗ[ℝ] Module.End ℝ E :=
  (LinearEquiv.refl ℝ E).arrowCongr
    (LinearMap.toContinuousLinearMap ≪≫ₗ
      (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv)

end TauCeti

namespace LinearMap

open TauCeti

/-- The inverse of `bilinFormToEnd` is metric lowering `A ↦ (innerₗ E).comp A`. -/
@[simp] theorem bilinFormToEnd_symm_apply (A : Module.End ℝ E) :
    bilinFormToEnd.symm A = (innerₗ E).comp A :=
  LinearMap.ext₂ fun u v ↦ by simp [bilinFormToEnd]

/-- Raising the metric-lowered form `(innerₗ E).comp A` recovers `A`. -/
@[simp] theorem bilinFormToEnd_innerₗ_comp (A : Module.End ℝ E) :
    bilinFormToEnd ((innerₗ E).comp A) = A := by
  rw [← A.bilinFormToEnd_symm_apply, LinearEquiv.apply_symm_apply]

end LinearMap

namespace LinearMap.BilinForm

open TauCeti

/-- Pairing `bilinFormToEnd B u` with `v` recovers `B u v`. -/
@[simp] theorem inner_bilinFormToEnd_left (B : BilinForm ℝ E) (u v : E) :
    ⟪bilinFormToEnd B u, v⟫ = B u v := by
  simp [bilinFormToEnd, InnerProductSpace.toDual_symm_apply]

/-- The operator trace of `bilinFormToEnd B` equals the metric trace
`LinearMap.BilinMap.metricTrace B`. -/
@[simp] theorem trace_bilinFormToEnd (B : BilinForm ℝ E) :
    LinearMap.trace ℝ E (bilinFormToEnd B) = LinearMap.BilinMap.metricTrace B := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.BilinMap.metricTrace_eq_sum B b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, B.inner_bilinFormToEnd_left]

end LinearMap.BilinForm


