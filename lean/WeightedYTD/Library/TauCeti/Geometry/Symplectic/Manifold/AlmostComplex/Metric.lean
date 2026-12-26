/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Orientation
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Flat
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.WithTopology
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Order.Star.Projection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Star.Unitary
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.BilinearForm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Almost complex structures determined by a metric and a two-form

Let `M` be a manifold with a smooth Riemannian metric `g` and let `σ` be a smooth two-form on `M`.
The metric represents `σ` by a field of skew-adjoint endomorphisms `A` of the tangent spaces,
`g(A u, w) = σ(u, w)` (`TauCeti.SmoothTwoForm.innerOperator`). At each point `A` is the
contraction by the two-vector representing `σ` (`TauCeti.twoVectorContraction`), and the field `A`
is smooth, being the sharp musical isomorphism of `g` composed with the flat map `u ↦ σ(u, ·)`.

A smooth almost complex structure `J` with `g(u, v) = σ(u, J v)` is therefore `A` itself, so it is
unique, and it is compatible with `σ`. On a four-manifold with an orientation, the pointwise
characterization `TauCeti.exists_almostComplexStructure_inner_eq_iff` assembles into the
following statement: such a `J` exists if and only if at every point `σ` is self-dual or
anti-self-dual, `⋆σ = ±σ`, and has pointwise norm `|σ| = √2`. If the orientation is the
symplectic orientation of `σ`, in the sense that `⟨⋆σ, σ⟩ > 0` at every point (equivalently,
`σ ∧ σ` is a positive volume form), the condition is `⋆σ = σ` and `|σ| = √2`. Thus, for a
symplectic form on an oriented four-manifold, these are exactly the metrics of the form
`σ(·, J ·)` for a smooth `σ`-compatible `J`.

## Main definitions

* `TauCeti.SmoothTwoForm.innerOperator`: the smooth endomorphism field `A` with
  `g(A u, w) = σ(u, w)`.

## Main results

* `TauCeti.SmoothTwoForm.inner_innerOperator_apply`: its defining property.
* `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_eq_innerOperator` and
  `TauCeti.SmoothAlmostComplexStructure.eq_of_inner_eq`: a smooth `J` with
  `g(u, v) = σ(u, J v)` is the operator of `σ`, so it is unique.
* `TauCeti.SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq` and
  `TauCeti.SmoothAlmostComplexStructure.inner_apply_left_of_inner_eq`: such a `J` is orthogonal,
  and `g(J u, w) = σ(u, w)`.
* `TauCeti.SmoothTwoForm.compatible_of_inner_eq`: such a `J` is compatible with `σ`.
* `TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq`: the Kähler two-form
  `⟪J ·, ·⟫` of such a `J` is `σ`.
* `TauCeti.SmoothAlmostComplexStructure.inner_eq_eval₂_kahlerTwoForm` and
  `TauCeti.SmoothAlmostComplexStructure.compatible_kahlerTwoForm`: conversely, an orthogonal `J`
  satisfies `g(u, v) = ω(u, J v)` for its Kähler two-form `ω`, which is therefore compatible with
  `J`.
* `TauCeti.SmoothTwoForm.exists_smoothAlmostComplexStructure_inner_eq_iff`: on an oriented
  four-manifold, such a `J` exists if and only if `⋆σ = ±σ` and `|σ|² = 2` at every point.
* `TauCeti.SmoothTwoForm.exists_smoothAlmostComplexStructure_inner_eq_iff_of_pos`: for the
  symplectic orientation, it exists if and only if `⋆σ = σ` and `|σ|² = 2` at every point.
* `TauCeti.SmoothAlmostComplexStructure.isCompatibleOrientation_of_symplectic`: when `σ` is
  nondegenerate, `g(u, v) = σ(u, J v)`, and `o` agrees fibrewise with the symplectic orientation of
  `σ`, `J` satisfies `IsCompatibleOrientation`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford (2017).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford (1990).
-/

public section

noncomputable section

open Bundle Module exteriorPower
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Almost complex structures with `g(u, v) = σ(u, J v)` -/

variable {σ : SmoothTwoForm I M} {J K : SmoothAlmostComplexStructure I M}

namespace SmoothAlmostComplexStructure

omit [FiniteDimensional ℝ E] in
/-- A smooth almost complex structure with `g(u, v) = σ(u, J v)` is orthogonal. -/
theorem inner_apply_apply_of_inner_eq
    (hJ : ∀ x u v, ⟪u, v⟫ = σ.eval₂ x u (J x v)) (x : M) (u v : TangentSpace I x) :
    ⟪J x u, J x v⟫ = ⟪u, v⟫ := by
  rw [hJ, SmoothAlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_right,
    ← SmoothBundleForm.eval₂_swap, ← hJ, real_inner_comm]

omit [FiniteDimensional ℝ E] in
/-- A smooth almost complex structure with `g(u, v) = σ(u, J v)` represents `σ` through the
metric: `g(J u, w) = σ(u, w)`. -/
theorem inner_apply_left_of_inner_eq
    (hJ : ∀ x u v, ⟪u, v⟫ = σ.eval₂ x u (J x v)) (x : M) (u w : TangentSpace I x) :
    ⟪J x u, w⟫ = σ.eval₂ x u w := by
  rw [← inner_apply_apply_of_inner_eq hJ x (J x u) w, SmoothAlmostComplexStructure.apply_apply,
    inner_neg_left, hJ x u (J x w), SmoothAlmostComplexStructure.apply_apply,
    SmoothBundleForm.eval₂_neg_right, _root_.neg_neg]

end SmoothAlmostComplexStructure

namespace SmoothTwoForm

omit [FiniteDimensional ℝ E] in
/-- **Compatibility.** A smooth almost complex structure with `g(u, v) = σ(u, J v)` is
compatible with `σ`: `σ` is `J`-invariant, and `σ(v, J v) = g(v, v) > 0` for `v ≠ 0`. -/
theorem compatible_of_inner_eq (hJ : ∀ x u v, ⟪u, v⟫ = σ.eval₂ x u (J x v)) :
    σ.Compatible J where
  invariant := invariant_iff.2 fun x u v ↦ by
    rw [← hJ]
    exact SmoothAlmostComplexStructure.inner_apply_left_of_inner_eq hJ x u v
  tames := tames_iff.2 fun x v hv ↦ by
    rw [← hJ]
    exact real_inner_self_pos.2 hv

end SmoothTwoForm

/-! ### Four-manifolds -/

end TauCeti
