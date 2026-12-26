/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.Surface of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Rescale
import WeightedYTD.Library.TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.LocalAtTarget
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Volume
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.ComplexSmulI
public import WeightedYTD.Library.TauCeti.Topology.FiberBundle.Trivialization
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.Algebra.Lie.SkewAdjoint

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Symplectic and almost complex geometry on surfaces

On a two-dimensional manifold, both the symplectic condition on a two-form and the formal
integrability condition on an almost complex structure simplify:

* a smooth two-form is closed automatically, because a three-form on a two-dimensional space
  vanishes (`TauCeti.SmoothForm.isClosed_of_finrank_le`), and an alternating form on a
  two-dimensional space is nondegenerate exactly when it is nonzero
  (`LinearMap.BilinForm.IsAlt.nondegenerate_iff_ne_zero_of_finrank_eq_two`);
* the Nijenhuis tensor of every smooth almost complex structure `J` vanishes identically: it
  vanishes on `(v, v)` by skew-symmetry and on `(v, J v)` by anticommutation with `J`, and every
  nonzero vector `v` together with `J v` spans a two-dimensional tangent space.

So every surface carrying a nowhere-vanishing two-form is a symplectic manifold, and every smooth
almost complex structure on a manifold of dimension at most two has vanishing Nijenhuis tensor.

The symplectic orientation of such an area form is its orientation as a top form
(`TauCeti.Manifold.Orientation.ofTopForm`), in which a tangent basis `(e₀, e₁)` is positive
exactly when `σ(e₀, e₁) > 0`. Conversely, every orientation of a Hausdorff σ-compact surface is
the orientation of a nowhere-vanishing smooth top form
(`TauCeti.Manifold.Orientation.exists_ofTopForm_eq`), hence the symplectic orientation of an area
form. So such a surface is orientable exactly when it carries a symplectic form. Rescaling an area
form by a constant `c ≠ 0` keeps or reverses its symplectic orientation according to the sign of
`c`.

## Main results

* `TauCeti.SmoothTwoForm.isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two`: on a surface, a
  smooth two-form is fiberwise nondegenerate exactly when it vanishes nowhere.
* `TauCeti.SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two`: on a surface, a
  smooth two-form is symplectic exactly when it vanishes nowhere.
* `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_eq_ofTopForm`: on a surface, the symplectic
  orientation of an area form is its orientation as a top form.
* `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg`: on a surface, rescaling an area
  form by `c < 0` reverses its symplectic orientation (rescaling by `c > 0` keeps it, by the
  general `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_pos`).
* `TauCeti.SmoothTwoForm.Tames.exists_nonneg_eval₂_map_eq_mul`: on a surface, a linear map between
  tangent spaces intertwining a tamed structure pulls the taming form back to a nonnegative
  multiple of itself.
* `TauCeti.SmoothTwoForm.Tames.eval₂_map_nonneg_of_det_nonneg`: on a Riemann surface, a real-linear
  map of nonnegative determinant between tangent planes keeps a two-form taming the complex
  structure nonnegative on the images of positively oriented pairs.
* `TauCeti.exists_isSymplectic_orientation_eq_of_finrank_eq_two`: every orientation of a
  Hausdorff σ-compact surface is the symplectic orientation of an area form.
* `TauCeti.orientable_iff_exists_isSymplectic_of_finrank_eq_two`: a Hausdorff σ-compact surface
  is orientable exactly when it carries a symplectic form.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_zero_of_finrank_le_two` and
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_zero_of_finrank_eq_two`: on a manifold of
  real dimension at most two (in particular on any surface), the Nijenhuis tensor vanishes.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.3 (area forms on oriented surfaces).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Appendix C.6 (integrability in real dimension two).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M}

/-- On a two-dimensional manifold, a smooth two-form is fiberwise nondegenerate exactly when it
vanishes nowhere. -/
theorem isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) :
    σ.IsNondegenerate ↔ ∀ x, σ.val x ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  refine ⟨fun h ↦ h.apply_ne_zero, fun h ↦ isNondegenerate_iff_separatingLeft.2 fun x v hv ↦ ?_⟩
  -- `TangentSpace I x` is the model space `E` by definition
  have hx : Module.finrank ℝ (TangentSpace I x) = 2 := hE
  have hnd : (σ.bilinFormAt x).Nondegenerate := by
    rw [(SmoothForm.isAlt_bilinFormAt σ x).nondegenerate_iff_ne_zero_of_finrank_eq_two hx, ne_eq,
      SmoothForm.bilinFormAt_eq_zero_iff]
    exact h x
  exact hnd.1 v fun w ↦ by rw [SmoothForm.bilinFormAt_apply, hv w]

/-- **Area forms on surfaces are symplectic.** On a two-dimensional manifold, a smooth two-form is
symplectic exactly when it vanishes nowhere: closedness is automatic in dimension two. -/
theorem isSymplectic_iff_forall_ne_zero_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) :
    σ.IsSymplectic ↔ ∀ x, σ.val x ≠ 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  rw [← isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two hE]
  exact ⟨IsSymplectic.isNondegenerate, fun h ↦ ⟨SmoothForm.isClosed_of_finrank_le hE.le σ, h⟩⟩

end SmoothTwoForm

end TauCeti
