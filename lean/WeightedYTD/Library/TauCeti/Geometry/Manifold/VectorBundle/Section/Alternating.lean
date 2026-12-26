/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.Section.Alternating of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Curry
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Sections of bundles of continuous alternating maps

For a vector bundle `V → M` with model fibre `F`, the continuous alternating maps
`V x [⋀^ι]→L[𝕜] 𝕜` form a vector bundle over `M` (viewing the scalar codomain as the trivial
bundle `Bundle.Trivial M 𝕜`). This file provides the algebraic and calculus operations on
`ContMDiffSection` needed to treat these sections as intrinsic cochains on `V`:

* evaluation `ContMDiffSection.evalAlternating` on tuples of `C^n` sections of `V`, bundled as a
  `C^n(M)`-multilinear alternating map (and evaluation extensionality
  `ContMDiffSection.eq_of_evalAlternating_eq`, contraction extensionality
  `ContMDiffSection.eq_of_interior_eq` and the separation of fibre vectors by `1`-forms
  `ContMDiffSection.eq_of_forall_oneForm_apply_eq` for `n ≤ ∞`);
* the degree-zero `C^n(M)`-linear equivalence `ContMDiffSection.constOfIsEmptyEquiv` between scalar
  functions `C^n⟮I, M; 𝕜⟯` and sections of `fun x ↦ V x [⋀^ι]→L[𝕜] 𝕜` for `[IsEmpty ι]`;
* the interior product `ContMDiffSection.interior` contracting the first slot of a
  bundle-valued alternating section with a section of `V`, intertwining evaluation with
  `AlternatingMap.curryLeft`, together with `ContMDiffSection.apply_eq_interior_tail` and
  `ContMDiffSection.interior_interior_anticomm`;
* the canonical `C^n` paired wedge product `ContMDiffSection.wedgeWith` for arbitrary target bundles
  and smooth fibrewise bilinear pairings (with its graded antiderivation law
  `ContMDiffSection.interior_wedgeWith_succ`), and its scalar specialization
  `ContMDiffSection.wedge` together with graded commutativity, associativity, and
  interior-product antiderivation laws on sections via `LinearEquiv.cast`;
* the tensoriality equivalence `ContMDiffSection.evalAlternatingEquiv` identifying `C^n` sections
  of `fun x ↦ V x [⋀^ι]→L[ℝ] ℝ` on a finite-rank `C^n` real vector bundle over a
  finite-dimensional Hausdorff `C^n` manifold (`n ≤ ∞`) with `C^n(M)`-multilinear alternating maps
  `Cₛ^n⟮I; F, V⟯ [⋀^ι]→ₗ[C^n⟮I, M; ℝ⟯] C^n⟮I, M; ℝ⟯`.

The coordinate-smoothness proof for `ContMDiffSection.wedgeWith` delegates directly to
`ContMDiffAt.pairedWedge_bundle` from
`TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap`, `ContMDiffSection.wedge`
specializes it via `TauCeti.contMDiff_const_bundlePairing`, and `ContMDiffSection.ofAlternating`
combines `TauCeti.Manifold.eq_of_contMDiff_tensorial` with `ContMDiffSection.liftModel` from
`TauCeti.Geometry.Manifold.VectorBundle.Section.Extension`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer (2013), Chapters 12 and 14.
* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), §3.3 and §7.1.
-/

public section

open Bundle Function
open scoped Manifold ContDiff Topology

namespace ContMDiffSection

/-! ### Interior product -/

/-! ### Fibrewise wedge product -/

noncomputable section WedgeWith

variable {E H M F₀ F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {n : ℕ∞ω} {V₀ V₁ V₂ V₃ : M → Type*}
  [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀] [VectorBundle ℝ F₀ V₀]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]

/-- The canonical `C^n` fibrewise paired wedge product of two `C^n` alternating-bundle sections
with values in `V₁` and `V₂`, paired along a `C^n` bundle bilinear map `μ` into `V₃`, bundled as
an `ℝ`-bilinear map. -/
def wedgeWith {k l : ℕ}
    (μ : (y : M) → V₁ y →L[ℝ] V₂ y →L[ℝ] V₃ y)
    (hμ : ∀ y, Continuous (Function.uncurry fun a b ↦ μ y a b))
    (hpair : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂ →L[ℝ] F₃) y (μ y))) :
    Cₛ^n⟮I; F₀ [⋀^Fin k]→L[ℝ] F₁, fun x ↦ V₀ x [⋀^Fin k]→L[ℝ] V₁ x⟯ →ₗ[ℝ]
      Cₛ^n⟮I; F₀ [⋀^Fin l]→L[ℝ] F₂, fun x ↦ V₀ x [⋀^Fin l]→L[ℝ] V₂ x⟯ →ₗ[ℝ]
        Cₛ^n⟮I; F₀ [⋀^Fin (k + l)]→L[ℝ] F₃, fun x ↦ V₀ x [⋀^Fin (k + l)]→L[ℝ] V₃ x⟯ :=
  LinearMap.mk₂ ℝ
    (fun φ ψ ↦
      { toFun x := ContinuousAlternatingMap.pairedWedge (μ x) (hμ x) (φ x) (ψ x)
        contMDiff_toFun x₀ :=
          ContMDiffAt.pairedWedge_bundle hμ (hpair x₀) (φ.contMDiff x₀) (ψ.contMDiff x₀) })
    (fun φ₁ φ₂ ψ ↦ ext fun x ↦
      ContinuousAlternatingMap.pairedWedge_add_left (μ x) (hμ x) (φ₁ x) (φ₂ x) (ψ x))
    (fun c φ ψ ↦ ext fun x ↦
      ContinuousAlternatingMap.pairedWedge_smul_left (μ x) (hμ x) c (φ x) (ψ x))
    (fun φ ψ₁ ψ₂ ↦ ext fun x ↦
      ContinuousAlternatingMap.pairedWedge_add_right (μ x) (hμ x) (φ x) (ψ₁ x) (ψ₂ x))
    (fun c φ ψ ↦ ext fun x ↦
      ContinuousAlternatingMap.pairedWedge_smul_right (μ x) (hμ x) c (φ x) (ψ x))

/-- Pointwise fibre value of `ContMDiffSection.wedgeWith`. -/
theorem wedgeWith_apply {k l : ℕ}
    (μ : (y : M) → V₁ y →L[ℝ] V₂ y →L[ℝ] V₃ y)
    (hμ : ∀ y, Continuous (Function.uncurry fun a b ↦ μ y a b))
    (hpair : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂ →L[ℝ] F₃) y (μ y)))
    (φ : Cₛ^n⟮I; F₀ [⋀^Fin k]→L[ℝ] F₁, fun x ↦ V₀ x [⋀^Fin k]→L[ℝ] V₁ x⟯)
    (ψ : Cₛ^n⟮I; F₀ [⋀^Fin l]→L[ℝ] F₂, fun x ↦ V₀ x [⋀^Fin l]→L[ℝ] V₂ x⟯) (x : M) :
    wedgeWith μ hμ hpair φ ψ x =
      ContinuousAlternatingMap.pairedWedge (μ x) (hμ x) (φ x) (ψ x) := (rfl)

end WedgeWith

/-! ### Tensoriality equivalence -/

end ContMDiffSection
