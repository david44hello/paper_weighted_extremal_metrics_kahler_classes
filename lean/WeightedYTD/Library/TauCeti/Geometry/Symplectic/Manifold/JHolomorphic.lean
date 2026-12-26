/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.JHolomorphic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Complex.Module.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Pseudoholomorphic maps between almost complex manifolds

A map `u : M → M'` between manifolds carrying smooth almost complex structures `j` and `J` is
*pseudoholomorphic* (a `J`-holomorphic curve, when `M` is a Riemann surface) at `x` when it has a
manifold Fréchet derivative there which intertwines the two structures:
`du_x ∘ j(x) = J(u x) ∘ du_x`. This is the nonlinear Cauchy--Riemann equation, here with a target
structure that genuinely varies over a manifold rather than over a normed space.

## Why the name is not `IsJHolomorphic`

`TauCeti.IsJHolomorphic` is already the varying-structure predicate for maps between *normed
spaces* (`TauCeti/Geometry/Symplectic/JHolomorphic/Varying.lean`), which is the local coordinate
model of this one, and `TauCeti.IsConstStructureJHolomorphic` is the flat, single-structure model
below that. The manifold-level predicate therefore takes the equally standard name
*pseudoholomorphic* (Gromov's term, used interchangeably with `J`-holomorphic in
McDuff--Salamon). `isPseudoholomorphicAt_iff_isJHolomorphicAt` below identifies the two on a
model vector space, so the naming records a difference of setting, not of mathematics.

## Main declarations

* `TauCeti.IsPseudoholomorphicWithinAt`, `TauCeti.IsPseudoholomorphicAt`: the Cauchy--Riemann
  equation for the derivative within a set, respectively at a point.
* `TauCeti.IsPseudoholomorphicOn`, `TauCeti.IsPseudoholomorphic`: the setwise and global
  predicates.
* `TauCeti.IsPseudoholomorphicAt.mfderiv_apply_commute` and
  `TauCeti.IsPseudoholomorphicAt.mfderiv_isComplexLinear`: the manifold derivative of a
  pseudoholomorphic map intertwines the two structures, and their within-set analogues.
* `TauCeti.IsPseudoholomorphicAt.comp`: pseudoholomorphic maps compose.
* `TauCeti.IsPseudoholomorphicAt.of_comp`: a map whose composite with a pseudoholomorphic
  immersion is pseudoholomorphic is pseudoholomorphic.
* `OpenPartialHomeomorph.MDifferentiable.isPseudoholomorphicAt_symm`: the inverse of a
  differentiable open partial homeomorphism that is pseudoholomorphic is pseudoholomorphic.
* `TauCeti.isPseudoholomorphicAt_neg_neg_iff` and its within-set, setwise, and global analogues:
  reversing both structures changes nothing.
* `TauCeti.isPseudoholomorphicAt_stdComplexLine_iff`: for a curve out of the standard complex
  line the equation reduces to the single coordinate identity `∂_t w = J(w) ∂_s w`.
* `TauCeti.isComplexLinearMap_mfderiv_of_stdComplexLineImag_eq`: a curve satisfying the
  Cauchy--Riemann equation `∂ₜu = J(u) ∂ₛu` for `mfderiv` at a point has complex-linear `mfderiv`
  there.
* `TauCeti.isPseudoholomorphicAt_iff_isJHolomorphicAt` and its within-set, setwise, and global
  analogues: on model vector spaces the predicate is the normed-space one.
* `TauCeti.isPseudoholomorphicAt_constSmooth_iff` and its within-set, setwise, and global
  analogues: for constant structures on model vector spaces it is the flat, constant-structure
  predicate.

No regularity beyond the existence of a derivative is imposed: as with the normed-space predicates,
smoothness of `u` is a separate hypothesis for the results that need it, and taming or compatibility
with a symplectic form is not part of the definition. This keeps the analytic hypotheses unbundled.

The convention follows McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.1: the Cauchy--Riemann equation is `du ∘ j = J ∘ du`.
-/

public section

open scoped Manifold ContDiff

noncomputable section

namespace TauCeti

variable {E H M E' H' M' E'' H'' M'' : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
variable [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M'']

/-- A map between almost complex manifolds is pseudoholomorphic within a set at a point when it
has a manifold derivative within that set intertwining the source structure at the point with the
target structure at the image point. -/
def IsPseudoholomorphicWithinAt (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (s : Set M) (x : M) : Prop :=
  ∃ u' : TangentSpace I x →L[ℝ] TangentSpace I' (u x),
    HasMFDerivWithinAt I I' u s x u' ∧ ∀ w, u' (j x w) = J (u x) (u' w)

/-- A map between almost complex manifolds is pseudoholomorphic at a point when it has a manifold
derivative there intertwining the source structure at the point with the target structure at the
image point. -/
def IsPseudoholomorphicAt (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') (x : M) : Prop :=
  ∃ u' : TangentSpace I x →L[ℝ] TangentSpace I' (u x),
    HasMFDerivAt I I' u x u' ∧ ∀ w, u' (j x w) = J (u x) (u' w)

/-- A map is pseudoholomorphic when it is pseudoholomorphic at every point. -/
def IsPseudoholomorphic (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' M') (u : M → M') : Prop :=
  ∀ x, IsPseudoholomorphicAt j J u x

variable {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' M'}
  {K : SmoothAlmostComplexStructure I'' M''} {u : M → M'} {v : M' → M''} {s t : Set M}
  {x : M}

/-! ### Building and unfolding the predicates -/

/-- The within-set Cauchy--Riemann equation of the definition says exactly that the derivative
within the set is complex-linear. -/
theorem isPseudoholomorphicWithinAt_iff_isComplexLinearMap :
    IsPseudoholomorphicWithinAt j J u s x ↔
      ∃ u' : TangentSpace I x →L[ℝ] TangentSpace I' (u x),
        HasMFDerivWithinAt I I' u s x u' ∧
          IsComplexLinearMap (j.almostComplexStructureAt x)
            (J.almostComplexStructureAt (u x)) u'.toLinearMap := by
  refine exists_congr fun u' ↦ and_congr_right fun _ ↦ ?_
  rw [isComplexLinearMap_iff_apply]
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContinuousLinearMap.coe_coe]

/-- Restate global pseudoholomorphicity as pointwise pseudoholomorphicity everywhere. -/
theorem isPseudoholomorphic_iff :
    IsPseudoholomorphic j J u ↔ ∀ x, IsPseudoholomorphicAt j J u x :=
  Iff.rfl

/-! ### Differentiability and continuity -/

/-! ### The Cauchy--Riemann equation for the canonical derivative -/

/-- The manifold derivative of a map pseudoholomorphic at a point intertwines the two almost
complex structures: this is the nonlinear Cauchy--Riemann equation. -/
theorem IsPseudoholomorphicAt.mfderiv_apply_commute (hu : IsPseudoholomorphicAt j J u x)
    (w : TangentSpace I x) :
    mfderiv I I' u x (j x w) = J (u x) (mfderiv I I' u x w) := by
  obtain ⟨u', hu', hlin⟩ := hu
  rw [hu'.mfderiv]
  exact hlin w

/-! ### Relations between the four predicates -/

/-- A map pseudoholomorphic at a point is pseudoholomorphic within every set there. -/
theorem IsPseudoholomorphicAt.isPseudoholomorphicWithinAt
    (hu : IsPseudoholomorphicAt j J u x) : IsPseudoholomorphicWithinAt j J u s x := by
  obtain ⟨u', hu', hlin⟩ := hu
  exact ⟨u', hu'.hasMFDerivWithinAt, hlin⟩

/-- Pseudoholomorphicity within a set that is a neighbourhood of the point upgrades to
pseudoholomorphicity at the point. -/
theorem IsPseudoholomorphicWithinAt.isPseudoholomorphicAt_of_mem_nhds
    (hu : IsPseudoholomorphicWithinAt j J u s x) (hs : s ∈ nhds x) :
    IsPseudoholomorphicAt j J u x := by
  obtain ⟨u', hu', hlin⟩ := hu
  exact ⟨u', hu'.hasMFDerivAt hs, hlin⟩

/-- A pseudoholomorphic map is pseudoholomorphic at every point. -/
theorem IsPseudoholomorphic.isPseudoholomorphicAt (hu : IsPseudoholomorphic j J u) (x : M) :
    IsPseudoholomorphicAt j J u x :=
  hu x

/-- Pseudoholomorphicity within the whole space is pseudoholomorphicity at the point. -/
@[simp]
theorem isPseudoholomorphicWithinAt_univ :
    IsPseudoholomorphicWithinAt j J u Set.univ x ↔ IsPseudoholomorphicAt j J u x :=
  ⟨fun hu ↦ hu.isPseudoholomorphicAt_of_mem_nhds Filter.univ_mem,
    fun hu ↦ hu.isPseudoholomorphicWithinAt⟩

/-! ### The identity, constants, and composition -/

/-! ### Reversing the structures -/

/-! ### Curves from the standard complex line -/

/-! ### Comparison with the normed-space predicates -/

end TauCeti

end
