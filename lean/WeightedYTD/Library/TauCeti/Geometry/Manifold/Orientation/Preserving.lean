/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Orientation.Preserving of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Determinant

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Orientation behavior of manifold maps

This file records the pointwise interface for a map to preserve or reverse manifold orientations.
The differential is required to be represented by a continuous linear equivalence, and its induced
orientation must agree with the target orientation (or its opposite). These predicates are the local
input for pullback orientations and orientation-sensitive integration. A local diffeomorphism at a
point either preserves or reverses orientations there
(`IsLocalDiffeomorphAt.isOrientationPreservingAt_or_isOrientationReversingAt`), so it fails to
preserve them exactly when it reverses them
(`IsLocalDiffeomorphAt.not_isOrientationPreservingAt_iff`).
The inverse of a diffeomorphism preserves orientation wherever the diffeomorphism does
(`IsOrientationPreservingAt.diffeomorph_symm`), so a diffeomorphism of `M` preserving an
orientation everywhere has all its integer powers orientation preserving
(`isOrientationPreservingAt_zpow`). These diffeomorphisms form the subgroup
`Diffeomorph.orientationPreservingSubgroup hn o` of the group of `Cⁿ` diffeomorphisms, for any
`n ≠ 0`. Likewise,
the inverse of a partial diffeomorphism, such as a chart, preserves orientation at the points of its
target where the partial diffeomorphism does (`IsOrientationPreservingAt.partialDiffeomorph_symm`).

For orientation lifts whose model orientations correspond under a linear equivalence of the model
spaces, the chart signs of the lifts compensate the sign of the coordinate Jacobian of an
orientation-preserving map, read in the source model through that equivalence.

For one-dimensional manifolds modelled on `ℝ` whose orientations are the standard orientation of
`ℝ` at the relevant points, `isOrientationPreservingAt_of_orientationAt_eq` and
`isOrientationReversingAt_of_orientationAt_eq` reduce preservation and reversal to the sign of the
real number by which the derivative multiplies. In particular, translations of `ℝ` preserve its
standard orientation (`isOrientationPreservingAt_add_const`).

On the model space `E` itself, every orientation is constant once the tangent spaces are identified
with `E` (`orientationAt_eq_orientationAt`). So the derivatives at two points of a map into `E`
preserving orientations there identify the two tangent spaces, carrying the orientation of the
source at one point to that at the other (`exists_linearEquiv_map_orientationAt`). Likewise a
continuous linear automorphism of `E` preserves or reverses every orientation of `E` according to
the sign of its determinant
(`isOrientationPreservingAt_of_det_pos`, `isOrientationReversingAt_of_det_neg`). In particular
precomposing with an automorphism of negative determinant exchanges preservation and reversal
(`isOrientationPreservingAt_comp_of_det_neg`, `isOrientationReversingAt_comp_of_det_neg`).
More generally, a map with negative derivative determinant reverses orientations at that point
(`isOrientationReversingAt_of_det_fderiv_neg`), and such a map of `E`, read in a model `H` through
`I` near interior points of the range of `I`, reverses the constant model orientation
(`isOrientationReversingAt_modelWithCorners_symm_comp_comp_of_det_neg`).

If the derivative carries a tangent basis `b` onto a basis `b'`, then, whether `b` is positively
or negatively oriented, preservation (reversal) means that `b` and `b'` have equal (opposite)
orientation signs (`isOrientationPreservingAt_iff_of_basis`,
`isOrientationReversingAt_iff_of_basis`).
-/

public section

noncomputable section

open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [FiniteDimensional ℝ E']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M''] [ChartedSpace H'' M''] [FiniteDimensional ℝ E'']
  {ι : Type*} [Fintype ι]

/-- A map preserves orientations at `x` when its manifold derivative is an equivalence that maps
`o`'s tangent orientation at `x` to `o'`'s tangent orientation at `f x`. -/
def IsOrientationPreservingAt [IsManifold I 1 M] [IsManifold I' 1 M']
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation I' M' ι)
    (f : M → M') (x : M) : Prop :=
  ∃ e : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x),
    (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x ∧
      _root_.Orientation.map ι e.toLinearEquiv (o.orientationAt x) = o'.orientationAt (f x)

/-- Unfold `IsOrientationPreservingAt` into its derivative witness and orientation equation. -/
theorem isOrientationPreservingAt_iff [IsManifold I 1 M] [IsManifold I' 1 M']
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation I' M' ι)
    (f : M → M') (x : M) :
    IsOrientationPreservingAt o o' f x ↔
      ∃ e : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x),
        (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x ∧
          _root_.Orientation.map ι e.toLinearEquiv (o.orientationAt x) = o'.orientationAt (f x) :=
  Iff.rfl

/-- Given a continuous linear equivalence representing the derivative, preservation is exactly its
orientation equation. -/
theorem isOrientationPreservingAt_iff_of_coe_eq [IsManifold I 1 M] [IsManifold I' 1 M']
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation I' M' ι)
    (f : M → M') (x : M) (e : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x) :
    IsOrientationPreservingAt o o' f x ↔
      _root_.Orientation.map ι e.toLinearEquiv (o.orientationAt x) = o'.orientationAt (f x) := by
  constructor
  · rintro ⟨e', he', h⟩
    have heq : e' = e := ContinuousLinearEquiv.coe_injective (he'.trans he.symm)
    simpa [heq] using h
  · intro h
    exact ⟨e, he, h⟩

/-- An orientation-preserving map has an invertible manifold derivative. -/
theorem IsOrientationPreservingAt.isInvertible_mfderiv [IsManifold I 1 M]
    [IsManifold I' 1 M'] {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation I' M' ι}
    {f : M → M'} {x : M} (h : IsOrientationPreservingAt o o' f x) :
    (mfderiv I I' f x).IsInvertible := by
  obtain ⟨e, he, _⟩ := h
  exact ⟨e, he⟩

end TauCeti.Manifold.Orientation

namespace TauCeti.Manifold.OrientationLift

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {k : ℕ}

open Set

/-- If `f` preserves the orientations of two lifts whose model orientations correspond under a
continuous linear equivalence `C : E ≃ E'` of the model spaces, then the chart signs of the lifts
compensate the sign of the coordinate Jacobian of `f` between any two preferred charts, read in
`E` through `C`. -/
theorem signAt_mul_signAt_mul_det_pos
    (l : OrientationLift I M (Fin k)) (l' : OrientationLift J N (Fin k)) (C : E ≃L[ℝ] E')
    (hl : l'.modelOrientation =
      _root_.Orientation.map (Fin k) C.toLinearEquiv l.modelOrientation)
    {f : M → N} {x : M}
    (ho : Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      (Manifold.Orientation.mk l') f x)
    {β : M} {α : N} (hx : x ∈ (chartAt H β).source) (hfx : f x ∈ (chartAt H' α).source) :
    0 < (l.signAt β x : ℝ) * (l'.signAt α (f x) : ℝ) *
      ((C.symm : E' →L[ℝ] E) ∘L fderivWithin ℝ (extChartAt J α ∘ f ∘ (extChartAt I β).symm)
        (range I) (extChartAt I β x)).det := by
  obtain ⟨e, he, hp⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp ho
  rw [Manifold.Orientation.orientationAt_mk, Manifold.Orientation.orientationAt_mk] at hp
  -- The tangent spaces are the model spaces `E` and `E'`; restate `hp` there, where the tangent
  -- orientations can be rewritten to the signed model orientations they equal.
  obtain ⟨A, hA⟩ : ∃ A : E ≃ₗ[ℝ] E', A = e.toLinearEquiv := ⟨_, rfl⟩
  replace hp : _root_.Orientation.map (Fin k) A
      (l.orientationAt x : _root_.Orientation ℝ E (Fin k)) =
        (l'.orientationAt (f x) : _root_.Orientation ℝ E' (Fin k)) := by
    subst hA
    exact hp
  rw [orientationAt_eq, orientationAt_eq, chartOrientation_eq_ite, chartOrientation_eq_ite, hl,
    ← _root_.Orientation.intCast_units_smul_eq_ite,
    ← _root_.Orientation.intCast_units_smul_eq_ite] at hp
  have h₁ := (_root_.Orientation.map_units_smul_eq_units_smul_map_iff_det_mul_pos
    l.modelOrientation A C.toLinearEquiv _ _ l.card_eq).mp hp
  have h₂ := l.compatible β x x hx (mem_chart_source H x)
  have h₃ := l'.compatible (f x) α (f x) (mem_chart_source H' (f x)) hfx
  rw [← tangentCoordChange_def] at h₂ h₃
  -- The tangent spaces at `x` and `f x` are the model spaces, so the manifold derivative of `f`
  -- is a map `D : E → E'`, which composes with the tangent coordinate changes.
  obtain ⟨D, hD₀⟩ : ∃ D : E →L[ℝ] E', D = mfderiv I J f x := ⟨_, rfl⟩
  -- If `f` is not differentiable at `x`, then `D = 0` is an equivalence, so `E` is trivial and
  -- every map out of `E` is zero; otherwise `f` is continuous at `x`.
  have hD : fderivWithin ℝ (extChartAt J α ∘ f ∘ (extChartAt I β).symm) (range I)
      (extChartAt I β x) = tangentCoordChange J (f x) α (f x) ∘L D ∘L
        tangentCoordChange I β x x := by
    by_cases hd : MDifferentiableAt I J f x
    · subst hD₀
      exact hd.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm
        (by simpa only [extChartAt_source] using hx) (by simpa only [extChartAt_source] using hfx)
    · have hsub : Subsingleton E := by
        refine ⟨fun v w ↦ ?_⟩
        have h0 : (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = 0 :=
          he.trans (mfderiv_zero_of_not_mdifferentiableAt hd)
        exact sub_eq_zero.1 (e.injective
          ((DFunLike.congr_fun h0 (v - w)).trans (map_zero e).symm))
      ext v
      rw [Subsingleton.elim v 0]
      simp
  -- `e` is the derivative `D`, read as a linear equivalence of the model spaces; this is `rfl`
  -- because `TangentSpace I x` and `TangentSpace J (f x)` are by definition `E` and `E'`.
  have hDA : (D : E →ₗ[ℝ] E') = A := by
    subst hD₀ hA
    rw [← he]
    rfl
  have hdet : ((C.symm : E' →L[ℝ] E) ∘L D).det =
      LinearMap.det (A.trans C.toLinearEquiv.symm).toLinearMap := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, hDA, LinearEquiv.coe_trans,
      ← ContinuousLinearEquiv.toLinearEquiv_symm,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [hD, C.det_symm_comp_comp_comp, hdet, signAt_of_mem _ hx, signAt_of_mem _ hfx]
  simp only [Units.coe_map] at h₁
  -- Multiply the three positive quantities; the signs at `x` and at `f x` appear squared.
  have ha := Int.isUnit_mul_self (l.sign x ⟨x, mem_chart_source H x⟩).isUnit
  have hc := Int.isUnit_mul_self (l'.sign (f x) ⟨f x, mem_chart_source H' (f x)⟩).isUnit
  generalize (l.sign x ⟨x, mem_chart_source H x⟩ : ℤ) = a at h₁ h₂ ha
  generalize (l'.sign (f x) ⟨f x, mem_chart_source H' (f x)⟩ : ℤ) = c at h₁ h₃ hc
  have ha' : (a : ℝ) * a = 1 := by exact_mod_cast ha
  have hc' : (c : ℝ) * c = 1 := by exact_mod_cast hc
  have hprod := mul_pos (mul_pos h₁ h₂) h₃
  convert hprod using 1
  linear_combination
    (-((l.sign β ⟨x, hx⟩ : ℤ) : ℝ) * (l'.sign α ⟨f x, hfx⟩ : ℤ) *
      (tangentCoordChange J (f x) α (f x)).det *
      LinearMap.det (A.trans C.toLinearEquiv.symm).toLinearMap *
      (tangentCoordChange I β x x).det) * ((c : ℝ) * c * ha' + hc')

end TauCeti.Manifold.OrientationLift

