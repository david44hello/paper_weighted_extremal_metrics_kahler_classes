/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Riemannian.VolumeForm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Orientation
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Orientation.Preserving
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Riemannian volume forms

An orientation and a Riemannian metric determine a top-degree alternating form on every tangent
space.  This file packages Mathlib's oriented inner-product-space volume form fibrewise, giving the
pointwise object for the manifold divergence and Stokes identities.

The construction is total, as are the rough forms in the differential-form API.  Its defining
characterization is that it evaluates to `1` on every positively oriented orthonormal basis, so any
alternating top form bounded by `1` in absolute value on orthonormal frames is dominated pointwise
by the Riemannian volume form (`TauCeti.abs_apply_le_abs_riemannianVolumeForm`,
`TauCeti.abs_apply_le_riemannianVolumeForm`, `TauCeti.apply_le_riemannianVolumeForm`), the
coefficient `c` of a top form `c vol` is bounded by its comass
(`TauCeti.abs_le_norm_smul_riemannianVolumeForm`), and pulling back along a map whose
differential preserves orientations and inner products recovers the source volume form
(`TauCeti.mpullback_riemannianVolumeForm_apply_of_isOrientationPreservingAt`,
`TauCeti.mpullback_riemannianVolumeForm_of_isOrientationPreservingAt`).

For a `C^n` metric on a `C^(n+1)` manifold the volume form is a `C^n` form
(`TauCeti.isSmoothForm_riemannianVolumeForm`): in the frame of a tangent trivialization its value
is `±√(det g)`, the chart volume density `TauCeti.chartVolumeDensity`, with a sign that is
locally constant because the orientation is. On the coordinate frame of a chart this is
`TauCeti.exists_eventually_riemannianVolumeForm_chartLocalFrame_eq`; at every point of the chart
source the sign is the chart sign of an orientation lift
(`TauCeti.signBasis_mul_signAt_mul_riemannianVolumeForm_chartLocalFrame`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Proposition 15.29.  The normalization on positively oriented orthonormal bases is the
  characterization stated in that proposition.
-/

public section

noncomputable section

open Bundle
open scoped Manifold RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {m : ℕ}

/-- The Riemannian volume form determined by an orientation, defined fibrewise on tangent spaces. -/
noncomputable def riemannianVolumeForm (o : Manifold.Orientation I M (Fin m)) :
    RoughForm I M ℝ m := fun x ↦
  let := o.fact_finrank_tangentSpace x
  (Manifold.Orientation.orientationAt o x).volumeFormL

/-- Unfolding the Riemannian volume form at a point exposes its oriented fibre form. -/
theorem riemannianVolumeForm_def
    (o : Manifold.Orientation I M (Fin m)) (x : M) :
    riemannianVolumeForm o x =
      (letI := o.fact_finrank_tangentSpace x
       (Manifold.Orientation.orientationAt o x).volumeFormL) := by
  simp only [riemannianVolumeForm]

/-- Evaluation of the Riemannian volume form is Mathlib's oriented volume form. -/
@[simp]
theorem riemannianVolumeForm_apply
    (o : Manifold.Orientation I M (Fin m)) (x : M)
    (v : Fin m → TangentSpace I x) :
    riemannianVolumeForm o x v =
      (letI := o.fact_finrank_tangentSpace x
       (Manifold.Orientation.orientationAt o x).volumeForm v) := by
  let := o.fact_finrank_tangentSpace x
  simp [riemannianVolumeForm]

open scoped Classical in
/-- The volume form on a tangent basis `b` is `±√(det G)` for the Gram matrix `G` of `b`, with
sign `+` exactly when `b` is positively oriented. -/
theorem riemannianVolumeForm_apply_basis (o : Manifold.Orientation I M (Fin m)) (x : M)
    (b : Module.Basis (Fin m) ℝ (TangentSpace I x)) :
    riemannianVolumeForm o x b =
      if b.orientation = o.orientationAt x then √(Matrix.gram ℝ b).det
        else -√(Matrix.gram ℝ b).det := by
  let := o.fact_finrank_tangentSpace x
  rw [riemannianVolumeForm_apply]
  split_ifs with hb
  · exact (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram b hb
  · exact (o.orientationAt x).volumeForm_apply_eq_neg_sqrt_det_gram b hb

/-- The volume form takes value `1` on a positively oriented orthonormal tangent basis. -/
theorem riemannianVolumeForm_apply_orthonormal
    (o : Manifold.Orientation I M (Fin m)) (x : M)
    (b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x))
    (hb : b.toBasis.orientation = Manifold.Orientation.orientationAt o x) :
    riemannianVolumeForm o x b = 1 := by
  let := o.fact_finrank_tangentSpace x
  rw [riemannianVolumeForm_def]
  exact Orientation.volumeFormL_apply_orthonormal _ b hb

/-- The Riemannian volume form is negative on an oppositely oriented orthonormal basis. -/
theorem riemannianVolumeForm_apply_orthonormal_of_opposite
    (o : Manifold.Orientation I M (Fin m)) (x : M)
    (b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x))
    (hb : b.toBasis.orientation ≠ Manifold.Orientation.orientationAt o x) :
    riemannianVolumeForm o x b = -1 := by
  let := o.fact_finrank_tangentSpace x
  rw [riemannianVolumeForm_def]
  rw [Orientation.volumeFormL_apply]
  rw [(Manifold.Orientation.orientationAt o x).volumeForm_robust_neg b hb, neg_apply]
  simpa only [OrthonormalBasis.coe_toBasis] using congrArg Neg.neg b.toBasis.det_self

section Smooth

open Filter Module
open scoped Topology

open scoped Classical in
/-- The volume of the frame of a tangent trivialization: at a point `y` of the base set of the
trivialization `e` at `x`, the volume form on the basis `e.basisAt b` of the tangent space, for `b`
a reindexing of the standard basis of the model space, is `±√(det G)`, the chart volume density
up to sign, with sign `+` exactly when the frame is positively oriented. -/
private theorem riemannianVolumeForm_basisAt (o : Manifold.Orientation I M (Fin m))
    (σ : Fin (finrank ℝ E) ≃ Fin m) {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    riemannianVolumeForm o y
      ((trivializationAt E (TangentSpace I) x).basisAt ((Module.finBasis ℝ E).reindex σ) hy) =
      if ((Module.finBasis ℝ E).reindex σ).orientation =
          (trivializationAt E (TangentSpace I) x).mapOrientation (Fin m) hy (o.orientationAt y)
        then chartVolumeDensity (I := I) x y
        else -chartVolumeDensity (I := I) x y := by
  set e := trivializationAt E (TangentSpace I) x
  set b := (Module.finBasis ℝ E).reindex σ
  have hdet : (Matrix.gram ℝ (e.basisAt b hy)).det =
      (Riemannian.Tensor.chartGramMatrix (I := I) x y).det := by
    rw [Riemannian.Tensor.gram_basisAt_finBasis_reindex, Matrix.det_submatrix_equiv_self]
  have hor : (e.basisAt b hy).orientation = o.orientationAt y ↔
      b.orientation = e.mapOrientation (Fin m) hy (o.orientationAt y) := by
    rw [Trivialization.basisAt, Module.Basis.orientation_map, Trivialization.mapOrientation_apply,
      ← Orientation.map_symm, Equiv.symm_apply_eq]
  rw [riemannianVolumeForm_apply_basis, chartVolumeDensity_def, ← hdet]
  exact if_congr hor rfl rfl

/-- **The volume form in a coordinate frame.** Near `x`, the volume form evaluated on the
coordinate frame of the chart at `x`, reindexed along `σ`, is `±√(det g)`: the chart volume
density times a sign that does not depend on the point. -/
theorem exists_eventually_riemannianVolumeForm_chartLocalFrame_eq
    (o : Manifold.Orientation I M (Fin m)) (σ : Fin (finrank ℝ E) ≃ Fin m) (x : M) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ᶠ y in 𝓝 x,
      riemannianVolumeForm o y (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y) =
        c * chartVolumeDensity (I := I) x y := by
  classical
  set e := trivializationAt E (TangentSpace I) x
  set b := (Module.finBasis ℝ E).reindex σ
  have hm : finrank ℝ E = m := by simpa using o.card_eq.symm
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hframe (y : M) (hy : y ∈ e.baseSet) :
      (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y) = e.basisAt b hy :=
    (Riemannian.Tensor.coe_basisAt_reindex_eq_chartLocalFrame σ x hy).symm
  have hconst := o.toVectorBundleOrientation.eventually_mapOrientation_eq (by simp [hm]) e hx
  simp only [Manifold.Orientation.toVectorBundleOrientation_apply] at hconst
  by_cases hP : b.orientation = e.mapOrientation (Fin m) hx (o.orientationAt x)
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hconst, e.open_baseSet.mem_nhds hx] with y hy hyb
    rw [hframe y hyb, riemannianVolumeForm_basisAt o σ hyb, hy hyb, ite_eq_left hP, one_mul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [hconst, e.open_baseSet.mem_nhds hx] with y hy hyb
    rw [hframe y hyb, riemannianVolumeForm_basisAt o σ hyb, hy hyb, ite_eq_right hP, neg_one_mul]

variable {n : WithTop ℕ∞} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

end Smooth

end TauCeti
