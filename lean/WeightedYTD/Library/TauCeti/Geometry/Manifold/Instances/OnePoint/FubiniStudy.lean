/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.TwoDim
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Surface
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.PolarCoord

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

namespace TauCeti.ComplexManifold
end TauCeti.ComplexManifold

/-!
# The Fubini–Study form of the Riemann sphere

The Riemann sphere `OnePoint ℂ`, regarded as a real surface through its holomorphic charts, carries
the **Fubini–Study form** `ω_FS = (i / 2π) ∂ ∂bar log (1 + |z|²)`. In the affine coordinate
`z = x + iy` it reads

`ω_FS = ρ(z) dx ∧ dy`, with density `ρ(z) = 1 / (π (1 + |z|²)²)`
(`OnePoint.fubiniStudyDensity`).

For `z ≠ 0` the density satisfies `ρ(z⁻¹) = |z|⁴ ρ(z)`, which is exactly the transformation law of
a two-form under the chart transition `z ↦ z⁻¹`, whose derivative is multiplication by `-z⁻²`. So in
the inverted coordinate `w = 1 / z` the form reads `ρ(w) du ∧ dv` again, and the two coordinate
expressions glue to a smooth two-form `OnePoint.fubiniStudyForm` on the whole sphere, including
the point `∞`. On a tangent space, identified with `ℂ` through the preferred chart, it is

`ω_FS(v, w) = ρ(c) Im (conj v * w)`,

where `c` is the coordinate of the base point (`OnePoint.eval₂_fubiniStudyForm`); in an arbitrary
chart of the atlas it has the same expression in that chart's coordinate
(`OnePoint.eval₂_fubiniStudyForm_tangentCoordChange`).

Since `ρ > 0` the form vanishes nowhere, so it is a symplectic form on the sphere
(`OnePoint.isSymplectic_fubiniStudyForm`). It is compatible with the complex structure of the
sphere, multiplication by `i` on each tangent space
(`OnePoint.compatible_fubiniStudyForm`); the associated Riemannian metric
`g_FS(v, w) = ω_FS(v, i w)` is `ρ(c) Re (conj v * w)`
(`OnePoint.eval₂_fubiniStudyForm_I_mul`). The form is normalized to total area one: the density
integrates to `1` over the affine chart
(`OnePoint.integral_fubiniStudyDensity`), which is the whole sphere except the point `∞`. The area
`π` of the unit disc and the polar integral `∫₀^∞ 2r / (1 + r²)² dr = 1` give this value. The
integral of the form itself over the sphere with its complex orientation is then `1`
(`OnePoint.integralTopForm_fubiniStudyForm`), and its measure `|ω_FS|` gives the sphere total mass
one (`OnePoint.measure_fubiniStudyForm_univ`), both in
`TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere`.

The plane `w(s, t) = s + it` in the Riemann sphere, the inclusion of the affine chart read on
`ℝ × ℝ`, has derivative the identification `ℝ × ℝ ≃ ℂ`, so its area density `ω_FS(∂ₛw, ∂ₜw)` is
the Fubini–Study density and its area is `1`
(`OnePoint.integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`).

This is the area form with which symplectic and holomorphic-curve arguments on the sphere are
normalized; other areas are obtained by scaling it.

## Main declarations

* `OnePoint.fubiniStudyDensity`: the density `1 / (π (1 + |z|²)²)` in the affine coordinate.
* `OnePoint.fubiniStudyDensity_inv`: its transformation law under `z ↦ z⁻¹`.
* `OnePoint.integrable_fubiniStudyDensity`, `OnePoint.integral_fubiniStudyDensity`: it is
  integrable over `ℂ`, with integral `1`.
* `OnePoint.integral_fubiniStudyDensity_equivRealProdCLM_symm`: read on `ℝ × ℝ`, it integrates
  to `1` over the plane.
* `OnePoint.fubiniStudyForm`: the Fubini–Study form, a smooth real two-form on `OnePoint ℂ`.
* `OnePoint.eval₂_fubiniStudyForm` and `OnePoint.eval₂_fubiniStudyForm_tangentCoordChange`: its
  values in the preferred chart and in every chart of the atlas.
* `OnePoint.isSymplectic_fubiniStudyForm`: it is symplectic.
* `OnePoint.compatible_fubiniStudyForm`: it is compatible with the complex structure.
* `OnePoint.integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`: the plane
  `w(s, t) = s + it` in the Riemann sphere has area density `ω_FS(∂ₛw, ∂ₜw)` equal to the
  Fubini–Study density (`OnePoint.eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`), so it has
  Fubini–Study area `1`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0,
  Section 2 (the Fubini–Study metric `(i / 2π) ∂ ∂bar log ‖Z‖²` on projective space).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.1
  (the Fubini–Study form).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 2.2 (compatible pairs).
-/

public section

open Set Filter Function _root_.MeasureTheory ComplexConjugate TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace OnePoint

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### The density -/

/-- The density `ρ(z) = 1 / (π (1 + |z|²)²)` of the Fubini–Study form in the affine coordinate
of the Riemann sphere. -/
def fubiniStudyDensity (z : ℂ) : ℝ :=
  (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹

theorem fubiniStudyDensity_def (z : ℂ) :
    fubiniStudyDensity z = (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ :=
  (rfl)

/-- The density at the origin is `1 / π`. -/
@[simp]
theorem fubiniStudyDensity_zero : fubiniStudyDensity 0 = Real.pi⁻¹ := by
  simp [fubiniStudyDensity]

/-- The Fubini–Study density is positive. -/
theorem fubiniStudyDensity_pos (z : ℂ) : 0 < fubiniStudyDensity z := by
  unfold fubiniStudyDensity
  positivity

/-- The Fubini–Study density is smooth, indeed real-analytic. -/
theorem contDiff_fubiniStudyDensity {n : WithTop ℕ∞} : ContDiff ℝ n fubiniStudyDensity :=
  (contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2)).inv fun z ↦ by positivity

/-- **The transformation law of the density under `z ↦ z⁻¹`.** The density at `z⁻¹` is `|z|⁴`
times the density at `z`, the factor `|z|⁴` being the reciprocal of the Jacobian determinant
`|z|⁻⁴` of `z ↦ z⁻¹` at `z`. This is what makes the coordinate expressions of the Fubini–Study
form in the two charts of the sphere agree. -/
theorem fubiniStudyDensity_inv {z : ℂ} (hz : z ≠ 0) :
    fubiniStudyDensity z⁻¹ = ‖z‖ ^ 4 * fubiniStudyDensity z := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp only [fubiniStudyDensity, norm_inv]
  field_simp
  ring

/-! ### The Fubini–Study form -/

/-- The underlying rough form of the Fubini–Study form: at a point with coordinate `c` in its
preferred chart, `ρ(c) dx ∧ dy`. -/
private def fubiniStudyRough : RoughForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 2 :=
  fun x ↦ fubiniStudyDensity (chartAt ℂ x x) • Complex.orientation.volumeFormL

private theorem fubiniStudyRough_apply (x : OnePoint ℂ) (u : Fin 2 → ℂ) :
    fubiniStudyRough x u = fubiniStudyDensity (chartAt ℂ x x) * (conj (u 0) * u 1).im :=
  -- The value at `x` is `ρ • vol` on the tangent space at `x`, which is `ℂ`.
  congrArg (fubiniStudyDensity (chartAt ℂ x x) * ·) (Complex.orientation_volumeFormL_apply u)

/-- **Chart independence of the coordinate expression.** In every chart of the atlas, the rough
Fubini–Study form reads `ρ dx ∧ dy` in that chart's coordinate. -/
private theorem fubiniStudyRough_tangentCoordChange {x y : OnePoint ℂ}
    (hy : y ∈ (chartAt ℂ x).source) (u : Fin 2 → ℂ) :
    fubiniStudyRough y (fun i ↦ tangentCoordChange 𝓘(ℝ, ℂ) x y y (u i)) =
      fubiniStudyDensity (chartAt ℂ x y) * (conj (u 0) * u 1).im := by
  refine (fubiniStudyRough_apply y _).trans ?_
  induction x using OnePoint.rec with
  | coe z₀ =>
    induction y using OnePoint.rec with
    | infty => simp at hy
    | coe z =>
      -- Both points use the affine chart, so the coordinate change is the identity.
      simp [Function.comp_def]
  | infty =>
    induction y using OnePoint.rec with
    | infty =>
      rw [tangentCoordChange_self (by simp), tangentCoordChange_self (by simp)]
    | coe z =>
      have hz : z ≠ 0 := by rintro rfl; simp at hy
      -- Multiplying both vectors by `c` scales their area `Im (conj v * w)` by `|c|²`.
      have hscale (v w c : ℂ) : (conj (c * v) * (c * w)).im = ‖c‖ ^ 2 * (conj v * w).im := by
        have hassoc : conj c * conj v * (c * w) = (conj c * c) * (conj v * w) := by ring
        rw [map_mul, hassoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
      rw [tangentCoordChange_infty_coe hz, tangentCoordChange_infty_coe hz, hscale,
        chartAt_infty, invChart_coe, fubiniStudyDensity_inv hz]
      simp only [chartAt_coe, affineChart_coe, norm_neg, norm_pow]
      ring

/-- The rough Fubini–Study form is smooth: in the tangent trivialization at any point it is the
smooth function `ρ` of the chart coordinate times a constant. -/
private theorem isSmoothForm_fubiniStudyRough {n : WithTop ℕ∞} :
    IsSmoothForm 𝓘(ℝ, ℂ) n fubiniStudyRough := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x u
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) n
      (fun y ↦ fubiniStudyDensity (extChartAt 𝓘(ℝ, ℂ) x y) * (conj (u 0) * u 1).im) x :=
    (contDiff_fubiniStudyDensity.mul contDiff_const).comp_contMDiffAt contMDiffAt_extChartAt
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  exact (fubiniStudyRough_tangentCoordChange hy u).trans (by simp)

/-- **The Fubini–Study form** of the Riemann sphere, the smooth real two-form
`ω_FS = (i / 2π) ∂ ∂bar log (1 + |z|²)`, which reads `ρ(z) dx ∧ dy` with
`ρ(z) = 1 / (π (1 + |z|²)²)` in the affine coordinate `z = x + iy`, and in the same way in the
inverted coordinate. -/
def fubiniStudyForm : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) :=
  ⟨fubiniStudyRough, isSmoothForm_fubiniStudyRough.mem_smoothBundleForms⟩

/-- **The Fubini–Study form on a tangent space.** Identifying the tangent space at `x` with `ℂ`
through the preferred chart, in which `x` has coordinate `c`, the Fubini–Study form is
`ω_FS(v, w) = ρ(c) Im (conj v * w)`. -/
theorem eval₂_fubiniStudyForm (x : OnePoint ℂ) (v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm x v w =
      fubiniStudyDensity (chartAt ℂ x x) * (conj v * w).im :=
  (SmoothBundleForm.eval₂_apply _ _ _ _).trans (fubiniStudyRough_apply x ![v, w])

/-- The Fubini–Study form at a finite point `z`, in the affine coordinate:
`ω_FS(v, w) = Im (conj v * w) / (π (1 + |z|²)²)`. -/
@[simp]
theorem eval₂_fubiniStudyForm_coe (z v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm (z : OnePoint ℂ) v w =
      fubiniStudyDensity z * (conj v * w).im := by
  simp [eval₂_fubiniStudyForm]

/-- The Fubini–Study form at `∞`, in the inverted coordinate: `ω_FS(v, w) = Im (conj v * w) / π`. -/
@[simp]
theorem eval₂_fubiniStudyForm_infty (v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm (∞ : OnePoint ℂ) v w =
      Real.pi⁻¹ * (conj v * w).im := by
  simp [eval₂_fubiniStudyForm]

/-- **The Fubini–Study metric.** The Riemannian metric `g_FS(v, w) = ω_FS(v, i w)` associated with
the Fubini–Study form and the complex structure is `ρ(c) Re (conj v * w)`, where `c` is the
coordinate of the base point. -/
theorem eval₂_fubiniStudyForm_I_mul (x : OnePoint ℂ) (v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm x v (Complex.I * w) =
      fubiniStudyDensity (chartAt ℂ x x) * (conj v * w).re := by
  rw [eval₂_fubiniStudyForm, mul_left_comm]
  simp

/-- The Fubini–Study form vanishes at no point. -/
theorem fubiniStudyForm_apply_ne_zero (x : OnePoint ℂ) : fubiniStudyForm.val x ≠ 0 := by
  intro h
  have h1 : fubiniStudyForm.val x (![1, Complex.I] : Fin 2 → ℂ) =
      fubiniStudyDensity (chartAt ℂ x x) :=
    (fubiniStudyRough_apply x _).trans (by simp)
  rw [h] at h1
  exact (fubiniStudyDensity_pos _).ne' h1.symm

/-- **The Fubini–Study form is symplectic**: it is a nowhere-vanishing two-form on a surface. -/
theorem isSymplectic_fubiniStudyForm : fubiniStudyForm.IsSymplectic :=
  (SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two
    Complex.finrank_real_complex).2 fubiniStudyForm_apply_ne_zero

/-- **The Fubini–Study form is compatible with the complex structure** of the Riemann sphere: it
is invariant under multiplication by `i`, and `ω_FS(v, i v) = ρ |v|² > 0` for `v ≠ 0`. -/
theorem compatible_fubiniStudyForm :
    fubiniStudyForm.Compatible (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) := by
  -- Each tangent space is `ℂ`, on which the complex structure is multiplication by `I`.
  refine ⟨SmoothTwoForm.invariant_iff.2 fun x (v w : ℂ) ↦ ?_,
    SmoothTwoForm.tames_iff.2 fun x (v : ℂ) hv ↦ ?_⟩
  · -- The complex structure is `v ↦ I • v` on the tangent space `ℂ`, and `conj I * I = 1`.
    have h (v w : ℂ) : SmoothBundleForm.eval₂ fubiniStudyForm x (Complex.I • v) (Complex.I • w) =
        SmoothBundleForm.eval₂ fubiniStudyForm x v w := by
      simp only [eval₂_fubiniStudyForm, smul_eq_mul, map_mul, Complex.conj_I]
      ring_nf
      simp
    exact (congrArg₂ (SmoothBundleForm.eval₂ fubiniStudyForm x)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x v)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x w)).trans (h v w)
  · -- On the tangent space `ℂ`, `ω_FS(v, I v) = ρ Re (conj v * v) = ρ |v|²`.
    have h (v : ℂ) (hv : v ≠ 0) :
        0 < SmoothBundleForm.eval₂ fubiniStudyForm x v (Complex.I • v) := by
      rw [smul_eq_mul, eval₂_fubiniStudyForm_I_mul, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
      exact mul_pos (fubiniStudyDensity_pos _) (pow_pos (norm_pos_iff.2 hv) 2)
    exact (congrArg (SmoothBundleForm.eval₂ fubiniStudyForm x v)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x v)).trans_gt (h v hv)

/-! ### The plane `s + it` -/

end OnePoint
