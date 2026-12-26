/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.Density.Chart of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Density.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Chart
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Chart coefficients of rough densities

A rough density `μ` of degree `m` is read in a preferred chart through a model basis `b`: its
coefficient `μ.inChartAt b α y` is the value of `μ` at `(extChartAt I α).symm y` on the image of
`b` under the derivative of the inverse chart, extended by zero outside the chart target. On a
chart overlap two coefficients differ by the absolute determinant of the transition derivative
(`TauCeti.RoughDensity.inChartAt_changeChart`), and two bases change the coefficient by their
absolute change-of-basis determinant (`TauCeti.RoughDensity.inChartAt_basis_change`).

These pointwise identities, together with support, algebraic operations, and pointwise
nonnegativity (`TauCeti.RoughDensity.inChartAt_nonneg`), are independent of integration and
measure theory.

## Main definitions

* `TauCeti.RoughDensity.inChartAt`: the coefficient of a rough density in a preferred chart.

## Main results

* `TauCeti.RoughDensity.inChartAt_changeChart`: the absolute determinant law on chart overlaps.
* `TauCeti.RoughDensity.inChartAt_basis_change`: the absolute change-of-basis determinant law.
* `TauCeti.RoughDensity.inChartAt_nonneg`: nonnegativity of chart coefficients for nonnegative
  densities.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open Set Module
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

namespace RoughDensity

/-- The coefficient of a rough density in the preferred chart at `α` and a model basis `b`: the
value of the density on the image of `b` under the derivative of the inverse chart, extended by
zero outside the chart target. -/
def inChartAt (μ : RoughDensity I M m) (b : Basis (Fin m) ℝ E) (α : M) (y : E) : ℝ := by
  classical
  exact if y ∈ (extChartAt I α).target then
    μ ((extChartAt I α).symm y)
      (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) y (b i))
  else 0

/-- In the chart target, the chart coefficient is the value of the density on the transported
model basis. -/
theorem inChartAt_of_mem_target (μ : RoughDensity I M m) (b : Basis (Fin m) ℝ E) (α : M)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    μ.inChartAt b α y = μ ((extChartAt I α).symm y)
      (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) y (b i)) := by
  unfold inChartAt
  exact ite_eq_left hy

/-- Outside the chart target, the chart coefficient is zero. -/
theorem inChartAt_of_notMem_target (μ : RoughDensity I M m) (b : Basis (Fin m) ℝ E) (α : M)
    {y : E} (hy : y ∉ (extChartAt I α).target) : μ.inChartAt b α y = 0 := by
  unfold inChartAt
  exact ite_eq_right hy

/-- Multiplying a density by a function multiplies its chart coefficient by the value of the
function at the chart preimage. -/
theorem inChartAt_fun_smul (f : M → ℝ) (μ : RoughDensity I M m) (b : Basis (Fin m) ℝ E)
    (α : M) (y : E) :
    inChartAt (I := I) (fun x ↦ f x • μ x) b α y =
      f ((extChartAt I α).symm y) * μ.inChartAt b α y := by
  by_cases hy : y ∈ (extChartAt I α).target
  · rw [inChartAt_of_mem_target _ b α hy, inChartAt_of_mem_target _ b α hy, Density.smul_apply,
      smul_eq_mul]
  · rw [inChartAt_of_notMem_target _ b α hy, inChartAt_of_notMem_target _ b α hy, mul_zero]

/-- The constant top form given by the determinant of a model basis. Its chart coefficients
are the determinants of the derivatives of the inverse charts. -/
private def detForm (b : Basis (Fin m) ℝ E) : RoughForm I M ℝ m :=
  have := Module.Finite.of_basis b
  fun _ ↦ AlternatingMap.toContinuousAlternatingMap b.det

private theorem detForm_apply (b : Basis (Fin m) ℝ E) (x : M) (v : Fin m → TangentSpace I x) :
    (detForm b : RoughForm I M ℝ m) x v = b.det v := by
  have := Module.Finite.of_basis b
  simp only [detForm]
  exact congrFun (AlternatingMap.coe_toContinuousAlternatingMap b.det) v

/-- In the chart target, the coefficient of a density is its value on the model basis, at the
chart preimage, times the absolute determinant of the derivative of the inverse chart. -/
private theorem inChartAt_eq_abs_det_mul (μ : RoughDensity I M m) (b : Basis (Fin m) ℝ E)
    (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    μ.inChartAt b α y =
      |(detForm b : RoughForm I M ℝ m).inChartAt α y b| * μ ((extChartAt I α).symm y) b := by
  rw [inChartAt_of_mem_target μ b α hy, RoughForm.inChartAt_apply, detForm_apply]
  exact (μ _).apply_eq_abs_det_mul b _

/-- In its own chart at the chart point, the coefficient of a density is its value on the
model basis. -/
theorem inChartAt_self [IsManifold I 1 M] (μ : RoughDensity I M m) (b : Basis (Fin m) ℝ E)
    (x : M) : μ.inChartAt b x (extChartAt I x x) = μ x b := by
  rw [inChartAt_of_mem_target μ b x (mem_extChartAt_target x), mfderivWithin_range_extChartAt_symm,
    extChartAt_to_inv]
  -- The derivative of the inverse chart at the chart point is the identity, applied pointwise.
  rfl

/-- On an overlap of two preferred charts, the chart coefficients of a density differ by the
absolute determinant of the within-range transition derivative. This includes boundary and
corner points. -/
theorem inChartAt_changeChart [IsManifold I 1 M] (μ : RoughDensity I M m)
    (b : Basis (Fin m) ℝ E) {α β x : M} (hα : x ∈ (extChartAt I α).source)
    (hβ : x ∈ (extChartAt I β).source) :
    μ.inChartAt b α (extChartAt I α x) =
      |(fderivWithin ℝ (extChartAt I β ∘ (extChartAt I α).symm) (range I)
        (extChartAt I α x)).toLinearMap.det| * μ.inChartAt b β (extChartAt I β x) := by
  have hc := (detForm b : RoughForm I M ℝ m).inChartAt_apply_basis_eq_det_mul b
    ((extChartAt I α).map_source hα) (x := β) (by rwa [(extChartAt I α).left_inv hα])
  rw [(extChartAt I α).left_inv hα] at hc
  rw [inChartAt_eq_abs_det_mul μ b α ((extChartAt I α).map_source hα),
    inChartAt_eq_abs_det_mul μ b β ((extChartAt I β).map_source hβ), hc, abs_mul,
    (extChartAt I α).left_inv hα, (extChartAt I β).left_inv hβ, mul_assoc]

/-- Changing the model basis multiplies the chart coefficient of a density by the absolute
change-of-basis determinant. -/
theorem inChartAt_basis_change (μ : RoughDensity I M m) (b b' : Basis (Fin m) ℝ E) (α : M)
    (y : E) : μ.inChartAt b' α y = |b.det b'| * μ.inChartAt b α y := by
  by_cases hy : y ∈ (extChartAt I α).target
  · -- Both tangent spaces of the inverse chart derivative are the model space, so the
    -- density transformation law applies to it as an endomorphism of `E`.
    let L : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) y
    let ν := μ ((extChartAt I α).symm y)
    have hL (v : Fin m → E) : ν (fun i ↦ L (v i)) = |LinearMap.det (L : E →ₗ[ℝ] E)| * ν v :=
      ν.comp_apply _ v
    rw [inChartAt_of_mem_target μ b' α hy, inChartAt_of_mem_target μ b α hy]
    calc ν (fun i ↦ L (b' i))
        = |LinearMap.det (L : E →ₗ[ℝ] E)| * ν b' := hL b'
      _ = |b.det b'| * (|LinearMap.det (L : E →ₗ[ℝ] E)| * ν b) := by
        rw [mul_left_comm]
        exact congrArg _ (ν.apply_eq_abs_det_mul b b')
      _ = |b.det b'| * ν (fun i ↦ L (b i)) := by rw [hL b]
  · rw [inChartAt_of_notMem_target μ b' α hy, inChartAt_of_notMem_target μ b α hy, mul_zero]

end RoughDensity

end TauCeti
