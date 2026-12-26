/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Squared

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Closed smooth differential forms

Closedness is the vanishing of the generic manifold exterior derivative of a smooth form. This
module also characterizes it by vanishing of the exterior derivatives of the chart expressions
(and hence of ordinary `extDeriv` on the interior of any chart target,
`TauCeti.SmoothForm.IsClosed.extDeriv_inChartAt_eq_zero`).
Finite sums of closed forms are closed (`TauCeti.SmoothForm.isClosed_sum`).
It also restates closedness through the bundled derivative `mextDerivₗ` and shows that
exterior derivatives are closed, as is a form differing from a closed form by an exterior
derivative (`TauCeti.SmoothForm.IsClosed.of_mextDeriv_eq_sub`) and a one-form equal to a constant
multiple of a differential (`TauCeti.SmoothForm.isClosed_of_degreeOneEquiv_eq_smul_mfderiv`,
with the coordinate form `TauCeti.SmoothForm.isClosed_of_degreeOneEquiv_eq_mul_mfderiv_apply`).
Two forms with the same exterior derivative at a point differ by a form whose exterior derivative
vanishes there (`TauCeti.SmoothForm.mextDerivₗ_sub_apply_eq_zero`).
The degree-two specialization in `TwoForm.Closed` supplies a constant-form convenience theorem.
Since pullback commutes with the exterior derivative, smooth pullback sends closed forms to closed
forms (`TauCeti.SmoothForm.IsClosed.mpullback`).
The forms whose exterior derivative vanishes at a given point form an additive subgroup
(`TauCeti.closedAtForms`, with membership through the bundled derivative in
`TauCeti.mem_closedAtForms_iff_mextDerivₗ`); a form lies in it at every point near `b` exactly
when it is closed near `b`.
The predicate and its generic API live here so they can be reused at every degree.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

section OnceDifferentiable

variable [IsManifold I 1 M] {form : SmoothForm I M F k}

/-- A smooth form is closed when the generic manifold exterior derivative vanishes. -/
def IsClosed (form : SmoothForm I M F k) : Prop := mextDeriv form.val = 0

/-- Closedness is exactly the vanishing of the manifold exterior derivative. -/
theorem isClosed_def (form : SmoothForm I M F k) :
    form.IsClosed ↔ mextDeriv form.val = 0 :=
  Iff.rfl

/-- On a manifold of finite dimension at most `k`, every smooth `k`-form is closed, since there are
no nonzero `(k + 1)`-forms. In particular, top-degree forms are closed. -/
theorem isClosed_of_finrank_le [FiniteDimensional ℝ E] (h : Module.finrank ℝ E ≤ k)
    (form : SmoothForm I M F k) : form.IsClosed :=
  mextDeriv_eq_zero_of_finrank_le h form.val

/-- Closedness can equivalently be checked pointwise on the exterior derivative. -/
theorem isClosed_iff_forall_mextDeriv_apply_eq_zero (form : SmoothForm I M F k) :
    form.IsClosed ↔ ∀ x, mextDeriv form.val x = 0 := by
  rw [isClosed_def, funext_iff]
  simp only [Pi.zero_apply]

/-- The zero smooth form is closed. -/
theorem isClosed_zero : (0 : SmoothForm I M F k).IsClosed := by
  rw [isClosed_def]
  exact mextDeriv_zero

/-- The sum of two closed smooth forms is closed. -/
theorem IsClosed.add {form' : SmoothForm I M F k} (h : form.IsClosed)
    (h' : form'.IsClosed) : (form + form').IsClosed := by
  rw [isClosed_def, SmoothForm.add_toRoughForm]
  have hform : IsSmoothForm I ∞ form.val := form.isSmoothForm
  have hform' : IsSmoothForm I ∞ form'.val := form'.isSmoothForm
  funext x
  rw [mextDeriv_add
    ((hform.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp))
    ((hform'.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)), h, h']
  simp

/-- A scalar multiple of a closed smooth form is closed, for any scalars acting continuously on
the coefficients and commuting with the real action (for instance `ℝ`, or `ℂ` on complex-valued
forms). -/
theorem IsClosed.smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) (h : form.IsClosed) : (c • form).IsClosed := by
  rw [isClosed_def, SmoothForm.smul_toRoughForm, RoughForm.smul_eq_mapCoeff,
    mextDeriv_mapCoeff _ (form.isSmoothForm.of_le (by simp)), h, RoughForm.mapCoeff_zero]

/-- The negative of a closed smooth form is closed. -/
theorem IsClosed.neg (h : form.IsClosed) : (-form).IsClosed := by
  rw [isClosed_def, SmoothForm.neg_toRoughForm]
  rw [mextDeriv_neg, h, neg_zero]

/-- The difference of two closed smooth forms is closed. -/
theorem IsClosed.sub {form' : SmoothForm I M F k} (h : form.IsClosed)
    (h' : form'.IsClosed) : (form - form').IsClosed := by
  rw [sub_eq_add_neg]
  exact SmoothForm.IsClosed.add (form := form) h
    (SmoothForm.IsClosed.neg (form := form') h')

end OnceDifferentiable

section TwiceDifferentiable

/-! The statements below assume a `C²` manifold; the `C¹` structure that `SmoothForm` and
`IsClosed` ask for is derived from it. -/

variable [IsManifold I 2 M] {form : SmoothForm I M F k}

/-- For a closed smooth form on a `C²` manifold, the ordinary flat exterior derivative `extDeriv`
of its coordinate expression in any preferred chart vanishes on the interior of the chart
target. -/
theorem IsClosed.extDeriv_inChartAt_eq_zero
    (h : form.IsClosed) (x₀ : M) {z : E} (hz : z ∈ interior (extChartAt I x₀).target) :
    extDeriv (RoughForm.inChartAt form.val x₀) z = 0 := by
  have hform : IsSmoothForm I 1 form.val := form.isSmoothForm.of_le (by norm_num)
  rw [isClosed_def] at h
  rw [← hform.inChartAt_mextDeriv_eq_extDeriv x₀ hz, h, RoughForm.inChartAt_zero, Pi.zero_apply]

/-- Closedness is the vanishing of the bundled exterior derivative. -/
theorem isClosed_iff_mextDerivₗ_eq_zero (form : SmoothForm I M F k) :
    form.IsClosed ↔ mextDerivₗ I k form = 0 := by
  rw [isClosed_def, ← mextDerivₗ_apply I k form, ZeroMemClass.coe_eq_zero]

/-- The exterior derivative of a smooth form is closed. -/
theorem isClosed_mextDerivₗ (form : SmoothForm I M F k) :
    (mextDerivₗ I k form).IsClosed := by
  rw [isClosed_def, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']

/-- The smooth pullback of a closed form is closed. -/
theorem IsClosed.mpullback {φ : SmoothForm I' M' F k} (hφ : φ.IsClosed) (f : M → M')
    (hf : ContMDiff I I' ∞ f) : (mpullback f hf φ).IsClosed := by
  rw [isClosed_def, ← mextDerivₗ_apply, mextDerivₗ_mpullback, coe_mpullback, mextDerivₗ_apply,
    (isClosed_def φ).mp hφ, map_zero]

end Pullback

end TwiceDifferentiable

end SmoothForm

end TauCeti

end
