/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Restriction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Directional derivatives of higher-order Sobolev functions

A function `u ∈ Lᵖ(Ω)` lies in `W^{k+1,p}(Ω)` exactly when, in every direction `v`, it has a weak
derivative `∂_v u` lying in `W^{k,p}(Ω)`; it suffices to check the directions of one orthonormal
basis. This is the description of the Sobolev scale by first derivatives,
`W^{k+1,p}(Ω) = {u ∈ Lᵖ(Ω) : ∂ᵢu ∈ W^{k,p}(Ω) for every i}`, and it is what lets a statement about
`W^{k,p}` be proved by induction on `k` one derivative at a time.

`TauCeti.Wkp` records the derivatives of `u` from the bottom up: the gradient first, and then the
weak Fréchet derivative of the previous field. The fields of `∂_v u` are therefore those of `u`
with `v` substituted in the innermost slot, the one belonging to the gradient. At the first level
this substitution is `A ↦ A† v`, since the gradient is identified with a vector through the inner
product. Conversely, the fields of `u` are reassembled from those of the `∂ᵢu` by inserting
`⟪eᵢ, ·⟫` in the innermost slot. Neither direction uses the symmetry of weak second derivatives,
which is proved separately: since weak derivatives commute, the weak Hessian is symmetric, and weak
directional differentiation commutes with `Wkp.iteratedGradient` at every order, identifying the
top derivative of `Wkp.lineDerivL v (j + 1) u` with evaluation of the outermost slot of
`Wkp.iteratedGradient (j + 1) u` at `v`.

No boundedness or boundary regularity of `Ω` is assumed.

## Main declarations

* `TauCeti.Wkp.exists_hasWeakLineDerivOn_value`: every directional weak derivative of an element
  of `W^{k+1,p}(Ω)` lies in `W^{k,p}(Ω)`.
* `TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq`: the first derivatives
  of an element of `W^{2,p}(Ω)` lie in `W^{1,p}(Ω)`, with gradients given by the weak Hessian.
* `TauCeti.Wkp.lineDerivL`: the directional weak derivative as a bounded operator
  `W^{k+1,p}(Ω) → W^{k,p}(Ω)`, characterised by `TauCeti.Wkp.hasWeakLineDerivOn_lineDerivL`, and
  bundled bilinearly in the direction and function as `TauCeti.Wkp.lineDerivBilinL`.
* `TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn`: if the weak derivatives of
  `u ∈ Lᵖ(Ω)` along an orthonormal basis lie in `W^{k,p}(Ω)`, then `u ∈ W^{k+1,p}(Ω)`.
* `TauCeti.Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn`: the same with
  given derivatives `d i ∈ W^{k,p}(Ω)`, identifying `Wkp.lineDerivL (b i) k` of the result as `d i`.
* `TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn`: the two combined.
* `TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn`: the reverse direction for a
  function representative, with weak derivatives in every direction.
* `TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn`: the second-order case in the
  form a difference-quotient argument supplies, with `Lᵖ` weak derivatives of the components
  `⟪∇u, eⱼ⟫` of the weak gradient.
* `TauCeti.W1p.exists_lowerOrder_eq_of_gradient_eq_of_hasWeakLineDerivOn`: the same on an open
  subdomain `V ≤ Ω`, for any `u ∈ W^{1,p}(V)` whose weak gradient agrees on `V` with that of a
  function on `Ω` whose gradient components are weakly differentiable.
* `TauCeti.W1p.exists_lowerOrder_eq_and_iteratedGradient_ae_eq_of_forall_hasWeakLineDerivOn`: if
  `u ∈ W^{1,p}(Ω)` has weak derivatives in `W^{1,p}(Ω)` along an orthonormal basis, then it is the
  first-order part of an element of `W^{2,p}(Ω)` whose weak Hessian along the basis is given by
  their gradients.
* `TauCeti.Wkp.norm_iteratedGradient_one_le_sum`: the `Lᵖ` norm of the weak Hessian is at most
  the sum of the `Lᵖ` norms of the derivatives `∂ᵢ ⟪∇u, eⱼ⟫`.
* `TauCeti.W1p.exists_lowerOrder_eq_restrictL_and_norm_iteratedGradient_one_le`: second weak
  derivatives on `V ≤ Ω` in every pair of directions, bounded by `‖y‖ ‖w‖ X`, put the restriction
  of `u` to `V` in `W^{2,p}(V)`, with weak Hessian of norm at most `n² X`.
* `TauCeti.Wkp.inner_iteratedGradient_one_apply_ae_eq`: the weak Hessian is symmetric.
* `TauCeti.Wkp.inner_setAverage_iteratedGradient_one_apply_comm`: so is its average over any
  subset of `Ω`.
* `TauCeti.Wkp.adjoint_iteratedGradient_one_ae_eq`: the weak Hessian is self-adjoint almost
  everywhere.
* `TauCeti.Wkp.lineDerivL_comm`: bundled directional derivatives commute at every Sobolev order.
* `TauCeti.Wkp.hasWeakLineDerivOn_inner_iteratedGradient_one_comm`: weak derivatives of the
  entries of the weak Hessian commute with its slots.
* `TauCeti.Wkp.exists_hasWeakLineDerivOn_inner_iteratedGradient_one_of_normal_of_tangential`: the
  third weak derivatives of an element of `W^{2,p}(Ω)` lie in `Lᵖ(Ω)` once those with a direction
  orthogonal to `ν` and the purely normal one `∂_ν ∂_ν ∂_ν u` do.
* `TauCeti.Wkp.hasWeakLineDerivOn_iteratedGradient`: weak directional differentiation commutes
  with `Wkp.iteratedGradient`.
* `TauCeti.Wkp.toOrderL_lineDerivL`: commutation of `lineDerivL` with order truncation
  `Wkp.toOrderL`.
* `TauCeti.Wkp.iteratedGradient_lineDerivL` and `TauCeti.Wkp.iteratedGradient_lineDerivL_ae`:
  the top weak derivative of `Wkp.lineDerivL v (j + 1) u` evaluates the outermost slot of
  `Wkp.iteratedGradient (j + 1) u` at `v`.
* `TauCeti.Wkp.iteratedGradient_lineDerivL_eq_zero_of_eq_zero`: vanishing of the top weak
  derivative is inherited by every directional derivative `Wkp.lineDerivL v (j + 1) u`.
* `TauCeti.Wkp.norm_lineDerivL_zero_apply_le`, `TauCeti.Wkp.norm_iteratedGradient_lineDerivL_le`,
  `TauCeti.Wkp.norm_lineDerivL_le_of_exponent_two`, `TauCeti.Wkp.norm_lineDerivL_le`, and
  `TauCeti.Wkp.norm_lineDerivBilinL_le`: sharp componentwise (`1`) and Sobolev graph-norm (`1` at
  `k = 0` or `p = 2`, `√2` in general) bounds for `lineDerivL` and `lineDerivBilinL`.
* `TauCeti.Wkp.value_lineDerivL_lineDerivL_ae_eq` and
  `TauCeti.Wkp.ae_inner_gradient_firstOrder_lineDerivL_eq`: every second derivative of `U` from
  the purely normal one `∂_e ∂_e U` and the derivatives of the tangential derivatives of `U`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.2.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Substituting and inserting a direction in the innermost slot -/

/-- Substitute `v` in the innermost slot of an iterated gradient. At order one this is
`A ↦ A† v`, the vector `w` with `⟪w, h⟫ = ⟪v, A h⟫`; at higher orders it acts on the value of
the outer slots. -/
private def contractL (v : E) : (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : E →L[ℝ] E => ContinuousLinearMap.adjoint A v
        map_add' := fun A B => by simp
        map_smul' := fun c A => by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractL v j)

/-- Insert the functional `⟪w, ·⟫` with value `e` in the innermost slot of an iterated gradient:
at order zero `w ↦ (h ↦ ⟪w, h⟫ e)`, and at higher orders the same on the value of the outer
slots. -/
private def insertL (e : E) : (j : ℕ) → IteratedGradient E j →L[ℝ] IteratedGradient E (j + 1)
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun w : E => (innerSL ℝ w).smulRight e
        map_add' := fun w w' => by ext; simp [add_smul]
        map_smul' := fun c w => by ext; simp [smul_smul] }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (insertL e j)

private theorem inner_contractL_zero (v : E) (A : E →L[ℝ] E) (h : E) :
    ⟪contractL v 0 A, h⟫_ℝ = ⟪v, A h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A h v

private theorem insertL_zero_apply (e w h : E) : insertL e 0 w h = ⟪w, h⟫_ℝ • e :=
  (rfl)

private theorem contractL_succ_apply (v : E) (j : ℕ) (A : IteratedGradient E (j + 2)) :
    contractL v (j + 1) A = (contractL v j).comp A :=
  (rfl)

private theorem insertL_succ_apply (e : E) (j : ℕ) (A : IteratedGradient E (j + 1)) :
    insertL e (j + 1) A = (insertL e j).comp A :=
  (rfl)

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-! ### From `W^{k+1,p}` to the directional derivatives -/

/-- The first-order case of `TauCeti.Wkp.exists_wkp_lineDeriv`: a directional derivative of an
element of `W^{2,p}(Ω)` lies in `W^{1,p}(Ω)`, with gradient obtained by substituting the
direction in the innermost slot of the Hessian field. -/
private theorem Wkp.exists_wkp_lineDeriv_zero (v : E) (w : Wkp mu Omega p 2) :
    ∃ d : Wkp mu Omega p 1, HasWeakLineDerivOn mu Omega (Wkp.value 2 w) (Wkp.value 1 d) v ∧
      Wkp.iteratedGradient 0 d = (contractL v 0).compLp (Wkp.iteratedGradient 1 w) := by
  set w₁ := Wkp.lowerOrder 1 w
  have hH := Wkp.hasWeakFDerivOn_iteratedGradient 0 w
  -- the candidate value `⟪v, ∇u⟫` and its weak gradient `(D²u)† v`
  have hd : HasWeakFDerivOn mu Omega ((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w₁))
      (fun x => innerSL ℝ ((contractL v 0).compLp (Wkp.iteratedGradient 1 w) x)) := by
    refine ((hH.clm_comp (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w₁)] with x hx
      rw [hx]
    · filter_upwards [(contractL v 0).coeFn_compLp (Wkp.iteratedGradient 1 w)] with x hx
      ext h
      rw [hx, innerSL_apply_apply, inner_contractL_zero, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply]
  refine ⟨W1p.mk _ _ hd, ?_, (Wkp.iteratedGradient_zero _).trans (W1p.gradient_mk _ _ hd)⟩
  rw [Wkp.value_one (W1p.mk _ _ hd), W1p.value_mk, Wkp.value_succ]
  have hu := (Wkp.hasWeakFDerivOn_value w₁).hasWeakLineDerivOn v
  refine hu.congr_ae_deriv ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w₁)] with x hx
  rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

/-- A directional derivative of an element of `W^{k+2,p}(Ω)` lies in `W^{k+1,p}(Ω)`, and its
highest derivative is obtained by substituting the direction in the innermost slot of the
highest derivative of the original function. -/
private theorem Wkp.exists_wkp_lineDeriv (v : E) :
    ∀ (k : ℕ) (w : Wkp mu Omega p (k + 2)), ∃ d : Wkp mu Omega p (k + 1),
      HasWeakLineDerivOn mu Omega (Wkp.value (k + 2) w) (Wkp.value (k + 1) d) v ∧
        Wkp.iteratedGradient k d = (contractL v k).compLp (Wkp.iteratedGradient (k + 1) w)
  | 0, w => Wkp.exists_wkp_lineDeriv_zero v w
  | k + 1, w => by
      obtain ⟨d, hd, hdk⟩ := Wkp.exists_wkp_lineDeriv v k (Wkp.lowerOrder (k + 2) w)
      have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient k d)
          ((contractL v (k + 1)).compLp (Wkp.iteratedGradient (k + 2) w)) := by
        rw [hdk]
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) w).clm_comp
          (contractL v k)).congr_ae ?_).congr_ae_deriv ?_
        · exact Filter.EventuallyEq.symm ((contractL v k).coeFn_compLp _)
        · filter_upwards [(contractL v (k + 1)).coeFn_compLp (Wkp.iteratedGradient (k + 2) w)]
            with x hx
          rw [hx, contractL_succ_apply]
      refine ⟨Wkp.mk k d _ hD, ?_, Wkp.iteratedGradient_mk k d _ hD⟩
      rw [Wkp.value_mk, Wkp.value_succ (k + 2) w]
      exact hd

/-- The first-order case of `TauCeti.Wkp.exists_hasWeakLineDerivOn_value`: the derivative of an
element of `W^{1,p}(Ω)` in the direction `v` is the component `⟪v, ∇u⟫` of its weak gradient. -/
theorem Wkp.hasWeakLineDerivOn_value_innerSL_compLp (v : E) (w : Wkp mu Omega p 1) :
    HasWeakLineDerivOn mu Omega (Wkp.value 1 w)
      (Wkp.value 0 ((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w))) v := by
  rw [Wkp.value_zero]
  refine ((Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v).congr_ae_deriv ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w)] with x hx
  rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

/-- **Directional derivatives of Sobolev functions are Sobolev.** In every direction `v`, an
element of `W^{k+1,p}(Ω)` has a weak derivative which is the value of an element of
`W^{k,p}(Ω)`. -/
theorem Wkp.exists_hasWeakLineDerivOn_value :
    ∀ (k : ℕ) (w : Wkp mu Omega p (k + 1)) (v : E), ∃ d : Wkp mu Omega p k,
      HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) w) (Wkp.value k d) v
  | 0, w, v => ⟨_, Wkp.hasWeakLineDerivOn_value_innerSL_compLp v w⟩
  | k + 1, w, v => (Wkp.exists_wkp_lineDeriv v k w).imp fun _ h => h.1

/-! ### The directional derivative as a bounded operator -/

/-- An element of `W^{k,p}(Ω)` is determined by being a weak derivative of a given function in a
given direction. -/
theorem Wkp.eq_of_hasWeakLineDerivOn {k : ℕ} {u : E → ℝ} {v : E} {d d' : Wkp mu Omega p k}
    (h : HasWeakLineDerivOn mu Omega u (Wkp.value k d) v)
    (h' : HasWeakLineDerivOn mu Omega u (Wkp.value k d') v) : d = d' :=
  Wkp.ext k (Lp.ext (h.ae_eq h'))

/-- The directional derivative `W^{k+1,p}(Ω) → W^{k,p}(Ω)` is bounded: its graph norm is
controlled by the graph norm of the function, one order higher. -/
private theorem Wkp.exists_norm_le_of_hasWeakLineDerivOn (v : E) :
    ∀ k : ℕ, ∃ C : ℝ≥0, ∀ (w : Wkp mu Omega p (k + 1)) (d : Wkp mu Omega p k),
      HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) w) (Wkp.value k d) v → ‖d‖ ≤ C * ‖w‖
  | 0 => by
    refine ⟨‖innerSL ℝ v‖₊, fun w d h => ?_⟩
    rw [Wkp.eq_of_hasWeakLineDerivOn h (Wkp.hasWeakLineDerivOn_value_innerSL_compLp v w),
      coe_nnNorm]
    exact ((innerSL ℝ v).norm_compLp_le _).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 0 w) (norm_nonneg _))
  | k + 1 => by
    obtain ⟨C, hC⟩ := Wkp.exists_norm_le_of_hasWeakLineDerivOn v k
    refine ⟨C + ‖contractL v k‖₊, fun w d h => ?_⟩
    obtain ⟨d', hd', hdk⟩ := Wkp.exists_wkp_lineDeriv v k w
    obtain rfl := Wkp.eq_of_hasWeakLineDerivOn h hd'
    rw [Wkp.value_succ (k + 1) w, Wkp.value_succ k d] at h
    have hlow := (hC _ _ h).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le (k + 1) w) C.coe_nonneg)
    have htop : ‖Wkp.iteratedGradient k d‖ ≤ ‖contractL v k‖ * ‖w‖ := by
      rw [hdk]
      exact ((contractL v k).norm_compLp_le _).trans
        (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le (k + 1) w) (norm_nonneg _))
    calc ‖d‖ ≤ ‖Wkp.lowerOrder k d‖ + ‖Wkp.iteratedGradient k d‖ :=
          Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient k d
      _ ≤ C * ‖w‖ + ‖contractL v k‖ * ‖w‖ := add_le_add hlow htop
      _ = ↑(C + ‖contractL v k‖₊) * ‖w‖ := by push_cast; ring

/-- **The directional derivative as a bounded operator.** The weak derivative in the direction
`v`, as a continuous linear map `W^{k+1,p}(Ω) → W^{k,p}(Ω)`; it is characterised by
`TauCeti.Wkp.hasWeakLineDerivOn_lineDerivL`. -/
def Wkp.lineDerivL (v : E) (k : ℕ) : Wkp mu Omega p (k + 1) →L[ℝ] Wkp mu Omega p k :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun w => (Wkp.exists_hasWeakLineDerivOn_value k w v).choose
      map_add' := fun w w' => by
        refine Wkp.eq_of_hasWeakLineDerivOn
          (Wkp.exists_hasWeakLineDerivOn_value k (w + w') v).choose_spec ?_
        refine (((Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec.add
          (Wkp.exists_hasWeakLineDerivOn_value k w' v).choose_spec).congr_ae ?_).congr_ae_deriv ?_
        · rw [Wkp.value_add]
          exact (Lp.coeFn_add _ _).symm
        · rw [Wkp.value_add]
          exact (Lp.coeFn_add _ _).symm
      map_smul' := fun c w => by
        refine Wkp.eq_of_hasWeakLineDerivOn
          (Wkp.exists_hasWeakLineDerivOn_value k (c • w) v).choose_spec ?_
        refine (((Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec.const_smul
          c).congr_ae ?_).congr_ae_deriv ?_
        · rw [Wkp.value_smul]
          exact (Lp.coeFn_smul _ _).symm
        · rw [RingHom.id_apply, Wkp.value_smul]
          exact (Lp.coeFn_smul _ _).symm }
    (by
      obtain ⟨C, hC⟩ := Wkp.exists_norm_le_of_hasWeakLineDerivOn (mu := mu) (Omega := Omega)
        (p := p) v k
      exact ⟨C, fun w => hC w _ (Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec⟩)

/-- The value of `TauCeti.Wkp.lineDerivL v k w` is a weak derivative of the value of `w` in the
direction `v`. -/
theorem Wkp.hasWeakLineDerivOn_lineDerivL (v : E) (k : ℕ) (w : Wkp mu Omega p (k + 1)) :
    HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) w) (Wkp.value k (Wkp.lineDerivL v k w)) v :=
  (Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec

/-- An element of `W^{k,p}(Ω)` whose value is a weak derivative of the value of `w` in the
direction `v` is `TauCeti.Wkp.lineDerivL v k w`. -/
theorem Wkp.lineDerivL_eq_of_hasWeakLineDerivOn {v : E} {k : ℕ} {w : Wkp mu Omega p (k + 1)}
    {d : Wkp mu Omega p k}
    (h : HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) w) (Wkp.value k d) v) :
    Wkp.lineDerivL v k w = d :=
  Wkp.eq_of_hasWeakLineDerivOn (Wkp.hasWeakLineDerivOn_lineDerivL v k w) h

/-- At order zero, `TauCeti.Wkp.lineDerivL` pairs the weak gradient with the direction `v` in
`Lᵖ(Ω)`. -/
theorem Wkp.lineDerivL_zero_apply (v : E) (w : Wkp mu Omega p 1) :
    Wkp.lineDerivL v 0 w = (innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w) :=
  Wkp.lineDerivL_eq_of_hasWeakLineDerivOn (Wkp.hasWeakLineDerivOn_value_innerSL_compLp v w)

/-- Two Sobolev functions of possibly different positive orders with the same `Lᵖ` value have the
same `Lᵖ` directional derivative in every direction. -/
theorem Wkp.value_lineDerivL_eq_of_value_eq {k₁ k₂ : ℕ} {u₁ : Wkp mu Omega p (k₁ + 1)}
    {u₂ : Wkp mu Omega p (k₂ + 1)} (h : Wkp.value (k₁ + 1) u₁ = Wkp.value (k₂ + 1) u₂) (v : E) :
    Wkp.value k₁ (Wkp.lineDerivL v k₁ u₁) = Wkp.value k₂ (Wkp.lineDerivL v k₂ u₂) := by
  apply Lp.ext
  have h₁ := Wkp.hasWeakLineDerivOn_lineDerivL v k₁ u₁
  rw [h] at h₁
  exact h₁.ae_eq (Wkp.hasWeakLineDerivOn_lineDerivL v k₂ u₂)

/-- Order truncation commutes with `TauCeti.Wkp.lineDerivL`. -/
theorem Wkp.toOrderL_lineDerivL (v : E) {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p (k + 1)) :
    Wkp.toOrderL h (Wkp.lineDerivL v k u) =
      Wkp.lineDerivL v j (Wkp.toOrderL (Nat.succ_le_succ h) u) :=
  Wkp.ext j ((Wkp.value_toOrderL h _).trans
    (Wkp.value_lineDerivL_eq_of_value_eq (Wkp.value_toOrderL (Nat.succ_le_succ h) u).symm v))

/-! ### From the directional derivatives to `W^{k+1,p}` -/

section Assembly

variable {ι : Type*} [Fintype ι]

/-- The first-order case of `TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn`: weak
derivatives in `Lᵖ(Ω)` along an orthonormal basis assemble into a weak gradient. -/
private theorem W1p.exists_value_eq_gradient_eq (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) (d : ι → Lp ℝ p (mu.restrict Omega))
    (hd : ∀ i, HasWeakLineDerivOn mu Omega u (d i) (b i)) :
    ∃ w : W1p mu Omega p, W1p.value w = u ∧
      W1p.gradient w = ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i) := by
  classical
  set g := ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i)
  have hg : ∀ k, (fun x => innerSL ℝ (g x) (b k)) =ᵐ[mu.restrict Omega] d k := by
    intro k
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i),
      ae_all_iff.mpr fun i => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLp (d i)]
      with x hsum hcomp
    rw [hsum, innerSL_apply_apply, sum_inner]
    simp [hcomp, inner_smul_left, OrthonormalBasis.inner_eq_ite]
  have hu : LocallyIntegrableOn (u : E → ℝ) Omega mu :=
    Lp.locallyIntegrableOn u Fact.out
  have hw : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x)) :=
    b.toBasis.hasWeakFDerivOn_of_forall hu fun k => by
      simpa only [OrthonormalBasis.coe_toBasis] using (hd k).congr_ae_deriv (hg k).symm
  exact ⟨W1p.mk u g hw, W1p.value_mk u g hw, W1p.gradient_mk u g hw⟩

/-- The second-order case of `TauCeti.Wkp.exists_wkp_succ_of_forall`. -/
private theorem Wkp.exists_wkp_two_of_forall (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) (d : ι → Wkp mu Omega p 1)
    (hd : ∀ i, HasWeakLineDerivOn mu Omega u (Wkp.value 1 (d i)) (b i)) :
    ∃ w : Wkp mu Omega p 2, Wkp.value 2 w = u ∧ Wkp.iteratedGradient 1 w =
      ∑ i, (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i)) := by
  obtain ⟨w₁, hw₁, hg₁⟩ := W1p.exists_value_eq_gradient_eq b u _ hd
  set D := ∑ i, (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i))
  -- `∇u = ∑ᵢ (∂ᵢu) eᵢ`, and each summand has weak derivative `h ↦ ⟪∇∂ᵢu, h⟫ eᵢ`
  have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient 0 w₁) D := by
    have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ =>
      (Wkp.hasWeakFDerivOn_value (d i)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b i))
    rw [Wkp.iteratedGradient_zero w₁, hg₁]
    refine (hsum.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (Wkp.value 1 (d i)),
        ae_all_iff.mpr fun i =>
          (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLp (Wkp.value 1 (d i))]
        with x hsum hcomp
      simp only [hsum, hcomp]
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i => (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i)),
        ae_all_iff.mpr fun i => (insertL (b i) 0).coeFn_compLp (Wkp.iteratedGradient 0 (d i))]
        with x hsum hcomp
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum.symm
      ext h
      rw [hcomp i, insertL_zero_apply]
      simp
  refine ⟨Wkp.mk 0 w₁ D hD, ?_, Wkp.iteratedGradient_mk 0 w₁ D hD⟩
  rw [Wkp.value_mk 0 w₁ D hD, Wkp.value_one w₁, hw₁]

/-- Elements of `W^{k+1,p}(Ω)` that are weak derivatives of `u` along an orthonormal basis assemble
into an element of `W^{k+2,p}(Ω)` with value `u`, whose highest derivative is obtained by
inserting the basis functionals in the innermost slot. -/
private theorem Wkp.exists_wkp_succ_of_forall (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) :
    ∀ (k : ℕ) (d : ι → Wkp mu Omega p (k + 1)),
      (∀ i, HasWeakLineDerivOn mu Omega u (Wkp.value (k + 1) (d i)) (b i)) →
      ∃ w : Wkp mu Omega p (k + 2), Wkp.value (k + 2) w = u ∧ Wkp.iteratedGradient (k + 1) w =
        ∑ i, (insertL (b i) k).compLp (Wkp.iteratedGradient k (d i))
  | 0, d, hd => Wkp.exists_wkp_two_of_forall b u d hd
  | k + 1, d, hd => by
      obtain ⟨w, hw, hwk⟩ := Wkp.exists_wkp_succ_of_forall b u k
        (fun i => Wkp.lowerOrder (k + 1) (d i)) fun i => by
          simpa only [← Wkp.value_succ] using hd i
      set D := ∑ i, (insertL (b i) (k + 1)).compLp (Wkp.iteratedGradient (k + 1) (d i))
      have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient (k + 1) w) D := by
        have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ =>
          (Wkp.hasWeakFDerivOn_iteratedGradient k (d i)).clm_comp (insertL (b i) k)
        rw [hwk]
        refine (hsum.congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i => (insertL (b i) k).compLp
            (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (d i))),
            ae_all_iff.mpr fun i => (insertL (b i) k).coeFn_compLp
              (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (d i)))]
            with x hsum hcomp
          simp only [hsum, hcomp]
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i =>
            (insertL (b i) (k + 1)).compLp (Wkp.iteratedGradient (k + 1) (d i)),
            ae_all_iff.mpr fun i => (insertL (b i) (k + 1)).coeFn_compLp
              (Wkp.iteratedGradient (k + 1) (d i))]
            with x hsum hcomp
          rw [hsum]
          exact Finset.sum_congr rfl fun i _ => by rw [hcomp i, insertL_succ_apply]
      refine ⟨Wkp.mk (k + 1) w D hD, ?_, Wkp.iteratedGradient_mk (k + 1) w D hD⟩
      rw [Wkp.value_mk, hw]

/-- **Sobolev functions from their directional derivatives.** If, along every vector of an
orthonormal basis, `u ∈ Lᵖ(Ω)` has a weak derivative which is the value of an element of
`W^{k,p}(Ω)`, then `u` is the value of an element of `W^{k+1,p}(Ω)`. -/
theorem Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) :
    ∀ k : ℕ, (∀ i, ∃ d : Wkp mu Omega p k,
      HasWeakLineDerivOn mu Omega u (Wkp.value k d) (b i)) →
      ∃ w : Wkp mu Omega p (k + 1), Wkp.value (k + 1) w = u
  | 0, h => by
      choose d hd using h
      obtain ⟨w, hw, -⟩ := W1p.exists_value_eq_gradient_eq b u d fun i => by
        simpa only [Wkp.value_zero] using hd i
      exact ⟨w, (Wkp.value_one w).trans hw⟩
  | k + 1, h => by
      choose d hd using h
      obtain ⟨w, hw, -⟩ := Wkp.exists_wkp_succ_of_forall b u k d hd
      exact ⟨w, hw⟩

end Assembly

/-- **The Sobolev scale by first derivatives.** A function `u ∈ Lᵖ(Ω)` is the value of an element
of `W^{k+1,p}(Ω)` exactly when, in every direction, it has a weak derivative which is the value of
an element of `W^{k,p}(Ω)`. -/
theorem Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn (k : ℕ)
    (u : Lp ℝ p (mu.restrict Omega)) :
    (∃ w : Wkp mu Omega p (k + 1), Wkp.value (k + 1) w = u) ↔
      ∀ v : E, ∃ d : Wkp mu Omega p k, HasWeakLineDerivOn mu Omega u (Wkp.value k d) v := by
  refine ⟨fun ⟨w, hw⟩ v => hw ▸ Wkp.exists_hasWeakLineDerivOn_value k w v, fun h => ?_⟩
  exact Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn (stdOrthonormalBasis ℝ E) u k
    fun i => h _

/-- A function `w` in `Lᵖ(Ω)` whose weak derivative on `Ω` in every direction `v` is the value of
an element `d v` of `W^{k,p}(Ω)` agrees almost everywhere on `Ω` with the value of an element of
`W^{k+1,p}(Ω)`. This is `TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn` for a
function representative rather than an element of `Lᵖ`. -/
theorem Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn (k : ℕ) {w : E → ℝ}
    (hw : MemLp w p (mu.restrict Omega)) (d : E → Wkp mu Omega p k)
    (hd : ∀ v, HasWeakLineDerivOn mu Omega w (Wkp.value k (d v)) v) :
    ∃ W : Wkp mu Omega p (k + 1), Wkp.value (k + 1) W =ᵐ[mu.restrict Omega] w := by
  obtain ⟨W, hW⟩ := (Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn k
    (hw.toLp w)).2 fun v => ⟨d v, (hd v).congr_ae hw.coeFn_toLp.symm⟩
  exact ⟨W, hW ▸ hw.coeFn_toLp⟩

/-! ### Second order from the components of the gradient -/

/-- **Second-order weak differentiability from directional derivatives.** Fix an orthonormal
basis `e` of `E`. If, for every pair of indices `i, j`, the scalar component `⟪∇u, eⱼ⟫` of the
weak gradient of `u ∈ W^{1,p}(Ω)` has a weak derivative in `Lᵖ(Ω)` in the direction `eᵢ`, then
`u` is the first-order part of an element of `W^{2,p}(Ω)`.

This is how a difference-quotient argument, which produces exactly these componentwise
derivatives, certifies membership in the second-order Sobolev space. -/
theorem W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn {ι : Type*} [Fintype ι]
    (u : W1p mu Omega p) (b : OrthonormalBasis ι ℝ E)
    (h : ∀ i j : ι, ∃ g : Lp ℝ p (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient u x, b j⟫_ℝ) g (b i)) :
    ∃ U : Wkp mu Omega p 2, Wkp.lowerOrder 1 U = u := by
  have hgrad : ∀ j, (fun x => ⟪W1p.gradient u x, b j⟫_ℝ) =ᵐ[mu.restrict Omega]
      (innerSL ℝ (b j)).compLp (W1p.gradient u) := fun j => by
    filter_upwards [(innerSL ℝ (b j)).coeFn_compLp (W1p.gradient u)] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm]
  -- each component `∂ⱼu = ⟪∇u, eⱼ⟫` lies in `W^{1,p}(Ω)`, so `u ∈ W^{2,p}(Ω)`
  have hcomp : ∀ j, ∃ d : Wkp mu Omega p 1,
      HasWeakLineDerivOn mu Omega (W1p.value u) (Wkp.value 1 d) (b j) := fun j => by
    obtain ⟨d, hd⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b
      ((innerSL ℝ (b j)).compLp (W1p.gradient u)) 0 fun i =>
        (h i j).imp fun _ hg => by simpa only [Wkp.value_zero] using hg.congr_ae (hgrad j)
    refine ⟨d, ?_⟩
    rw [hd]
    exact ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)).congr_ae_deriv (hgrad j)
  obtain ⟨U, hU⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (W1p.value u) 1 hcomp
  exact ⟨U, W1p.ext_value (((Wkp.value_one _).symm.trans (Wkp.value_succ 1 U).symm).trans hU)⟩

/-- **Second-order weak differentiability on a subdomain.** Let `w ∈ W^{1,p}(Ω)` and let
`V ≤ Ω` be open. Suppose that the components `⟪∇w, eⱼ⟫` of the weak gradient of `w` along an
orthonormal basis `e` have weak derivatives in `Lᵖ(Ω)` along every `eᵢ`. Then every `u ∈ W^{1,p}(V)`
whose weak gradient agrees almost everywhere on `V` with that of `w` is the first-order part of an
element of `W^{2,p}(V)`. -/
theorem W1p.exists_lowerOrder_eq_of_gradient_eq_of_hasWeakLineDerivOn {ι : Type*} [Fintype ι]
    {V : Opens E} {w : W1p mu Omega p} {u : W1p mu V p} (b : OrthonormalBasis ι ℝ E)
    (hV : V ≤ Omega)
    (hgrad : ∀ᵐ x ∂mu.restrict V, W1p.gradient w x = W1p.gradient u x)
    (h : ∀ i j : ι, ∃ g : Lp ℝ p (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient w x, b j⟫_ℝ) g (b i)) :
    ∃ U : Wkp mu V p 2, Wkp.lowerOrder 1 U = u := by
  refine W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u b fun i j => ?_
  obtain ⟨G, hG⟩ := h i j
  have hGm : MemLp G p (mu.restrict V) :=
    (Lp.memLp G).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV) le_rfl)
  refine ⟨hGm.toLp G, ((hG.mono hV).congr_ae ?_).congr_ae_deriv hGm.coeFn_toLp.symm⟩
  filter_upwards [hgrad] with x hx
  rw [hx]

/-! ### Commutativity of directional derivatives -/

/-- **Bundled directional derivatives commute.** For `u ∈ W^{k+2,p}(Ω)` and directions `v, w : E`,
differentiating in direction `w` and then `v` gives the same element of `W^{k,p}(Ω)` as
differentiating in direction `v` and then `w`. -/
theorem Wkp.lineDerivL_comm (v w : E) (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    Wkp.lineDerivL v k (Wkp.lineDerivL w (k + 1) u) =
      Wkp.lineDerivL w k (Wkp.lineDerivL v (k + 1) u) := by
  have hv := Wkp.hasWeakLineDerivOn_lineDerivL v (k + 1) u
  have hw := Wkp.hasWeakLineDerivOn_lineDerivL w (k + 1) u
  have hvw := Wkp.hasWeakLineDerivOn_lineDerivL w k (Wkp.lineDerivL v (k + 1) u)
  exact Wkp.lineDerivL_eq_of_hasWeakLineDerivOn (hv.comm hvw hw)

/-- Operator form of `TauCeti.Wkp.lineDerivL_comm`. -/
theorem Wkp.lineDerivL_comp_lineDerivL_comm (v w : E) (k : ℕ) :
    (Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := p) v k).comp (Wkp.lineDerivL w (k + 1)) =
      (Wkp.lineDerivL w k).comp (Wkp.lineDerivL v (k + 1)) :=
  ContinuousLinearMap.ext fun u => Wkp.lineDerivL_comm v w k u

/-! ### Commutativity of directional derivatives with `iteratedGradient` -/

/-- **Weak directional derivatives commute with `Wkp.iteratedGradient`.** If the value of `g` is a
weak derivative of the value of `f` in the direction `w` on `Ω`, then at every recorded order `j`
the highest weak derivative `Wkp.iteratedGradient j g` is a weak derivative of
`Wkp.iteratedGradient j f` in the direction `w`. -/
theorem Wkp.hasWeakLineDerivOn_iteratedGradient :
    ∀ (j : ℕ) {f g : Wkp mu Omega p (j + 1)} {w : E},
      HasWeakLineDerivOn mu Omega (Wkp.value (j + 1) f) (Wkp.value (j + 1) g) w →
      HasWeakLineDerivOn mu Omega (Wkp.iteratedGradient j f) (Wkp.iteratedGradient j g) w
  | 0, f, g, w, h => by
      refine hasWeakLineDerivOn_of_forall_clm_comp
        (Lp.locallyIntegrableOn _ Fact.out) (Lp.locallyIntegrableOn _ Fact.out)
        (fun z : E ↦ innerSL ℝ z) (fun y y' hy ↦ ext_inner_left ℝ fun z ↦ hy z) fun z ↦ ?_
      have hf : HasWeakLineDerivOn mu Omega (Wkp.value 1 f)
          (fun x ↦ innerSL ℝ z (Wkp.iteratedGradient 0 f x)) z := by
        simpa only [innerSL_apply_apply, real_inner_comm] using
          (Wkp.hasWeakFDerivOn_value f).hasWeakLineDerivOn z
      have hg : HasWeakLineDerivOn mu Omega (Wkp.value 1 g)
          (fun x ↦ innerSL ℝ z (Wkp.iteratedGradient 0 g x)) z := by
        simpa only [innerSL_apply_apply, real_inner_comm] using
          (Wkp.hasWeakFDerivOn_value g).hasWeakLineDerivOn z
      exact h.comm hg hf
  | j + 1, f, g, w, h => by
      have ih := Wkp.hasWeakLineDerivOn_iteratedGradient j
        (f := Wkp.lowerOrder (j + 1) f) (g := Wkp.lowerOrder (j + 1) g)
        (by simpa only [Wkp.value_succ] using h)
      refine hasWeakLineDerivOn_of_forall_clm_comp
        (Lp.locallyIntegrableOn _ Fact.out) (Lp.locallyIntegrableOn _ Fact.out)
        (fun z : E ↦ ContinuousLinearMap.apply ℝ (IteratedGradient E j) z)
        (fun A B hAB ↦ ContinuousLinearMap.ext hAB) fun z ↦ ?_
      exact ih.comm ((Wkp.hasWeakFDerivOn_iteratedGradient j g).hasWeakLineDerivOn z)
        ((Wkp.hasWeakFDerivOn_iteratedGradient j f).hasWeakLineDerivOn z)

/-- **Top weak derivative of a directional derivative.** Because weak derivatives commute, the
highest weak derivative of `Wkp.lineDerivL v (j + 1) u` is obtained by evaluating the outermost
direction slot of `Wkp.iteratedGradient (j + 1) u` at `v`. -/
theorem Wkp.iteratedGradient_lineDerivL (v : E) (j : ℕ) (u : Wkp mu Omega p (j + 2)) :
    Wkp.iteratedGradient j (Wkp.lineDerivL v (j + 1) u) =
      (ContinuousLinearMap.apply ℝ (IteratedGradient E j) v).compLp
        (Wkp.iteratedGradient (j + 1) u) := by
  have h1 : HasWeakLineDerivOn mu Omega
      (Wkp.iteratedGradient j (Wkp.lowerOrder (j + 1) u))
      (Wkp.iteratedGradient j (Wkp.lineDerivL v (j + 1) u)) v :=
    Wkp.hasWeakLineDerivOn_iteratedGradient j (f := Wkp.lowerOrder (j + 1) u)
      (by simpa only [Wkp.value_succ] using Wkp.hasWeakLineDerivOn_lineDerivL v (j + 1) u)
  have h2 := (Wkp.hasWeakFDerivOn_iteratedGradient j u).hasWeakLineDerivOn v
  apply Lp.ext
  refine (h1.ae_eq h2).trans (Filter.EventuallyEq.symm ?_)
  exact (ContinuousLinearMap.apply ℝ (IteratedGradient E j) v).coeFn_compLp _

/-- Almost-everywhere pointwise form of `TauCeti.Wkp.iteratedGradient_lineDerivL`. -/
theorem Wkp.iteratedGradient_lineDerivL_ae (v : E) (j : ℕ) (u : Wkp mu Omega p (j + 2)) :
    ∀ᵐ x ∂mu.restrict Omega,
      Wkp.iteratedGradient j (Wkp.lineDerivL v (j + 1) u) x =
        Wkp.iteratedGradient (j + 1) u x v := by
  rw [Wkp.iteratedGradient_lineDerivL]
  filter_upwards [(ContinuousLinearMap.apply ℝ (IteratedGradient E j) v).coeFn_compLp
    (Wkp.iteratedGradient (j + 1) u)] with x hx
  rw [hx, ContinuousLinearMap.apply_apply]

/-! ### Symmetry of the weak Hessian -/

/-! ### Componentwise and graph-norm bounds -/

/-- Componentwise `Lᵖ` bound at order zero: `‖∂_v u‖_{Lᵖ} ≤ ‖v‖ ‖∇u‖_{Lᵖ}`. -/
theorem Wkp.norm_lineDerivL_zero_apply_le (v : E) (u : Wkp mu Omega p 1) :
    ‖Wkp.lineDerivL v 0 u‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient 0 u‖ := by
  rw [Wkp.lineDerivL_zero_apply]
  exact ((innerSL ℝ v).norm_compLp_le _).trans_eq (by rw [innerSL_apply_norm])

/-- Componentwise `Lᵖ` bound on the highest weak derivative of `lineDerivL v (j + 1) u`. -/
theorem Wkp.norm_iteratedGradient_lineDerivL_le (v : E) (j : ℕ) (u : Wkp mu Omega p (j + 2)) :
    ‖Wkp.iteratedGradient j (Wkp.lineDerivL v (j + 1) u)‖ ≤
      ‖v‖ * ‖Wkp.iteratedGradient (j + 1) u‖ := by
  rw [Wkp.iteratedGradient_lineDerivL]
  have hv : ‖ContinuousLinearMap.apply ℝ (IteratedGradient E j) v‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun G =>
      (G.le_opNorm v).trans_eq (mul_comm _ _)
  exact ((ContinuousLinearMap.apply ℝ (IteratedGradient E j) v).norm_compLp_le _).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

/-! ### Second derivatives from the normal and the tangential ones -/

end TauCeti
