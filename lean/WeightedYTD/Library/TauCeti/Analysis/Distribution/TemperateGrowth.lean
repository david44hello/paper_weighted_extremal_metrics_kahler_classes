/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.TemperateGrowth of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Sign
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Equiv

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Derivatives of functions of temperate growth

A smooth function whose iterated derivatives are all bounded — or even only those of positive order,
by the mean value theorem — has temperate growth. Typical examples
are smooth functions which outside a ball agree with a homogeneous function of degree at most `0`,
and diffeomorphisms whose derivatives of positive order are bounded.
So does a smooth function satisfying symbol estimates
`‖D^k f(x)‖ ≤ C_k (1 + ‖x‖ ^ 2) ^ ((m - k) / 2)` of some real order `m`, and the rescaled
Bessel potential `x ↦ (1 + ‖c • x‖ ^ 2) ^ r`, together with its multiples
`x ↦ (a ‖x‖ ^ 2 + c) ^ r` for `0 ≤ a` and `0 < c`. On a real inner product space, so does the
logarithm `x ↦ log (1 + ‖x‖ ^ 2)` of the squared Japanese bracket, which enters the complex powers
of the Japanese bracket. So does the exponential `y ↦ exp(i ⟪y, ξ⟫)` of an angular frequency
`ξ`, which therefore defines a tempered distribution.
On the real line, so do the functions `x ↦ 1 / (x ± iε)` for `ε ≠ 0`, products of the
coordinate `x ∓ iε` with `(x² + ε²)⁻¹`.

The derivative `Df` of a function `f` of temperate growth has temperate growth, since the iterated
derivatives of `Df` are those of `f` shifted by one order. So does each directional derivative
`x ↦ Df(x) v`. These are the coefficients that appear when the Leibniz rule is applied to the
product of a Schwartz function or a tempered distribution with `f`. Applying a fixed continuous
linear map `L` to the values, for instance taking coordinates of a matrix-valued `f`, also
preserves temperate growth.

On a finite-dimensional space the determinant is a polynomial in the matrix entries, so it has
temperate growth, and so does the Jacobian determinant `x ↦ det Df(x)`. The absolute value of a
real function of temperate growth without zeros has temperate growth: on the connected space `E`
the function has constant sign. These give the Jacobian factor `|det Dφ⁻¹|` of a change of
variables `φ` of Schwartz functions.

When the derivatives of positive order of `φ⁻¹` are bounded, so are all derivatives of the
Jacobian factor `|det Dφ⁻¹|`. This is an input of the Sobolev estimates for changes of variables
in `TauCeti.Analysis.Sobolev.BesselPotential.ChangeOfVariables`.

If `g ∘ f = id` and `g` has temperate growth, then `‖x‖` is
bounded by a polynomial in `‖f x‖`, the growth condition of Mathlib's `SchwartzMap.compCLM`.

A smooth map between arbitrary real normed spaces that is affine outside a compact set has
uniformly bounded derivatives of every positive order and temperate growth. Its order-zero values
need not be bounded. A measure of temperate growth is finite on compact sets, and on a
finite-dimensional space it integrates a positive weight `w ≤ 1` such that `w` and `1 / w` both
have temperate growth.

## Main results

* `ContDiff.exists_bound_iteratedFDeriv_pos_and_hasTemperateGrowth_of_eqOn_affine`:
  smooth maps affine outside a compact set have bounded positive derivatives and temperate growth.

* `Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le`: bounded derivatives give temperate
  growth.
* `Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_of_pos`: bounded positive-order derivatives
  give temperate growth.
* `Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow`: symbol estimates
  give temperate growth.
* `TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow`: the complex-valued Bessel potential
  `x ↦ (1 + ‖x‖ ^ 2) ^ r` has temperate growth.
* `Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow`,
  `Function.hasTemperateGrowth_one_add_norm_sub_sq_rpow`: rescaled and translated Bessel potentials
  have temperate growth.
* `TauCeti.hasTemperateGrowth_mul_norm_sq_add_rpow`: so does `x ↦ (a ‖x‖ ^ 2 + c) ^ r` for
  `0 ≤ a` and `0 < c`.
* `Function.hasTemperateGrowth_log_one_add_norm_sq`: `x ↦ log (1 + ‖x‖ ^ 2)` has temperate growth.
* `Function.hasTemperateGrowth_norm_sub_pow`: `y ↦ ‖x - y‖ ^ (2N)` has temperate growth.
* `Function.hasTemperateGrowth_inv_add_mul_I`, `Function.hasTemperateGrowth_inv_sub_mul_I`:
  `x ↦ 1 / (x ± iε)` on the real line has temperate growth for `ε ≠ 0`.
* `Function.HasTemperateGrowth.fderiv`: `Df` has temperate growth.
* `Function.HasTemperateGrowth.fderiv_apply`: `x ↦ Df(x) v` has temperate growth.
* `Function.HasTemperateGrowth.continuousLinearMap_comp`: `L ∘ f` has temperate growth for a
  continuous linear map `L`.
* `Function.HasTemperateGrowth.basis_repr`: the coordinates of `f` in a finite basis have temperate
  growth.
* `Function.HasTemperateGrowth.basis_repr_fderiv_apply`: so do the coordinates of `Df(x) v` in a
  basis.
* `Function.HasTemperateGrowth.prod`: finite products of functions of temperate growth.
* `Function.HasTemperateGrowth.mvPolynomial_eval`: a polynomial expression in functions of
  temperate growth has temperate growth.
* `Function.HasTemperateGrowth.mvPolynomial_eval_basis_repr`: so does a polynomial in the
  coordinates of a finite basis.
* `ContinuousLinearEquiv.hasTemperateGrowth_comp_iff`: precomposing with a continuous linear
  equivalence preserves and reflects temperate growth.
* `ContinuousLinearMap.hasTemperateGrowth_det`, `Function.HasTemperateGrowth.det_fderiv`: the
  determinant and the Jacobian determinant have temperate growth.
* `Function.HasTemperateGrowth.abs`: `|f|` has temperate growth if `f` has no zeros.
* `Function.HasTemperateGrowth.abs_det_fderiv_symm`: the Jacobian factor `|det Dφ⁻¹|` of a
  bijection `φ` such that `φ` and `φ⁻¹` have temperate growth.
* `Function.HasTemperateGrowth.exists_norm_iteratedFDeriv_abs_det_fderiv_symm_le`: the Jacobian
  factor `|det Dφ⁻¹|` has a bounded derivative of order `n` when those of `φ⁻¹` of orders `1` to
  `n + 1` are bounded.
* `Function.HasTemperateGrowth.exists_norm_le_of_leftInverse`: a polynomial lower bound for
  `‖f x‖` from a left inverse of temperate growth.
* `MeasureTheory.Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts`: a measure of temperate
  growth is finite on compact sets.
* `MeasureTheory.Measure.HasTemperateGrowth.exists_integrable_hasTemperateGrowth`: a measure of
  temperate growth integrates a positive weight `w ≤ 1` with `w` and `1 / w` of temperate growth.
-/

public section

open scoped ContDiff

namespace Function.HasTemperateGrowth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- The derivative of a function of temperate growth has temperate growth. -/
theorem fderiv (hf : f.HasTemperateGrowth) : (fderiv ℝ f).HasTemperateGrowth := by
  refine ⟨hf.1.fderiv_right le_rfl, fun n ↦ ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 (n + 1)
  exact ⟨k, C, fun x ↦ by simpa only [norm_iteratedFDeriv_fderiv] using h x⟩

/-- A directional derivative `x ↦ Df(x) v` of a function of temperate growth has temperate
growth. -/
theorem fderiv_apply (hf : f.HasTemperateGrowth) (v : E) :
    (fun x ↦ _root_.fderiv ℝ f x v).HasTemperateGrowth :=
  (ContinuousLinearMap.apply ℝ F v).hasTemperateGrowth.comp hf.fderiv

end Function.HasTemperateGrowth

open _root_.MeasureTheory

/-- A measure of temperate growth is finite on compact sets: `(1 + ‖x‖) ^ (-n)` is integrable and
bounded below by a positive constant on any bounded set. -/
theorem MeasureTheory.Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
    [h : μ.HasTemperateGrowth] : IsFiniteMeasureOnCompacts μ := by
  obtain ⟨n, hn⟩ := h.exists_integrable
  refine ⟨fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hε : 0 < (1 + max R 0) ^ (-(n : ℝ)) := by positivity
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (hn.measure_norm_ge_lt_top hε)
  have hx' : ‖x‖ ≤ max R 0 := by simpa using (hR hx).trans (le_max_left R 0)
  rw [Set.mem_ofPred_eq, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)

