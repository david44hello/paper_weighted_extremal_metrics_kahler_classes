/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.W1p.Zero of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The Sobolev space `W^{1,p}_0(Ω)`

This file builds `W^{1,p}_0(Ω)`, the closure of the test functions `C_c^∞(Ω)` inside the weak
Sobolev space `W^{1,p}(Ω)` of `TauCeti/Analysis/Sobolev/W1p/Basic.lean`. Meyers--Serrin density
is not proved here.

## Test functions as Sobolev functions

The embedding `C_c^∞(Ω) → W^{1,p}(Ω)` sends `φ` to the value-gradient jet `(φ, ∇φ)`, where `∇`
is Mathlib's `gradient`, the Riesz representative of the Fréchet derivative. Two things have to be
checked, and both are easy for a test function: the jet is `Lᵖ`, because `φ` and `∇φ` are
continuous with compact support; and the weak-derivative identity holds, because `∇φ` represents
the *classical* derivative, which is a weak derivative by
`TauCeti.hasWeakFDerivOn_of_differentiableOn`. The embedding is linear
(`TauCeti.W1p.ofTestFunctionₗ`), which is what makes its range a subspace.

## Why the closure, and why not all of `W^{1,p}(Ω)`

`W^{1,p}_0(Ω)` is defined as `TauCeti.w1p0Submodule`, the topological closure of that range. It is
the Sobolev-space stand-in for the homogeneous Dirichlet boundary condition `u|_{∂Ω} = 0`: no
boundary regularity of `Ω` is assumed, and no trace operator is needed to state it. The
distinction from `W^{1,p}(Ω)` is real: for example, the Poincaré inequality holds on this closed
subspace under a suitable geometric hypothesis but not on all of `W^{1,p}(Ω)`.

## Main declarations

* `TauCeti.W1p.ofTestFunctionₗ` and `TauCeti.W1p.ofTestFunctionₗ_injective`: the linear embedding
  `C_c^∞(Ω) → W^{1,p}(Ω)`, and its injectivity.
* `TauCeti.W1p.norm_sq_ofTestFunctionₗ_top_le`: on the whole space, the squared `W^{1,2}` norm of
  a finite family of test functions is at most the integral of their squared values and gradients.
* `TauCeti.W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub_of_norm_le`:
  rescaling a bounded sequence of test functions, separated in `L^q(Ω)`, into the unit ball of
  `W^{1,p}(Ω)`.
* `TauCeti.w1p0Submodule` and `TauCeti.W1p0`: the space `W^{1,p}_0(Ω)`, complete for the graph
  norm.
* `TauCeti.W1p0.valueL`, `TauCeti.W1p0.valueL_injective` and `TauCeti.W1p0.norm_valueL_le_one`:
  the canonical continuous value map into `Lᵖ(Ω)`, its injectivity, and its operator norm at most
  one.
* `TauCeti.W1p0.aestronglyMeasurable_value` and `TauCeti.W1p0.aestronglyMeasurable_gradient`: the
  values and the gradients of an almost everywhere strongly measurable family in `W^{1,p}_0(Ω)`
  are almost everywhere strongly measurable families in `Lᵖ(Ω)`.
* `TauCeti.W1p0.denseRange_valueL_two`: test functions make the value map from
  `W^{1,2}_0(Ω)` dense in `L²(Ω)`, and `TauCeti.W1p0.valueL_ne_zero`: on a nonempty `Ω` the value
  map is nonzero for every `p`.
* `TauCeti.w1p0Submodule_subset_of_isClosed`: a closed set containing every test-function jet
  contains `W^{1,p}_0(Ω)`, which is how a property is extended from test functions to the whole
  space.
* `TauCeti.W1p.w1p0Submodule_le_ker_of_ae_mem_frontier`: a bounded operator into `L^q` of a
  measure carried by `frontier Ω` that sends every function continuous up to the boundary to its
  restriction vanishes on `W^{1,p}_0(Ω)`; this is how every trace operator kills `W^{1,p}_0(Ω)`.
* `TauCeti.mem_w1p0Submodule_iff_exists_seq_tendsto`: the elements of `W^{1,p}_0(Ω)` are exactly
  the graph-norm limits of sequences of test-function jets.
* `TauCeti.W1p.ofExponentLE_mem_w1p0Submodule` and `TauCeti.W1p0.ofExponentLEL`: on a set of
  finite measure and for `p ≤ q`, lowering the exponent maps `W^{1,q}_0(Ω)` into `W^{1,p}_0(Ω)`,
  as a continuous linear inclusion whose underlying `W^{1,p}(Ω)` function is
  `TauCeti.W1p.ofExponentLE` of the original one (`TauCeti.W1p0.coe_ofExponentLEL`).
* `TauCeti.W1p0.instNormedAddCommGroup` and `TauCeti.W1p0.instInnerProductSpace`: shortcut
  instances for the normed group structure of `W^{1,p}_0(Ω)` and the Hilbert space structure of
  `W^{1,2}_0(Ω)`. They are `local`: a file that needs them registers them.

## References

L. C. Evans, *Partial Differential Equations*, Section 5.2.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-! ### Test functions as Sobolev functions -/

omit [Fact (1 ≤ p)] in
private theorem hasWeakFDerivOn_testFunctionLp (phi : 𝓓(Omega, ℝ)) :
    HasWeakFDerivOn mu Omega (testFunctionLp (mu := mu) p phi)
      fun x => innerSL ℝ (gradientTestFunctionLp (mu := mu) p phi x) := by
  refine ((hasWeakFDerivOn_testFunction (μ := mu) phi).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [testFunctionLp_apply_ae (mu := mu) p phi] with x hx using hx.symm
  · filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p phi] with x hx
    rw [hx]

/-- **The test functions inside `W^{1,p}(Ω)`**: the linear embedding sending `φ ∈ C_c^∞(Ω)` to the
value-gradient jet `(φ, ∇φ)`. Linearity is what makes the range a subspace, hence its closure
`TauCeti.w1p0Submodule` a subspace too. -/
def W1p.ofTestFunctionₗ (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] : 𝓓(Omega, ℝ) →ₗ[ℝ] W1p mu Omega p where
  toFun phi := W1p.mk (testFunctionLp p phi) (gradientTestFunctionLp p phi)
    (hasWeakFDerivOn_testFunctionLp phi)
  map_add' phi psi := by
    apply W1p.ext <;>
      simp only [map_add] <;> simp
  map_smul' c phi := by
    apply W1p.ext <;>
      simp only [map_smul] <;> simp

@[simp]
theorem W1p.value_ofTestFunctionₗ (phi : 𝓓(Omega, ℝ)) :
    W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) = testFunctionLp p phi :=
  W1p.value_mk _ _ _

/-- The value of an embedded test function agrees almost everywhere on `Ω` with the test
function itself. -/
theorem W1p.value_ofTestFunctionₗ_ae (phi : 𝓓(Omega, ℝ)) :
    W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) =ᵐ[mu.restrict Omega] phi := by
  rw [W1p.value_ofTestFunctionₗ]
  exact testFunctionLp_apply_ae p phi

@[simp]
theorem W1p.gradient_ofTestFunctionₗ (phi : 𝓓(Omega, ℝ)) :
    W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi) = gradientTestFunctionLp p phi :=
  W1p.gradient_mk _ _ _

/-! ### The space `W^{1,p}_0(Ω)` -/

/-- **The closed subspace `W^{1,p}_0(Ω)` of `W^{1,p}(Ω)`**: the closure of the test functions
`C_c^∞(Ω)`, the Sobolev formulation of the homogeneous Dirichlet boundary condition. No
regularity, and no boundedness, of `Ω` is assumed. -/
def w1p0Submodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] : ClosedSubmodule ℝ (W1p mu Omega p) :=
  (LinearMap.range (W1p.ofTestFunctionₗ mu Omega p)).closure

/-- `W^{1,p}_0(Ω)` is the closure of the set of test-function jets. -/
theorem coe_w1p0Submodule :
    (w1p0Submodule mu Omega p : Set (W1p mu Omega p)) =
      closure (Set.range (W1p.ofTestFunctionₗ mu Omega p)) := by
  rw [w1p0Submodule, Submodule.coe_closure, LinearMap.coe_range]

/-- A test function, viewed in `W^{1,p}(Ω)`, lies in `W^{1,p}_0(Ω)`. -/
theorem W1p.ofTestFunctionₗ_mem_w1p0Submodule (phi : 𝓓(Omega, ℝ)) :
    W1p.ofTestFunctionₗ mu Omega p phi ∈ w1p0Submodule mu Omega p :=
  Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨phi, rfl⟩)

/-- **Minimality of the closure**: a closed set containing every test-function jet contains all
of `W^{1,p}_0(Ω)`. -/
theorem w1p0Submodule_subset_of_isClosed {s : Set (W1p mu Omega p)} (hs : IsClosed s)
    (h : ∀ phi, W1p.ofTestFunctionₗ mu Omega p phi ∈ s) :
    (w1p0Submodule mu Omega p : Set (W1p mu Omega p)) ⊆ s := by
  rw [coe_w1p0Submodule]
  exact closure_minimal (by rintro _ ⟨phi, rfl⟩; exact h phi) hs

/-- **The Sobolev space `W^{1,p}_0(Ω)`**, the closure of `C_c^∞(Ω)` in `W^{1,p}(Ω)`. -/
abbrev W1p0 (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] := (w1p0Submodule mu Omega p).toSubmodule

/-- Shortcut instance for the norm `W^{1,p}_0(Ω)` inherits through the two nested Sobolev
subspaces; instance search does not find it on its own. -/
noncomputable instance instSeminormedAddCommGroupW1p0 :
    SeminormedAddCommGroup (W1p0 mu Omega p) := inferInstance

/-- Shortcut instance for the scalar action `W^{1,p}_0(Ω)` inherits through the two nested
Sobolev subspaces. -/
noncomputable instance instNormedSpaceW1p0 : NormedSpace ℝ (W1p0 mu Omega p) := inferInstance

/-- **The canonical value map of `W^{1,p}_0(Ω)`**, the value component of the Sobolev jet read
off a zero-boundary function, as a continuous linear map into `Lᵖ(Ω)`. -/
def W1p0.valueL : W1p0 mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  W1p.value.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL

@[simp]
theorem W1p0.valueL_apply (u : W1p0 mu Omega p) :
    W1p0.valueL u = W1p.value (u : W1p mu Omega p) :=
  by simp [W1p0.valueL]

/-! ### Lowering the exponent on a set of finite measure

On a set of finite measure, `W^{1,q}(Ω) ⊆ W^{1,p}(Ω)` for `p ≤ q` (`TauCeti.W1p.ofExponentLEL`), and
this inclusion respects the homogeneous Dirichlet condition: a test function's jet in `W^{1,q}(Ω)`
is sent to its jet in `W^{1,p}(Ω)`, and `W^{1,p}_0(Ω)` is closed, so the closure of the test
functions in the stronger norm lands in their closure in the weaker one. -/

/-! ### Shortcut instances for the Hilbert space `W^{1,2}_0(Ω)`

The instances below are `local`, so they take part in instance search only in a file that
registers them with `attribute [local instance]`. -/

/-- Shortcut instance for the normed group structure of `W^{1,p}_0(Ω)`, the separated form of
`instSeminormedAddCommGroupW1p0`. Instance search finds this structure when the measure and the
open set are known, but it can time out while they are still metavariables, as happens when an
argument of an abstract Hilbert space lemma is elaborated. -/
noncomputable local instance W1p0.instNormedAddCommGroup :
    NormedAddCommGroup (W1p0 mu Omega p) := inferInstance

/-- Shortcut instance for the Hilbert space structure of `W^{1,2}_0(Ω)`, inherited from the `L²`
jet space through the two nested closed subspaces. A file that applies abstract Hilbert space
results to `W^{1,2}_0(Ω)` registers it together with `W1p0.instNormedAddCommGroup`. -/
noncomputable local instance W1p0.instInnerProductSpace :
    InnerProductSpace ℝ (W1p0 mu Omega 2) := inferInstance

end TauCeti
