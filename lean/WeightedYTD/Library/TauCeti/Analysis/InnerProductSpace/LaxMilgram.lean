/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.InnerProductSpace.LaxMilgram of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Existence and uniqueness form of Lax--Milgram

Mathlib's Lax--Milgram theorem is packaged over `ℝ` as
`IsCoercive.continuousLinearEquivOfBilin`: a coercive continuous bilinear form
`B : V →L[ℝ] V →L[ℝ] ℝ` induces a continuous linear equivalence `V ≃L[ℝ] V` sending
`u` to the Riesz representative of the functional `v ↦ B u v`.

The variational formulation of coercive equations uses the corresponding solution API:
given a forcing functional `ℓ`, there is a unique `u` satisfying `B u v = ℓ v` for every test
vector `v`. This file records that existence/uniqueness form, both for forcing represented by a
vector `F` (`ℓ = ⟪F, ·⟫`) and for an arbitrary continuous linear functional, first for Mathlib's
real `IsCoercive` predicate and then over any `RCLike` scalar field `𝕜` for bounded sesquilinear
forms `B : V →L⋆[𝕜] V →L[𝕜] 𝕜` whose Fréchet--Riesz operator `continuousLinearMapOfBilin B` is a
unit (in particular, coercive forms satisfying `c * ‖u‖ ^ 2 ≤ re (B u u)` for `0 < c`, by
`InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive`, and real `IsCoercive` forms via
`IsCoercive.isUnit_continuousLinearMapOfBilin`).

Parameterizing the constructions by the proposition `IsUnit (continuousLinearMapOfBilin B)` keeps
them independent of any coercivity constant and provides a single canonical forcing API shared by
both real variational spectral/semigroup theory and complex/real closed-form representation:
* `InnerProductSpace.continuousLinearEquivOfBilin`: the Lax--Milgram equivalence `V ≃L[𝕜] V`,
  whose inverse has operator norm at most `c⁻¹` whenever
  `c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖`;
* `InnerProductSpace.solutionOfFunctional`: the conjugate-linear dual-forcing solution map
  `StrongDual 𝕜 V →L⋆[𝕜] V` of norm at most `c⁻¹` solving `B u v = ℓ v`;
* `InnerProductSpace.formSolutionMap` and `InnerProductSpace.formSolutionOperator`: for a
  continuous linear map `j : V →L[𝕜] H` into a seminormed inner-product space `H`, the `𝕜`-linear
  `H`-forcing map `H →L[𝕜] V` solving `B u v = ⟪h, j v⟫_𝕜`, which has dense range on a Hilbert
  space `H` whenever `j` is injective, and the induced bounded operator
  `j ∘ formSolutionMap : H →L[𝕜] H`, which is compact when `j` is compact, symmetric (and
  self-adjoint when `H` is a Hilbert space) when `B` is Hermitian, has nonnegative real quadratic
  form when `0 ≤ re (B u u)` (so `1 + S` is a unit on a Hilbert space `H`), has dense range on a
  Hilbert space `H` whenever `j` is injective with dense range, and under diagonal nondegeneracy
  `∀ u, B u u = 0 → u = 0` has kernel `(range j)ᗮ`, is nonzero when `j ≠ 0` and injective when `j`
  has dense range (on normed `H`), and has dense range on a Hilbert space `H`.

At `𝕜 = ℝ`, `IsCoercive.isUnit_continuousLinearMapOfBilin`,
`IsCoercive.eq_zero_of_apply_self_eq_zero`, `IsCoercive.continuousLinearEquivOfBilin_eq`, and
`IsCoercive.solutionOfFunctional_eq` bridge Mathlib's real `IsCoercive` API with the `RCLike`
constructions.

## Main declarations

* `TauCeti.isCoercive_innerSL`: the inner product of a real inner product space is coercive, so
  that the variational theory applies to `⟪u, v⟫_V = κ ⟪J u, J v⟫`.
* `IsCoercive.solutionOfInner`, `IsCoercive.solutionOfFunctional`: real Lax--Milgram solution
  maps and uniqueness theorems.
* `InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive` and
  `InnerProductSpace.mul_norm_le_norm_continuousLinearMapOfBilin`: coercivity yields invertibility
  and a lower norm bound for `continuousLinearMapOfBilin B`.
* `InnerProductSpace.continuousLinearEquivOfBilin`: the `RCLike` Lax--Milgram equivalence for an
  invertible sesquilinear form.
* `InnerProductSpace.solutionOfFunctional`: conjugate-linear dual-forcing solution map over
  `RCLike` scalars, with norm bound `c⁻¹` under a lower norm bound `c * ‖u‖ ≤ ‖B♯ u‖`.
* `InnerProductSpace.formSolutionMap` and `InnerProductSpace.formSolutionOperator`: canonical
  `𝕜`-linear `H`-forcing solution map and induced operator on `H`, with norm bounds, compactness
  under compact `j`, Hermitian symmetry, nonnegativity of the real part of its quadratic form
  (positivity for Hermitian forms),
  kernel characterization `(range j)ᗮ`, nonvanishing and injectivity on normed `H`, and
  self-adjointness, dense range, and invertibility of `1 + S` on a Hilbert space `H`, where
  the solution map factors as `B♯⁻¹ ∘ j†` (`InnerProductSpace.formSolutionMap_eq_comp_adjoint`).

## References

* P. D. Lax and A. N. Milgram, *Parabolic equations*, Contributions to the Theory of Partial
  Differential Equations, Annals of Mathematics Studies **33** (1954), 167--190.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace IsCoercive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The solution supplied by Lax--Milgram for a represented forcing functional.

For `F : V`, `solutionOfInner hB F` is the unique vector `u` satisfying
`B u v = ⟪F, v⟫` for every `v`. -/
def solutionOfInner (hB : IsCoercive B) (F : V) : V :=
  hB.continuousLinearEquivOfBilin.symm F

/-- The represented-forcing solution is the inverse Lax--Milgram operator. -/
theorem solutionOfInner_def (hB : IsCoercive B) (F : V) :
    solutionOfInner hB F = hB.continuousLinearEquivOfBilin.symm F :=
  (rfl)

/-- Applying the Lax--Milgram equivalence to the represented-forcing solution returns the
forcing vector. -/
@[simp]
theorem continuousLinearEquivOfBilin_solutionOfInner (hB : IsCoercive B) (F : V) :
    hB.continuousLinearEquivOfBilin (solutionOfInner hB F) = F := by
  simp [solutionOfInner_def]

/-- The Lax--Milgram solution satisfies the variational equation. -/
@[simp]
theorem apply_solutionOfInner_eq_inner (hB : IsCoercive B) (F v : V) :
    B (solutionOfInner hB F) v = ⟪F, v⟫_ℝ := by
  rw [← hB.continuousLinearEquivOfBilin_apply, continuousLinearEquivOfBilin_solutionOfInner]

/-- A vector satisfying the represented variational equation is the Lax--Milgram solution. -/
theorem eq_solutionOfInner (hB : IsCoercive B) {F u : V} (hu : ∀ v : V, B u v = ⟪F, v⟫_ℝ) :
    u = solutionOfInner hB F := by
  rw [solutionOfInner_def, ContinuousLinearEquiv.eq_symm_apply]
  exact (hB.unique_continuousLinearEquivOfBilin fun v => (hu v).symm).symm

/-- The Lax--Milgram solution map on continuous linear functionals, as a continuous linear map.

It sends `ℓ` to the unique vector `u` satisfying `B u v = ℓ v` for every `v`: this is
`solutionOfInner` applied to the Fréchet--Riesz representative of `ℓ`. -/
def solutionOfFunctional (hB : IsCoercive B) : StrongDual ℝ V →L[ℝ] V :=
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The functional solution is obtained by solving against the Fréchet--Riesz representative. -/
theorem solutionOfFunctional_apply (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    solutionOfFunctional hB ℓ =
      solutionOfInner hB ((InnerProductSpace.toDual ℝ V).symm ℓ) :=
  (rfl)

/-- The Lax--Milgram solution for a continuous linear functional satisfies the variational
equation. -/
@[simp]
theorem apply_solutionOfFunctional_eq (hB : IsCoercive B) (ℓ : StrongDual ℝ V) (v : V) :
    B (solutionOfFunctional hB ℓ) v = ℓ v := by
  rw [solutionOfFunctional_apply, apply_solutionOfInner_eq_inner,
    InnerProductSpace.toDual_symm_apply]

/-- A vector satisfying the variational equation for a continuous linear functional is the
Lax--Milgram solution for that functional. -/
theorem eq_solutionOfFunctional (hB : IsCoercive B) {ℓ : StrongDual ℝ V} {u : V}
    (hu : ∀ v : V, B u v = ℓ v) :
    u = solutionOfFunctional hB ℓ := by
  rw [solutionOfFunctional_apply]
  exact eq_solutionOfInner hB fun v => by rw [hu, InnerProductSpace.toDual_symm_apply]

/-- Lax--Milgram as an existence-and-uniqueness theorem for arbitrary continuous linear
functionals. -/
theorem existsUnique_forall_eq (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    ∃! u : V, ∀ v : V, B u v = ℓ v :=
  ⟨solutionOfFunctional hB ℓ, apply_solutionOfFunctional_eq hB ℓ,
    fun _ hu => eq_solutionOfFunctional hB hu⟩

end IsCoercive

/-! ### Sesquilinear Lax--Milgram over `RCLike` scalars -/

/-! ### Compatibility of the real and `RCLike` Lax--Milgram APIs -/

