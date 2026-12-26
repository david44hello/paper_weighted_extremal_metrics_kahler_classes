/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.EnergyForm.Linearity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Linearity of pointwise PDE energy integrands

The divergence-form energy integrand
`energyIntegrand A b c` is linear in the coefficient triple `(A, b, c)`.  This file records
that bookkeeping as bundled continuous-bilinear-map equalities and as pointwise evaluation
lemmas.

The weak energy form is an integral of `energyIntegrand (a x) (b x) (c x)`, so this API lets
bounded perturbations and decompositions into principal, drift, and mass pieces be rewritten
before applying the boundedness and Gårding estimates.

## Main declarations

* `TauCeti.PDE.energyIntegrand_add`, `TauCeti.PDE.energyIntegrand_smul`,
  `TauCeti.PDE.energyIntegrand_neg`, and `TauCeti.PDE.energyIntegrand_sub`: bundled
  coefficient-linearity of the pointwise energy integrand.
* `TauCeti.PDE.energyIntegrand_principal_add_lowerOrder` and
  `TauCeti.PDE.energyIntegrand_principal_drift_mass`: decomposition into the principal,
  drift, and mass pieces.
* `TauCeti.PDE.energyIntegrand_add_apply`, `TauCeti.PDE.energyIntegrand_neg_apply`,
  `TauCeti.PDE.energyIntegrand_sub_apply`, and `TauCeti.PDE.energyIntegrand_smul_apply`:
  pointwise evaluation forms of coefficient linearity.
* `TauCeti.PDE.energyIntegrand_eq_one_zero_baseMass_add_perturbation` and its `_apply`
  form: shifted-Laplacian-plus-residual decomposition with a chosen base mass.
-/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {n : Type*} [Fintype n]

variable (A B : Matrix n n ℝ) (b d : EuclideanSpace ℝ n) (c e m r : ℝ)
variable (U V : ℝ × EuclideanSpace ℝ n)

/-- The pointwise energy integrand is additive in its coefficient triple. -/
@[simp]
lemma energyIntegrand_add :
    energyIntegrand (A + B) (b + d) (c + e) =
      energyIntegrand A b c + energyIntegrand B d e := by
  apply ContinuousLinearMap.ext
  intro U
  apply ContinuousLinearMap.ext
  intro V
  simp [energyIntegrand_apply, driftForm_apply, massForm_apply, inner_add_left]
  ring_nf

/-- Pointwise evaluation form of `energyIntegrand_add`. -/
lemma energyIntegrand_add_apply :
    energyIntegrand (A + B) (b + d) (c + e) U V =
      energyIntegrand A b c U V + energyIntegrand B d e U V := by
  simp

/-- The pointwise energy integrand is homogeneous in its coefficient triple. -/
@[simp]
lemma energyIntegrand_smul :
    energyIntegrand (r • A) (r • b) (r * c) = r • energyIntegrand A b c := by
  apply ContinuousLinearMap.ext
  intro U
  apply ContinuousLinearMap.ext
  intro V
  simp [energyIntegrand_apply, driftForm_apply, massForm_apply, inner_smul_left, smul_eq_mul]
  ring

/-- Pointwise evaluation form of `energyIntegrand_smul`. -/
lemma energyIntegrand_smul_apply :
    energyIntegrand (r • A) (r • b) (r * c) U V = r * energyIntegrand A b c U V := by
  simp [smul_eq_mul]

variable [DecidableEq n]

end PDE

end TauCeti
