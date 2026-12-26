/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.EnergyForm.Integrated.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Linearity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyLowerBounds

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Integrated divergence-form energy forms

The weak energy form of a divergence-form operator is

`a(u, v) = ∫ aⁱʲ ∂ⱼu ∂ᵢv + bⁱ ∂ᵢu v + c u v`.

The preceding PDE files build the pointwise jet integrand
`energyIntegrand (a x) (b x) (c x)` and prove the measurability and integrability estimates
needed to integrate it.  This file performs that integration for raw jet fields
`U V : X → ℝ × EuclideanSpace ℝ n`.  It deliberately does not define a Sobolev space or weak
derivative: the value-gradient jets of Sobolev functions can feed this definition.

## Main declarations

* `TauCeti.PDE.energyFormIntegral`: the integrated scalar energy form on two jet fields.
* `TauCeti.PDE.energyFormIntegral_one_zero_zero` and
  `TauCeti.PDE.energyFormIntegral_one_zero_mass`: the `−Δ` and shifted-`−Δ + c` model forms.
* `TauCeti.PDE.energyFormIntegral_zero_zero_eq_integral`: with no drift and no mass the form is
  `∫ ⟨a U₂, V₂⟩`.
* `TauCeti.PDE.energyFormIntegral_add_left`, `TauCeti.PDE.energyFormIntegral_add_right`,
  `TauCeti.PDE.energyFormIntegral_smul_left`, and
  `TauCeti.PDE.energyFormIntegral_smul_right`: bilinearity identities under the usual
  Bochner-integrability hypotheses.
* `TauCeti.PDE.norm_energyFormIntegral_le_of_bounds`: the integrated boundedness estimate
  obtained from the pointwise coefficient bounds.
* `TauCeti.PDE.integral_min_lam_mass_mul_norm_sq_le_energyFormIntegral_zero_drift_self`:
  the zero-drift integrated diagonal lower bound from a nonnegative principal quadratic lower
  bound and arbitrary mass.
* `TauCeti.PDE.integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self`: the integrated
  zero-drift lower bound for the squared gradient component.
* `TauCeti.PDE.UniformlyEllipticOn.norm_energyFormIntegral_le_on`: the corresponding
  boundedness estimate from uniform ellipticity on an a.e. domain.
-/

public section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory Matrix
open scoped InnerProductSpace

variable {X n : Type*} [MeasurableSpace X] [Fintype n]

/-- The scalar energy form obtained by integrating the divergence-form pointwise jet
integrand against a measure.

For a Sobolev function `u`, the intended jet field is `x ↦ (u x, ∇u x)`.  This definition stays
at the raw-jet level because weak-derivative Sobolev spaces are a separate prerequisite. -/
public noncomputable def energyFormIntegral (μ : Measure X) (a : X → Matrix n n ℝ)
    (b : X → EuclideanSpace ℝ n) (c : X → ℝ) (U V : X → ℝ × EuclideanSpace ℝ n) : ℝ :=
  ∫ x, (energyIntegrand (a x) (b x) (c x) (U x) (V x)) ∂μ

/-- Unfolding rule for the integrated energy form. -/
theorem energyFormIntegral_def (μ : Measure X) (a : X → Matrix n n ℝ)
    (b : X → EuclideanSpace ℝ n) (c : X → ℝ) (U V : X → ℝ × EuclideanSpace ℝ n) :
    energyFormIntegral μ a b c U V =
      ∫ x, (energyIntegrand (a x) (b x) (c x) (U x) (V x)) ∂μ :=
  by simp [energyFormIntegral]

variable (μ : Measure X) (a : X → Matrix n n ℝ)
variable (b : X → EuclideanSpace ℝ n) (c : X → ℝ)
variable (U V W : X → ℝ × EuclideanSpace ℝ n)

/-- The integrated energy form respects almost-everywhere equality of all coefficient and jet
fields. -/
lemma energyFormIntegral_congr_ae {a' : X → Matrix n n ℝ} {b' : X → EuclideanSpace ℝ n}
    {c' : X → ℝ} {U' V' : X → ℝ × EuclideanSpace ℝ n}
    (ha : a =ᵐ[μ] a') (hb : b =ᵐ[μ] b') (hc : c =ᵐ[μ] c') (hU : U =ᵐ[μ] U') (hV : V =ᵐ[μ] V') :
    energyFormIntegral μ a b c U V = energyFormIntegral μ a' b' c' U' V' := by
  rw [energyFormIntegral_def, energyFormIntegral_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ha, hb, hc, hU, hV] with x hax hbx hcx hUx hVx
  simp [hax, hbx, hcx, hUx, hVx]

-- Pointwise equality of scalar integrands lifts to Bochner integrals (file-local only).
private lemma integral_congr_forall {f g : X → ℝ} (h : ∀ x, f x = g x) :
    ∫ x, f x ∂μ = ∫ x, g x ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall h)

variable (a' : X → Matrix n n ℝ) (b' : X → EuclideanSpace ℝ n) (c' : X → ℝ)
variable (m : X → ℝ) (r : ℝ)

/-- The integrated energy form is additive in the coefficient triple, under the corresponding
integrability assumptions for the two summand densities. -/
lemma energyFormIntegral_add
    (h : Integrable (fun x ↦ energyIntegrand (a x) (b x) (c x) (U x) (V x)) μ)
    (h' : Integrable (fun x ↦ energyIntegrand (a' x) (b' x) (c' x) (U x) (V x)) μ) :
    energyFormIntegral μ (fun x ↦ a x + a' x) (fun x ↦ b x + b' x) (fun x ↦ c x + c' x)
        U V =
      energyFormIntegral μ a b c U V + energyFormIntegral μ a' b' c' U V := by
  simp only [energyFormIntegral_def]
  rw [integral_congr_forall (μ := μ)
      (f := fun x ↦ energyIntegrand (a x + a' x) (b x + b' x) (c x + c' x) (U x) (V x))
      (g := fun x ↦ energyIntegrand (a x) (b x) (c x) (U x) (V x) +
          energyIntegrand (a' x) (b' x) (c' x) (U x) (V x))
      (fun x ↦ by simp),
    integral_add h h']

/-- The integrated full energy form splits into its principal and lower-order parts. -/
lemma energyFormIntegral_principal_add_lowerOrder
    (hprincipal : Integrable (fun x ↦ energyIntegrand (a x) 0 0 (U x) (V x)) μ)
    (hlower : Integrable (fun x ↦ energyIntegrand 0 (b x) (c x) (U x) (V x)) μ) :
    energyFormIntegral μ a b c U V =
      energyFormIntegral μ a (fun _ ↦ 0) (fun _ ↦ 0) U V +
        energyFormIntegral μ (fun _ ↦ 0) b c U V := by
  simpa using
    energyFormIntegral_add μ a (fun _ ↦ 0) (fun _ ↦ 0) U V
      (fun _ ↦ 0) b c hprincipal hlower

/-- The integrated full energy form splits into its principal, drift, and mass pieces. -/
lemma energyFormIntegral_principal_drift_mass
    (hprincipal : Integrable (fun x ↦ energyIntegrand (a x) 0 0 (U x) (V x)) μ)
    (hdrift : Integrable (fun x ↦ energyIntegrand 0 (b x) 0 (U x) (V x)) μ)
    (hmass : Integrable (fun x ↦ energyIntegrand 0 0 (c x) (U x) (V x)) μ) :
    energyFormIntegral μ a b c U V =
      energyFormIntegral μ a (fun _ ↦ 0) (fun _ ↦ 0) U V +
        energyFormIntegral μ (fun _ ↦ 0) b (fun _ ↦ 0) U V +
          energyFormIntegral μ (fun _ ↦ 0) (fun _ ↦ 0) c U V := by
  -- Integrability of the combined lower-order density from drift + mass.
  have hlower :
      Integrable (fun x ↦ energyIntegrand 0 (b x) (c x) (U x) (V x)) μ := by
    refine (hdrift.add hmass).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Pi.add_apply]
  -- Lower-order additivity: drift + mass.
  have hlower_eq :
      energyFormIntegral μ (fun _ ↦ 0) b c U V =
        energyFormIntegral μ (fun _ ↦ 0) b (fun _ ↦ 0) U V +
          energyFormIntegral μ (fun _ ↦ 0) (fun _ ↦ 0) c U V := by
    simpa using
      energyFormIntegral_add μ (fun _ ↦ 0) b (fun _ ↦ 0) U V
        (fun _ ↦ 0) (fun _ ↦ 0) c hdrift hmass
  -- Principal + lower-order, then algebra.
  calc
    energyFormIntegral μ a b c U V =
        energyFormIntegral μ a (fun _ ↦ 0) (fun _ ↦ 0) U V +
          energyFormIntegral μ (fun _ ↦ 0) b c U V :=
      energyFormIntegral_principal_add_lowerOrder μ a b c U V hprincipal hlower
    _ = energyFormIntegral μ a (fun _ ↦ 0) (fun _ ↦ 0) U V +
          (energyFormIntegral μ (fun _ ↦ 0) b (fun _ ↦ 0) U V +
            energyFormIntegral μ (fun _ ↦ 0) (fun _ ↦ 0) c U V) := by
      rw [hlower_eq]
    _ = energyFormIntegral μ a (fun _ ↦ 0) (fun _ ↦ 0) U V +
          energyFormIntegral μ (fun _ ↦ 0) b (fun _ ↦ 0) U V +
            energyFormIntegral μ (fun _ ↦ 0) (fun _ ↦ 0) c U V := by
      rw [add_assoc]

variable {Lam beta gamma : ℝ}

/-- An integrated zero-drift energy form dominates the integral of the squared gradient
component under an a.e. principal quadratic lower bound and nonnegative mass coefficient. -/
lemma integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self
    (ha : ∀ᵐ x ∂μ, ∀ ξ : EuclideanSpace ℝ n,
      lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ᵐ x ∂μ, 0 ≤ c x)
    (hlower : Integrable (fun x ↦ lam * ‖(U x).2‖ ^ 2) μ)
    (henergy : Integrable (fun x ↦ energyIntegrand (a x) 0 (c x) (U x) (U x)) μ) :
    ∫ x, lam * ‖(U x).2‖ ^ 2 ∂μ ≤ energyFormIntegral μ a (fun _ ↦ 0) c U U := by
  rw [energyFormIntegral_def]
  refine integral_mono_ae hlower henergy ?_
  filter_upwards [ha, hc] with x hax hcx
  exact mul_norm_snd_sq_le_energyIntegrand_zero_drift_self
    (fun ξ ↦ by simpa [Matrix.toQuadraticForm'_apply] using hax ξ) hcx (U x)

end PDE

end TauCeti
