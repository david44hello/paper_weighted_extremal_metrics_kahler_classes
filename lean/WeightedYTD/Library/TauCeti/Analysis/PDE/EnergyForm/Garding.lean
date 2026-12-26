/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.EnergyForm.Garding of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Sobolev

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Gårding's inequality and coercivity lower bounds for the `H¹` energy form

This file proves **Gårding's inequality** `a(u, u) ≥ α‖u‖²_{H¹} - β‖u‖²_{L²}` and the diagonal
lower bounds used to establish coercivity of the divergence-form energy form
`TauCeti.PDE.energyFormH1` from `TauCeti/Analysis/PDE/EnergyForm/Sobolev.lean` on `H¹(Ω)` and
`H¹₀(Ω)` under suitable hypotheses.

## Gårding, and what coercivity needs

The pointwise Gårding bound absorbs the drift by Young's inequality, paying for it out of half
of the ellipticity floor, and integrating it gives

`a(u, u) ≥ (λ/2)‖∇u‖²_{L²} - (β²/2λ)‖u‖²_{L²}`

for every `u ∈ H¹(Ω)`, with `λ` the lower ellipticity constant, `β` a bound for the drift and
`c ≥ 0` (`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self`). This is *not yet*
coercivity, and under the hypotheses assumed here the negative `L²` term cannot be dropped:
`c ≥ 0` allows `c = 0`, and then on a domain of finite measure a nonzero constant lies in
`H¹(Ω)` with zero gradient, so no lower bound by a positive multiple of `‖u‖²_{H¹}` holds. It
is the weakness of `c ≥ 0` that is responsible, not `H¹(Ω)` itself: a mass coefficient bounded
below by a constant `δ` satisfying `β² < 4λδ` controls constants too. A positive Young
parameter `ε` between `β²/(4δ)` and `λ` makes both coefficients in
`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`
positive, giving coercivity on all of `H¹(Ω)` with explicit constant
`min (λ - ε) (δ - β²/(4ε))`, independently of the domain.

A **Poincaré inequality** `‖u‖_{L²} ≤ P‖∇u‖_{L²}` closes the gap, and
`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab` supplies one on `H¹₀(Ω)` for a
domain trapped in a slab (instantiated in `TauCeti/Analysis/PDE/EnergyForm/Poincare.lean`). The
resulting bound

`a(u, u) ≥ (λ² - β²P²)/(2λ(P² + 1)) · ‖u‖²_{H¹}`

holds outright (`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`),
and it *is* coercivity once its constant is positive, for which
`TauCeti.PDE.energyFormH1_poincare_constant_pos` supplies the sufficient smallness condition
`βP < λ` relating the drift to the ellipticity and the domain; with no drift there is no
smallness condition at all. The condition is what this estimate needs, not a proof that
coercivity fails without it; when coercivity is genuinely unavailable, the Fredholm alternative
(`TauCeti/Analysis/PDE/FredholmAlternative.lean`) takes the place of Lax--Milgram.

This file supplies both lower bounds and does not package an `IsCoercive` proof; that packaging is
`TauCeti.PDE.isCoercive_energyFormH1L0` in `TauCeti/Analysis/PDE/DirichletProblem.lean`. No
boundary regularity of `Ω` is used anywhere: the Poincaré hypothesis is carried explicitly, and
the interior estimates do not see the boundary.

## Main declarations

* `TauCeti.PDE.energyFormH1_poincare_constant_pos`: the smallness condition `βP < λ` under which
  the Poincaré lower-bound constant is positive.
* `TauCeti.PDE.mul_norm_gradient_sq_le_energyFormH1_self`: `λ‖∇u‖² ≤ a(u, u)` if `b = 0` a.e., and
  `TauCeti.PDE.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`: the Gårding bound
  `(λ - ε)‖∇u‖² + (δ - β²/(4ε))‖u‖² ≤ a(u, u)`, `ε > 0`, from a.e. bounds `λ‖ξ‖² ≤ ξ ⬝ a ξ`,
  `‖b‖ ≤ β`, `δ ≤ c` (`0 ≤ c` in the first); the uniformly elliptic versions follow.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self`: Gårding's inequality on `H¹(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm`: the equivalent form with an
  `H¹` norm and a negative `L²` term.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`, in
  `TauCeti/Analysis/PDE/EnergyForm/InverseCoercive.lean`: the same form with no sign condition on
  the mass coefficient, only a bound `‖c‖ ≤ γ`.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound`: the bound
  retaining an arbitrary mass floor `δ` with the half split.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`:
  the mass-floor bound with any positive Young parameter.
* `TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound` and
  `UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter`:
  the `H¹`-norm lower bounds with constants `min (λ/2) (δ - β²/(2λ))` and
  `min (λ - ε) (δ - β²/(4ε))`.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`: the lower bound
  by `‖u‖²_{H¹}` obtained from a Poincaré inequality.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift`: the
  lower bound `λ‖∇u‖²_{L²} ≤ a(u, u)` when the drift vanishes, and
  `TauCeti.PDE.UniformlyEllipticOn.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`: the
  corresponding `H¹`-norm lower bound for any function satisfying a Poincaré inequality.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.2 (energy estimates and Gårding's
inequality); D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, Chapter 8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma P : ℝ}

variable [mu.IsAddHaarMeasure]

/-- **The drift-free energy dominates the Dirichlet energy.** If the drift vanishes almost
everywhere on `Ω`, the principal coefficient satisfies `λ‖ξ‖² ≤ ξ ⬝ a(x) ξ` and the mass
coefficient satisfies `0 ≤ c(x)` for almost every `x ∈ Ω`, and the energy density is essentially
bounded, then `λ‖∇u‖²_{L²} ≤ a(u, u)` for every `u ∈ H¹(Ω)`. Only the lower quadratic bound on
`a` enters, with no symmetry; for an inverse-coercive `a` it is part of
`TauCeti.PDE.IsUniformlyEllipticAE.ae_bounds`. -/
theorem mul_norm_gradient_sq_le_energyFormH1_self
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hb : b =ᵐ[mu.restrict Omega] 0)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hcoeff0 : MemLp (fun x => energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι) x) (c x)) ⊤ (mu.restrict Omega) :=
    hcoeff.ae_eq (hb.mono fun x hx => by rw [hx])
  have key := integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self
    (μ := mu.restrict Omega) (a := a) (c := c) (U := jetField u) ha hc
    ((integrable_norm_jetField_snd_sq u).const_mul lam)
    (integrable_energyIntegrand_jetField hcoeff0 u u)
  rw [energyFormH1_congr_ae .rfl hb .rfl, ← integral_norm_jetField_snd_sq_eq_norm_gradient_sq u,
    ← integral_const_mul, energyFormH1_def]
  exact key.trans_eq (energyFormIntegral_def _ _ _ _ _ _)

namespace UniformlyEllipticOn

variable [DecidableEq ι]

/-- **The drift-free energy dominates the Dirichlet energy.** When the drift vanishes on `Ω`
and the mass coefficient is nonnegative, uniform ellipticity integrates to

`λ‖∇u‖²_{L²} ≤ a(u, u)`

for every `u ∈ H¹(Ω)`. With no drift there is nothing for Young's inequality to absorb, so this
keeps the full ellipticity constant where `garding_energyFormH1_self` is left with `λ/2`. -/
theorem mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hmem := ae_restrict_mem Omega.isOpen.measurableSet (μ := mu)
  rw [energyFormH1_congr_ae .rfl (hmem.mono hb_zero) .rfl]
  exact mul_norm_gradient_sq_le_energyFormH1_self
    (h.memLp_energyIntegrand_zero_drift ha hc hc_bound) .rfl
    (hmem.mono fun x hx xi => by
      simpa [Matrix.toQuadraticForm'_apply] using h.lower_bound hx xi)
    (hmem.mono hc_nonneg) u

end UniformlyEllipticOn

end Domain

end PDE

end TauCeti
