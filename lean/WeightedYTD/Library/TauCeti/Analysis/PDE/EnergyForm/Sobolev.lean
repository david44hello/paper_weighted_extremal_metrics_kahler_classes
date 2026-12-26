/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.EnergyForm.Sobolev of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Integrated.Basic
public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.VariableLp
import Mathlib.MeasureTheory.Integral.Prod
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
import WeightedYTD.Library.TauCeti.Topology.Instances.Matrix
public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Measurability
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Zero

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The divergence-form energy form on `H¹(Ω)`

This file defines the weak energy form

`a(u, v) = ∫_Ω aⁱʲ ∂ⱼu ∂ᵢv + bⁱ ∂ᵢu v + c u v`

of a divergence-form operator `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` on the Sobolev space
`H¹(Ω) = W^{1,2}(Ω)`, establishes its integrability, algebraic properties, symmetry, and
boundedness, and bundles it as a continuous bilinear map on `H¹(Ω)` and `H¹₀(Ω)`.
`TauCeti.PDE.energyIntegrand` is the pointwise jet form and `TauCeti.PDE.energyFormIntegral` its
integral against a measure, stated for raw jet fields `X → ℝ × EuclideanSpace ℝ ι`; this file
joins them with the Sobolev space `TauCeti.W1p`. Gårding's inequality and the coercivity lower
bounds live in `TauCeti/Analysis/PDE/EnergyForm/Garding.lean`.

## The energy form on Sobolev functions

`TauCeti.PDE.jetField u` is the raw value-gradient jet field `x ↦ (u x, ∇u x)` of a Sobolev
function, and `TauCeti.PDE.energyFormH1 a b c u v` integrates the pointwise energy density
against it. Both components of the jet are `L²` on `Ω`, so the energy density of two Sobolev
functions is integrable as soon as their pointwise bilinear form is essentially bounded
(`TauCeti.PDE.integrable_energyIntegrand_jetField`). The bounds-based wrapper
`TauCeti.PDE.UniformlyEllipticOn.integrable_energyIntegrand_jetField` constructs that hypothesis
from measurable bounded coefficients.

Boundedness comes from the pointwise operator-norm bound `Λ + β + γ` on the energy integrand
together with Cauchy--Schwarz (`TauCeti.PDE.UniformlyEllipticOn.norm_energyFormH1_le`).
Bilinearity and that bound package the form as a bundled continuous bilinear map on `H¹(Ω)`
(`TauCeti.PDE.energyFormH1L`), by restricting the existing `TauCeti.PDE.energyFormLpVariable`
along the Sobolev jet inclusion. Restricting further along the closed-subspace inclusion gives
`TauCeti.PDE.energyFormH1L0` on `H¹₀(Ω)`. These forms have the shape required by Lax--Milgram;
coercivity lower bounds are proved in `TauCeti/Analysis/PDE/EnergyForm/Garding.lean` and packaged
into `IsCoercive` by `TauCeti.PDE.isCoercive_energyFormH1L0` in
`TauCeti/Analysis/PDE/DirichletProblem.lean`.

Everything is stated with explicit constants `λ, Λ, β, γ`, and coefficient bounds are inline
hypotheses `∀ x ∈ Ω, ‖b x‖ ≤ β` rather than a bespoke predicate. No boundary regularity of `Ω`
is used anywhere.

## Main declarations

* `TauCeti.PDE.jetField`: the value-gradient jet field of a Sobolev function.
* `TauCeti.PDE.energyFormH1`: the divergence-form energy form on `H¹(Ω) = W^{1,2}(Ω)`.
* `TauCeti.PDE.energyFormH1_eq_of_eqOn_of_ae_gradient_eq_zero`: the energy form only sees the
  principal coefficients where `∇u` does not vanish.
* `TauCeti.PDE.energyFormH1_eq_of_ae_jetField_eq`: the energy form only sees its second argument
  through its jet where the coefficients do not all vanish.
* `TauCeti.PDE.energyFormH1_smul_coefficients_eq_of_eq`: multiplying the coefficients `a, b, c`
  and the data `f, G` of the weak equation for `energyFormH1 a b c` with right-hand side
  `f - div G` by a scalar preserves its weak solutions.
* `TauCeti.PDE.aestronglyMeasurable_energyFormH1`: for coefficients jointly measurable in a
  parameter and in space, the energy form is a.e. strongly measurable in the parameter.
* `TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral`,
  `TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral_inner`: the energy form with no lower-order
  terms is the integral of `⟨a ∇u, ∇v⟩`.
* `TauCeti.PDE.energyFormH1_eq_zero_of_gradient_eq_zero`: with no mass term, a left argument
  with vanishing gradient has zero energy against everything.
* `TauCeti.PDE.energyFormH1_add_const_left`: with no mass term, shifting the left argument by a
  constant does not change the form.
* `TauCeti.PDE.energyFormH1_const_right`: with no drift and no mass term, the form vanishes on a
  constant right argument.
* `TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`: symmetry of the drift-free energy form under an
  almost everywhere symmetric principal coefficient, and
  `TauCeti.PDE.energyFormH1_zero_drift_transpose_apply`: with no drift, `aᵀ(u, v) = a(v, u)`.
* `TauCeti.PDE.energyFormH1L` and `TauCeti.PDE.energyFormH1L0`: the energy form bundled as a
  continuous bilinear map on `H¹(Ω)` and on `H¹₀(Ω)`, built from
  `TauCeti.PDE.energyFormLpVariable`, and
  `TauCeti.PDE.abs_energyFormH1_le_norm_energyFormH1L_mul`: `|B(u, v)| ≤ ‖B‖ ‖u‖ ‖v‖`.
* `TauCeti.PDE.energyFormH1L0_comm`: symmetry of the bundled `H¹₀` energy form, from symmetry of
  the energy form at the functions of `H¹₀(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.integrable_energyIntegrand_jetField`: the energy density of
  two Sobolev functions is integrable.
* `TauCeti.PDE.UniformlyEllipticOn.memLp_energyIntegrand_zero_drift`: without drift, the energy
  density of uniformly elliptic coefficients with a bounded mass coefficient is bounded.
* `TauCeti.PDE.UniformlyEllipticOn.memLp_energyIntegrand_zero_zero`: the energy density of a
  uniformly elliptic principal part is essentially bounded.
* `TauCeti.PDE.integrable_value_mul_inner_gradient`: the density `u ⟪e, ∇w⟫` of a bounded
  lower-order term in divergence form is integrable, and
  `TauCeti.PDE.integral_value_sub_mul_inner_gradient`: its integral is linear in `u`.
* `TauCeti.PDE.energyFormH1_le_energyFormH1_of_mass_nonneg_ae`: an almost everywhere
  nonnegative mass coefficient increases the energy on the diagonal.
* `TauCeti.PDE.UniformlyEllipticOn.integrable_matrixBilinearForm_gradient`: the principal
  density `⟨a ∇u, ∇w⟩` of `u ∈ W^{1,p}(Ω)`, `w ∈ W^{1,q}(Ω)`, `p`, `q` Hölder conjugate, is
  integrable.
* `TauCeti.PDE.UniformlyEllipticOn.continuous_energyFormIntegral_jetField_left`: for
  `v ∈ W^{1,q}(Ω)` the drift- and mass-free form `u ↦ a(u, v)` is continuous on `W^{1,p}(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.norm_energyFormH1_le`: boundedness of the energy form, with
  explicit constant `Λ + β + γ`.
* `TauCeti.PDE.abs_energyFormH1_sub_energyFormH1_le`: `|B(u, v) - B'(u, v)| ≤ (Λ + β + γ) ‖u‖ ‖v‖`
  when the coefficient differences are bounded by `Λ, β, γ`.
* `TauCeti.PDE.norm_energyFormH1L_le_of_bounds`: the bundled form's operator-norm bound, stated
  from almost-everywhere upper coefficient bounds without requiring lower ellipticity.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.2 (energy estimates); D. Gilbarg and
N. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Chapter 8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace Matrix

/-! ### The jet field of a Sobolev function -/

section JetField

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The **value-gradient jet field** `x ↦ (u x, ∇u x)` of a first-order Sobolev function.

This is the raw jet field that `TauCeti.PDE.energyFormIntegral` expects; the two components
are the `Lᵖ` classes `TauCeti.W1p.value` and `TauCeti.W1p.gradient`, so the jet field is only
determined almost everywhere on `Ω`, which is all an integrated energy form sees.

Its application theorem exposes the componentwise fact needed downstream. -/
def jetField (u : W1p mu Omega p) : E → ℝ × E := fun x => (W1p.value u x, W1p.gradient u x)

/-- The value-gradient jet field evaluated at a point. -/
@[simp]
theorem jetField_apply (u : W1p mu Omega p) (x : E) :
    jetField u x = (W1p.value u x, W1p.gradient u x) :=
  by
    unfold jetField
    rfl

end JetField

private theorem ae_mem_restrict {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
    [OpensMeasurableSpace alpha] {mu : Measure alpha} {Omega : Opens alpha} :
    ∀ᵐ x ∂mu.restrict (Omega : Set alpha), x ∈ (Omega : Set alpha) :=
  ae_restrict_mem Omega.isOpen.measurableSet

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma : ℝ}

/-- Measurable coefficients bounded almost everywhere on `Ω` define an essentially bounded field
of pointwise energy forms. Only the displayed upper bound on the principal part is needed;
ellipticity is not. -/
theorem memLp_energyIntegrand_of_ae_bounds
    (hLam : 0 ≤ Lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (ha_bound : ∀ᵐ x ∂mu.restrict Omega,
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) := by
  refine memLp_top_of_bound (f := fun x => energyIntegrand (a x) (b x) (c x))
    (aestronglyMeasurable_energyIntegrand ha hb hc) (Lam + beta + gamma) ?_
  filter_upwards [ha_bound, hb_bound, hc_bound] with x hax hbx hcx
  exact opNorm_energyIntegrand_le_of_bounds hLam hax hbx hcx

/-- Bounded measurable coefficients define an essentially bounded field of pointwise energy
forms. Only the displayed upper bound on the principal part is needed; ellipticity is not. -/
theorem memLp_energyIntegrand_of_bounds
    (hLam : 0 ≤ Lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_ae_bounds hLam ha hb hc (ae_mem_restrict.mono ha_bound)
    (ae_mem_restrict.mono hb_bound) (ae_mem_restrict.mono hc_bound)

/-- Measurable coefficients whose matrix bilinear forms have norm at most `Λ` on `Ω` define an
essentially bounded field of drift- and mass-free energy integrands on `Ω`. -/
theorem memLp_energyIntegrand_zero_zero_of_norm_le (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hbd : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖matrixBilinearForm (a x)‖ ≤ Lam) :
    MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hLam ha
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx eta xi => by
      simpa [Real.norm_eq_abs] using
        (matrixBilinearForm (a x)).le_of_opNorm₂_le_of_le (hbd x hx) le_rfl le_rfl)
    (fun _ _ => by simp) (fun _ _ => by simp)

/-- A bounded coefficient field with continuously varying matrix bilinear forms has an essentially
bounded field of drift- and mass-free energy integrands on every open set. -/
theorem memLp_energyIntegrand_of_continuous (hLam : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (ha : Continuous fun x => matrixBilinearForm (a x)) (U : Opens (EuclideanSpace ℝ ι)) :
    MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict U) :=
  memLp_energyIntegrand_zero_zero_of_norm_le
    ((norm_nonneg (matrixBilinearForm (a 0))).trans (hLam 0))
    (continuous_of_continuous_matrixBilinearForm ha).aestronglyMeasurable fun x _ => hLam x

variable [mu.IsAddHaarMeasure]

/-- The continuous linear inclusion that forgets the `W^{1,2}` weak-derivative constraint and
views a Sobolev function as its square-integrable value-gradient jet. -/
def jetLpL : W1p mu Omega 2 →L[ℝ] Lp (ℝ × EuclideanSpace ℝ ι) 2 (mu.restrict Omega) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap.compLpL
      2 (mu.restrict Omega)).comp
    (w1pSubmodule mu Omega 2).toSubmodule.subtypeL

/-- The `L²` jet inclusion agrees almost everywhere with `jetField`. -/
theorem jetLpL_apply_ae (u : W1p mu Omega 2) : jetLpL u =ᵐ[mu.restrict Omega] jetField u := by
  filter_upwards [
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ ι)).toContinuousLinearMap.coeFn_compLpL (u : Sobolev1JetLp mu Omega 2),
    W1p.value_apply_ae u, W1p.gradient_apply_ae u] with x hjet hvalue hgradient
  rw [jetField_apply]
  -- `jetLpL` is the ambient jet inclusion followed by the `Lᵖ` action of the product
  -- identification; name that equation so the pointwise `compLpL` lemma applies.
  have hcomp : jetLpL u =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ ι)).toContinuousLinearMap.compLpL 2 (mu.restrict Omega))
        (u : Sobolev1JetLp mu Omega 2) := (rfl)
  rw [hcomp, hjet]
  simpa only [WithLp.prodContinuousLinearEquiv_apply] using Prod.ext hvalue.symm hgradient.symm

/-- The squared gradient component of the Sobolev jet field is integrable. -/
theorem integrable_norm_jetField_snd_sq (u : W1p mu Omega 2) :
    Integrable (fun x => ‖(jetField u x).2‖ ^ 2) (mu.restrict Omega) := by
  simpa only [jetField_apply] using (Lp.memLp (W1p.gradient u)).norm.integrable_sq

/-- The integral of the squared gradient component of a Sobolev jet is the squared `L²`
gradient norm. -/
theorem integral_norm_jetField_snd_sq_eq_norm_gradient_sq (u : W1p mu Omega 2) :
    ∫ x in Omega, ‖(jetField u x).2‖ ^ 2 ∂mu = ‖W1p.gradient u‖ ^ 2 := by
  simpa only [jetField_apply] using W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u

/-! ### The energy form on `H¹(Ω)` -/

/-- The **divergence-form energy form on `H¹(Ω) = W^{1,2}(Ω)`**,

`a(u, v) = ∫_Ω aⁱʲ ∂ⱼu ∂ᵢv + bⁱ ∂ᵢu v + c u v`,

obtained by integrating the pointwise jet form `TauCeti.PDE.energyIntegrand` against the jet fields
of two Sobolev functions. The coefficients stay separate, explicit data: no boundedness, ellipticity
or measurability is assumed here, and each estimate below names the hypotheses it needs. -/
def energyFormH1 (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (u v : W1p mu Omega 2) : ℝ :=
  energyFormIntegral (mu.restrict Omega) a b c (jetField u) (jetField v)

/-- The energy form on `H¹(Ω)` is the integral of the pointwise energy density over `Ω`. -/
theorem energyFormH1_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v =
      ∫ x in Omega, energyIntegrand (a x) (b x) (c x) (jetField u x) (jetField v x) ∂mu :=
  energyFormIntegral_def _ _ _ _ _ _

/-- The energy form on `H¹(Ω)` only sees the coefficients almost everywhere on `Ω`. -/
theorem energyFormH1_congr_ae {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c c' : EuclideanSpace ℝ ι → ℝ}
    (ha : a =ᵐ[mu.restrict Omega] a') (hb : b =ᵐ[mu.restrict Omega] b')
    (hc : c =ᵐ[mu.restrict Omega] c') (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v = energyFormH1 a' b' c' u v :=
  energyFormIntegral_congr_ae _ _ _ _ _ _ ha hb hc .rfl .rfl

/-- Essential boundedness of the drift- and mass-free energy densities is preserved by
translations that map the domain onto itself. -/
theorem memLp_energyIntegrand_comp_add_right {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (h : EuclideanSpace ℝ ι) (hOmega : (Omega : Set _) = (· + h) ⁻¹' Omega) :
    MemLp (fun x => energyIntegrand (a (x + h)) 0 0) ⊤ (mu.restrict Omega) := by
  let : NormedAddCommGroup
      ((ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) := inferInstance
  have hres : MeasurePreserving (· + h) (mu.restrict Omega) (mu.restrict Omega) :=
    by simpa only [← hOmega] using
      (measurePreserving_add_right mu h).restrict_preimage Omega.isOpen.measurableSet
  exact hcoeff.comp_measurePreserving hres

/-- **The drift- and mass-free energy form.** With no drift or mass term, the energy form on
`H¹(Ω)` is the integral of `⟨a ∇u, ∇v⟩` over `Ω`. This is the shape the difference-quotient
arguments of elliptic regularity work with. -/
theorem energyFormH1_zero_zero_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u v : W1p mu Omega 2) :
    energyFormH1 a 0 0 u v
      = ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormH1_def]
  simp

/-- Shortcut seminormed group instance on `W^{1,2}(Ω)` to aid instance search for continuous
bilinear forms. -/
noncomputable local instance instSeminormedAddCommGroupW1p :
    SeminormedAddCommGroup (W1p mu Omega 2) := inferInstance

/-- Shortcut normed space instance on `W^{1,2}(Ω)` to aid instance search for continuous
bilinear forms. -/
noncomputable local instance instNormedSpaceW1p :
    NormedSpace ℝ (W1p mu Omega 2) := inferInstance

/-- The energy density of two Sobolev functions is integrable whenever its pointwise bilinear
coefficient field is essentially bounded. -/
theorem integrable_energyIntegrand_jetField
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    Integrable (fun x => energyIntegrand (a x) (b x) (c x) (jetField u x) (jetField v x))
      (mu.restrict Omega) := by
  refine (hcoeff.integrable_bilinear_apply (Lp.memLp (jetLpL u)) (Lp.memLp (jetLpL v))).congr ?_
  filter_upwards [jetLpL_apply_ae u, jetLpL_apply_ae v] with x hu hv
  rw [hu, hv]

/-- Adding an essentially bounded function `c'` to the mass coefficient adds the weighted `L²`
pairing `∫_Ω c' u v` to the Sobolev energy form. No boundary or coercivity assumption is needed. -/
theorem energyFormH1_mass_add
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {c' : EuclideanSpace ℝ ι → ℝ} (hc' : MemLp c' ⊤ (mu.restrict Omega)) (u v : W1p mu Omega 2) :
    energyFormH1 a b (fun x ↦ c x + c' x) u v =
      energyFormH1 a b c u v + ∫ x in Omega, c' x * W1p.value u x * W1p.value v x ∂mu := by
  have hcu : MemLp (fun x ↦ c' x * W1p.value u x) 2 (mu.restrict Omega) := hc'.fun_mul (Lp.memLp _)
  have hmass : Integrable (fun x ↦ c' x * W1p.value u x * W1p.value v x) (mu.restrict Omega) :=
    hcu.integrable_mul (Lp.memLp (W1p.value v))
  rw [energyFormH1_def, energyFormH1_def, ← integral_add
    (integrable_energyIntegrand_jetField hcoeff u v) hmass]
  apply integral_congr_ae
  filter_upwards with x
  simp only [energyIntegrand_apply, massForm_apply, jetField_apply]
  ring

/-- The energy form on `H¹(Ω)` as a continuous bilinear form, obtained by restricting the
existing variable-coefficient `L²` energy form along the continuous Sobolev jet inclusion. -/
def energyFormH1L
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    W1p mu Omega 2 →L[ℝ] W1p mu Omega 2 →L[ℝ] ℝ :=
  (energyFormLpVariable (mu.restrict Omega) a b c hcoeff).bilinearComp jetLpL jetLpL

/-- The bundled Sobolev energy form evaluates to `energyFormH1`. -/
@[simp]
theorem energyFormH1L_apply
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    energyFormH1L hcoeff u v = energyFormH1 a b c u v := by
  rw [energyFormH1L, ContinuousLinearMap.bilinearComp_apply, energyFormLpVariable_apply,
    energyFormH1_def]
  apply integral_congr_ae
  filter_upwards [jetLpL_apply_ae u, jetLpL_apply_ae v] with x hu hv
  rw [hu, hv]

namespace UniformlyEllipticOn

variable [DecidableEq ι]

omit [mu.IsAddHaarMeasure] in
/-- Uniformly elliptic measurable principal coefficients, no drift and a bounded measurable mass
coefficient define an essentially bounded field of pointwise energy forms: the case `b = 0` of
`TauCeti.PDE.memLp_energyIntegrand_of_bounds`. -/
theorem memLp_energyIntegrand_zero_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) (c x))
      ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds h.upper_nonneg ha aestronglyMeasurable_zero hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) (beta := 0) (fun _ _ => by simp) hc_bound

omit [mu.IsAddHaarMeasure] in
/-- A measurable principal coefficient, uniformly elliptic on `Ω`, has an essentially bounded
energy density when there is no drift and no mass. -/
theorem memLp_energyIntegrand_zero_zero
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (b := fun _ => 0) (c := fun _ => 0) (beta := 0) (gamma := 0)
    h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => h.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)

end UniformlyEllipticOn

end Domain

end PDE

end TauCeti
