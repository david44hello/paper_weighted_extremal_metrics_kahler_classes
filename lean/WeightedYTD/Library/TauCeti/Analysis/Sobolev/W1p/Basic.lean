/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.W1p.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import WeightedYTD.Library.TauCeti.Analysis.Normed.Lp.ProdLp
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Exponent
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.GraphStep.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.L2Space
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Restrict

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# First-order weak Sobolev spaces

This file constructs the first-order, real-valued Sobolev space `W^{1,p}(Ω)` on an open subset
of a finite-dimensional real inner product space `E`. An element is an `Lᵖ` value-gradient jet
`(u, ∇u)` satisfying the distributional integration-by-parts pairing against test functions, and
this closed-subspace definition is identified with the weak Fréchet derivative predicate
`TauCeti.HasWeakFDerivOn`. The definitions do not assume finite dimension, but on an
infinite-dimensional `E` every compactly supported continuous function vanishes
(`HasCompactSupport.eq_zero_or_finiteDimensional`), so every test function is zero and every jet
is a member.

The quotient issue is handled at the definition boundary.  Both components of a jet are `Lp`
classes for `μ.restrict Ω`, and the weak relation is the one of the generic closed
weak-derivative graph `TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)` with the identity base:
`TauCeti.w1pSubmodule` is its preimage under the continuous linear map that keeps the value and
reads the gradient as the field of functionals `⟪·, ∇u x⟫`.

Consequently the admissible jets form an intersection of kernels of continuous linear
functionals.  This makes `TauCeti.W1p` a closed subspace of the ambient Bochner `Lᵖ` space, and
hence complete when `E` is complete.
The theorem `TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn` identifies this closed subspace
definition with the weak-derivative predicate, so the construction does not replace the
distributional condition by a merely formal closedness assumption.

The pointwise jet uses the Euclidean product norm on `ℝ × E`.  Thus at `p = 2` the inherited norm
is the usual Hilbert norm

`(‖u‖²₂ + ‖∇u‖²₂)¹⁄²`,

which is the space needed for energy methods in PDE.  No boundedness or
boundary regularity of `Ω` is used.

The ambient jet projections and component norm estimates only require `E` to be a real normed
space. The inner product is needed to interpret the gradient as a weak derivative.

## Main declarations

* `TauCeti.Sobolev1Jet`: the value-gradient fibre `ℝ × E` with its Euclidean product norm.
* `TauCeti.w1pSubmodule`: the closed subspace of jets annihilating every weak-derivative test.
* `TauCeti.W1p`: the corresponding normed space (complete when `E` is complete).
* `TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn`: membership is exactly weak
  differentiability of the value component with the recorded gradient.
* `TauCeti.W1p.value` and `TauCeti.W1p.gradient`: the two components as continuous linear
  projections from the Sobolev space, with `TauCeti.W1p.value_coe` and
  `TauCeti.W1p.gradient_coe` identifying them with the components of the ambient jet.
* `TauCeti.W1p.directionalGradientL`: the directional weak derivative `⟪v, ∇u⟫` as a continuous
  linear map to `Lᵖ`.
* `TauCeti.W1p.coe_ae_eq_toLp_value_gradient`: the ambient jet of a Sobolev function is almost
  everywhere its value-gradient pair.
* `TauCeti.Sobolev1Jet.norm_toLp_le_max_one_mul`: the pointwise jet bound behind precomposition
  operators, `‖(a, g')‖ ≤ max 1 M ‖(a, g)‖` when `‖g'‖ ≤ M ‖g‖`.
* `TauCeti.W1p.inner_eq_inner_value_add_inner_gradient`: at `p = 2` the inner product is
  `⟪u, v⟫_{L²(Ω)} + ⟪∇u, ∇v⟫_{L²(Ω; E)}`.
* `TauCeti.W1p.mul_norm_sq_le_of_gradient_sub_value_bound`: a Poincaré inequality turns a
  gradient-minus-value lower bound `A ‖∇u‖² - B ‖u‖² ≤ q` (`0 ≤ A + B`) into an `H¹`-norm lower
  bound `(A - B P²)/(P² + 1) · ‖u‖² ≤ q`.
* `TauCeti.W1p.eLpNorm_two_eq_ofReal_sqrt_setIntegral`: on `s ⊆ Ω`, the `L²(s)` seminorm of the
  value of `w ∈ W^{1,2}(Ω)` is `√(∫_s w²)`, which is at most `‖w‖`
  (`TauCeti.W1p.sqrt_setIntegral_value_sq_le_norm`).
* `TauCeti.W1p.inner_value_eq_setIntegral` and
  `TauCeti.W1p.setIntegral_mul_eq_inner_value_of_ae_eq`: the `L²(Ω)` pairing with the value of a
  Sobolev function as an integral over `Ω`.
* `TauCeti.W1p.locallyIntegrableOn_gradient`: the weak gradient is locally integrable on `Ω`.
* `TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero`: the weak gradient vanishes wherever
  the value vanishes on an open subset, and with it the whole jet
  (`TauCeti.W1p.coe_ae_eq_zero_of_value_ae_eq_zero`), and likewise off a closed set
  (`TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed`).
* `TauCeti.W1p.const`: on a domain of finite measure, a constant function is an element of
  `W^{1,p}(Ω)` with weak gradient `0`, and nonzero value on a nonempty domain
  (`TauCeti.W1p.value_const_ne_zero`).
* `TauCeti.W1p.integralL`: the integral `∫_Ω u` as a continuous linear functional on
  `W^{1,p}(Ω)`, for `Ω` of finite measure.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn`: an `Lᵖ` function with an `Lᵖ`
  weak derivative is an element of `W^{1,p}(Ω)` whose weak gradient is dual to that derivative.
* `TauCeti.W1p.ofExponentLE`: on a domain of finite measure, `W^{1,q}(Ω) ⊆ W^{1,p}(Ω)` for
  `p ≤ q`.
* `TauCeti.W1p.ofExponentLEL`: the same inclusion as a continuous linear map, with norm at most
  `μ(Ω) ^ (1/p - 1/q)` (`TauCeti.W1p.opNorm_ofExponentLEL_le`).

## References

The graph-space construction and completeness argument follow L. C. Evans, *Partial Differential
Equations*, Chapter 5, §5.2.  The continuous annihilator presentation is the quotient-respecting
version of the standard proof that weak differentiation is a closed operator on `Lᵖ`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
variable {mu : Measure E} {Omega : Opens E} {p : ENNReal}

/-! ### Bochner `Lᵖ` Sobolev jets -/

/-- The fibre of a first-order scalar Sobolev jet: a value and its gradient, with the Euclidean
product norm. -/
abbrev Sobolev1Jet (E : Type*) :=
  WithLp 2 (ℝ × E)

/-- The ambient Bochner `Lᵖ` space of value-gradient jets on `Ω`. -/
abbrev Sobolev1JetLp (mu : Measure E) (Omega : Opens E) (p : ENNReal) :=
  Lp (Sobolev1Jet E) p (mu.restrict Omega)

private theorem memLp_assembleSobolev1Jet (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    MemLp (fun x => WithLp.toLp 2 (u x, g x)) p (mu.restrict Omega) := by
  apply MemLp.of_fst_of_snd_prodLp
  exact ⟨by simpa only [WithLp.toLp_fst] using Lp.memLp u,
    by simpa only [WithLp.toLp_snd] using Lp.memLp g⟩

private def assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) : Sobolev1JetLp mu Omega p :=
  (memLp_assembleSobolev1Jet u g).toLp fun x => WithLp.toLp 2 (u x, g x)

private theorem assembleSobolev1JetLp_apply_ae (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    ∀ᵐ x ∂mu.restrict Omega,
      assembleSobolev1JetLp u g x = WithLp.toLp 2 (u x, g x) := by
  exact (memLp_assembleSobolev1Jet u g).coeFn_toLp

section NormedSpace

variable [NormedSpace ℝ E] [Fact (1 <= p)]

/-- The value component of an `Lᵖ` Sobolev jet, as a continuous linear projection. -/
def Sobolev1JetLp.value :
    Sobolev1JetLp mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (WithLp.fstL 2 ℝ ℝ E).compLpL p (mu.restrict Omega)

/-- The bundled value projection is postcomposition with the first projection of the fibre. -/
theorem Sobolev1JetLp.value_eq_compLpL :
    Sobolev1JetLp.value (mu := mu) (Omega := Omega) (p := p) =
      (WithLp.fstL 2 ℝ ℝ E).compLpL p (mu.restrict Omega) := (rfl)

/-- The gradient component of an `Lᵖ` Sobolev jet, as a continuous linear projection. -/
def Sobolev1JetLp.gradient :
    Sobolev1JetLp mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  (WithLp.sndL 2 ℝ ℝ E).compLpL p (mu.restrict Omega)

/-- The bundled gradient projection is postcomposition with the second projection of the fibre. -/
theorem Sobolev1JetLp.gradient_eq_compLpL :
    Sobolev1JetLp.gradient (mu := mu) (Omega := Omega) (p := p) =
      (WithLp.sndL 2 ℝ ℝ E).compLpL p (mu.restrict Omega) := (rfl)

/-- The value component of a Sobolev jet is, almost everywhere on `Ω`, the first coordinate of the
jet. -/
@[simp]
theorem Sobolev1JetLp.value_apply_ae (J : Sobolev1JetLp mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      Sobolev1JetLp.value J x = WithLp.fst (J x) := by
  rw [Sobolev1JetLp.value_eq_compLpL]
  filter_upwards [(WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL J] with x hx
  simpa only [WithLp.fstL_apply] using hx

/-- The gradient component of a Sobolev jet is, almost everywhere on `Ω`, the second coordinate of
the jet. -/
@[simp]
theorem Sobolev1JetLp.gradient_apply_ae (J : Sobolev1JetLp mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      Sobolev1JetLp.gradient J x = WithLp.snd (J x) := by
  rw [Sobolev1JetLp.gradient_eq_compLpL]
  filter_upwards [(WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL J] with x hx
  simpa only [WithLp.sndL_apply] using hx

-- `Sobolev1JetLp` abbreviates an `Lp` space, and Mathlib's `MeasureTheory.Lp.ext` is `@[ext high]`;
-- the priority puts this lemma before it.
/-- Two Sobolev jets are equal when their value and gradient components are equal. -/
@[ext high + 1]
theorem Sobolev1JetLp.ext {J K : Sobolev1JetLp mu Omega p}
    (hvalue : Sobolev1JetLp.value J = Sobolev1JetLp.value K)
    (hgradient : Sobolev1JetLp.gradient J = Sobolev1JetLp.gradient K) : J = K := by
  apply Lp.ext
  have hvalue_ae : Sobolev1JetLp.value J =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.value K := by
    rwa [← Lp.ext_iff]
  have hgradient_ae : Sobolev1JetLp.gradient J =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.gradient K := by
    rwa [← Lp.ext_iff]
  filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.value_apply_ae K,
    Sobolev1JetLp.gradient_apply_ae J, Sobolev1JetLp.gradient_apply_ae K,
    hvalue_ae, hgradient_ae] with x hJvalue hKvalue hJgradient hKgradient hvalue hgradient
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).injective
  apply Prod.ext
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.fst, hJvalue, hKvalue] using hvalue
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.snd, hJgradient, hKgradient]
      using hgradient

/-- The norm of the value component of a Sobolev jet is at most the norm of the jet. -/
theorem Sobolev1JetLp.norm_value_le (J : Sobolev1JetLp mu Omega p) :
    ‖Sobolev1JetLp.value J‖ ≤ ‖J‖ :=
  Lp.norm_le_norm_of_ae_le <| (Sobolev1JetLp.value_apply_ae J).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_fst_le ℝ (J x)

/-- The norm of the gradient component of a Sobolev jet is at most the norm of the jet. -/
theorem Sobolev1JetLp.norm_gradient_le (J : Sobolev1JetLp mu Omega p) :
    ‖Sobolev1JetLp.gradient J‖ ≤ ‖J‖ :=
  Lp.norm_le_norm_of_ae_le <| (Sobolev1JetLp.gradient_apply_ae J).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_snd_le ℝ (J x)

/-- The norm of a Sobolev jet is at most the sum of the norms of its value and gradient
components. -/
theorem Sobolev1JetLp.norm_le_norm_value_add_norm_gradient (J : Sobolev1JetLp mu Omega p) :
    ‖J‖ ≤ ‖Sobolev1JetLp.value J‖ + ‖Sobolev1JetLp.gradient J‖ := by
  have hle : ∀ᵐ x ∂mu.restrict Omega,
      ‖J x‖ ≤ 1 * ‖Sobolev1JetLp.value J x‖ + 1 * ‖Sobolev1JetLp.gradient J x‖ := by
    filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.gradient_apply_ae J]
      with x hv hg
    rw [one_mul, one_mul, hv, hg]
    exact WithLp.prod_norm_le_norm_fst_add_norm_snd (J x)
  simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hle

@[simp]
private theorem value_assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    Sobolev1JetLp.value (assembleSobolev1JetLp u g) = u := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.value_apply_ae (assembleSobolev1JetLp u g),
    assembleSobolev1JetLp_apply_ae u g] with x hvalue hassemble
  simpa only [hassemble, WithLp.toLp_fst] using hvalue

@[simp]
private theorem gradient_assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    Sobolev1JetLp.gradient (assembleSobolev1JetLp u g) = g := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (assembleSobolev1JetLp u g),
    assembleSobolev1JetLp_apply_ae u g] with x hgradient hassemble
  simpa only [hassemble, WithLp.toLp_snd] using hgradient

end NormedSpace

variable [InnerProductSpace ℝ E] [Fact (1 <= p)]

/-- The candidate weak Fréchet derivative recorded by the gradient component of a Sobolev jet. -/
def Sobolev1JetLp.candidateWeakFDeriv (J : Sobolev1JetLp mu Omega p) : E → E →L[ℝ] ℝ :=
  fun x => innerSL ℝ (Sobolev1JetLp.gradient J x)

/-- The defining formula of the candidate weak Fréchet derivative. It is not a simp lemma: simp
evaluates the candidate at a vector with `Sobolev1JetLp.candidateWeakFDeriv_apply`. -/
theorem Sobolev1JetLp.candidateWeakFDeriv_def (J : Sobolev1JetLp mu Omega p) (x : E) :
    Sobolev1JetLp.candidateWeakFDeriv J x = innerSL ℝ (Sobolev1JetLp.gradient J x) := (rfl)

@[simp]
theorem Sobolev1JetLp.candidateWeakFDeriv_apply (J : Sobolev1JetLp mu Omega p) (x v : E) :
    Sobolev1JetLp.candidateWeakFDeriv J x v = ⟪v, Sobolev1JetLp.gradient J x⟫_ℝ := by
  rw [Sobolev1JetLp.candidateWeakFDeriv, innerSL_apply_apply, real_inner_comm]

/-! ### The weak Sobolev space `W^{1,p}(Ω)` -/

variable [OpensMeasurableSpace E] [mu.IsAddHaarMeasure]

/-- A value-gradient jet as a jet of `TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)`: the value is
kept, and the `E`-valued gradient becomes the field of continuous linear functionals
`x ↦ ⟪·, ∇u x⟫`. -/
private def toWeakDerivStepJet :
    Sobolev1JetLp mu Omega p →L[ℝ]
      WeakDerivStepJetLp mu Omega p (Lp ℝ p (mu.restrict Omega)) ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (Sobolev1JetLp.value.prod
      (((innerSL ℝ (E := E)).compLpL p (mu.restrict Omega)).comp Sobolev1JetLp.gradient))

omit [OpensMeasurableSpace E] [mu.IsAddHaarMeasure] in
/-- The first component of `toWeakDerivStepJet J` is the value of `J`. -/
private theorem fst_toWeakDerivStepJet (J : Sobolev1JetLp mu Omega p) :
    WithLp.fst (toWeakDerivStepJet J) = Sobolev1JetLp.value J := by
  simp only [toWeakDerivStepJet, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_fst]

omit [OpensMeasurableSpace E] [mu.IsAddHaarMeasure] in
/-- The second component of `toWeakDerivStepJet J` is the gradient of `J`, read as the field of
functionals `x ↦ ⟪·, ∇u x⟫`. -/
private theorem snd_toWeakDerivStepJet (J : Sobolev1JetLp mu Omega p) :
    WithLp.snd (toWeakDerivStepJet J) =
      (innerSL ℝ (E := E)).compLpL p (mu.restrict Omega) (Sobolev1JetLp.gradient J) := by
  simp only [toWeakDerivStepJet, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_snd]

/-- The first-order weak Sobolev subspace: the preimage of the closed weak-derivative graph
`TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)`, with the identity base, under the map reading the
gradient of a jet as a field of functionals.  Its members are the `Lᵖ` value-gradient jets
satisfying the weak integration-by-parts identity against every test function
(`TauCeti.mem_w1pSubmodule_iff`). -/
def w1pSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 <= p)] : ClosedSubmodule ℝ (Sobolev1JetLp mu Omega p) :=
  (weakDerivStepSubmodule mu Omega p
    (ContinuousLinearMap.id ℝ (Lp ℝ p (mu.restrict Omega)))).comap toWeakDerivStepJet

/-- Membership in `w1pSubmodule` is the family of weak integration-by-parts identities. -/
theorem mem_w1pSubmodule_iff (J : Sobolev1JetLp mu Omega p) :
    J ∈ w1pSubmodule mu Omega p ↔
      ∀ (phi : 𝓓(Omega, ℝ)) (v : E),
        ∫ x in Omega, (lineDeriv ℝ (phi : E → ℝ) x v * Sobolev1JetLp.value J x +
          phi x * Sobolev1JetLp.candidateWeakFDeriv J x v) ∂mu = 0 := by
  rw [w1pSubmodule, ClosedSubmodule.mem_comap, mem_weakDerivStepSubmodule_iff]
  refine forall₂_congr fun phi v => ?_
  symm
  let _ : (ENNReal.conjExponent p).HolderConjugate p := ENNReal.HolderConjugate.symm
  have hd : MemLp (fun x => lineDeriv ℝ (phi : E → ℝ) x v) (ENNReal.conjExponent p)
      (mu.restrict Omega) := by
    have hmem := memLp_testFunction (mu := mu) (ENNReal.conjExponent p)
      (TestFunction.lineDerivCLM ℝ v phi)
    rwa [show ((TestFunction.lineDerivCLM ℝ v phi : 𝓓(Omega, ℝ)) : E → ℝ) =
      fun x => lineDeriv ℝ (phi : E → ℝ) x v from
        funext fun _ => TestFunction.lineDerivCLM_apply_of_le le_top] at hmem
  have hcand : MemLp (fun x => Sobolev1JetLp.candidateWeakFDeriv J x v) p
      (mu.restrict Omega) := by
    simp only [Sobolev1JetLp.candidateWeakFDeriv_apply]
    exact (Lp.memLp (Sobolev1JetLp.gradient J)).const_inner v
  have h1 : Integrable (fun x => lineDeriv ℝ (phi : E → ℝ) x v * Sobolev1JetLp.value J x)
      (mu.restrict Omega) := hd.integrable_mul (Lp.memLp _)
  have h2 : Integrable (fun x => phi x * Sobolev1JetLp.candidateWeakFDeriv J x v)
      (mu.restrict Omega) :=
    (memLp_testFunction (mu := mu) (ENNReal.conjExponent p) phi).integrable_mul hcand
  have hsnd : (fun x => phi x • (WithLp.snd (toWeakDerivStepJet J) :
      Lp (E →L[ℝ] ℝ) p (mu.restrict Omega)) x v) =ᵐ[mu.restrict Omega]
      fun x => phi x * Sobolev1JetLp.candidateWeakFDeriv J x v := by
    rw [snd_toWeakDerivStepJet]
    filter_upwards [(innerSL ℝ (E := E)).coeFn_compLpL (μ := mu.restrict Omega) (p := p)
      (Sobolev1JetLp.gradient J)] with x hx
    rw [hx, smul_eq_mul, Sobolev1JetLp.candidateWeakFDeriv]
  rw [integral_add h1 h2, ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← setIntegral_smul_eq_integral_smul, integral_congr_ae hsnd, fst_toWeakDerivStepJet,
    ContinuousLinearMap.id_apply]
  simp only [smul_eq_mul]

/-- The first-order, real-valued weak Sobolev space `W^{1,p}(Ω)`, represented by its value and
weak gradient. -/
abbrev W1p (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 <= p)] := (w1pSubmodule mu Omega p).toSubmodule

/-- `W^{1,p}(Ω)` is complete in its value-gradient graph norm. -/
instance [CompleteSpace E] : CompleteSpace (W1p mu Omega p) :=
  (w1pSubmodule mu Omega p).isClosed.completeSpace_coe

/-- The `Lᵖ` value component of a Sobolev function, as a continuous linear projection. -/
def W1p.value : W1p mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  Sobolev1JetLp.value.comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL

/-- The `Lᵖ` weak-gradient component of a Sobolev function, as a continuous linear projection. -/
def W1p.gradient : W1p mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  Sobolev1JetLp.gradient.comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL

/-- `W1p.value` is the ambient jet projection precomposed with the inclusion, so the Sobolev
value component *is* the value component of the underlying ambient jet. -/
theorem W1p.value_coe (u : W1p mu Omega p) :
    W1p.value u = Sobolev1JetLp.value (u : Sobolev1JetLp mu Omega p) := (rfl)

/-- The Sobolev value component agrees almost everywhere with the first component of its
ambient value-gradient jet. -/
theorem W1p.value_apply_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value u x = WithLp.fst ((u : Sobolev1JetLp mu Omega p) x) := by
  rw [W1p.value_coe]
  exact Sobolev1JetLp.value_apply_ae (u : Sobolev1JetLp mu Omega p)

/-- As for `TauCeti.W1p.value_coe`: the Sobolev gradient component is the gradient component of
the underlying ambient jet. -/
theorem W1p.gradient_coe (u : W1p mu Omega p) :
    W1p.gradient u = Sobolev1JetLp.gradient (u : Sobolev1JetLp mu Omega p) := (rfl)

/-- The Sobolev gradient component agrees almost everywhere with the second component of its
ambient value-gradient jet. -/
theorem W1p.gradient_apply_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient u x = WithLp.snd ((u : Sobolev1JetLp mu Omega p) x) := by
  rw [W1p.gradient_coe]
  exact Sobolev1JetLp.gradient_apply_ae (u : Sobolev1JetLp mu Omega p)

/-- The directional weak derivative `x ↦ ⟪v, ∇u x⟫` as a continuous linear map from `W1p` to
real `Lᵖ`. -/
def W1p.directionalGradientL (v : E) : W1p mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  ((innerSL ℝ v).compLpL p (mu.restrict Omega)).comp W1p.gradient

/-- The directional weak derivative is almost everywhere the inner product of the direction with
the weak gradient. -/
theorem W1p.coeFn_directionalGradientL (v : E) (u : W1p mu Omega p) :
    W1p.directionalGradientL v u =ᵐ[mu.restrict Omega] fun x ↦ ⟪v, W1p.gradient u x⟫_ℝ := by
  simpa only [W1p.directionalGradientL, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply] using (innerSL ℝ v).coeFn_compLpL (W1p.gradient u)

/-- Two Sobolev functions are equal when their value and weak-gradient components are equal. -/
@[ext]
theorem W1p.ext {u v : W1p mu Omega p}
    (hvalue : W1p.value u = W1p.value v)
    (hgradient : W1p.gradient u = W1p.gradient v) : u = v :=
  Subtype.ext (Sobolev1JetLp.ext hvalue hgradient)

/-- The norm of a Sobolev function controls the norm of its value component. -/
theorem W1p.norm_value_le (u : W1p mu Omega p) : ‖W1p.value u‖ ≤ ‖u‖ :=
  Sobolev1JetLp.norm_value_le u.val

/-- The norm of a Sobolev function controls the norm of its weak gradient. -/
theorem W1p.norm_gradient_le (u : W1p mu Omega p) : ‖W1p.gradient u‖ ≤ ‖u‖ :=
  Sobolev1JetLp.norm_gradient_le u.val

/-- The norm of a Sobolev function is at most the sum of the norms of its value and its weak
gradient. -/
theorem W1p.norm_le_norm_value_add_norm_gradient (u : W1p mu Omega p) :
    ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ :=
  Sobolev1JetLp.norm_le_norm_value_add_norm_gradient u.val

/-- Almost everywhere on `Ω`, the squared norm of the jet of a Sobolev function is the sum of the
squared norms of its value and its weak gradient. -/
theorem W1p.norm_apply_sq_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖(u : Sobolev1JetLp mu Omega p) x‖ ^ 2 = ‖W1p.value u x‖ ^ 2 + ‖W1p.gradient u x‖ ^ 2 := by
  filter_upwards [W1p.value_apply_ae u, W1p.gradient_apply_ae u] with x hv hg
  rw [hv, hg]
  exact WithLp.prod_norm_sq_eq_of_L2 _

/-- **The pointwise jet bound for precompositions.** If `‖g'‖ ≤ M ‖g‖`, then the jet `(a, g')` has
norm at most `max 1 M` times the norm of the jet `(a, g)`. -/
theorem Sobolev1Jet.norm_toLp_le_max_one_mul {F F' : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup F'] (a : ℝ) {g : F} {g' : F'} {M : ℝ} (h : ‖g'‖ ≤ M * ‖g‖) :
    ‖(WithLp.toLp 2 (a, g') : Sobolev1Jet F')‖ ≤
      max 1 M * ‖(WithLp.toLp 2 (a, g) : Sobolev1Jet F)‖ := by
  have h1M : 1 ≤ max 1 M := le_max_left _ _
  have h' : ‖g'‖ ≤ max 1 M * ‖g‖ :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h' 2, sq_nonneg ‖a‖,
    mul_le_mul h1M h1M zero_le_one (by positivity)]

/-- The ambient jet of a Sobolev function is almost everywhere its value-gradient pair. -/
theorem W1p.coe_ae_eq_toLp_value_gradient (u : W1p mu Omega p) :
    (u : Sobolev1JetLp mu Omega p) =ᵐ[mu.restrict Omega]
      fun x => WithLp.toLp 2 (W1p.value u x, W1p.gradient u x) := by
  filter_upwards [W1p.value_apply_ae u, W1p.gradient_apply_ae u] with x hv hg
  rw [hv, hg]
  simp only [WithLp.fst, WithLp.snd, Prod.mk.eta, WithLp.toLp_ofLp]

/-- The integral of the squared Sobolev gradient is its squared `L²` norm. -/
theorem W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u : W1p mu Omega 2) :
    ∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu = ‖W1p.gradient u‖ ^ 2 :=
  Lp.integral_norm_sq_eq_norm_sq (W1p.gradient u)

/-- Convergence in the first-order Sobolev norm is equivalent to convergence of both the
value and the weak gradient in `Lᵖ`. -/
theorem W1p.tendsto_iff_value_gradient {I : Type*} {l : Filter I}
    {v : I → W1p mu Omega p} {u : W1p mu Omega p} :
    Filter.Tendsto v l (nhds u) ↔
      Filter.Tendsto (fun i => W1p.value (v i)) l (nhds (W1p.value u)) ∧
      Filter.Tendsto (fun i => W1p.gradient (v i)) l (nhds (W1p.gradient u)) := by
  refine ⟨fun h => ⟨(W1p.value.continuous.tendsto u).comp h,
    (W1p.gradient.continuous.tendsto u).comp h⟩, fun ⟨hv, hg⟩ => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using hv.add hg)
  simpa only [map_sub] using
    W1p.norm_le_norm_value_add_norm_gradient (v i - u)

/-! ### Identification with weak Fréchet derivatives -/

section WeakDerivIdentification

variable [FiniteDimensional ℝ E]

/-- A jet belongs to `w1pSubmodule` exactly when its value component has the recorded gradient as
its weak Fréchet derivative. -/
theorem mem_w1pSubmodule_iff_hasWeakFDerivOn (J : Sobolev1JetLp mu Omega p) :
    J ∈ w1pSubmodule mu Omega p ↔
      HasWeakFDerivOn mu Omega (Sobolev1JetLp.value J)
        (Sobolev1JetLp.candidateWeakFDeriv J) := by
  rw [w1pSubmodule, ClosedSubmodule.mem_comap,
    mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn, fst_toWeakDerivStepJet,
    ContinuousLinearMap.id_apply]
  have hderiv : (WithLp.snd (toWeakDerivStepJet J) :
      Lp (E →L[ℝ] ℝ) p (mu.restrict Omega)) =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.candidateWeakFDeriv J := by
    rw [snd_toWeakDerivStepJet]
    exact (innerSL ℝ (E := E)).coeFn_compLpL (Sobolev1JetLp.gradient J)
  exact ⟨fun h => h.congr_ae_deriv hderiv, fun h => h.congr_ae_deriv hderiv.symm⟩

/-- Construct a Sobolev function from its `Lᵖ` value and weak-gradient components. -/
def W1p.mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) : W1p mu Omega p :=
  ⟨assembleSobolev1JetLp u g, (mem_w1pSubmodule_iff_hasWeakFDerivOn _).mpr (by
    rw [value_assembleSobolev1JetLp]
    convert h using 1
    funext x
    rw [Sobolev1JetLp.candidateWeakFDeriv, gradient_assembleSobolev1JetLp])⟩

/-- The value component of `W1p.mk u g h` is `u`. -/
@[simp]
theorem W1p.value_mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) :
    W1p.value (W1p.mk u g h) = u :=
  value_assembleSobolev1JetLp u g

/-- The gradient component of `W1p.mk u g h` is `g`. -/
@[simp]
theorem W1p.gradient_mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) :
    W1p.gradient (W1p.mk u g h) = g :=
  gradient_assembleSobolev1JetLp u g

/-- The value-gradient pair represented by an element of `W1p` satisfies the weak derivative
identity. -/
theorem W1p.hasWeakFDerivOn (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (W1p.value u)
      (fun x => innerSL ℝ (W1p.gradient u x)) :=
  (mem_w1pSubmodule_iff_hasWeakFDerivOn u.val).mp u.property

section
variable [BorelSpace E]

/-- **A Sobolev function vanishing on an open subset has vanishing weak gradient there.** The
weak gradient is determined almost everywhere by the function on every open set
(`TauCeti.HasWeakFDerivOn.ae_eq`), and the zero function has zero weak gradient. -/
theorem W1p.gradient_ae_eq_zero_of_value_ae_eq_zero {V : Opens E} (hV : V ≤ Omega)
    {u : W1p mu Omega p} (hu : ∀ᵐ x ∂mu.restrict (V : Set E), W1p.value u x = 0) :
    ∀ᵐ x ∂mu.restrict (V : Set E), W1p.gradient u x = 0 := by
  have hzero : HasWeakFDerivOn mu V (W1p.value u) 0 :=
    hasWeakFDerivOn_zero.congr_ae (by filter_upwards [hu] with x hx; exact hx.symm)
  filter_upwards [((W1p.hasWeakFDerivOn u).mono hV).ae_eq hzero] with x hx
  have h0 : innerSL ℝ (W1p.gradient u x) = innerSL ℝ (0 : E) := by
    rw [map_zero]
    simpa using hx
  exact innerSL_inj.1 h0

/-- **The weak gradient of a Sobolev function vanishing off a closed set vanishes off it.**  If
`u ∈ W^{1,p}(Ω)` vanishes almost everywhere outside a closed set `K`, then so does its weak
gradient, because `u` vanishes on the open set `Ω \ K`. -/
theorem W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed {K : Set E}
    {u : W1p mu Omega p} (hK : IsClosed K)
    (hu : ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∉ K → W1p.value u x = 0) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∉ K → W1p.gradient u x = 0 := by
  have hmeas : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  have humu : ∀ᵐ x ∂mu, x ∈ (Omega : Set E) → x ∉ K → W1p.value u x = 0 :=
    (ae_restrict_iff' hmeas).1 hu
  set V : Opens E := ⟨(Omega : Set E) \ K, Omega.isOpen.sdiff hK⟩
  have hVmeas : MeasurableSet (V : Set E) := V.isOpen.measurableSet
  have hvalV : ∀ᵐ x ∂mu.restrict (V : Set E), W1p.value u x = 0 := by
    rw [ae_restrict_iff' hVmeas]
    filter_upwards [humu] with x hx hxV
    exact hx hxV.1 hxV.2
  have hgradV := (ae_restrict_iff' hVmeas).1
    (W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (V := V) Set.sdiff_subset hvalV)
  rw [ae_restrict_iff' hmeas]
  filter_upwards [hgradV] with x hx hxO hxK
  exact hx ⟨hxO, hxK⟩

/-- Two Sobolev functions are equal when their `Lᵖ` value components are equal.  Uniqueness of
weak derivatives determines the gradient component. -/
@[ext]
theorem W1p.ext_value {u v : W1p mu Omega p} (hvalue : W1p.value u = W1p.value v) : u = v := by
  apply W1p.ext hvalue
  apply Lp.ext
  have hderiv :
      (fun x => innerSL ℝ (W1p.gradient u x)) =ᵐ[mu.restrict Omega]
        fun x => innerSL ℝ (W1p.gradient v x) := by
    apply (W1p.hasWeakFDerivOn u).ae_eq
    simpa only [hvalue] using W1p.hasWeakFDerivOn v
  filter_upwards [hderiv] with x hx
  exact innerSL_inj.mp hx

end

end WeakDerivIdentification

end TauCeti
