/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.EnergyForm.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Basic
public import WeightedYTD.Library.TauCeti.Analysis.PDE.LowerOrder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The pointwise integrand of a divergence-form energy bilinear form

For a divergence-form operator `L u = -∂ᵢ(aⁱʲ ∂ⱼ u) + bⁱ ∂ᵢ u + c u`, the weak (energy)
bilinear form is

`a(u, v) = ∫_Ω (aⁱʲ ∂ⱼu ∂ᵢv + bⁱ ∂ᵢu v + c u v)`,

whose integrand at a point `x` depends only on the *jets* `(u(x), ∇u(x))` and
`(v(x), ∇v(x))`, that is, on pairs in `ℝ × EuclideanSpace ℝ n`. This file assembles the
three pointwise coefficient forms already available

* the principal matrix form `matrixBilinearForm (a x)` (in
  `TauCeti.Analysis.PDE.Ellipticity.BilinearForm`),
* the drift form `driftForm (b x)` and the mass form `massForm (c x)` (in
  `TauCeti.Analysis.PDE.LowerOrder`),

into a single bundled continuous bilinear form on jets, `energyIntegrand (a x) (b x) (c x)`,
matching `(U, V) ↦ ⟨a(x) U.2, V.2⟩ + ⟪b(x), U.2⟫ V.1 + c(x) U.1 V.1`, where `U.2 = ∇u`,
`U.1 = u`. Integrating this jet form over `Ω` against the jets of `u` and `v` recovers the
energy bilinear form.

The two estimates the energy method needs are proved pointwise, with their constants left
explicit (never hidden in a `∃ C`):

* **boundedness**: the operator norm of the jet form is at most `Λ + β + γ`, the sum of the
  ellipticity, drift, and mass constants;
* **Gårding's inequality (pointwise)**: with a sign condition `c ≥ 0` on the mass
  coefficient, the diagonal of the jet form is bounded below by
  `(λ/2)‖∇u‖² − (β²/2λ)|u|²`, the integrand-level version of Gårding's
  `a(u, u) ≥ α‖u‖²_{H¹} − K‖u‖²_{L²}`. The drift is absorbed by Young's inequality, paid
  for out of half of the ellipticity floor.

## Main declarations

* `TauCeti.PDE.energyIntegrand`: the bundled jet bilinear form of a divergence-form operator.
* `TauCeti.PDE.energyIntegrand_apply`, `TauCeti.PDE.energyIntegrand_self`: its value and its
  diagonal value.
* `TauCeti.PDE.energyIntegrand_one_zero_zero_apply`,
  `TauCeti.PDE.energyIntegrand_one_zero_zero_self`: the Laplacian model `−Δ`, whose jet form
  is the Dirichlet integrand `⟨∇u, ∇v⟩`, with diagonal `‖∇u‖²`.
* `TauCeti.PDE.energyIntegrand_one_zero_mass_apply`,
  `TauCeti.PDE.energyIntegrand_one_zero_mass_self`: the shifted Laplacian model `−Δ + c`,
  whose jet form is `⟨∇u, ∇v⟩ + c u v`.
* `TauCeti.PDE.norm_energyIntegrand_apply_le_of_bounds`,
  `TauCeti.PDE.opNorm_energyIntegrand_le_of_bounds`: pointwise boundedness with explicit
  constant `Λ + β + γ`.
* `TauCeti.PDE.garding_energyIntegrand_self_of_bounds`: the pointwise Gårding lower bound
  on the diagonal.

The main estimates take single coefficients and inline bounds (`‖b₀‖ ≤ β`, and so on).
-/

public section

namespace TauCeti

namespace PDE

open Matrix
open scoped InnerProductSpace

variable {n : Type*} [Fintype n]

/-- Local classical decidable equality for finite coordinate indices in energy-form proofs. -/
noncomputable local instance energyFormDecidableEq : DecidableEq n := Classical.decEq n

/-- The pointwise weak-form (energy) integrand of a divergence-form operator
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`, as a bundled continuous bilinear form on jets
`(value, gradient) ∈ ℝ × EuclideanSpace ℝ n`.

On jets `U = (u, ∇u)` and `V = (v, ∇v)` it evaluates to
`⟨a ∇u, ∇v⟩ + ⟪b, ∇u⟫ v + c u v`, the integrand of `a(u, v)`. Bundling it as a
`ContinuousLinearMap` lets it feed Mathlib's bounded-bilinear-form and Lax--Milgram APIs
once the energy form is integrated over the Sobolev space.

The index convention is `(a ∇u)ⁱ = aⁱʲ ∂ⱼu`: the principal term is `aⁱʲ ∂ⱼu ∂ᵢv`, so the
operator is `-div (a ∇u) = -∂ᵢ(aⁱʲ ∂ⱼu)`. The matrix `a` need not be symmetric, and for a
non-symmetric `a` this differs from `-div (aᵀ ∇u) = -∂ⱼ(aⁱʲ ∂ᵢu)`. -/
noncomputable def energyIntegrand (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) :
    (ℝ × EuclideanSpace ℝ n) →L[ℝ] (ℝ × EuclideanSpace ℝ n) →L[ℝ] ℝ :=
  letI := Classical.decEq n
  (matrixBilinearForm A).flip.bilinearComp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n))
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n))
    + (driftForm b).flip.bilinearComp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n))
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n))
    + (massForm c).bilinearComp
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n))
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n))

/-- The jet form evaluates to `⟨a ∇u, ∇v⟩ + ⟪b, ∇u⟫ v + c u v` on jets `U`, `V`. -/
@[simp]
lemma energyIntegrand_apply (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ)
    (U V : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand A b c U V
      = matrixBilinearForm A V.2 U.2 + driftForm b V.1 U.2 + massForm c U.1 V.1 := by
  simp [energyIntegrand]

/-- The diagonal of the jet form, the energy density `⟨a ∇u, ∇u⟩ + ⟪b, ∇u⟫ u + c u²`. -/
lemma energyIntegrand_self (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (c : ℝ) (U : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand A b c U U
      = A.toQuadraticForm' U.2 + ⟪b, U.2⟫_ℝ * U.1 + c * U.1 ^ 2 := by
  rw [energyIntegrand_apply, matrixBilinearForm_self, driftForm_apply, massForm_apply]
  ring

variable {lam Lam beta gamma : ℝ}

/-- Pointwise boundedness of the jet form with explicit constant `Λ + β + γ`: the principal,
drift, and mass contributions are each controlled by the corresponding constant times the jet
norms. -/
lemma norm_energyIntegrand_apply_le_of_bounds (hLam : 0 ≤ Lam)
    {A : Matrix n n ℝ} {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (ha : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hb : ‖b₀‖ ≤ beta) (hc : ‖c₀‖ ≤ gamma) (U V : ℝ × EuclideanSpace ℝ n) :
    ‖energyIntegrand A b₀ c₀ U V‖ ≤ (Lam + beta + gamma) * ‖U‖ * ‖V‖ := by
  have hmat : ‖matrixBilinearForm A V.2 U.2‖ ≤ Lam * ‖U‖ * ‖V‖ :=
    (matrixBilinearForm_apply_norm_le_of_upper_bound hLam ha (norm_snd_le V)
      (norm_snd_le U)).trans_eq (mul_right_comm _ _ _)
  have hdrift : ‖driftForm b₀ V.1 U.2‖ ≤ beta * ‖U‖ * ‖V‖ :=
    (norm_driftForm_apply_le_of_norm_le_of_le hb (norm_fst_le V) (norm_snd_le U)).trans_eq
      (mul_right_comm _ _ _)
  have hmass : ‖massForm c₀ U.1 V.1‖ ≤ gamma * ‖U‖ * ‖V‖ :=
    norm_massForm_apply_le_of_norm_le_of_le hc (norm_fst_le U) (norm_fst_le V)
  rw [energyIntegrand_apply]
  exact norm_add₃_le.trans <| (add_le_add (add_le_add hmat hdrift) hmass).trans_eq (by ring)

/-- The operator norm of the pointwise jet form is at most `Λ + β + γ`.

This finite-dimensional estimate is consumed after integration to prove boundedness of the
Sobolev-space energy form; it is not itself the Lax--Milgram boundedness hypothesis. -/
lemma opNorm_energyIntegrand_le_of_bounds (hLam : 0 ≤ Lam)
    {A : Matrix n n ℝ} {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (ha : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hb : ‖b₀‖ ≤ beta) (hc : ‖c₀‖ ≤ gamma) :
    ‖energyIntegrand A b₀ c₀‖ ≤ Lam + beta + gamma := by
  have hbeta : 0 ≤ beta := (norm_nonneg b₀).trans hb
  have hgamma : 0 ≤ gamma := (norm_nonneg c₀).trans hc
  refine (energyIntegrand A b₀ c₀).opNorm_le_bound₂
    (_root_.add_nonneg (_root_.add_nonneg hLam hbeta) hgamma) ?_
  intro U V
  exact norm_energyIntegrand_apply_le_of_bounds hLam ha hb hc U V

end PDE

end TauCeti
