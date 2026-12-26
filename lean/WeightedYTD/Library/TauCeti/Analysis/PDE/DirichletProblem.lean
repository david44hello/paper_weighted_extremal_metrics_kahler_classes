/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.DirichletProblem of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Sobolev
import WeightedYTD.Library.TauCeti.Algebra.Order.Field.Basic
import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Garding
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Holder
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.L2Space.Pairing
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Duality
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The Dirichlet problem: existence and uniqueness of a weak solution

For a divergence-form operator

`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`

whose energy form is coercive on `H¹₀(Ω)`, the homogeneous Dirichlet problem `L u = f` in `Ω`,
`u = 0` on `∂Ω`, has a unique weak solution. This file assembles that theorem out of pieces
that are already in place: the bundled energy form `TauCeti.PDE.energyFormH1L0` from
`TauCeti/Analysis/PDE/EnergyForm/Sobolev.lean`, its lower bounds from
`TauCeti/Analysis/PDE/EnergyForm/Garding.lean`, and the variational form of
Lax--Milgram `IsCoercive.existsUnique_forall_eq` from
`TauCeti/Analysis/InnerProductSpace/LaxMilgram.lean`.

## The weak formulation

A weak solution is a function `u ∈ H¹₀(Ω)` satisfying

`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`,

which is `TauCeti.PDE.IsWeakSolutionDirichlet`. Two hypotheses are hidden in that sentence and
neither is a boundary-regularity assumption. The homogeneous boundary condition is carried by
membership in `H¹₀(Ω) = W^{1,2}_0(Ω)`, the closure of `C_c^∞(Ω)`, so no trace operator and no
regularity of `∂Ω` is needed to state it. The right-hand side is an `L²(Ω)` function paired
against the *value* component of the test function, which is what makes it a continuous linear
functional on `H¹₀(Ω)`: `TauCeti.PDE.dirichletForcing`, of norm at most `‖f‖_{L²}` because the
value component of a Sobolev jet is dominated by the graph norm.

## Where coercivity comes from

Lax--Milgram needs `IsCoercive`, that is `∃ C > 0, ∀ u, C‖u‖‖u‖ ≤ a(u, u)`, and the energy-form
file supplies exactly such diagonal lower bounds without packaging them.
`TauCeti.PDE.isCoercive_energyFormH1L0` packages such a bound as coercivity.

On any open domain, a lower bound `δ` on the potential can absorb the drift. When the drift
bound `β` satisfies `β² < 4λδ`, one can choose `0 < ε < λ` with `β² < 4εδ`. This gives the
coercivity constant `min (λ - ε) (δ - β²/(4ε))`, even on all of Euclidean space, in
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`.

When the domain is a ball `B(x₀, ρ)`, its radius gives the Poincaré bound
`‖v‖_{L²} ≤ ρ ‖∇v‖_{L²}` on `H¹₀(B(x₀, ρ))`. For nonnegative potential and `2βρ ≤ λ`,
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball` uses this bound
to solve the problem for every `H⁻¹` forcing.

For domains contained in a slab or a ball, and for the bounded-domain and Poisson applications,
see `TauCeti/Analysis/PDE/DirichletProblem/Poincare.lean`. When coercivity is unavailable, see
`TauCeti/Analysis/PDE/FredholmAlternative.lean` for the Fredholm alternative.

## Prescribed boundary values

The inhomogeneous boundary condition `u = g` on `∂Ω`, for boundary values given by a function
`g ∈ H¹(Ω)`, is again carried by `H¹₀(Ω)`: it means `u - g ∈ H¹₀(Ω)`.
`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq` solves the resulting
problem for a forcing `ℓ ∈ H⁻¹(Ω) = (H¹₀(Ω))*` by applying Lax--Milgram to `u - g`, with
right-hand side `v ↦ ℓ v - a(g, v)`. The reduction itself, for existence and for unique
existence, holds for every bounded form and is, in the namespace `TauCeti.PDE`,
`exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_exists_w1p0` and
`existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0`.
The solution obeys the estimate `‖u - g‖ ≤ (‖ℓ‖ + ‖a‖ ‖g‖) / C`, and for a symmetric form it
minimizes the Dirichlet energy `a(v, v) / 2 - ℓ (v - g)` over `g + H¹₀(Ω)`. For `L = -Δ` and
`ℓ = 0` the solution is the *harmonic replacement* of `g`, the comparison function of the
Campanato approach to regularity (`TauCeti/Analysis/PDE/Regularity/HarmonicReplacement.lean`).
On a bounded Lipschitz domain the condition `u - g ∈ H¹₀(Ω)` is the trace condition `u = g` on
`∂Ω` (`TauCeti/Analysis/PDE/DirichletProblem/Trace.lean`).

## A priori bound

`TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet` records the energy estimate `‖u‖_{H¹} ≤ ‖f‖/C`
attached to a coercivity constant `C`. It is proved for *every* weak solution rather than for
the constructed one, so it is available before, and independently of, uniqueness.

## Main declarations

* `TauCeti.PDE.dirichletForcing`: the `L²` right-hand side as a continuous linear functional on
  `H¹₀(Ω)`, with `TauCeti.PDE.norm_dirichletForcing_le`.
* `TauCeti.PDE.divergenceForcing`: the divergence-form right-hand side `∂ᵢFⁱ`, `F ∈ L²(Ω; ℝⁿ)`,
  as the continuous linear functional `v ↦ -∫_Ω ⟪F, ∇v⟫` on `H¹₀(Ω)`, with
  `TauCeti.PDE.norm_divergenceForcing_le`.
* `TauCeti.PDE.IsWeakSolutionDirichlet`: the weak formulation of `L u = f` in `Ω`, `u = 0` on
  `∂Ω`.
* `TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction` and
  `TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction`: for bounded coefficients it is
  enough to test the weak formulation against `C_c^∞(Ω)`; conversely
  `TauCeti.PDE.IsWeakSolutionDirichlet.energyFormH1_ofTestFunctionₗ` tests a weak solution against
  `C_c^∞(Ω)` with no hypothesis on the coefficients.
* `TauCeti.PDE.isCoercive_energyFormH1L0`: a diagonal lower bound packaged as `IsCoercive`, and
  `TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound`: coercivity
  when the potential absorbs the drift.
* `TauCeti.PDE.weakSolutionDirichlet` and
  `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet`: the Lax--Milgram solution and the
  existence-and-uniqueness theorem.
* `TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet`: the energy estimate `‖u‖ ≤ ‖f‖/C`.
* `TauCeti.PDE.UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le`: the energy
  estimate `‖u‖_{H¹} ≤ (2/λ) (‖f‖ + κ ‖u‖_{L²})` from Gårding's inequality, with no coercivity.
* `TauCeti.PDE.weakEquationGraph` and `TauCeti.PDE.isClosed_weakEquationGraph`: the pairs
  `(u, f)` with `L u = f` weakly and no boundary condition form a closed subspace of
  `H¹(Ω) × L²(Ω)`.
* `TauCeti.PDE.dirichletGraph` and `TauCeti.PDE.isClosed_dirichletGraph`: the pairs `(u, f)` of
  a weak solution and its datum form a closed subspace of `H¹(Ω) × L²(Ω)`;
  `TauCeti.PDE.mk_mem_dirichletGraph_iff` identifies membership with
  `TauCeti.PDE.IsWeakSolutionDirichlet`.
* `TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`: existence and
  uniqueness for prescribed boundary values `u = g` on `∂Ω`, `g ∈ H¹(Ω)`, and forcing
  `ℓ ∈ H⁻¹(Ω)`.
* `TauCeti.PDE.norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`: the
  energy estimate comparing two problems with different coefficients, data and boundary values,
  and its case `TauCeti.PDE.norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`, the
  energy estimate with boundary values.
* `TauCeti.PDE.energyFormH1_self_div_two_le_of_forall_energyFormH1_eq`: Dirichlet's principle
  for symmetric forms.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`:
  existence and uniqueness on an arbitrary open domain when the potential absorbs the drift.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`:
  existence and uniqueness for `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = ℓ`, `c ≥ 0`, on a domain of finite measure
  for every `ℓ ∈ H⁻¹(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top`:
  a weak solution in `H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼv) = ∂ᵢHⁱ`, `H ∈ L²(Ω; ℝⁿ)`, on a domain of finite
  measure.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball`: existence and
  uniqueness for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = ℓ`, `c ≥ 0`, on a ball `B(x₀, ρ)` with `2βρ ≤ λ`,
  for every `ℓ ∈ H⁻¹`.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp`:
  existence and uniqueness for `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f`, `c ≥ 0`, on a domain of finite measure
  with data `f ∈ Lʳ(Ω)`, `r > max 1 (2n/(n+2))`, which need not be square integrable.
* `TauCeti.PDE.UniformlyEllipticOn.forall_energyFormH1_sub_eq_divergence`: the difference of the
  weak solutions in `H¹₀(Ω)` for divergence data `G₁, G₂` is the weak solution for `G₁ - G₂`.
* `TauCeti.PDE.energyFormIntegral_jetField_ofExponentLEL_eq_divergence`: such a weak solution,
  read in `W^{1,p}_0(Ω)` for `p ≤ 2`, satisfies the equation against `W^{1,q}_0(Ω)` for `q ≥ 2`.
* `TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`: an
  estimate `‖∇u‖_{Lᵖ} ≤ D ‖G‖_{Lᵖ}` for square integrable divergence data `G`, `p ≤ 2`, gives
  solutions in `W^{1,p}_0(Ω)` with the same estimate for all data `F ∈ Lᵖ(Ω; ℝⁿ)`.
## References

L. C. Evans, *Partial Differential Equations*, Section 6.2.2 (existence of weak solutions);
D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Chapter 8, Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
-- The shortcut instances of the energy-form file, so that the operator norm of the bundled
-- energy form `TauCeti.PDE.energyFormH1L` is found by instance search.
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-! ### The forcing functional -/

/-- The **right-hand side of the Dirichlet problem** as a continuous linear functional on
`H¹₀(Ω)`: an `L²(Ω)` function `f` acts by `v ↦ ∫_Ω f v`, pairing against the value component of
the Sobolev jet. Continuity is automatic from the construction, the value map
`TauCeti.W1p0.valueL` being continuous and the pairing `MeasureTheory.Lp.pairingL` being the `L²`
inner product. -/
def dirichletForcing (f : Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (W1p0 mu Omega 2) :=
  Lp.pairingL f W1p0.valueL

/-- The forcing functional written as the integral `∫_Ω f v` it names. -/
theorem dirichletForcing_apply_eq_setIntegral (f : Lp ℝ 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  rw [dirichletForcing, Lp.pairingL_apply, W1p0.valueL_apply]

/-- The forcing functional is the `L²` inner product against the value component. -/
@[simp] theorem dirichletForcing_apply (f : Lp ℝ 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  rw [dirichletForcing_apply_eq_setIntegral, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [RCLike.inner_apply, mul_comm])

/-! ### The weak formulation -/

/-- **The weak formulation of the homogeneous Dirichlet problem.** `u ∈ H¹₀(Ω)` is a weak
solution of `L u = f` in `Ω`, `u = 0` on `∂Ω`, for
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`, when

`a(u, v) = ∫_Ω f v` for every test function `v ∈ H¹₀(Ω)`.

The boundary condition is not a side condition here: it is membership of `u` in `H¹₀(Ω)`, the
closure of `C_c^∞(Ω)`, so no regularity of `∂Ω` and no trace operator enters the statement.
Nothing is assumed about the coefficients; each theorem below names the hypotheses it uses. -/
def IsWeakSolutionDirichlet (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) : Prop :=
  ∀ v : W1p0 mu Omega 2,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v

/-- Being a weak solution, written out as the integral identity `a(u, v) = ∫_Ω f v`. -/
@[simp] theorem isWeakSolutionDirichlet_iff (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2)
          = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  simp only [IsWeakSolutionDirichlet, dirichletForcing_apply_eq_setIntegral]

/-- **Testing against test functions suffices.** When the energy density is essentially bounded,
so that the energy form is continuous on `H¹(Ω)`, a function `u ∈ H¹(Ω)` satisfies the weak
equation `a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)` as soon as it does for every test function
`v ∈ C_c^∞(Ω)`: both sides are continuous in `v`, and `H¹₀(Ω)` is the closure of `C_c^∞(Ω)`.
No boundary condition is imposed on `u`. -/
theorem forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2)
        = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu := by
  -- On `H¹₀(Ω)`, the integral against `f` is the `L²` inner product with `f`.
  have hforce : ∀ v : W1p0 mu Omega 2, ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ
      = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := fun v =>
    (dirichletForcing_apply f v).symm.trans (dirichletForcing_apply_eq_setIntegral f v)
  have htest : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in Omega, f x * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x ∂mu
        = ∫ x in Omega, f x * φ x ∂mu := fun φ =>
    integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx =>
      congrArg (f x * ·) hx)
  refine ⟨fun h φ => (h ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (htest φ),
    fun h v => ?_⟩
  have hclosed : IsClosed {v : W1p mu Omega 2 |
      energyFormH1L hcoeff u v = ⟪f, W1p.value v⟫_ℝ} :=
    isClosed_eq (energyFormH1L hcoeff u).continuous
      (((innerSL ℝ f).continuous.comp W1p.value.continuous).congr fun v => by
        simp only [Function.comp_apply, innerSL_apply_apply])
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ =>
    ((energyFormH1L_apply hcoeff _ _).trans ((h φ).trans (htest φ).symm)).trans
      (hforce ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).symm) v.property
  rw [← energyFormH1L_apply hcoeff, ← hforce v]
  exact hmem

/-- **Testing against test functions suffices.** When the energy density is essentially bounded,
so that the energy form is continuous on `H¹(Ω)`, `u` is a weak solution as soon as the weak
equation `a(u, φ) = ∫_Ω f φ` holds for every test function `φ ∈ C_c^∞(Ω)`: both sides are
continuous in the test function, and `H¹₀(Ω)` is the closure of `C_c^∞(Ω)`. -/
theorem isWeakSolutionDirichlet_iff_forall_testFunction
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c (u : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu :=
  (isWeakSolutionDirichlet_iff f u).trans
    (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u)

/-! ### The graph of the Dirichlet problem -/

/-! ### Coercivity and Lax--Milgram -/

/-! ### Prescribed boundary values -/

/-! ### Domains of finite measure -/

/-! ### Solutions for `Lᵖ` divergence data -/

/-! ### The Laplacian model -/

end Domain

end PDE

end TauCeti
