/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.EnergyForm.Restriction of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.LowerOrder
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Extension
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Restriction
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Restriction
import WeightedYTD.Library.TauCeti.Analysis.PDE.DirichletProblem
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.Analysis.RCLike.ContinuousMap
import Mathlib.Topology.ContinuousMap.CompactlySupported

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The energy form under restriction to a smaller domain

Let `U ⊆ Ω` be open sets. Testing the restriction `u|_U ∈ H¹(U)` of `u ∈ H¹(Ω)` against
`v ∈ H¹₀(U)` is the same as testing `u` against the zero extension of `v` to `Ω`: both jets of
the extension vanish off `U`, and on `U` the jets of `u` and `u|_U` agree. Consequently a weak
subsolution or supersolution on `Ω` restricts to one on `U`, and a weak solution of `L u = f` on
`Ω` restricts to a weak solution of `L u = f` on `U`. This lets local estimates for weak
subsolutions and supersolutions be proved on a ball, which has finite measure, without global
integrability hypotheses on `Ω`.

## Main declarations

* `TauCeti.PDE.energyFormH1_restrictL`: `a(u|_U, v) = a(u, v₀)` for `v ∈ H¹₀(U)` with zero
  extension `v₀ ∈ H¹₀(Ω)`.
* `TauCeti.PDE.energyFormH1_extendByZeroL`: `a(u₀, v₀) = a(u, v)` for `u, v ∈ H¹₀(U)` with zero
  extensions `u₀, v₀ ∈ H¹₀(Ω)`.
* `TauCeti.PDE.energyFormH1_extendByZeroL_left`: `a(u₀, w) = a(u, w|_U)` for `u ∈ H¹₀(U)` with
  zero extension `u₀ ∈ H¹₀(Ω)` and any `w ∈ H¹(Ω)`.
* `TauCeti.PDE.isCoercive_energyFormH1L0_of_domain_le`: coercivity passes to smaller domains.
* `TauCeti.PDE.energyFormH1_restrictL_nonpos`: weak subsolutions restrict to weak subsolutions.
* `TauCeti.PDE.energyFormH1_restrictL_nonneg`: weak supersolutions restrict to weak
  supersolutions.
* `TauCeti.PDE.energyFormH1_restrictL_add_setIntegral_flux_nonneg`: the same for weak
  supersolutions of an equation with a flux term `-∂ᵢ(eⁱ u)` inside the divergence.
* `TauCeti.PDE.energyFormH1_restrictL_max_nonneg`: a weak supersolution that is nonnegative on
  `U` restricts to a weak supersolution with the mass coefficient `c` replaced by `max c 0`.
* `TauCeti.PDE.energyFormH1_restrictL_add_const_nonpos`,
  `TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg`: the restriction of a weak subsolution
  or supersolution with no mass term, shifted by a constant, is again one.
* `TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg_of_mul_nonneg`: with a mass term `c`, the
  same for a weak supersolution and a shift `δ` with `c δ ≥ 0`.
* `TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg_mass`: with a mass term, the restriction
  of a nonnegative weak supersolution shifted by `δ > 0` is a weak supersolution of the equation
  with the modified mass coefficient `c u⁺ / (u⁺ + δ)`, still bounded by `|c|`.
* `TauCeti.PDE.aestronglyMeasurable_mass_add_const`, `TauCeti.PDE.norm_mass_add_const_le`: that
  mass coefficient is measurable, and bounded by `|c|`.
* `TauCeti.PDE.exists_energyFormH1_restrictL_add_const_nonneg`: the same shift with the mass
  coefficient packaged existentially, as a measurable coefficient bounded by `|c|`.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral`: weak solutions restrict to weak solutions.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_restrictL`: the same for data in `W^{k,2}(Ω)`,
  restricted with it.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_of_eqOn`: the same after replacing the
  principal coefficient by one that agrees with it on the subdomain.
* `TauCeti.PDE.exists_energyFormH1_restrictL_eq_setIntegral`: a weak solution with data in
  `W^{k,2}(Ω)` restricts to a weak solution on an open set between a compactly contained `V` and
  `Ω`, with compact closure in `Ω`.
* `TauCeti.PDE.exists_forcing_restrictL_of_eqOn`: for `b, c ∈ L∞(Ω)`, the restriction of a weak
  solution to a set where the principal coefficient is replaced by an essentially bounded one
  solves the equation without lower-order terms, with an `L²` forcing bounded by
  `‖f‖₂ + ‖b‖_∞ ‖∇u‖₂ + ‖c‖_∞ ‖u‖₂` (`TauCeti.PDE.eLpNorm_sub_inner_gradient_sub_mul_value_le`).
* `TauCeti.PDE.energyFormH1_restrictL_eq_neg_setIntegral_inner`: weak solutions of `L u = div F`
  restrict to weak solutions of the same equation.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner`: weak solutions of
  `L u = f + div F` restrict to weak solutions of the same equation.
* `TauCeti.PDE.setIntegral_sub_setIntegral_inner_le_energyFormH1_restrictL`: weak supersolutions
  of `L u ≥ f + div F` restrict to weak supersolutions of the same inequality.
* `TauCeti.PDE.energyFormH1_restrictL_eq_of_forall_testFunction`: if a continuous functional
  `ℓ` on `H¹(B)` agrees with `a(u, ·)` on test functions on `B ⊆ Ω`, then `a(u|_B, v) = ℓ(v)`
  for every `v ∈ H¹₀(B)`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner`: if `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
  weakly on `Ω`, tested against test functions, then on every open `B ⊆ Ω` on which `a` is
  essentially bounded it satisfies `a(u, v) = ⟪G - c, ∇v⟫_{L²(B)}` for every `v ∈ H¹₀(B)` and
  every constant `c` with `G - c ∈ L²(B)`, since constants have zero divergence. This is the
  hypothesis of the energy estimate for the replacement on a ball.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner_add_inner`: the same for
  `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` with `f ∈ L²(B)`, which gives
  `a(u, v) = ⟪G - c, ∇v⟫_{L²(B)} + ⟪f, v⟫_{L²(B)}`.
* `TauCeti.PDE.energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral`: the
  same equation for the restriction of `u` to `B`, tested against test functions on `B`.
* `energyFormH1_restrictL_extendByZeroL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral`:
  the zero extension of a weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` to an open
  `W ⊇ Ω`, restricted to `W ∩ Ω`, solves the same equation there, tested against test functions.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral`: if `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f`
  weakly on `Ω`, tested against test functions, then on every open `B ⊆ Ω` on which `a` is
  essentially bounded and `f` is square integrable it satisfies `a(u, v) = ∫_B f v` for every
  `v ∈ H¹₀(B)`, with no integrability of `f` on all of `Ω`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner`: the
  same for `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` with `f, G - c ∈ L²(B)` for a constant `c`, in the integral
  form `a(u, v) = ∫_B f v - ∫_B ⟪-(G - c), ∇v⟫`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_of_eqOn`: if `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
  on `Ω`, tested against test functions, then `u|_B` solves `-∂ᵢ(a'ⁱʲ ∂ⱼu) = -div G` on an open
  `B ⊆ Ω`, tested against test functions, for every `a'` equal to `a` on `B`.
* `TauCeti.PDE.inner_toLp_gradient_ofTestFunctionₗ`: the test-function case,
  `⟪G - c, ∇φ⟫_{L²(B)} = ∫_B ⟨G, ∇φ⟩`.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0`: an equation
  `a(u, v) = ∫_B ⟨G, ∇v⟩` tested against `H¹₀(B)` holds for test functions on `B`.
* `TauCeti.PDE.setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq`: an equation
  `a(u, φ) = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` at a test function `φ`, in the integral form
  `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟨G, ∇φ⟩`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_top_eq_setIntegral`: if `v ∈ H¹(ℝⁿ)` solves `Δv = G`
  weakly, tested against compactly supported smooth functions, and `G = -F` on an open `Ω` with
  `F ∈ L²(Ω)`, then `v|_Ω` solves `-Δv = F` weakly on `Ω`, tested against `H¹₀(Ω)`.
* `TauCeti.PDE.energyFormH1_one_zero_zero_restrictL_eq_restrictL`: the Dirichlet forms of the
  restrictions of two functions whose weak gradients agree almost everywhere on `U` coincide.
-/

public section

noncomputable section

open _root_.MeasureTheory Set TopologicalSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega U : Opens (EuclideanSpace ℝ ι)}

/-- The jet field of the zero extension of `v ∈ H¹₀(U)` to `Ω ⊇ U` is the zero extension of the
jet field of `v`. -/
private theorem jetField_extendByZeroL_ae (hU : U ≤ Omega) (v : W1p0 mu U 2) :
    jetField (W1p0.extendByZeroL hU v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
      (U : Set (EuclideanSpace ℝ ι)).indicator (jetField (v : W1p mu U 2)) := by
  have hUn := U.isOpen.nullMeasurableSet (μ := mu)
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hUn hUO (W1p.value (v : W1p mu U 2)),
    coeFn_extendByZeroLpₗᵢ ℝ hUn hUO (W1p.gradient (v : W1p mu U 2))] with x hx hy
  rw [jetField_apply, W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL, hx, hy]
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU, jetField_apply]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, indicator_of_notMem hxU]
    rfl

/-- On `U ⊆ Ω`, the jet field of the restriction `w|_U` of `w ∈ H¹(Ω)` is that of `w`. -/
private theorem jetField_restrictL_ae (hU : U ≤ Omega) (w : W1p mu Omega 2) :
    jetField (W1p.restrictL hU w) =ᵐ[mu.restrict U] jetField w := by
  filter_upwards [W1p.value_restrictL_ae hU w, W1p.gradient_restrictL_ae hU w] with x hx hy
  rw [jetField_apply, jetField_apply, hx, hy]

/-- **The energy form of a restriction.** For open sets `U ⊆ Ω`, `u ∈ H¹(Ω)` and `v ∈ H¹₀(U)`,
the energy form on `U` of the restriction `u|_U` against `v` equals the energy form on `Ω` of `u`
against the zero extension of `v`. -/
theorem energyFormH1_restrictL (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (hU : U ≤ Omega)
    (u : W1p mu Omega 2) (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      energyFormH1 a b c u (W1p0.extendByZeroL hU v : W1p mu Omega 2) := by
  have hUm := U.isOpen.measurableSet
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  have hjet := jetField_extendByZeroL_ae (mu := mu) hU v
  have hjetU := jetField_restrictL_ae hU u
  rw [energyFormH1_def, energyFormH1_def]
  calc ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField (W1p.restrictL hU u) x)
          (jetField (v : W1p mu U 2) x) ∂mu
      = ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField u x)
          (jetField (v : W1p mu U 2) x) ∂mu :=
        integral_congr_ae (by filter_upwards [hjetU] with x hx; rw [hx])
    _ = ∫ x in Omega, (U : Set (EuclideanSpace ℝ ι)).indicator (fun x => energyIntegrand (a x)
          (b x) (c x) (jetField u x) (jetField (v : W1p mu U 2) x)) x ∂mu := by
        rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.2 hUO]
    _ = ∫ x in Omega, energyIntegrand (a x) (b x) (c x) (jetField u x)
          (jetField (W1p0.extendByZeroL hU v : W1p mu Omega 2) x) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hjet] with x hx
        by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
        · rw [hx, indicator_of_mem hxU, indicator_of_mem hxU]
        · rw [hx, indicator_of_notMem hxU, indicator_of_notMem hxU, map_zero]

/-- **Weak solutions restrict to weak solutions.** If `u ∈ H¹(Ω)` satisfies
`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, then for every open `U ⊆ Ω` its restriction `u|_U`
satisfies `a(u|_U, v) = ∫_U f v` for every `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_restrictL, hu, W1p0.value_extendByZeroL]
  exact setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _) _

/-- **Weak solutions restrict to weak solutions for a coefficient field agreeing on the
subdomain.** If `u ∈ H¹(Ω)` satisfies `a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)` and `a'` agrees
with `a` on an open `U ⊆ Ω`, then `a'(u|_U, v) = ∫_U f v` for every `v ∈ H¹₀(U)`, where `a'(·, ·)`
is the energy form with principal coefficient `a'` and the same lower-order coefficients. -/
theorem energyFormH1_restrictL_eq_setIntegral_of_eqOn {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    (haa' : EqOn a' a U) {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a' b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_congr_ae (ae_restrict_of_forall_mem U.isOpen.measurableSet haa') .rfl .rfl]
  exact energyFormH1_restrictL_eq_setIntegral hU hu v

/-- Restrict a weak solution to an open subdomain where the principal coefficients agree.
The restricted scalar L² forcing is the restriction of the original forcing, so its norm is at
most the norm of the original forcing. -/
theorem exists_forcing_restrictL_and_norm_le_of_eqOn {W : Opens (EuclideanSpace ℝ ι)}
    {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hW : W ≤ Omega) (haa' : EqOn a' a W)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ f' : Lp ℝ 2 (mu.restrict W), f' =ᵐ[mu.restrict W] f ∧ ‖f'‖ ≤ ‖f‖ ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a' b c (W1p.restrictL hW u) (v : W1p mu W 2) =
        ∫ x in W, f' x * W1p.value (v : W1p mu W 2) x ∂mu := by
  have hWΩ : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hW
  have hf := Lp.coeFn_restrictOfSubsetL hWΩ f
  refine ⟨Lp.restrictOfSubsetL hWΩ f, hf, ?_, fun v => ?_⟩
  · exact ((Lp.restrictOfSubsetL hWΩ).le_of_opNorm_le (Lp.norm_restrictOfSubsetL_le hWΩ)
      f).trans_eq (one_mul _)
  · rw [energyFormH1_restrictL_eq_setIntegral_of_eqOn hW haa' hu v]
    exact integral_congr_ae (hf.mono fun x hx => congrArg (· * _) hx.symm)

/-- **Weak solutions with Sobolev data restrict to weak solutions.** If `u ∈ H¹(Ω)` satisfies
`a(u, v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`, with `F ∈ W^{k,2}(Ω)`, then for every open `U ⊆ Ω`
its restriction `u|_U` satisfies `a(u|_U, v) = ∫_U F|_U v` for every `v ∈ H¹₀(U)`, with the
restricted datum `F|_U ∈ W^{k,2}(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral_restrictL {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {k : ℕ} {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, Wkp.value k (Wkp.restrictL hU k F) x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_restrictL_eq_setIntegral hU hu v]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.value_restrictL_ae hU k F] with x hx
  rw [hx]

/-- A weak solution restricts to an intermediate open set: for `V` with compact closure inside
`Ω` there is an open `W` with `closure V ⊆ W`, `closure W` compact and contained in `Ω`, on which
the restriction of `u` solves the same equation with the restricted data. -/
theorem exists_energyFormH1_restrictL_eq_setIntegral
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {k : ℕ} {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ (W : Opens (EuclideanSpace ℝ ι)) (hWΩ : W ≤ Omega),
      closure (V : Set (EuclideanSpace ℝ ι)) ⊆ W ∧
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega ∧
      IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a b c (W1p.restrictL hWΩ u) (v : W1p mu W 2) =
        ∫ x in W, Wkp.value k (Wkp.restrictL hWΩ k F) x * W1p.value (v : W1p mu W 2) x ∂mu := by
  obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
    exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
  have hWΩ : (⟨W₀, hW₀⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega :=
    SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
  exact ⟨⟨W₀, hW₀⟩, hWΩ, hVW₀, hWΩ₀, hWc, energyFormH1_restrictL_eq_setIntegral_restrictL hWΩ hu⟩

/-- If `a'` agrees with `a` on an open `U ≤ Ω`, is essentially bounded on `U`, `b, c ∈ L∞(Ω)`, and
`u ∈ H¹(Ω)` solves the equation with coefficients `a, b, c` and right-hand side `f`, then the
restriction of `u` to `U` solves the equation with principal part `a'` and no lower-order terms,
with a forcing `g ∈ L²(U)` bounded by

`‖g‖_{L²(U)} ≤ ‖f‖_{L²(U)} + ‖b‖_{L∞(U)} ‖∇u‖_{L²(U)} + ‖c‖_{L∞(U)} ‖u‖_{L²(U)}`.

The forcing is `f - ⟪b, ∇u⟫ - c u`. -/
theorem exists_forcing_restrictL_of_eqOn {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hU : U ≤ Omega) (haa' : EqOn a' a U)
    (ha' : MemLp (fun x => energyIntegrand (a' x) 0 0) ⊤ (mu.restrict U))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ g : Lp ℝ 2 (mu.restrict U), (∀ v : W1p0 mu U 2,
      energyFormH1 a' 0 0 (W1p.restrictL hU u) (v : W1p mu U 2) =
        ∫ x in U, g x * W1p.value (v : W1p mu U 2) x ∂mu) ∧
      ‖g‖ ≤ (eLpNorm f 2 (mu.restrict U)).toReal +
        (eLpNorm b ⊤ (mu.restrict U)).toReal * ‖W1p.gradient (W1p.restrictL hU u)‖ +
        (eLpNorm c ⊤ (mu.restrict U)).toReal * ‖W1p.value (W1p.restrictL hU u)‖ := by
  set uU := W1p.restrictL hU u
  have hle : mu.restrict U ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU) le_rfl
  have hbU := hb.mono_measure hle
  have hcU := hc.mono_measure hle
  obtain ⟨f', hf', -, hu₁⟩ := exists_forcing_restrictL_and_norm_le_of_eqOn hU haa' hu
  obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq ha' hbU hcU hu₁
  exact ⟨g, hg, hgle.trans_eq (by rw [Lp.norm_def, eLpNorm_congr_ae hf'])⟩

end PDE

end TauCeti
