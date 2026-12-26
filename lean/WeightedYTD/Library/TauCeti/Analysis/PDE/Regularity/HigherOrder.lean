/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Regularity.HigherOrder of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
public import WeightedYTD.Library.TauCeti.Analysis.PDE.Regularity.Interior.Basic
public import WeightedYTD.Library.TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Restriction
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Regularity
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Classical
import Mathlib.Analysis.Normed.Operator.Prod
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Zero
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.PreciseRepresentative

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Interior `Hᵏ` regularity and estimates

Let `k ≥ 0`, let `a` be a uniformly elliptic coefficient field on `Ω` whose entries are of class
`C^{k+1}` on `Ω`, let the drift `b` and the mass `c` lie in `W^{k,∞}_loc(Ω)`, for instance be of
class `Cᵏ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of the divergence-form equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = f` in `Ω`, with `f ∈ W^{k,2}(Ω)`,

meaning `∫_Ω (⟨∇v, a ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, with no
boundary condition on `u`, nothing assumed about `∂Ω` and no sign condition on `c`. This file
proves that `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is compact and contained in `Ω`,
the restriction of `u` is the value of an element of `W^{k+2,2}(V)`. Each derivative of the data
and of the coefficients buys one more derivative of the solution, so smooth data give a solution
in every `H^m_loc(Ω)`. A constant matrix `A` is the special case
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL`.

Evans (§6.3.1, Theorem 2) assumes all coefficients of class `C^{k+1}`; here the drift and the mass
need only have `k` locally bounded weak derivatives, that is, lie in `W^{k,∞}` on every open set
whose closure is compact and contained in `Ω`. At `k = 0` they are only locally essentially
bounded. The coefficients and their derivatives need not be bounded on `Ω`: only their values on
compact subsets of `Ω` enter.

## Differentiating the equation

Interior regularity rests on differentiating the equation. When `A` is constant, a weak
derivative of a weak solution is again a weak solution, with the derivative of the data as
right-hand side. If `u` solves `-div(A ∇u) = f`, `∂ₑu ∈ H¹(Ω)` and `∂ₑf ∈ L²(Ω)`, then `∂ₑu`
solves `-div(A ∇(∂ₑu)) = ∂ₑf` (`TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn`).
Since weak derivatives commute (`TauCeti.HasWeakLineDerivOn.comm`), the derivative `∂ₑ` moves
from `∂ⱼ(∂ₑu)` onto the test function, so `a(∂ₑu, φ) = -a(u, ∂ₑφ) = -∫ f ∂ₑφ = ∫ (∂ₑf) φ`.

For a variable field the derivative also falls on `a`, and `∂ₑu` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = ∂ₑf + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`
(`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`). When the
entries of `a` lie in `W^{k+2,∞}(Ω)`, the derivative `∂ᵢ` can instead fall on the Sobolev product
`∂ₑaⁱʲ ∂ⱼu`, so for `u ∈ H^{k+2}(Ω)` and `f ∈ W^{k+1,2}(Ω)` the right-hand side lies in
`W^{k,2}(Ω)` (`TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top`).
Entries of class `C^{k+2}` with bounded derivatives on `Ω` are a case
(`TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_bddDerivOn`).

## Regularity

Interior `H^{k+2}` regularity holds for principal coefficients in `W^{k+1,∞}` and lower-order
coefficients in `W^{k,∞}`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top`), by an induction
on `k` that differentiates the equation and moves the drift and mass terms to the right-hand side,
with no smallness of `b` and no sign of `c`. Principal coefficients of class `C^{k+1}` with
lower-order coefficients in `W^{k,∞}_loc` are a special case
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top`).
Given `V`, choose an open `W` with `closure V ⊆ W` and `closure W` compact in `Ω`, on which `u`
still solves the equation (`TauCeti.PDE.exists_energyFormH1_restrictL_eq_setIntegral`). The
derivatives of coefficients of class `C^{k+1}` on `Ω` are bounded on `W`, so these coefficients
lie in `W^{k+1,∞}(W)` (`TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact`), and
regularity on `W` gives `u ∈ H^{k+2}(V)`. In the same way, the forcing `f - ⟪b, ∇u⟫ - c u` of
the principal equation lies in `W^{k,2}(Ω)` for `u ∈ H^{k+1}(Ω)` and drift and mass of class `Cᵏ`
near the compact set `closure Ω`
(`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_contDiffOn`).

## The estimate

The regularity statement comes with the estimate of Evans (§6.3.1, Theorem 2) and
Gilbarg–Trudinger (Theorem 8.10), proved here for principal coefficients in `W^{k+1,∞}(Ω)` and drift
and mass in `W^{k,∞}(Ω)`
(`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_wkp_top`): for `V`
as above there is a constant `C`, depending on `k`, `V`, `Ω` and the coefficients, with
`‖u‖_{W^{k+2,2}(V)} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{L²(Ω)})` for every weak solution `u` with forcing
`F`. Coefficients of class `C^{k+1}` and `Cᵏ` on `Ω`, which need not be bounded on `Ω`, lie in
these spaces on an open set between `V` and `Ω` with compact closure in `Ω`, so the estimate holds
for them too
(`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_contDiffOn`). It
is proved in two steps.

* **With `‖u‖_{H¹}` on the right.** The bound with `‖u‖_{H¹(W)}` in place of `‖u‖_{L²(Ω)}`, on an
  open `W` between `V` and `Ω` with compact closure in `Ω`, follows from regularity by the closed
  graph theorem. The coefficients are essentially bounded, so the energy form is continuous on
  `H¹(W)` and the solution-forcing pairs `(u, F)` on `W` form a closed subspace of
  `H¹(W) × W^{k,2}(W)`, a Banach space. Regularity on `W` sends each pair to the element of
  `W^{k+2,2}(V)` with the value of `u`, and this map has a closed graph because the value map on
  `W^{k+2,2}(V)` is continuous and injective
  (`ContinuousLinearMap.exists_norm_le_of_range_le_range`).
* **Removing the gradient.** Caccioppoli's inequality with lower-order terms, on a set at positive
  distance `δ` from `∂Ω` (`TauCeti.PDE.exists_toReal_eLpNorm_gradient_le_of_thickening`), bounds
  `‖∇u‖_{L²(W)}` by `C (δ ‖F‖_{L²(Ω)} / λ + ‖u‖_{L²(Ω)} / δ)`, with `C` depending on the dimension
  and the essential bounds of the coefficients on a compact neighbourhood of `closure W` in `Ω`.
  Hence `‖u‖_{H¹(W)} ≤ C (‖F‖_{L²(Ω)} + ‖u‖_{L²(Ω)})`
  (`TauCeti.PDE.UniformlyEllipticOn.exists_norm_restrictL_le_of_memLpLoc`).

## Main declarations

* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_of_hasWeakLineDerivOn`: a weak derivative
  moves from the solution to the test function across the constant-coefficient energy form.
* `TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn`: a weak derivative of a weak
  solution of a constant-coefficient equation solves the differentiated equation.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_sub_setIntegral`: for `C¹`
  coefficients, a weak derivative `∂ₑu` of a weak solution, on any open `V ⊆ Ω`, solves the
  equation differentiated along `e`, with the derivative of the coefficients kept in divergence
  form; no compactness of `V` in `Ω` is needed.
* `UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub_of_contDiffOn`:
  for `C¹` coefficients and `L²` data, each first derivative of a weak solution lies in `H¹` on
  compactly contained open sets and solves the equation differentiated in the sense of
  distributions.
* `TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_setIntegral`:
  its constant-coefficient case: for `L²` data, each first derivative of a weak solution lies in
  `H¹` on compactly contained open sets and solves the equation with the distributional derivative
  of the data.
* `TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_bddDerivOn`: for
  `C^{k+2}` coefficients with bounded derivatives, `u ∈ H^{k+2}` and data in `W^{k+1,2}`, each
  first derivative of a weak solution solves an equation with data in `W^{k,2}`.
* `TauCeti.PDE.exists_wkp_value_ae_eq_inner_gradient_add_mul`: for `Cᵏ` drift and mass on a
  neighbourhood of the compact set `closure Ω` and `u ∈ H^{k+1}`, the lower-order terms lie in
  `W^{k,2}`.
* `TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_contDiffOn`: for `Cᵏ` drift and
  mass on a neighbourhood of the compact set `closure Ω`, `u ∈ H^{k+1}` and data in `W^{k,2}`, the
  forcing of the principal equation lies in `W^{k,2}`; a case of
  `TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top`:
  interior `H^{k+2}` regularity for principal coefficients of class `C^{k+1}`, lower-order
  coefficients in `W^{k,∞}_loc` and data in `W^{k,2}`, as a case of
  `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`: its case of
  lower-order coefficients of class `Cᵏ`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL`: its constant-coefficient
  case.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_wkp_top`: the
  interior `H^{k+2}` estimate `‖u‖_{W^{k+2,2}(V)} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{L²(Ω)})` for
  principal coefficients in `W^{k+1,∞}` and drift and mass in `W^{k,∞}`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_contDiffOn`: its
  case of principal coefficients of class `C^{k+1}` and drift and mass of class `Cᵏ`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL`: its
  constant-coefficient case.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 2 (higher interior regularity).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
-/

public section

noncomputable section

open LineDeriv _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}

/-! ### Differentiating the equation -/

/-! ### Differentiating the equation with differentiable coefficients -/

/-! ### Moving lower-order terms to the right-hand side -/

/-! ### Interior `H^{k+2}` regularity -/

/-- **Interior `H^{k+2}` regularity with lower-order coefficients in `W^{k,∞}_loc`.** Let `a` be
uniformly elliptic on `Ω`, with entries of class `C^{k+1}` on `Ω`, let the coordinates `bᵢ` of the
drift and the mass `c` lie in `W^{k,∞}_loc(Ω)`, in the sense that on every open `W` whose closure
is compact and contained in `Ω` they represent elements of `W^{k,∞}(W)`, let `F ∈ W^{k,2}(Ω)`, and
let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`,

in the sense that `∫_Ω (⟨∇v, a ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`,
with no boundary condition on `u`. Then `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is
compact and contained in `Ω`, the restriction of `u` is the value of an element of
`W^{k+2,2}(V)`.

At `k = 0` the drift and the mass are only locally essentially bounded. No regularity of `∂Ω`,
sign of `c` or smallness of `b` is assumed, and the coefficients and their derivatives need not be
bounded on `Ω`: on an open set between `V` and `Ω` with compact closure in `Ω` the principal
coefficients lie in `W^{k+1,∞}`, so this is a case of
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top`. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hdiff : ∀ i j, ContDiffOn ℝ (k + 1) (fun x => a x i j) Omega)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ∀ W : Opens (EuclideanSpace ℝ ι), IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) →
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega → ∀ i, ∃ B : Wkp mu W ∞ k,
        (Wkp.value k B : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W] fun x => b x i)
    (hc : ∀ W : Opens (EuclideanSpace ℝ ι), IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) →
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega → ∃ C : Wkp mu W ∞ k,
        (Wkp.value k C : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W] c)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) := by
  -- On an intermediate `W` with compact closure in `Ω`, the `C^{k+1}` principal coefficients lie
  -- in `W^{k+1,∞}(W)` and the drift and the mass in `W^{k,∞}(W)`.
  obtain ⟨W, hWΩ, hVW₀, hWΩ₀, hWc, huW⟩ := exists_energyFormH1_restrictL_eq_setIntegral hu hV hVΩ
  obtain ⟨U, hU⟩ := (ha.mono_set (SetLike.coe_subset_coe.mpr hWΩ))
    |>.exists_value_eq_value_restrictL_of_wkp_top k
      (fun i j => Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact _ Omega.isOpen
        (by exact_mod_cast hdiff i j) hWc subset_closure hWΩ₀)
      (hb W hWc hWΩ₀) (hc W hWc hWΩ₀) huW hV hVW₀
  exact ⟨U, by rw [hU, W1p.restrictL_restrictL]⟩

/-- **Interior `H^{k+2}` regularity for differentiable coefficients.** Let `a` be uniformly
elliptic on `Ω`, with entries of class `C^{k+1}` on `Ω`, let the drift `b` and the mass `c` be of
class `Cᵏ` on `Ω`, let `F ∈ W^{k,2}(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`,

in the sense that `∫_Ω (⟨∇v, a ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`,
with no boundary condition on `u`. Then `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is
compact and contained in `Ω`, the restriction of `u` is the value of an element of
`W^{k+2,2}(V)`. This is the case of
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top` where
the drift and the mass are `Cᵏ`, so that they lie in `W^{k,∞}_loc(Ω)`.

No regularity of `∂Ω`, sign of `c` or smallness of `b` is assumed, and the coefficients and
their derivatives need not be bounded on `Ω`. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hdiff : ∀ i j, ContDiffOn ℝ (k + 1) (fun x => a x i j) Omega)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiffOn ℝ k b Omega) (hc : ContDiffOn ℝ k c Omega)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) :=
  ha.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top k hdiff
    (fun _ hWc hWΩ i => Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Omega.isOpen
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hb) hWc
      subset_closure hWΩ)
    (fun _ hWc hWΩ => Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Omega.isOpen hc hWc
      subset_closure hWΩ) hu hV hVΩ

/-! ### The interior `H^{k+2}` estimate -/

end PDE

end TauCeti
