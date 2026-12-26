/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Regularity.Interior.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.Regularity.Basic
import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Extension
import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Restriction
import WeightedYTD.Library.TauCeti.Analysis.PDE.Regularity.Interior.Localization
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Restriction

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Interior `H²` regularity for Lipschitz principal coefficients

Let `a` be a coefficient field that is uniformly elliptic on `Ω` and whose bilinear forms
`x ↦ a(x)` are locally Lipschitz on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of the
divergence-form equation

`-div(a ∇u) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)` and `b, c ∈ L∞(Ω)`,

meaning `∫_Ω (⟨∇v, a ∇u⟩ + ⟨b, ∇u⟩ v + c u v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`.
No boundary condition is imposed on `u` and nothing is assumed about `∂Ω`. This file proves that
`u ∈ H²_loc(Ω)`: on every open `V` whose closure is compact and contained in `Ω`, the restriction
of `u` is the first-order part of an element of `W^{2,2}(V)`. A constant coefficient matrix is the
case of a field with Lipschitz constant zero. It also proves the corresponding estimate on balls:
if `a` is `K`-Lipschitz with constants `λ ≤ Λ` on `B(x₀, 2 r) ⊆ Ω`, and `‖b‖ ≤ β`, `|c| ≤ γ`
almost everywhere there, then the second weak derivatives of `u` on `B(x₀, r)` satisfy

`λ ‖D²u‖_{L²(B_r)} ≲ ‖f‖ + (β + K + Λ / r) ‖∇u‖ + (γ + K / r + Λ / r²) ‖u‖`,

with norms on `B(x₀, 2 r)` on the right and a constant depending only on the dimension.

## Proof outline

The lower-order terms belong to `L²`, so moving them to the right-hand side gives
`-div(a ∇u) = g` with `g = f - ⟨b, ∇u⟩ - c u ∈ L²(Ω)`. No sign or smallness condition on `b`
or `c` is needed. The whole-space theorem
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith`
does the analytic work, combined with cutoff localization to the whole space
(`TauCeti.PDE.exists_isWeakSolutionDirichlet_top_ae_eq_on_of_isCompact` and
`TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul` in
`TauCeti.Analysis.PDE.Regularity.Interior.Localization`) and extension of the coefficients
(`TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn`).

For the quantitative estimate on balls, a cutoff with `|ψ| ≤ 1`, `‖∇ψ‖ ≤ N` and `∇ψ`
`L`-Lipschitz gives a localized forcing bounded in `L²` by
`‖f‖ + 2 Λ N ‖∇u‖ + n (K N + Λ L) ‖u‖` (`TauCeti.PDE.eLpNorm_localizedForcing_le`), and the
gradient of `ψ u` is bounded by `‖∇u‖ + N ‖u‖`; the whole-space estimate then bounds `D²(ψ u)`.
On a ball the field is extended by precomposing with the radial retraction onto a closed ball,
which keeps the ellipticity constants and at most doubles the Lipschitz constant, and the cutoff
from radius `r` to `3 r / 2` has `N ≲ 1 / r` and `L ≲ 1 / r²`
(`TauCeti.exists_forall_contDiff_cutoff_closedBall`).

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn`:
  interior `H²` regularity for locally Lipschitz principal coefficients.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL`: its case of a constant
  principal coefficient.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_eqOn_one`: the
  interior `H²` estimate on the set where a given cutoff equals one.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball`: **the
  interior `H²` estimate on balls**, with lower-order terms and explicit dependence on the radius.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_ball_and_norm_le`: the same
  estimate as a bound on the norm of `u` in `W^{2,2}(B(x₀, r))`.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 1 (interior `H²` regularity, for
  `C¹` coefficients).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.8 (for Lipschitz coefficients).
-/

public section

noncomputable section

open InnerProductSpace _root_.MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {K : ℝ≥0}

/-! ### Interior `H²` regularity -/

/-- **Interior `H²` regularity for Lipschitz principal coefficients.** Let `a` be uniformly
elliptic on `Ω`, with `x ↦ a(x)` locally Lipschitz on `Ω` in the operator norm of its bilinear
forms, let `b, c ∈ L∞(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)`,

in the sense that `∫_Ω (⟨∇v, a ∇u⟩ + ⟨b, ∇u⟩ v + c u v) = ∫_Ω f v` for every
`v ∈ H¹₀(Ω)`, with no boundary condition on `u`. Then `u ∈ H²_loc(Ω)`: on every open `V`
whose closure is compact and contained in `Ω`, the restriction of `u` is the first-order part
of an element of `W^{2,2}(V)`.

No regularity of `∂Ω`, sign of `c`, or smallness of the lower-order terms is assumed, and the
Lipschitz bound on `a` need not be uniform on `Ω`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn [DecidableEq ι]
    {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x => matrixBilinearForm (a x))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 2, Wkp.lowerOrder 1 U =
      W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u := by
  -- Near `closure V`, the field agrees with a Lipschitz uniformly elliptic field `a'` on `ℝⁿ`.
  obtain ⟨a', K', U, hVU, hUΩ, ha', hK', haa'⟩ := ha.exists_lipschitzWith_eqOn hK hV hVΩ
  -- On `U`, the restriction of `u` solves the equation with the principal coefficient `a'`, and
  -- the lower-order terms move to the right-hand side.
  obtain ⟨g, hg, -⟩ := exists_forcing_restrictL_of_eqOn hUΩ haa'
    (memLp_energyIntegrand_of_continuous
      (fun x => ha'.opNorm_matrixBilinearForm_le (mem_univ x)) hK'.continuous _) hb hc hu
  obtain ⟨w, f', hw, -, hgrad, -⟩ := exists_isWeakSolutionDirichlet_top_ae_eq_on_of_isCompact
    (fun x => ha'.opNorm_matrixBilinearForm_le (mem_univ x)) hK' hg hV hVU
  have hVU' : (V : Set (EuclideanSpace ℝ ι)) ⊆ U := subset_closure.trans hVU
  -- On `V`, the gradient of the localized solution is that of `u`.
  have hgradV : ∀ᵐ x ∂mu.restrict V, W1p.gradient (w : W1p mu ⊤ 2) x =
      W1p.gradient (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) x := by
    filter_upwards [W1p.gradient_restrictL_ae (SetLike.coe_subset_coe.mp
        (subset_closure.trans hVΩ)) u,
      ae_restrict_of_ae_restrict_of_subset hVU' (W1p.gradient_restrictL_ae hUΩ u),
      (ae_restrict_iff' V.isOpen.measurableSet).2
        (hgrad.mono fun x hx hxV => hx (subset_closure hxV))] with x h1 h2 h3
    rw [h1, h3, h2]
  exact W1p.exists_lowerOrder_eq_of_gradient_eq_of_hasWeakLineDerivOn (EuclideanSpace.basisFun ι ℝ)
    le_top hgradV fun i j => by
      obtain ⟨G, -, hG⟩ := ha'.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith hK' hw
        (EuclideanSpace.basisFun ι ℝ j) (EuclideanSpace.basisFun ι ℝ i)
      exact ⟨G, hG⟩

/-! ### The interior `H²` estimate -/

end PDE

end TauCeti
