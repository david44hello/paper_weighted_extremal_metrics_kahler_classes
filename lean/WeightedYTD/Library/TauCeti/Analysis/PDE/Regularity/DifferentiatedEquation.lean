/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import WeightedYTD.Library.TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Zero
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.ContDiff
import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Multiplication
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Affine.MazurUlam
import WeightedYTD.Library.TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import WeightedYTD.Library.TauCeti.Analysis.Matrix.EuclideanLin
import WeightedYTD.Library.TauCeti.Analysis.PDE.DirichletProblem

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Differentiating a divergence-form equation with differentiable coefficients

Let `a` be a matrix-valued coefficient field whose entries are `C²` on an open `Ω ⊆ ℝⁿ`, and let
`u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`,

meaning `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ` for every test function `φ`. When the coefficients are
constant, a weak derivative `∂ₑu ∈ H¹(Ω)` solves the same equation with data `∂ₑf`. For variable
coefficients the derivative also falls on `a`, and `∂ₑu` solves

`-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = ∂ₑf + ∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)` in `Ω`.

The commutator `∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)` is a distribution in general. Once `u` has second weak
derivatives it is the function `∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`, which lies in `L²_loc(Ω)` when
`u ∈ H²_loc(Ω)`. This computation serves the tangential step of half-space regularity
(`TauCeti.Analysis.PDE.Regularity.HalfSpace.Basic`). Interior `Hᵏ` regularity is proved in
`TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients` for coefficients in
`W^{k+1,∞}`, where the derivative `∂ᵢ` falls on the Sobolev product `(∂ₑaⁱʲ) ∂ⱼu` instead
(`TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top`).

All three statements are identities against test functions and need neither ellipticity, nor
boundedness of the coefficients, nor a boundary condition on `u`. Moving a derivative across the
energy form needs the coefficients to be `C¹` on `Ω`, and the differentiated equation, whose
right-hand side contains `∂ᵢ∂ₑaⁱʲ`, needs them to be `C²`; the Leibniz rule for a `C¹` factor
`TauCeti.HasWeakLineDerivOn.contDiffOn_smul_of_ne_zero` supplies the products.

## Main declarations

* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_sum_sum`: the energy form of a continuous
  coefficient field against a test function, entry by entry.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn`: a weak derivative
  `∂ₑ` moves from the solution onto the test function across the energy form of a `C¹`
  coefficient field, at the cost of the energy form of the coefficient field `∂ₑa`.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn`: for `u`
  with second weak derivatives, the energy form of a `C¹` coefficient field against a test
  function is integration against the function `-∂ᵢ(Bⁱʲ ∂ⱼu)`.
* `TauCeti.PDE.ae_sum_sum_eq_neg_of_hasWeakLineDerivOn`: a weak solution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with second weak derivatives satisfies the equation almost everywhere.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_contDiff`: conversely, a `C²`
  function satisfying the equation pointwise is a weak solution.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`: the weak
  derivative `∂ₑu` of a weak solution with second weak derivatives solves the differentiated
  equation with the data `∂ₑf + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_laplacian_smul`: for a `C²`
  function `u`, a representative of `∂ₑu` solves `-Δ(∂ₑu) = -div ((Δu) e)` weakly.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 2 (higher interior regularity),
  where the differentiated equation is derived in the proof.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
-/

public section

noncomputable section

open LineDeriv _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- The drift- and mass-free energy form of `w ∈ H¹(Ω)` against a test function `φ`, entry by
entry: `a(w, φ) = ∑ᵢ ∑ⱼ ∫ (∂ᵢφ) (aⁱʲ ∂ⱼw)`, each integral taken over the whole space. -/
theorem energyFormH1_ofTestFunctionₗ_eq_sum_sum {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) Omega) (w : W1p mu Omega 2)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.basisFun ι ℝ i) •
        (a x i j • innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun ι ℝ j)) ∂mu := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hloc : ∀ i j, LocallyIntegrableOn
      (fun x => a x i j • innerSL ℝ (W1p.gradient w x) (b j)) Omega mu := fun i j =>
    ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv.continuousOn_smul
      Omega.isOpen.isLocallyClosed (ha i j)
  -- Pointwise, `⟨η, A ξ⟩ = ∑ᵢ ∑ⱼ ηᵢ Aᵢⱼ ξⱼ`.
  have hB : ∀ (A : Matrix ι ι ℝ) (η ξ : EuclideanSpace ℝ ι), matrixBilinearForm A η ξ =
      ∑ i, ∑ j, ⟪η, b i⟫_ℝ * (A i j * innerSL ℝ ξ (b j)) := fun A η ξ => by
    rw [← sum_inner_mul_matrixBilinearForm η ξ]
    simp only [matrixBilinearForm_basisFun_left, Finset.mul_sum, innerSL_apply_apply, b]
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient w x) ∂mu
      = ∫ x in Omega, ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hB]
        simp only [smul_eq_mul, inner_gradient_left,
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    _ = ∑ i, ∑ j, ∫ x in Omega, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) ∂mu := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b i)

end PDE

end TauCeti
