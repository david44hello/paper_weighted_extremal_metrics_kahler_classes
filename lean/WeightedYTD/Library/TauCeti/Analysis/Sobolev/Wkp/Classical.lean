/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.Classical of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Basic
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.ContDiff
import WeightedYTD.Library.TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import WeightedYTD.Library.TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import WeightedYTD.Library.TauCeti.Analysis.Sobolev.Wkp.Restriction
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Restrict
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Adjoint
import WeightedYTD.Library.TauCeti.Analysis.Calculus.Bilinear
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Prod
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.BilinearForm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Classical derivatives of smooth Sobolev representatives

A smooth representative of a weak Sobolev function has classical derivatives equal almost
everywhere to its recorded weak derivatives. The nested iterated-gradient fields have exactly
the same pointwise norms as Mathlib's multilinear derivatives. Consequently smooth Sobolev
representatives satisfy the integrability hypotheses of classical higher-order cutoff estimates.
Conversely, a function that is `Cᵏ` on the domain and whose classical derivatives through order
`k` lie in `Lᵖ` represents an element of `W^{k,p}` (`TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn`),
whose norm is at most the sum of the `Lᵖ` seminorms of these derivatives
(`TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn`); on the whole space the two
combine into `TauCeti.Wkp.exists_value_ae_eq_and_norm_le`. So a `Cᵏ` function on the domain is a
Sobolev function exactly when these derivatives lie in `Lᵖ`
(`TauCeti.Wkp.exists_value_ae_eq_iff_of_contDiffOn`). In particular every constant `c` lies in
`W^{k,∞}(Ω)` with norm at most `|c|` (`TauCeti.Wkp.exists_value_ae_eq_const`), while for finite
`p` no nonzero constant lies in `W^{k,p}` of a space of positive dimension
(`TauCeti.Wkp.not_value_ae_eq_const_top_of_ne_top`). On a domain in `ℝⁿ`, the weak
Hessian of a `W^{2,p}` function with a `C²` representative `f` has entries `∂ᵢ∂ⱼf` almost
everywhere (`TauCeti.Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn`). Consequently,
for `u ∈ W^{2,p}(U)` and a function `w` that is `C²` near the closure of a bounded open `Ω ⊆ U`,
`w - u` is an element of `W^{2,p}(Ω)` with weak Hessian `∇²w - ∇²u`
(`TauCeti.Wkp.exists_value_ae_eq_sub_of_contDiffOn`). A function of class `C^k` on a compact
domain closure also represents an element of `W^{k,p}` for every standard exponent
(`TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_closure`).

The weak-to-classical identification uses `TauCeti.HasWeakFDerivOn.ae_eq_fderiv`; the norm
comparison uses Mathlib's `norm_iteratedFDeriv_fderiv` and the Riesz isometry. These are the
identifications used in smooth approximation in Evans, *Partial Differential Equations*, §5.3.1.

The classical derivative norm comparisons are adapted from Tau Ceti contribution
[#12418](https://github.com/TauCetiProject/TauCeti/pull/12418),
*Bound smooth multiplication in higher-order zero-boundary Sobolev spaces*.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff

section Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The highest recorded weak derivative of a Sobolev representative that is `C^{k+1}` on the
domain is its classical iterated-gradient field almost everywhere there. -/
theorem Wkp.iteratedGradient_ae_eq_of_contDiffOn (k : ℕ) (u : Wkp mu Omega p (k + 1))
    {f : E → ℝ} (hf : ContDiffOn ℝ (k + 1) f Omega)
    (hu : (value (k + 1) u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    (iteratedGradient k u : E → IteratedGradient E k) =ᵐ[mu.restrict Omega]
      iteratedGradientChain f k := by
  induction k with
  | zero =>
      have hd := ((hasWeakFDerivOn_value u).congr_ae hu).ae_eq_fderiv
        ((hf.continuousOn_fderiv_of_isOpen Omega.isOpen (by simp)).locallyIntegrableOn
          Omega.isOpen.measurableSet)
        (fun x hx => (hf.contDiffAt (Omega.isOpen.mem_nhds hx)).differentiableAt (by simp))
      filter_upwards [hd] with x hx
      exact (InnerProductSpace.toDual ℝ E).injective (by
        -- `innerSL` is the continuous-linear-map view of the Riesz isometry.
        ext y
        simpa only [iteratedGradientChain_zero, gradient,
          LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
          innerSL_apply_apply] using congrArg (fun l : E →L[ℝ] ℝ => l y) hx)
  | succ k ih =>
      have hprev : (value (k + 1) (lowerOrder (k + 1) u) : E → ℝ) =ᵐ[mu.restrict Omega] f := by
        simpa only [value_succ] using hu
      have hs : ContDiffOn ℝ 1 (iteratedGradientChain f k) Omega := fun x hx =>
        (contDiffAt_iteratedGradientChain (hf.contDiffAt (Omega.isOpen.mem_nhds hx)) k
          (by simp [add_comm, add_left_comm])).contDiffWithinAt
      have hc := hs.continuousOn_fderiv_of_isOpen Omega.isOpen (by simp)
      have hd := ((hasWeakFDerivOn_iteratedGradient k u).congr_ae
        (ih _ (hf.of_le (by simp)) hprev)).ae_eq_fderiv
        (hc.locallyIntegrableOn Omega.isOpen.measurableSet)
        (fun x hx => (hs.contDiffAt (Omega.isOpen.mem_nhds hx)).differentiableAt (by simp))
      simpa only [iteratedGradientChain_succ] using hd

/-- The `Lᵖ` norm of the highest weak derivative agrees with the classical derivative
seminorm for a representative that is `C^{k+1}` on the domain. -/
theorem Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn (k : ℕ)
    (u : Wkp mu Omega p (k + 1)) {f : E → ℝ}
    (hf : ContDiffOn ℝ (k + 1) f Omega)
    (hu : (value (k + 1) u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    ‖iteratedGradient k u‖ = lpNorm (iteratedFDeriv ℝ (k + 1) f) p (mu.restrict Omega) := by
  rw [Lp.norm_def, lpNorm]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    ((ContinuousOn.continuousOn_iteratedFDeriv hf Omega.isOpen (by simp)).aestronglyMeasurable
      Omega.isOpen.measurableSet) ?_
  filter_upwards [iteratedGradient_ae_eq_of_contDiffOn k u hf hu] with x hx
  rw [hx, norm_iteratedGradientChain]

/-- The full Sobolev norm controls the `Lᵖ` seminorm of each classical derivative through
order `k` of a representative that is `C^k` on the domain. -/
theorem Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn (k : ℕ) (u : Wkp mu Omega p k)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f Omega)
    (hu : (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    ∀ i ≤ k, lpNorm (iteratedFDeriv ℝ i f) p (mu.restrict Omega) ≤ ‖u‖ := by
  induction k with
  | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      have he : eLpNorm (iteratedFDeriv ℝ 0 f) p (mu.restrict Omega) =
          eLpNorm (value 0 u) p (mu.restrict Omega) := by
        rw [eLpNorm_iteratedFDeriv_zero]
        exact eLpNorm_congr_ae hu.symm
      simpa only [lpNorm, he, ← Lp.norm_def, value_zero] using le_rfl (a := ‖u‖)
  | succ k ih =>
      intro i hi
      by_cases hik : i ≤ k
      · exact (ih (lowerOrder k u) (hf.of_le (by simp))
          (by simpa only [value_succ] using hu) i hik).trans (norm_lowerOrder_le k u)
      · have hi' : i = k + 1 := by omega
        subst i
        rw [← norm_iteratedGradient_eq_lpNorm_of_contDiffOn k u hf hu]
        exact norm_iteratedGradient_le k u

/-- Every classical derivative through order `k` of a `W^{k,p}` representative that is `C^k`
on the domain belongs to `Lᵖ` there. -/
theorem Wkp.memLp_iteratedFDeriv_of_contDiffOn (k : ℕ) (u : Wkp mu Omega p k)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f Omega)
    (hu : (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p (mu.restrict Omega) := by
  induction k with
  | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact memLp_iteratedFDeriv_zero_iff.2 (MemLp.ae_eq hu (Lp.memLp (value 0 u)))
  | succ k ih =>
      intro i hi
      by_cases hik : i ≤ k
      · exact ih (lowerOrder k u) (hf.of_le (by simp)) (by simpa only [value_succ] using hu) i hik
      · have hi' : i = k + 1 := by omega
        subst i
        have hchain := MemLp.ae_eq (iteratedGradient_ae_eq_of_contDiffOn k u hf hu)
          (Lp.memLp (iteratedGradient k u))
        refine hchain.congr_norm
          ((ContinuousOn.continuousOn_iteratedFDeriv hf Omega.isOpen
            (by simp)).aestronglyMeasurable Omega.isOpen.measurableSet) ?_
        exact .of_forall fun x => norm_iteratedGradientChain f k x

/-- The `Lᵖ` norm of the value of a Sobolev function agrees with the order-zero classical
derivative seminorm for any almost-everywhere representative on the domain. -/
theorem Wkp.norm_value_eq_lpNorm_iteratedFDeriv_zero (k : ℕ) (u : Wkp mu Omega p k)
    {f : E → ℝ} (hu : (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    ‖value k u‖ = lpNorm (iteratedFDeriv ℝ 0 f) p (mu.restrict Omega) := by
  rw [lpNorm_iteratedFDeriv_zero, Lp.norm_def, lpNorm, eLpNorm_congr_ae hu]

/-- **`Cᵏ` functions with `Lᵖ` derivatives are Sobolev functions.** If `f` is `Cᵏ` on the open set
`Ω` and its classical derivatives of orders `0` through `k` lie in `Lᵖ(Ω)`, then `f` represents an
element of `W^{k,p}(Ω)`. Nothing is assumed about `f` at the boundary of `Ω`. -/
theorem Wkp.exists_value_ae_eq_of_contDiffOn :
    ∀ (k : ℕ) {f : E → ℝ}, ContDiffOn ℝ k f Omega →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p (mu.restrict Omega)) →
      ∃ u : Wkp mu Omega p k, (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f
  | 0, f, _, hmem => by
      have hv : MemLp f p (mu.restrict Omega) :=
        memLp_iteratedFDeriv_zero_iff.1 (hmem 0 le_rfl)
      exact ⟨hv.toLp f, by rw [value_zero]; exact hv.coeFn_toLp⟩
  | 1, f, hf, hmem => by
      have hv : MemLp f p (mu.restrict Omega) :=
        memLp_iteratedFDeriv_zero_iff.1 (hmem 0 (by simp))
      have hg : MemLp (gradient f) p (mu.restrict Omega) :=
        (hmem 1 le_rfl).congr_norm
          (((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
            (hf.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl)).aestronglyMeasurable
              Omega.isOpen.measurableSet)
          (.of_forall fun x => by rw [norm_iteratedFDeriv_one, norm_gradient_eq_norm_fderiv])
      obtain ⟨u, hu, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hf hv hg
      let v : Wkp mu Omega p 1 := u
      exact ⟨v, by rw [value_one]; exact hu⟩
  | k + 2, f, hf, hmem => by
      obtain ⟨u, hu⟩ := exists_value_ae_eq_of_contDiffOn (k + 1)
        (hf.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))
        fun i hi => hmem i (by omega)
      have hs : ContDiffOn ℝ 1 (iteratedGradientChain f k) Omega := fun x hx =>
        (contDiffAt_iteratedGradientChain (hf.contDiffAt (Omega.isOpen.mem_nhds hx)) k
          (by exact_mod_cast (by omega : 1 + k + 1 ≤ k + 2))).contDiffWithinAt
      have hc' : ContinuousOn (fderiv ℝ (iteratedGradientChain f k)) Omega :=
        hs.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl
      have hc : ContinuousOn (iteratedGradientChain f (k + 1)) Omega := by
        rw [iteratedGradientChain_succ]
        exact hc'
      have hD : MemLp (iteratedGradientChain f (k + 1)) p (mu.restrict Omega) :=
        (hmem (k + 2) le_rfl).congr_norm (hc.aestronglyMeasurable Omega.isOpen.measurableSet)
          (.of_forall fun x => (norm_iteratedGradientChain f (k + 1) x).symm)
      have hweak : HasWeakFDerivOn mu Omega (iteratedGradient k u) (hD.toLp _) :=
        ((hasWeakFDerivOn_of_differentiableOn
          (hc'.locallyIntegrableOn Omega.isOpen.measurableSet)
          fun x hx => (hs.contDiffAt (Omega.isOpen.mem_nhds hx)).differentiableAt
            (by simp)).congr_ae
          (iteratedGradient_ae_eq_of_contDiffOn k u
            (hf.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))) hu).symm).congr_ae_deriv
          (by rw [← iteratedGradientChain_succ]; exact hD.coeFn_toLp.symm)
      exact ⟨mk k u _ hweak, by rw [value_mk]; exact hu⟩

/-- **A `Cᵏ` function is a Sobolev function on compactly contained subdomains.** If `f` is `Cᵏ` on
an open set `U` and `Ω` lies in a compact subset `K` of `U`, then `f` represents an element of
`W^{k,p}(Ω)`: its derivatives through order `k` are continuous on `K`, hence bounded on `Ω`. -/
theorem Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (k : ℕ) {f : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hK : IsCompact K) (hΩK : (Omega : Set E) ⊆ K)
    (hKU : K ⊆ U) :
    ∃ u : Wkp mu Omega p k, (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f :=
  exists_value_ae_eq_of_contDiffOn k (hf.mono (hΩK.trans hKU)) fun i hi =>
    ((ContinuousOn.continuousOn_iteratedFDeriv hf hU (by exact_mod_cast hi)).mono
      hKU).memLp_restrict_of_subset_isCompact hK Omega.isOpen.measurableSet hΩK p

end Sobolev

end TauCeti
