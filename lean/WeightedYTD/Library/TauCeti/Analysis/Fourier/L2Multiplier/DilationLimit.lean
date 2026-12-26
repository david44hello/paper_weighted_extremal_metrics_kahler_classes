/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# `Lᵠ` bounds of Fourier multipliers pass to limits and dilation limits of their symbols

Let `T_m` be the Fourier multiplier on `L²(E, F)` with symbol `m ∈ L^∞(E)`
(`MeasureTheory.Lp.fourierMultiplierCLM`). Conjugating `T_m` by the normalized dilation of `L²`
dilates its symbol (`MeasureTheory.Lp.fourierMultiplierCLM_dilateLp`), and a normalized dilation
multiplies every `Lᵠ` seminorm by the same factor. So a bound `‖T_m f‖_q ≤ C ‖f‖_q` for all
`f ∈ L²` holds with the same constant for every dilated symbol `m (c • ·)`, `c > 0`
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_dilateLp_le`).

If uniformly bounded symbols converge almost everywhere, the multipliers converge strongly on `L²`
(`MeasureTheory.Lp.tendsto_fourierMultiplierCLM_apply`), and Fatou's lemma along an almost
everywhere convergent subsequence passes a common `Lᵠ` bound to the limit
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto`). In particular, if the dilated
symbols `m (c n • ·)` converge almost everywhere to a symbol `m₀`, the bound for `m` holds for `m₀`
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul`). As `c → ∞` the limit
symbol records the behaviour of `m` at high frequencies, and as `c → 0` at low frequencies. So an
`Lᵠ`-bounded multiplier has `Lᵠ`-bounded multipliers as its symbol's limits at high and at low
frequencies; conversely, a multiplier whose symbol is asymptotic at infinity to that of an
unbounded operator is unbounded itself, whatever its symbol does on bounded sets.

## Main declarations

* `MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_dilateLp_le`: `Lᵠ` bounds are invariant under
  dilating the symbol.
* `MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto`: `Lᵠ` bounds pass to almost
  everywhere limits of uniformly bounded symbols.
* `MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul`: `Lᵠ` bounds pass to
  almost everywhere limits of dilated symbols.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 2.5 (dilations of multipliers).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **`Lᵠ` bounds pass to almost everywhere limits of symbols.** Let the symbols `M n` be
eventually bounded in `L^∞` and converge almost everywhere to `m₀`. If the multipliers with
symbols `M n` satisfy `‖T_{M n} f‖_q ≤ C ‖f‖_q`, then so does the multiplier with symbol `m₀`, with
the same constant: the multipliers converge strongly on `L²`, and Fatou's lemma applies along an
almost everywhere convergent subsequence. -/
theorem eLpNorm_fourierMultiplierCLM_le_of_tendsto {M : ℕ → Lp ℂ ∞ (volume : Measure E)}
    {m₀ : Lp ℂ ∞ (volume : Measure E)} {B : ℝ} (hB : ∀ᶠ n in atTop, ‖M n‖ ≤ B)
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m₀ ξ)))
    (f : Lp F 2 (volume : Measure E)) {q : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ n, eLpNorm (fourierMultiplierCLM F (M n) f) q volume ≤ C * eLpNorm f q volume) :
    eLpNorm (fourierMultiplierCLM F m₀ f) q volume ≤ C * eLpNorm f q volume := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_fourierMultiplierCLM_apply hB hlim f)).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
    (Lp.aestronglyMeasurable _) hae).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall fun n ↦ hC (ns n))

end MeasureTheory.Lp
