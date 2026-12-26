/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.BilinearMap of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Holder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Bilinear maps with `L∞` coefficients on `Lᵖ` spaces

An essentially bounded field of continuous bilinear maps acts on an `Lᵖ` function and an `Lᵠ`
function, for Hölder conjugate exponents `p` and `q`, by pointwise evaluation and integration.
The integrated bilinear map depends continuously and linearly on the coefficient field.
The construction uses Mathlib's Hölder multiplication and `Lᵖ` pairing. The motivating case
is a field of bilinear forms acting on two square-integrable functions.

The integrability of the pointwise action, for functions rather than `Lᵖ` classes, is
`MeasureTheory.MemLp.integrable_bilinear_apply` in `TauCeti.MeasureTheory.Function.Holder`.

## Main declarations

* `TauCeti.lpBilinearMap`: the continuous linear map from `L∞` fields to integrated bilinear maps.
* `TauCeti.lpBilinearMap_apply`: its integral characterization.
* `TauCeti.norm_lpBilinearMap_le`: the operator norm bound `‖lpBilinearMap μ B‖ ≤ ‖B‖`.
* `MeasureTheory.MemLp.smul_mul`: an essentially bounded function `V` gives the essentially
  bounded field `z ↦ V z • (s, t) ↦ s t` of bilinear forms on `ℝ`.
-/

public section

noncomputable section

namespace TauCeti

open ENNReal MeasureTheory

variable {X 𝕜 E F G : Type*} [MeasurableSpace X] [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G]
  [CompleteSpace G]
variable {p q : ℝ≥0∞} [HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The continuous linear map sending an `L∞` field of bilinear maps to its integrated
continuous bilinear map on `Lᵖ × Lᵠ`, for Hölder conjugate exponents `p` and `q`. -/
noncomputable def lpBilinearMap (μ : Measure X) :
    Lp (E →L[𝕜] F →L[𝕜] G) ⊤ μ →L[𝕜] Lp E p μ →L[𝕜] Lp F q μ →L[𝕜] G :=
  (ContinuousLinearMap.compL 𝕜 (Lp E p μ) (Lp (F →L[𝕜] G) p μ) (Lp F q μ →L[𝕜] G)
    ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] G)).lpPairing μ p q)).comp
      ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] F →L[𝕜] G)).holderL μ ⊤ p p)

/-- The bilinear map with `L∞` coefficients is the integral of its pointwise action. -/
@[simp]
theorem lpBilinearMap_apply (μ : Measure X) (B : Lp (E →L[𝕜] F →L[𝕜] G) ⊤ μ) (U : Lp E p μ)
    (V : Lp F q μ) : lpBilinearMap μ B U V = ∫ x, B x (U x) (V x) ∂μ := by
  rw [lpBilinearMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.id 𝕜 (E →L[𝕜] F →L[𝕜] G)).coeFn_holder
    (𝕜 := 𝕜) (r := p) B U] with x hx
  simp [hx]

end TauCeti

end
