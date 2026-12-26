/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Holder of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.One
import Mathlib.Analysis.InnerProductSpace.Continuous
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Hölder estimates for pointwise pairings

Consequences of Mathlib's Hölder estimates for the pairings used in duality and weak
integration-by-parts arguments:

* `MeasureTheory.MemLp.integrable_apply`: evaluating an `L^p` function with values in continuous
  linear maps `V →L[𝕜] W` on a `V`-valued `L^q` function, for Hölder conjugate exponents, gives
  an integrable function. This supplies the integrability needed to split integrals in weak
  integration-by-parts formulas. It specializes Mathlib's bilinear Hölder estimate
  `ContinuousLinearMap.memLp_of_bilin` to evaluation.
* `MeasureTheory.eLpNorm_clm_apply_le`: Hölder's inequality
  `‖x ↦ f x (g x)‖_{Lᶜ} ≤ ‖f‖_{Lᵃ} ‖g‖_{Lᵇ}` for evaluation, and
  `MeasureTheory.eLpNorm_clm_apply_const_le`, evaluation at a fixed vector.
* `MeasureTheory.MemLp.clm_comp`: the pointwise composition of fields of continuous linear maps in
  `Lᵖ` and `L^q` lies in `L^r` for a Hölder triple `(p, q, r)`; in particular two `L^∞` fields
  compose to an `L^∞` field.
* `MeasureTheory.MemLp.integrable_bilinear_apply`: more generally, an essentially bounded field of
  continuous bilinear maps applied to an `L^p` function and an `L^q` function is integrable.
* `MeasureTheory.MemLp.integrable_inner_of_holderConjugate`: Hölder's inequality makes the
  pointwise inner product `⟪h, g⟫` of `h ∈ L^q` and `g ∈ L^{q'}` integrable.
* `MeasureTheory.MemLp.integrable_inner_apply_mul_inner_apply`: a product `⟪a, A v⟫ ⟪b, B w⟫` of
  matrix coefficients of operator fields `A ∈ Lᵖ` and `B ∈ L^q` with Hölder conjugate exponents is
  integrable.
* `ContinuousLinearMap.lpPairing_mul_eq_integral`: the Hölder pairing
  `ContinuousLinearMap.lpPairing` of the multiplication of a complete normed algebra is the
  integral of the product.
* `ContinuousLinearMap.integrableOn_of_bilin_of_continuousOn_of_ae_mem`: a continuous bilinear
  pairing of a function integrable on a set `s` with a function continuous on a compact set `K` of
  full measure for `μ.restrict s` is integrable on `s`.
* `ContinuousLinearMap.integrable_of_bilin_of_continuousOn`: a continuous bilinear pairing of a
  function integrable on a compact set `K` and vanishing almost everywhere off `K` with a function
  continuous on `K` is integrable.
* `ContinuousLinearMap.norm_holder_le`: Hölder's inequality `‖B.holder r f g‖ ≤ ‖f‖ * ‖g‖` for a
  bilinear map `B` with `‖B x y‖ ≤ ‖x‖ * ‖y‖`.
* `TauCeti.enorm_integral_smul_le`: Hölder's inequality `‖∫ a • f‖ ≤ ‖a‖_p ‖f‖_q` for the
  Bochner integral of a pointwise scalar multiple, for any boundedly acting scalars, and
  `TauCeti.enorm_integral_clm_apply_le`: `‖∫ x, f x (g x) ∂μ‖ₑ ≤ eLpNorm f p μ * eLpNorm g q μ`
  for a field `f` of continuous linear maps, which bounds the integral pairing of dual-valued with
  vector-valued functions.
* `TauCeti.eNorm_integral_smul_sub_integral_smul_le`: against an integrable weight, the integrals
  of two products `a • b` and `f • g` of `L^∞` functions differ by at most
  `‖b‖_∞ ∫ |ψ| ‖a - f‖ + ‖f‖_∞ ∫ |ψ| ‖b - g‖`.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_mul_eLpNorm_mul_eLpNorm_of_ae_eNorm_le`:
  Hölder's inequality `‖h‖_r ≤ c ‖f‖_p ‖g‖_q` for a function `h` with `‖h‖ ≤ c ‖f‖ ‖g‖` almost
  everywhere.
* `TauCeti.lintegral_enorm_mul_enorm_le`: Hölder's inequality `∫ ‖f‖ ‖g‖ ≤ ‖f‖_p ‖g‖_q` for
  the lower integral of a product of norms, for `1/p + 1/q = 1`.
* `TauCeti.lintegral_enorm_mul_enorm_mul_enorm_le`, its Bochner form
  `TauCeti.integral_norm_mul_norm_mul_norm_le` and
  `MeasureTheory.MemLp.integrable_norm_mul_norm_mul_norm`: Hölder's inequality in three factors,
  `∫ |w| |g| |f| ≤ ‖w‖_p ‖g‖_r ‖f‖_q` for `1/p + 1/q = 1/s` and `1/r + 1/s = 1`, and the resulting
  integrability; `TauCeti.integrable_const_add_norm_mul_norm_mul_norm`: `(C + ‖d‖) ‖g‖ ‖f‖` is
  integrable for `d ∈ Lᵖ`, `g ∈ L²` and `f ∈ L² ∩ L^q` with `1/p + 1/q = 1/2`.
* `TauCeti.norm_integral_inner_apply_le_of_holderTriple`: Hölder's inequality
  `|∫ ⟪U(x) u(x), v(x)⟫| ≤ ‖v‖_p ‖U‖₂ ‖u‖_s` for `1/p + 1/s = 1/2`, which bounds convective
  integrands.
* `MeasureTheory.Lp.sum_smul` and `MeasureTheory.Lp.smul_sum`: the heterogeneous scalar
  multiplication `Lᵖ × L^q → Lʳ` distributes over finite sums in each factor.
* `MeasureTheory.Lp.lpSMul_comm`, `MeasureTheory.Lp.lpSMulₗ`, `MeasureTheory.Lp.tendsto_lpSMul`,
  and `MeasureTheory.Lp.continuous_lpSMul`: commutativity over a commutative normed ring, bilinear
  map packaging, and joint continuity of heterogeneous `Lp` scalar multiplication.
* `MeasureTheory.MemLp.toLp_smul_toLp`: the product of the classes of `f` and `g` is the class of
  `f • g`; `MeasureTheory.Lp.one_smul`: the constant one of `L^∞` acts trivially.
* `TauCeti.bochnerDualMap`: the integral pairing `L^q(μ; X⋆) →L[𝕜] (Lᵖ(μ; X))⋆`,
  `g ↦ (f ↦ ∫ g s (f s) dμ)`, of Bochner spaces for Hölder conjugate exponents, as Mathlib's
  `ContinuousLinearMap.lpPairing` of the evaluation map. It is a contraction
  (`TauCeti.norm_bochnerDualMap_apply_le`), its value is the integral of any almost everywhere
  equal representatives (`TauCeti.bochnerDualMap_apply_of_ae_eq`), and it is natural in the
  target (`ContinuousLinearMap.bochnerDualMap_apply_compLp`). Its isometry and norming properties
  are in `TauCeti.MeasureTheory.Function.Lp.BochnerDual`.
* `MeasureTheory.Lp.smul_eq_smul_of_ae_eq`: products of almost everywhere equal factors agree,
  even across different Hölder triples with the same target exponent. For different target
  exponents they agree almost everywhere (`MeasureTheory.Lp.smul_ae_eq_smul_of_ae_eq`).
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.MemLp

variable {α 𝕜 : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜] {μ : Measure α}
  {p q : ℝ≥0∞} [p.HolderConjugate q]

section Evaluation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] {f : α → V →L[𝕜] W} {g : α → V}

/-- Evaluating an `L^p` function with values in continuous linear maps on an `L^q` function is
integrable when the exponents are Hölder conjugate. This covers dual pairings, where
`W = 𝕜`. -/
theorem integrable_apply (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x ↦ f x (g x)) μ :=
  memLp_one_iff_integrable.1
    ((ContinuousLinearMap.id 𝕜 (V →L[𝕜] W)).memLp_of_bilin 1 hf hg)

end Evaluation

section Bilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {B : α → E →L[𝕜] F →L[𝕜] G}
  {f : α → E} {g : α → F}

/-- Applying an essentially bounded field of continuous bilinear maps to an `L^p` function and
an `L^q` function gives an integrable function when the exponents are Hölder conjugate. -/
theorem integrable_bilinear_apply (hB : MemLp B ⊤ μ) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x ↦ B x (f x) (g x)) μ := by
  -- The Hölder exponents are pinned explicitly, and the application goes through `exact`:
  -- elaborating it against the expected type in term mode unfolds `MemLp` and loops.
  have hBf : MemLp (fun x ↦ B x (f x)) p μ := by
    exact (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F →L[𝕜] G)).memLp_of_bilin (𝕜 := 𝕜)
      (p := ⊤) (q := p) (f := B) (g := f) p hB hf
  -- The partial application `x ↦ B x (f x)` is an `L^p` field of linear maps `F →L[𝕜] G`.
  exact hBf.integrable_apply hg

end Bilinear

end MeasureTheory.MemLp

namespace MeasureTheory

open scoped InnerProductSpace

variable {α 𝕜 H : Type*} [MeasurableSpace α] [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] {μ : Measure α}

/-- Hölder's inequality makes the pairing `x ↦ ⟪h x, g x⟫` integrable for `h ∈ L^q` and
`g ∈ L^{q'}`. For `q = q' = 2` this is `MeasureTheory.MemLp.integrable_inner`. -/
theorem MemLp.integrable_inner_of_holderConjugate {q q' : ℝ≥0∞} [q.HolderConjugate q']
    {h g : α → H} (hh : MemLp h q μ) (hg : MemLp g q' μ) :
    Integrable (fun x => ⟪h x, g x⟫_𝕜) μ :=
  memLp_one_iff_integrable.1 <| hh.of_bilin (fun a b => ⟪a, b⟫_𝕜) 1 hg continuous_inner
    (ae_of_all _ fun x => by simpa [← NNReal.coe_le_coe] using norm_inner_le_norm (h x) (g x))

end MeasureTheory

namespace ContinuousLinearMap

open _root_.MeasureTheory

variable {α 𝕜 E F G : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] {μ : Measure α}

/-- A continuous bilinear pairing of a function integrable on a set `s` with a function continuous
on a compact set `K` of full measure for `μ.restrict s` (that is, `∀ᵐ x ∂μ.restrict s, x ∈ K`) is
integrable on `s`. Neither `s` nor `K` needs to be measurable. -/
theorem integrableOn_of_bilin_of_continuousOn_of_ae_mem (B : E →L[𝕜] F →L[𝕜] G) {f : α → E}
    {g : α → F} {s K : Set α} (hf : IntegrableOn f s μ) (hg : ContinuousOn g K)
    (hK : IsCompact K) (hsK : ∀ᵐ x ∂μ.restrict s, x ∈ K) :
    IntegrableOn (fun x ↦ B (f x) (g x)) s μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  -- `K` need not be measurable, so measure `g` on a measurable `T ⊆ K` of full measure.
  obtain ⟨T, hTae, hTm, hTK⟩ := hsK.exists_measurable_mem
  have hgT : AEStronglyMeasurable g ((μ.restrict s).restrict T) :=
    (hg.aestronglyMeasurable_of_subset_isCompact hK hTm hTK).mono_measure
      (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
  rw [Measure.restrict_eq_self_of_ae_mem hTae] at hgT
  exact B.integrable_of_bilin_of_bdd_right C hf hgT (hsK.mono fun x hx ↦ hC x hx)

/-- A continuous bilinear pairing of a function integrable on a compact set `K` and vanishing
almost everywhere off `K` with a function continuous on `K` is integrable. The domain need not be
Hausdorff, and `K` need not be measurable. -/
theorem integrable_of_bilin_of_continuousOn (B : E →L[𝕜] F →L[𝕜] G) {f : α → E} {K : Set α}
    (hf : IntegrableOn f K μ) (hK : IsCompact K) (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0) {g : α → F}
    (hg : ContinuousOn g K) : Integrable (fun x => B (f x) (g x)) μ := by
  have hfi := hf.integrable_of_ae_notMem_eq_zero hfK
  -- `K` need not be measurable, so integrate over the support of `f` instead: it is
  -- null-measurable, and almost all of it lies in `K`.
  refine (B.integrableOn_of_bilin_of_continuousOn_of_ae_mem (s := Function.support f)
    hfi.integrableOn hg hK ?_).integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
  · filter_upwards [ae_restrict_mem₀ hfi.aestronglyMeasurable.nullMeasurableSet_support,
      ae_restrict_of_ae hfK] with x hx hxK
    exact by_contra fun h ↦ Function.mem_support.mp hx (hxK h)
  · simp [Function.notMem_support.mp hx]

end ContinuousLinearMap


