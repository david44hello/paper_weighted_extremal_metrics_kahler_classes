/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.ContDiff.Convolution of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.MetricSpace.Thickening
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Holder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smoothness of convolutions with dominated kernels

Mathlib differentiates a convolution `f ⋆ g` under the integral sign when one factor is `C^n`
with compact support (`HasCompactSupport.contDiff_convolution_right`). Kernels such as the heat
kernel are not compactly supported, but their derivatives decay fast enough to be dominated,
uniformly over unit translates, by integrable functions: for each order `n` there is an
integrable `φ` with `‖D^n g (z + h)‖ ≤ φ z` whenever `‖h‖ ≤ 1`. This file proves that if the
other factor is essentially bounded, then `f ⋆ g` is as smooth as `g`, and its derivatives are
computed by differentiating `g` under the integral. The first-order argument is that of Mathlib's
`HasCompactSupport.hasFDerivAt_convolution_right`, with the compact-support bound replaced by the
domination hypothesis.

The dominated results use a measure invariant under translations and negation. Translations,
negation and open sets are measurable. The continuity theorem needs a seminormed abelian
domain, any nontrivially normed scalar field, and second-countability of either the domain or
the kernel's codomain. The convolution codomain also carries the real normed-space structure
needed for the Bochner integral. The dominated derivative statements use a second-countable
real normed domain.

The iterated derivative of `f ⋆[L, μ] g` is a convolution against the iterated derivative of `g`,
for the bilinear map `L_n` sending `(a, B)` to the multilinear map `m ↦ L a (B m)`
(`ContinuousLinearMap.compContinuousMultilinearMapL` composed with `L`).

For an integrable left kernel `f` with compact support, the right factor `g` can be differentiated
under the integral whenever open sets are measurable. At each point, continuity bounds the
derivatives of `g` on a neighbourhood of the translated support of `f`.

For a compactly supported `C^N` factor,
`HasCompactSupport.iteratedFDeriv_convolution_right` computes the `n`-th derivative for `n ≤ N`
on that factor, without a domination assumption, and
`HasCompactSupport.iteratedFDeriv_convolution_left` does the same with the factors swapped.
Applied to directions `v`, this is the convolution with the iterated directional derivative `∂^v`
of that factor. When the other factor is integrable and the compactly supported factor is `C¹`,
the `L¹`–`L∞` pairing bounds the derivative of the convolution by `‖L‖ * (∫ ‖f‖) * ⨆ ‖D g‖` (or
symmetrically with the factors swapped), making the convolution globally Lipschitz without any
boundedness assumption on the integrable factor or local finiteness of the measure.

For a compactly supported `C¹` factor `g`, the file also records the directional form
`∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g` of Mathlib's rule `HasCompactSupport.hasFDerivAt_convolution_right`, in
which the derivative is a convolution with values in `F` rather than in a space of linear maps, and
its counterpart `∂ᵥ (f ⋆ g) = ∂ᵥ f ⋆ g` for a compactly supported `C¹` kernel `f`.

For mollification by a nonnegative compactly supported kernel `ρ` of integral `1`, the file
records two bounds that need no regularity of the mollified function `u`. One-sided bounds on the
forward differences of `u` in a direction pass to the directional derivative of `ρ ⋆ u`: this is
how a nonsmooth subsolution of a Hamilton–Jacobi inequality, such as a Hopf–Lax function, becomes
a smooth one. And a bounded `u` has a mollification with bounded derivatives of every order the
kernel allows, hence Lipschitz.

## Main declarations

* `MeasureTheory.continuous_convolution_right_of_dominated`: continuity of `f ⋆ g`.
* `MeasureTheory.hasFDerivAt_convolution_right_of_dominated`: `D (f ⋆ g) = f ⋆ D g`.
* `MeasureTheory.iteratedFDeriv_convolution_right_of_dominated`: `D^n (f ⋆ g) = f ⋆ D^n g`.
* `MeasureTheory.contDiff_convolution_right_of_dominated`,
  `MeasureTheory.contDiff_convolution_left_of_dominated`: `f ⋆ g` is `C^N` when the smooth factor
  is.
* `MeasureTheory.iteratedFDeriv_convolution_left_of_dominated`: `D^n (f ⋆ g) = D^n f ⋆ g`.
* `HasCompactSupport.hasFDerivAt_convolution_right_of_integrable`,
  `HasCompactSupport.iteratedFDeriv_convolution_right_of_integrable`: derivatives on the right
  for an integrable, compactly supported left kernel.
* `HasCompactSupport.iteratedFDeriv_convolution_right`,
  `HasCompactSupport.iteratedFDeriv_convolution_left`: `D^n (f ⋆ g) = f ⋆ D^n g` for compactly
  supported `C^N` `g`, respectively `D^n (f ⋆ g) = D^n f ⋆ g` for compactly supported `C^N` `f`,
  and `n ≤ N`.
* `HasCompactSupport.norm_fderiv_convolution_right_le_of_integrable`,
  `HasCompactSupport.norm_fderiv_convolution_left_le_of_integrable`: derivative norm bound for the
  convolution of an integrable function and a compactly supported `C¹` factor.
* `HasCompactSupport.lipschitzWith_convolution_right_of_integrable`,
  `HasCompactSupport.lipschitzWith_convolution_left_of_integrable`: corresponding global Lipschitz
  bounds.
* `HasCompactSupport.fderiv_convolution_right_apply`: for `g` compactly supported, the
  directional derivative `∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g`.
* `HasCompactSupport.fderiv_convolution_left_apply`: for `f` compactly supported, the
  directional derivative falls on the kernel, `∂ᵥ (f ⋆ g) = ∂ᵥ f ⋆ g`.
* `HasCompactSupport.iteratedFDeriv_convolution_right_apply`,
  `HasCompactSupport.iteratedFDeriv_convolution_left_apply`: the iterated directional derivatives
  `∂^v (f ⋆ g)` are `f ⋆ ∂^v g`, respectively `∂^v f ⋆ g`, on the compactly supported factor.
* `HasCompactSupport.fderiv_fderiv_convolution_right_apply`: the same for two directional
  derivatives, `∂ᵥ ∂ᵥ' (f ⋆ g) = f ⋆ ∂ᵥ ∂ᵥ' g`.
* `HasCompactSupport.fderiv_convolution_left_apply_le`: mollifying by a nonnegative kernel of
  integral `1` turns a one-sided bound `u (y + s • d) ≤ u y + s * c` on forward differences into
  the bound `∂_d (ρ ⋆ u) ≤ c` on the directional derivative.
* `HasCompactSupport.norm_fderiv_convolution_left_le`: the mollification of a function bounded by
  `M` has derivative bounded by `M * ∫ ‖Dρ‖`.
* `HasCompactSupport.norm_iteratedFDeriv_convolution_left_le`: its `n`-th derivative is bounded by
  `M * ∫ ‖Dⁿρ‖`.
* `HasCompactSupport.lipschitzWith_convolution_left`: so it is Lipschitz with constant
  `M * ∫ ‖Dρ‖`.
-/

public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Set
open scoped Convolution Topology

variable {G E E' F : Type*} {f : G → E} {g : G → E'} {φ : G → ℝ} {M : ℝ}

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[𝕜] E' →L[𝕜] F)

/-- The common induction for iterated convolution derivatives, given each first derivative. -/
private theorem iteratedFDeriv_convolution_right_of_hasFDerivAt
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (hderiv : ∀ (n : ℕ), (n + 1 : ℕ) ≤ N → ∀ x,
      HasFDerivAt (𝕜 := 𝕜)
        (f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
          iteratedFDeriv 𝕜 n g)
        (convolution (𝕜 := 𝕜) f (fderiv 𝕜 (iteratedFDeriv 𝕜 n g))
          (((compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L).precompR G)
          μ x) x)
    {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv 𝕜 n g := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, convolution_def]
    refine ((continuousMultilinearCurryFin0 𝕜 G F).symm.toContinuousLinearEquiv.integral_comp_comm
      _).symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    ext m
    rfl
  | succ n ih =>
    have hn' : (n : ℕ∞) ≤ N := le_trans (by exact_mod_cast n.le_succ) hn
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih hn',
      (hderiv n hn x).fderiv,
      convolution_def, convolution_def]
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := 𝕜) (μ := μ)
      (E := G →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin n => G) F)
      (F := ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) => G) F)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => G)
        F).symm.toContinuousLinearEquiv _).symm.trans
      (integral_congr_ae (ae_of_all _ fun t => ?_))
    ext m
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_symm_apply, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, ContinuousLinearMap.comp_apply,
      compContinuousMultilinearMapL_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe]

section

variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OpensMeasurableSpace G]

/-- Differentiate the right factor of a convolution against an integrable, compactly supported
left kernel. Only values of the derivative near the translated support enter the bound, so the
measure need not be translation invariant. -/
theorem _root_.HasCompactSupport.hasFDerivAt_convolution_right_of_integrable
    (hcf : HasCompactSupport f) (hf : Integrable f μ) (hg : ContDiff 𝕜 1 g) (x₀ : G) :
    HasFDerivAt (f ⋆[L, μ] g) ((f ⋆[L.precompR G, μ] fderiv 𝕜 g) x₀) x₀ := by
  have hc := hg.continuous_fderiv one_ne_zero
  have hK := hcf.isCompact.image ((continuous_const (y := x₀)).sub continuous_id)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open
    (isOpen_lt hc.norm (continuous_const (y := C + 1))) fun y hy ↦ (hC y hy).trans_lt
      (lt_add_one C)
  have hz : ∀ᵐ t ∂μ, t ∉ tsupport f → f t = 0 :=
    .of_forall fun _ ↦ image_eq_zero_of_notMem_tsupport
  have hi (x : G) := L.integrable_of_bilin_of_continuousOn hf.integrableOn hcf.isCompact hz
    (hg.continuous.comp ((continuous_const (y := x)).sub continuous_id)).continuousOn
  have hi' := (L.precompR G).integrable_of_bilin_of_continuousOn hf.integrableOn hcf.isCompact hz
    (hc.comp ((continuous_const (y := x₀)).sub continuous_id)).continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := 𝕜)
    (F := fun x t ↦ L (f t) (g (x - t)))
    (F' := fun x t ↦ L.precompR G (f t) (fderiv 𝕜 g (x - t))) (ball_mem_nhds x₀ hδ)
    (.of_forall fun x ↦ (hi x).aestronglyMeasurable) (hi x₀)
    hi'.aestronglyMeasurable ?_
    ((hf.norm.const_mul ‖L‖).mul_const (C + 1)) ?_
  · filter_upwards with t x hx
    by_cases ht : f t = 0
    · simp [ht]
    refine (opNorm_comp_le (L (f t)) (fderiv 𝕜 g (x - t))).trans ?_
    refine (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_of_lt (hsub (mem_thickening_iff.2
      ⟨x₀ - t, mem_image_of_mem _ (subset_closure ht), by simpa using hx⟩))
  · filter_upwards with t x _
    apply (L (f t)).hasFDerivAt.comp x
    simpa using! (hg.differentiable one_ne_zero (x - t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const t)

/-- For an integrable, compactly supported left kernel, all available derivatives of the
right factor pass through convolution whenever open sets are measurable. -/
theorem _root_.HasCompactSupport.iteratedFDeriv_convolution_right_of_integrable
    (hcf : HasCompactSupport f) (hf : Integrable f μ) (hg : ContDiff 𝕜 N g)
    {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv 𝕜 n g := by
  apply iteratedFDeriv_convolution_right_of_hasFDerivAt L _ hn
  intro k hk x
  have hD : ContDiff 𝕜 1 (iteratedFDeriv 𝕜 k g) :=
    hg.iteratedFDeriv_right (by rw [add_comm]; exact_mod_cast hk)
  exact hcf.hasFDerivAt_convolution_right_of_integrable _ hf hD x

end

variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [BorelSpace G] [SFinite μ]
  [μ.IsAddLeftInvariant]

end RCLike

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[ℝ] E' →L[ℝ] F)

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [BorelSpace G] [SFinite μ]
  [μ.IsAddLeftInvariant]

end MeasureTheory
