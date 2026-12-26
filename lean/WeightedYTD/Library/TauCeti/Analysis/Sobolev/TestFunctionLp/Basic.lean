/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.TestFunctionLp.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.Translation
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Function.L2Space
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.LocallyIntegrable
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Precomposition
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Trace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Test functions as elements of `Lp`

This file provides the generic bridge from compactly supported test functions on an open set to
`Lp` classes. A test function belongs to every `Lᵖ` space for any measure finite on compact sets.
The construction is used by the closed-graph presentations of weak Sobolev spaces.

The bridge is linear: `TauCeti.testFunctionLp_add`, `TauCeti.testFunctionLp_sub` and
`TauCeti.testFunctionLp_smul` record that passing to the `Lᵖ` class commutes with the vector
space structure of the test functions, and `TauCeti.testFunctionLpₗ` bundles it as a linear map.
For an inner product space,
`TauCeti.gradientTestFunctionLp` and `TauCeti.gradientTestFunctionLpₗ` provide the parallel
construction for the gradient. These facts make the image of `C_c^∞(Ω)` in an `Lᵖ`-based function
space a subspace. On the whole space, passing a test function or its gradient to `Lᵖ`
commutes with translation, as recorded by `TauCeti.testFunctionLp_translateTestFunction` and
`TauCeti.gradientTestFunctionLp_translateTestFunction`, and turns dilation of test functions into
the normalized `Lᵖ` dilation `MeasureTheory.Measure.dilateLp`, up to an explicit power of the
factor, as recorded by `TauCeti.testFunctionLp_dilateTestFunction` and
`TauCeti.gradientTestFunctionLp_dilateTestFunction`.

A distributional derivative bounded by the `Lᵠ` norm of test functions extends by Hahn–Banach
to a bounded functional on `Lᵠ(Ω)` for every `q ≥ 1`. At `q = 2`, the negative of its Riesz
representative is a weak derivative:
`TauCeti.exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le`.
`ContDiffOn.enorm_integral_lineDeriv_smul_le` supplies the corresponding conjugate-exponent
test bound for a smooth map, using its actual `Lᵖ` derivative seminorm.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [IsFiniteMeasureOnCompacts mu] {Omega : Opens E}

/-- A test function on `Omega` lies in every `Lᵠ(Omega)`: it is continuous with compact support. -/
theorem memLp_testFunction (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    MemLp (phi : E → ℝ) q (mu.restrict Omega) :=
  phi.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport

/-- A test function on `Omega` as an element of `Lᵠ(Omega)`. -/
def testFunctionLp (q : ENNReal) (phi : 𝓓(Omega, ℝ)) : Lp ℝ q (mu.restrict Omega) :=
  (memLp_testFunction (mu := mu) q phi).toLp phi

@[simp]
theorem testFunctionLp_apply_ae (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    ∀ᵐ x ∂mu.restrict Omega, testFunctionLp (mu := mu) q phi x = phi x :=
  (memLp_testFunction (mu := mu) q phi).coeFn_toLp

/-- The extended norm of a test function's `Lᵖ` class is its `eLpNorm` for the *ambient* measure:
the function vanishes outside `Omega`, so the restriction may be dropped. -/
theorem enorm_testFunctionLp_eq_eLpNorm (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    ‖testFunctionLp (mu := mu) q phi‖ₑ = eLpNorm (phi : E → ℝ) q mu := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (testFunctionLp_apply_ae q phi),
    eLpNorm_restrict_eq_of_support_subset phi.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans phi.tsupport_subset)]

@[simp]
theorem testFunctionLp_add (q : ENNReal) (phi psi : 𝓓(Omega, ℝ)) :
    testFunctionLp (mu := mu) q (phi + psi) =
      testFunctionLp (mu := mu) q phi + testFunctionLp (mu := mu) q psi := by
  rw [testFunctionLp, testFunctionLp, testFunctionLp, ← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun x => congrFun (FunLike.coe_add phi psi) x

@[simp]
theorem testFunctionLp_smul (q : ENNReal) (c : ℝ) (phi : 𝓓(Omega, ℝ)) :
    testFunctionLp (mu := mu) q (c • phi) = c • testFunctionLp (mu := mu) q phi := by
  rw [testFunctionLp, testFunctionLp, ← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun x => congrFun (FunLike.coe_smul c phi) x

variable (mu Omega) in
/-- Passing from a test function on `Omega` to its class in `Lᵠ(Omega)`, as a linear map. -/
def testFunctionLpₗ (q : ENNReal) : 𝓓(Omega, ℝ) →ₗ[ℝ] Lp ℝ q (mu.restrict Omega) where
  toFun := testFunctionLp q
  map_add' := testFunctionLp_add q
  map_smul' := testFunctionLp_smul q

@[simp]
theorem testFunctionLpₗ_apply (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    testFunctionLpₗ mu Omega q phi = testFunctionLp q phi :=
  (rfl)

section Representation

variable [IsLocallyFiniteMeasure (mu.restrict Omega)]

omit [IsLocallyFiniteMeasure (mu.restrict Omega)] in
/-- A distributional directional test bound extends to a continuous functional on `Lᵠ`
with the same bound, for every `q ≥ 1`. No σ-finiteness assumption is needed. -/
theorem exists_dual_norm_le_of_abs_integral_lineDeriv_mul_le_eLpNorm {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {u : E → ℝ} (hu : LocallyIntegrableOn u Omega mu) (v : E)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ phi : 𝓓(Omega, ℝ),
      |∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu| ≤
        C * (eLpNorm (phi : E → ℝ) q mu).toReal) :
    ∃ Λ : StrongDual ℝ (Lp ℝ q (mu.restrict Omega)), ‖Λ‖ ≤ C ∧
      ∀ phi : 𝓓(Omega, ℝ),
        Λ (testFunctionLp q phi) = ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu := by
  let ℓ : 𝓓(Omega, ℝ) →L[ℝ] ℝ :=
    (TestFunction.integralAgainstBilinCLM (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ) mu u).comp
      (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ v)
  have hℓ (phi : 𝓓(Omega, ℝ)) :
      ℓ phi = ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu := by
    simp [ℓ, TestFunction.integralAgainstBilinCLM_eq_integral hu]
  let T := testFunctionLpₗ mu Omega q
  have hnorm (phi : 𝓓(Omega, ℝ)) :
      ‖T phi‖ = (eLpNorm (phi : E → ℝ) q mu).toReal := by
    rw [testFunctionLpₗ_apply, ← toReal_eNorm]
    exact congrArg ENNReal.toReal (enorm_testFunctionLp_eq_eLpNorm q phi)
  have hker : LinearMap.ker T.rangeRestrict ≤ LinearMap.ker ℓ.toLinearMap := by
    rw [LinearMap.ker_rangeRestrict]
    intro phi hphi
    have h := hbound phi
    rw [← hnorm, LinearMap.mem_ker.mp hphi, norm_zero, mul_zero] at h
    rw [LinearMap.mem_ker]
    exact (hℓ phi).trans (abs_nonpos_iff.mp h)
  let f₀ : LinearMap.range T →ₗ[ℝ] ℝ :=
    T.rangeRestrict.liftOfSurjective T.surjective_rangeRestrict ⟨ℓ.toLinearMap, hker⟩
  have hf₀_apply (phi : 𝓓(Omega, ℝ)) : f₀ (T.rangeRestrict phi) = ℓ phi :=
    LinearMap.equivOfSurjective_apply T.surjective_rangeRestrict hker
  have hcoe (phi : 𝓓(Omega, ℝ)) :
      (T.rangeRestrict phi : Lp ℝ q (mu.restrict Omega)) = testFunctionLp q phi :=
    testFunctionLpₗ_apply q phi
  have hf₀ : ∀ s, ‖f₀ s‖ ≤ C * ‖s‖ := by
    intro s
    obtain ⟨phi, rfl⟩ := T.surjective_rangeRestrict s
    rw [hf₀_apply, Real.norm_eq_abs, hℓ, ← Submodule.norm_coe, hcoe]
    simpa only [testFunctionLpₗ_apply] using (hnorm phi ▸ hbound phi)
  obtain ⟨Λ, hΛ, hΛnorm⟩ := exists_extension_norm_eq _ (f₀.mkContinuous C hf₀)
  refine ⟨Λ, hΛnorm.trans_le (LinearMap.mkContinuous_norm_le _ hC hf₀), fun phi ↦ ?_⟩
  have h := hΛ (T.rangeRestrict phi)
  simpa only [hcoe, LinearMap.mkContinuous_apply, hf₀_apply, hℓ] using h

omit [IsFiniteMeasureOnCompacts mu] in
/-- The Riesz representation step of the `L²` weak-derivative criterion:
a functional on `L²(Omega)` of norm at most `C` that integrates a test function against `u` and
the directional derivative of the test function is represented by a weak directional derivative of
`u` in `L²(Omega)` of norm at most `C`. -/
private theorem exists_norm_le_hasWeakLineDerivOn_of_dual {u : E → ℝ}
    [IsFiniteMeasureOnCompacts (mu.restrict Omega)]
    (hu : LocallyIntegrableOn u Omega mu) (v : E)
    (hld : ∀ phi : 𝓓(Omega, ℝ), ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu.restrict Omega =
      ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu)
    {C : ℝ} {Λ : StrongDual ℝ (Lp ℝ 2 ((mu.restrict Omega).restrict Omega))} (hΛnorm : ‖Λ‖ ≤ C)
    (hΛphi : ∀ phi : 𝓓(Omega, ℝ), Λ (testFunctionLp (mu := mu.restrict Omega) 2 phi) =
      ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu.restrict Omega) :
    ∃ g : Lp ℝ 2 ((mu.restrict Omega).restrict Omega),
      ‖g‖ ≤ C ∧ HasWeakLineDerivOn mu Omega u g v := by
  have hres : (mu.restrict Omega).restrict Omega = mu.restrict Omega :=
    Measure.restrict_restrict_of_subset subset_rfl
  let g := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ((mu.restrict Omega).restrict Omega))).symm (-Λ)
  refine ⟨g, ?_, ?_⟩
  · simpa only [g, LinearIsometryEquiv.norm_map, norm_neg] using hΛnorm
  · have hg : LocallyIntegrableOn g Omega mu :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (((Lp.memLp g).locallyIntegrable (by norm_num)).mono_measure hres.ge)
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hg, fun phi => ?_⟩
    have hinner : ⟪g, testFunctionLp (mu := mu.restrict Omega) 2 phi⟫_ℝ =
        ∫ x, (phi : E → ℝ) x • g x ∂mu := by
      rw [L2.inner_def, ← setIntegral_smul_eq_integral_smul (w := (g : E → ℝ)) phi]
      have hrestrict (F : E → ℝ) :
          ∫ x in Omega, F x ∂mu.restrict Omega = ∫ x in Omega, F x ∂mu := by
        rw [hres]
      refine Eq.trans ?_ (hrestrict fun x => phi x • g x)
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := mu.restrict Omega) 2 phi] with x hx
      simp [hx]
    rw [← hinner, InnerProductSpace.toDual_symm_apply, neg_apply, hΛphi, neg_neg, hld]
    simp only [smul_eq_mul]

omit [IsFiniteMeasureOnCompacts mu] in
/-- **An `L²`-bounded distributional derivative is an `L²` weak derivative.** Let `u` be locally
integrable on `Omega`. If for some `C ≥ 0` every test function `phi` on `Omega` satisfies

`|∫ ∂_v phi * u| ≤ C ‖phi‖₂`,

then `u` has a weak derivative in the direction `v` on `Omega` that lies in `L²(Omega)` and has
norm at most `C`. Only the restriction of `mu` to `Omega` needs to be locally finite. -/
theorem exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le {u : E → ℝ}
    (hu : LocallyIntegrableOn u Omega mu) (v : E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ phi : 𝓓(Omega, ℝ),
      |∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu| ≤ C * (eLpNorm (phi : E → ℝ) 2 mu).toReal) :
    ∃ g : Lp ℝ 2 (mu.restrict Omega), ‖g‖ ≤ C ∧ HasWeakLineDerivOn mu Omega u g v := by
  -- Test functions on `Omega` only see `mu.restrict Omega`, which is finite on compact sets, so
  -- the argument runs for that measure.
  have hld (phi : 𝓓(Omega, ℝ)) : ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu.restrict Omega =
      ∫ x, lineDeriv ℝ (phi : E → ℝ) x v * u x ∂mu := by
    simpa only [smul_eq_mul] using
      setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := mu) (w := u) phi v
  obtain ⟨Λ, hΛnorm, hΛphi⟩ :=
    exists_dual_norm_le_of_abs_integral_lineDeriv_mul_le_eLpNorm (mu := mu.restrict Omega)
      (hu.mono_measure Measure.restrict_le_self) v hC fun phi => by
        rw [hld, eLpNorm_restrict_eq_of_support_subset phi.continuous.aestronglyMeasurable
          ((subset_tsupport _).trans phi.tsupport_subset)]
        exact hbound phi
  have hres : (mu.restrict Omega).restrict Omega = mu.restrict Omega :=
    Measure.restrict_restrict_of_subset subset_rfl
  rw [← hres]
  exact exists_norm_le_hasWeakLineDerivOn_of_dual hu v hld hΛnorm hΛphi

end Representation

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Omega : Opens E}

/-! ### The gradient of a test function -/

/-- The gradient of a test function is smooth. -/
theorem contDiff_gradient_testFunction (phi : 𝓓(Omega, ℝ)) :
    ContDiff ℝ ∞ fun x => ∇ (phi : E → ℝ) x :=
  phi.contDiff.gradient_right (by simp)

/-- The gradient of a test function is continuous. -/
@[fun_prop]
theorem continuous_gradient_testFunction (phi : 𝓓(Omega, ℝ)) :
    Continuous fun x => ∇ (phi : E → ℝ) x :=
  (contDiff_gradient_testFunction phi).continuous

/-- The gradient of a test function on `Ω` vanishes outside `Ω`. -/
theorem support_gradient_testFunction_subset (phi : 𝓓(Omega, ℝ)) :
    Function.support (fun x => ∇ (phi : E → ℝ) x) ⊆ (Omega : Set E) :=
  (Function.support_comp_subset (map_zero (InnerProductSpace.toDual ℝ E).symm) _).trans <|
    (subset_tsupport _).trans <| (tsupport_fderiv_subset ℝ).trans phi.tsupport_subset

variable [MeasurableSpace E] [OpensMeasurableSpace E] {mu : Measure E}
  [IsFiniteMeasureOnCompacts mu]

/-- The gradient of a test function on `Ω` is continuous with compact support, so it lies in every
`Lᵠ(Ω)`. -/
theorem memLp_gradient_testFunction (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    MemLp (fun x => ∇ (phi : E → ℝ) x) q (mu.restrict Omega) :=
  (continuous_gradient_testFunction phi).memLp_of_hasCompactSupport
    phi.hasCompactSupport.gradient

/-- The gradient of a test function on `Ω`, as an element of `Lᵠ(Ω, E)`. -/
def gradientTestFunctionLp (q : ENNReal) (phi : 𝓓(Omega, ℝ)) : Lp E q (mu.restrict Omega) :=
  (memLp_gradient_testFunction (mu := mu) q phi).toLp _

@[simp]
theorem gradientTestFunctionLp_apply_ae (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    ∀ᵐ x ∂mu.restrict Omega, gradientTestFunctionLp (mu := mu) q phi x = ∇ (phi : E → ℝ) x :=
  (memLp_gradient_testFunction (mu := mu) q phi).coeFn_toLp

@[simp]
theorem gradientTestFunctionLp_add (q : ENNReal) (phi psi : 𝓓(Omega, ℝ)) :
    gradientTestFunctionLp (mu := mu) q (phi + psi) =
      gradientTestFunctionLp (mu := mu) q phi + gradientTestFunctionLp (mu := mu) q psi := by
  rw [gradientTestFunctionLp, gradientTestFunctionLp, gradientTestFunctionLp,
    ← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun x => gradient_add ((phi.contDiff.differentiable (by simp)) x)
    ((psi.contDiff.differentiable (by simp)) x)

@[simp]
theorem gradientTestFunctionLp_smul (q : ENNReal) (c : ℝ) (phi : 𝓓(Omega, ℝ)) :
    gradientTestFunctionLp (mu := mu) q (c • phi) =
      c • gradientTestFunctionLp (mu := mu) q phi := by
  rw [gradientTestFunctionLp, gradientTestFunctionLp, ← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun x => by simpa using gradient_const_smul (f := (phi : E → ℝ)) (x := x) c

end Gradient

/-! ### Translation on the whole space -/

/-! ### Dilation on the whole space -/

end TauCeti
