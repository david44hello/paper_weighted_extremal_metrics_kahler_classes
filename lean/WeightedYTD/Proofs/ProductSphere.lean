/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The projective line: rotations and the potential of the Fubini–Study form

The Fubini–Study form of area one on `ℂ ∪ {∞}` is preserved by the rotations, and away from `0` it is
`dd^c` of `(1/2) log (1 + |λ|²)`, where `λ = 1/τ`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology ComplexConjugate
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

namespace Sphere

/-! ### Multiplication by `e^s` -/

/-- The map `τ ↦ e^s τ` of the projective line. -/
def rot (s : ℂ) : OnePoint ℂ → OnePoint ℂ
  | .infty => .infty
  | .some z => ((Complex.exp s * z : ℂ) : OnePoint ℂ)

theorem rot_infty (s : ℂ) : rot s OnePoint.infty = OnePoint.infty := rfl

theorem rot_coe (s z : ℂ) : rot s (z : OnePoint ℂ) = ((Complex.exp s * z : ℂ) : OnePoint ℂ) := rfl

theorem rot_eq_affine (s : ℂ) {x : OnePoint ℂ} (hx : x ≠ OnePoint.infty) :
    rot s x = ((Complex.exp s * OnePoint.affineChart x : ℂ) : OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rw [OnePoint.affineChart_coe, rot_coe]

theorem rot_eq_inv (s : ℂ) {x : OnePoint ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    rot s x = OnePoint.invChart.symm (Complex.exp (-s) * OnePoint.invChart x) := by
  induction x using OnePoint.rec with
  | infty => rw [OnePoint.invChart_infty, mul_zero, OnePoint.invChart_symm_zero, rot_infty]
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (congrArg _ h)
    rw [OnePoint.invChart_coe,
      OnePoint.invChart_symm_of_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hz)),
      rot_coe, mul_inv, inv_inv, Complex.exp_neg, inv_inv]

theorem contMDiff_rot : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
    fun p : ℂ × OnePoint ℂ => rot p.1 p.2 := by
  rintro ⟨s, x⟩
  have he : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
      (fun p : ℂ × OnePoint ℂ => Complex.exp p.1) (s, x) :=
    (Complex.contDiff_exp.contMDiff.comp contMDiff_fst).contMDiffAt
  have he' : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
      (fun p : ℂ × OnePoint ℂ => Complex.exp (-p.1)) (s, x) :=
    ((Complex.contDiff_exp.comp contDiff_neg).contMDiff.comp contMDiff_fst).contMDiffAt
  by_cases hx : x = OnePoint.infty
  · have hx0 : x ≠ ((0 : ℂ) : OnePoint ℂ) := by rw [hx]; exact OnePoint.infty_ne_coe 0
    have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
        (fun p : ℂ × OnePoint ℂ => OnePoint.invChart p.2) (s, x) :=
      (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) OnePoint.invChart_mem_maximalAtlas
        (show x ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source by simpa using hx0)).comp
          (s, x) contMDiffAt_snd
    have h0 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (OnePoint.invChart.symm : ℂ → OnePoint ℂ) :=
      OnePoint.contMDiff_invChart_symm.of_le le_top
    have h2 := h0.contMDiffAt.comp (s, x) (he'.mul h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds
      (show ((s, x) : ℂ × OnePoint ℂ) ∈ Prod.snd ⁻¹' {((0 : ℂ) : OnePoint ℂ)}ᶜ from hx0)] with p hp
    exact rot_eq_inv p.1 hp
  · have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞
        (fun p : ℂ × OnePoint ℂ => OnePoint.affineChart p.2) (s, x) :=
      (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) OnePoint.affineChart_mem_maximalAtlas
        (show x ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source by simpa using hx)).comp
          (s, x) contMDiffAt_snd
    have h0 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := OnePoint.contMDiff_coe.of_le le_top
    have h2 := h0.contMDiffAt.comp (s, x) (he.mul h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds
      (show ((s, x) : ℂ × OnePoint ℂ) ∈ Prod.snd ⁻¹' {OnePoint.infty}ᶜ from hx)] with p hp
    exact rot_eq_affine p.1 hp

theorem contMDiff_rot_real (s : ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (rot s) := by
  have h : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (rot s) :=
    contMDiff_rot.comp (contMDiff_const.prodMk contMDiff_id)
  simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars ℝ

/-- In the preferred charts the rotation is the multiplication by a constant. -/
private theorem exists_mfderiv_rot (s : ℂ) (x : OnePoint ℂ) :
    ∃ c : ℂ, (c = Complex.exp s ∨ c = Complex.exp (-s)) ∧
      (∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (rot s) x v : ℂ) = c * v) ∧
      chartAt ℂ (rot s x) (rot s x) = c * chartAt ℂ x x := by
  have hmul : ∀ c w : ℂ, HasFDerivWithinAt (fun z : ℂ => c * z)
      ((ContinuousLinearMap.mul ℝ ℂ) c) (Set.range 𝓘(ℝ, ℂ)) w := fun c w =>
    ((ContinuousLinearMap.mul ℝ ℂ) c).hasFDerivAt.hasFDerivWithinAt
  have hc := (contMDiff_rot_real s).continuous.continuousAt (x := x)
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨Complex.exp (-s), Or.inr rfl, fun v => ?_, ?_⟩
    · have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) (rot s) =
          fun z : ℂ => Complex.exp (-s) * z := by
        funext z
        have h0 : OnePoint.invChart.symm z ≠ ((0 : ℂ) : OnePoint ℂ) := by
          simpa using OnePoint.invChart.map_target (x := z) (by simp)
        simp [writtenInExtChartAt, rot_infty, rot_eq_inv s h0]
      have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (rot s) (OnePoint.infty : OnePoint ℂ)
          ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (-s))) := ⟨hc, by rw [h]; exact hmul _ _⟩
      rw [h1.mfderiv]; rfl
    · simp [rot_infty]
  | coe z =>
    refine ⟨Complex.exp s, Or.inl rfl, fun v => ?_, ?_⟩
    · have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (z : OnePoint ℂ) (rot s) =
          fun z : ℂ => Complex.exp s * z := by
        funext w
        simp [writtenInExtChartAt, rot_coe]
      have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (rot s) (z : OnePoint ℂ)
          ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp s)) := ⟨hc, by rw [h]; exact hmul _ _⟩
      rw [h1.mfderiv]; rfl
    · simp [rot_coe]

/-- The rotations preserve the Fubini–Study form. -/
theorem fubiniStudy_rot (b : ℝ) (x : OnePoint ℂ) (v w : ℂ) :
    OnePoint.fubiniStudyForm.eval₂ (rot (Complex.I * b) x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (rot (Complex.I * b)) x v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (rot (Complex.I * b)) x w) =
        OnePoint.fubiniStudyForm.eval₂ x v w := by
  obtain ⟨c, hc, hd, hch⟩ := exists_mfderiv_rot (Complex.I * b) x
  have hn : ‖c‖ = 1 := by
    rcases hc with rfl | rfl
    · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I b
    · rw [show -(Complex.I * b) = ((-b : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-b)
  have hcc : conj c * c = 1 := by rw [Complex.conj_mul', hn]; simp
  refine (OnePoint.eval₂_fubiniStudyForm _ _ _).trans ?_
  refine Eq.trans ?_ (OnePoint.eval₂_fubiniStudyForm x v w).symm
  rw [hd v, hd w, hch, OnePoint.fubiniStudyDensity_def, OnePoint.fubiniStudyDensity_def, norm_mul, hn,
    one_mul]
  congr 2
  rw [map_mul]
  linear_combination (conj v * w) * hcc

/-! ### The potential on `ℂ` -/

private theorem one_add_pos (w : ℂ) : 0 < 1 + (w.re * w.re + w.im * w.im) := by
  nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]

private theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

/-- The function `(1/2) log (1 + |λ|²)`. -/
def pot (w : ℂ) : ℝ := 2⁻¹ * Real.log (1 + ‖w‖ ^ 2)

theorem contDiff_pot : ContDiff ℝ ∞ pot :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun w => by positivity)

/-- The function `(1/2) log (1 + |λ|²)` as a smooth function. -/
def potFun : SmoothFun ℂ ℂ := ⟨pot, contDiff_pot.contMDiff⟩

private theorem hasFDerivAt_sq (z : ℂ) : HasFDerivAt (fun y : ℂ => 1 + (y.re * y.re + y.im * y.im))
    ((z.re • Complex.reCLM + z.re • Complex.reCLM) + (z.im • Complex.imCLM + z.im • Complex.imCLM)) z :=
  (((Complex.reCLM.hasFDerivAt (x := z)).fun_mul (Complex.reCLM.hasFDerivAt (x := z))).add
    ((Complex.imCLM.hasFDerivAt (x := z)).fun_mul (Complex.imCLM.hasFDerivAt (x := z)))).const_add 1

private theorem fderiv_pot (z u : ℂ) :
    fderiv ℝ pot z u = (z.re * u.re + z.im * u.im) / (1 + (z.re * z.re + z.im * z.im)) := by
  have h : pot = fun y : ℂ => 2⁻¹ * Real.log (1 + (y.re * y.re + y.im * y.im)) :=
    funext fun y => by rw [pot, norm_sq_eq]
  rw [h, (((hasFDerivAt_sq z).log (one_add_pos z).ne').const_mul 2⁻¹).fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have := (one_add_pos z).ne'
  field_simp
  ring

/-- `dd^c` of `(1/2) log (1 + |λ|²)` is the Fubini–Study form in the coordinate `λ`. -/
theorem ddc_potFun (z v w : ℂ) :
    (ddc potFun).eval₂ z v w = OnePoint.fubiniStudyDensity z * (conj v * w).im := by
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC ℂ potFun).val
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 (realHalfDC ℂ potFun).isSmoothForm).differentiable (by simp)
  have hΘ : ∀ y u : ℂ, Θ y (fun _ => u) =
      2⁻¹ * ((y.re * u.im - y.im * u.re) / (1 + (y.re * y.re + y.im * y.im))) := fun y u => by
    have h1 := realHalfDC_apply (E := ℂ) potFun y u
    have h2 : (fun _ : Fin 1 => u) = ![u] := funext fun i => by fin_cases i; rfl
    rw [h2]
    refine h1.trans ?_
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply]
    have h3 : mvfderiv 𝓘(ℝ, ℂ) potFun y (Complex.I • u : ℂ) = fderiv ℝ pot y (Complex.I • u) := by
      rw [mvfderiv_eq_fderiv]; rfl
    rw [h3, fderiv_pot]
    simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hder : ∀ u d : ℂ, fderiv ℝ (fun y => Θ y fun _ => u) z d =
      2⁻¹ * ((d.re * u.im - d.im * u.re) / (1 + (z.re * z.re + z.im * z.im)) -
        (z.re * u.im - z.im * u.re) * (2 * (z.re * d.re + z.im * d.im)) /
          (1 + (z.re * z.re + z.im * z.im)) ^ 2) := fun u d => by
    have h1 : HasFDerivAt (fun y : ℂ => y.re * u.im - y.im * u.re)
        (u.im • Complex.reCLM - u.re • Complex.imCLM) z :=
      ((Complex.reCLM.hasFDerivAt (x := z)).mul_const u.im).sub
        ((Complex.imCLM.hasFDerivAt (x := z)).mul_const u.re)
    have h3 : HasFDerivAt (fun y : ℂ => (1 + (y.re * y.re + y.im * y.im))⁻¹) _ z :=
      (hasDerivAt_inv (one_add_pos z).ne').comp_hasFDerivAt z (hasFDerivAt_sq z)
    have h2 := (h1.fun_mul h3).const_mul (2⁻¹ : ℝ)
    rw [funext fun y => (hΘ y u).trans (by rw [div_eq_mul_inv]), h2.fderiv]
    simp only [add_apply, sub_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    have := (one_add_pos z).ne'
    field_simp
    ring
  have h1 : (realIDelDelBar ℂ potFun).val z ![v, w] =
      fderiv ℝ (fun y => Θ y fun _ => w) z v - fderiv ℝ (fun y => Θ y fun _ => v) z w := by
    rw [coe_realIDelDelBar]
    exact (congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ => A ![v, w])
      (mextDeriv_eq_extDeriv (realHalfDC ℂ potFun).val z)).trans
        (extDeriv_apply_pair_of_differentiableAt (hdΘ z) v w)
  refine (SmoothForm.eval₂_smul _ _ _ _ _).trans ?_
  refine (congrArg ((Real.pi)⁻¹ * ·) ((SmoothBundleForm.eval₂_apply _ _ _ _).trans h1)).trans ?_
  simp only [hder]
  rw [OnePoint.fubiniStudyDensity_def, norm_sq_eq]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have := (one_add_pos z).ne'
  have := Real.pi_ne_zero
  field_simp
  ring

/-! ### Locality of `dd^c` -/

/-- The value of `dd^c u` at a point depends only on the germ of `u`. -/
theorem ddc_congr {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {u v : SmoothFun E M} {x : M}
    (h : (u : M → ℝ) =ᶠ[𝓝 x] v) : (ddc u).val x = (ddc v).val x := by
  have h1 : (realIDelDelBar E u).val x = (realIDelDelBar E v).val x := by
    rw [coe_realIDelDelBar, coe_realIDelDelBar]
    refine mextDeriv_congr_of_eventuallyEq ?_
    filter_upwards [h.eventuallyEq_nhds] with y hy
    ext a
    have ha : a = ![a 0] := funext fun i => by fin_cases i; rfl
    rw [ha, realHalfDC_apply, realHalfDC_apply, hy.mvfderiv_eq]
  rw [ddc, ddc, SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm, Pi.smul_apply, Pi.smul_apply, h1]

/-! ### The potential on the projective line -/

/-- The inverse of the inverted chart has an invertible derivative, and the Fubini–Study form is given by
the density in this chart. -/
private theorem invChart_symm_deriv (z : ℂ) : ∃ c : ℂ, c ≠ 0 ∧
    (∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.invChart.symm : ℂ → OnePoint ℂ) z v : ℂ) = c * v) ∧
    ∀ v w : ℂ, OnePoint.fubiniStudyForm.eval₂ (OnePoint.invChart.symm z) (c * v : ℂ) (c * w : ℂ) =
      OnePoint.fubiniStudyDensity z * (conj v * w).im := by
  have hscale : ∀ c v w : ℂ, (conj (c * v) * (c * w)).im = ‖c‖ ^ 2 * (conj v * w).im := fun c v w => by
    rw [show conj (c * v) * (c * w) = (conj c * c) * (conj v * w) by simp; ring,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hcont := (OnePoint.contMDiff_invChart_symm_real (n := ∞)).continuous
  by_cases hz : z = 0
  · subst hz
    refine ⟨1, one_ne_zero, fun v => ?_, fun v w => ?_⟩
    · have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (0 : ℂ) (OnePoint.invChart.symm : ℂ → OnePoint ℂ) =
          id := by
        funext w
        have h0 : OnePoint.invChart (OnePoint.invChart.symm w) = w := OnePoint.invChart.right_inv (by simp)
        simp [writtenInExtChartAt, h0]
      have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.invChart.symm : ℂ → OnePoint ℂ) (0 : ℂ)
          (ContinuousLinearMap.id ℝ ℂ) :=
        ⟨hcont.continuousAt, by rw [h]; exact (hasFDerivAt_id _).hasFDerivWithinAt⟩
      rw [h1.mfderiv, one_mul]; rfl
    · rw [OnePoint.invChart_symm_zero, one_mul, one_mul, OnePoint.fubiniStudyDensity_zero]
      exact OnePoint.eval₂_fubiniStudyForm_infty v w
  · refine ⟨-(z ^ 2)⁻¹, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hz)), fun v => ?_, fun v w => ?_⟩
    · have h1 : HasFDerivAt (fun y : ℂ => y⁻¹)
          (((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)) : ℂ →L[ℂ] ℂ).restrictScalars ℝ) z :=
        (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
      have h2 := (OnePoint.hasMFDerivAt_coe z⁻¹).comp z h1.hasMFDerivAt
      have h3 : (OnePoint.invChart.symm : ℂ → OnePoint ℂ) =ᶠ[𝓝 z]
          ((↑) : ℂ → OnePoint ℂ) ∘ fun y : ℂ => y⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hz] with y hy
        exact OnePoint.invChart_symm_of_ne_zero hy
      rw [(h2.congr_of_eventuallyEq h3).mfderiv]
      exact mul_comm v (-(z ^ 2)⁻¹)
    · rw [OnePoint.invChart_symm_of_ne_zero hz]
      refine (OnePoint.eval₂_fubiniStudyForm_coe _ _ _).trans ?_
      rw [hscale, OnePoint.fubiniStudyDensity_inv hz, norm_neg, norm_inv, norm_pow]
      have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      field_simp

/-- Away from `0`, the Fubini–Study form is `dd^c` of `(1/2) log (1 + |λ|²)`. -/
theorem exists_potential {x : OnePoint ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ∃ G : SmoothFun ℂ (OnePoint ℂ), (fun y => pot (OnePoint.invChart y)) =ᶠ[𝓝 x] G ∧
      ∀ a b : ℂ, OnePoint.fubiniStudyForm.eval₂ x a b = (ddc G).eval₂ x a b := by
  have hsrc : x ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by simpa using hx
  have hR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.invChart : OnePoint ℂ → ℂ)
      (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞)
        OnePoint.invChart_mem_maximalAtlas).restrictScalars ℝ
  obtain ⟨G, hG⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := ⊤)
    (contDiff_pot.contMDiff.comp_contMDiffOn hR) (OnePoint.invChart.open_source.mem_nhds hsrc)
  refine ⟨G, hG.symm, fun a b => ?_⟩
  have hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (OnePoint.invChart.symm : ℂ → OnePoint ℂ) :=
    OnePoint.contMDiff_invChart_symm.of_le le_top
  have hfR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.invChart.symm : ℂ → OnePoint ℂ) :=
    OnePoint.contMDiff_invChart_symm_real
  obtain ⟨z, rfl⟩ : ∃ z, OnePoint.invChart.symm z = x := ⟨_, OnePoint.invChart.left_inv hsrc⟩
  obtain ⟨c, hc, hd, hσ⟩ := invChart_symm_deriv z
  have h1 : SmoothForm.mpullback (OnePoint.invChart.symm : ℂ → OnePoint ℂ) hfR (ddc G) =
      ddc (G.comp ⟨_, hfR⟩) := by
    rw [ddc, ddc, map_smul, ← mpullback_realIDelDelBar hf G]
  have h2 : ((G.comp ⟨_, hfR⟩ : SmoothFun ℂ ℂ) : ℂ → ℝ) =ᶠ[𝓝 z] potFun := by
    filter_upwards [hfR.continuous.continuousAt.eventually hG] with y hy
    refine hy.trans ?_
    exact congrArg pot (OnePoint.invChart.right_inv (by simp))
  have h3 : ∀ v w : ℂ, (ddc G).eval₂ (OnePoint.invChart.symm z) (c * v : ℂ) (c * w : ℂ) =
      OnePoint.fubiniStudyDensity z * (conj v * w).im := fun v w => by
    have h4 := SmoothForm.eval₂_mpullback (OnePoint.invChart.symm : ℂ → OnePoint ℂ) hfR (ddc G) z v w
    rw [hd v, hd w] at h4
    rw [← h4, h1, ← ddc_potFun]
    refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans (Eq.trans ?_ (SmoothBundleForm.eval₂_apply _ _ _ _).symm)
    exact congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ => A ![v, w]) (ddc_congr h2)
  have ha : ∀ a : ℂ, a = c * (c⁻¹ * a) := fun a => by rw [mul_inv_cancel_left₀ hc]
  rw [ha a, ha b, h3]
  exact hσ _ _

end Sphere

end WeightedYTD
