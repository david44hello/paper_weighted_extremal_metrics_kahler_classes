/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import WeightedYTD.Proofs.ProductSphere
import Mathlib.Analysis.Complex.Conformal
import WeightedYTD.Library.TauCeti.Analysis.Complex.Liouville
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The definitions are not empty

The projective line with its rotations carries the data of the main theorem, with a maximal torus of
dimension one. For every choice of the data there is the product test configuration, see
`exists_isProduct` in `Proofs.ProductTest`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### The rotations -/

/-- The projective line with the action `z ↦ exp (2πi s) z` of `ℂ / ℤ`. -/
private def lineTorus : TorusAction ℂ (OnePoint ℂ) 1 where
  act z := Sphere.rot (2 * Real.pi * Complex.I * z 0)
  act_zero x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => rw [Sphere.rot_coe]; simp
  act_add z z' x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w =>
      rw [Sphere.rot_coe, Sphere.rot_coe, Sphere.rot_coe, Pi.add_apply, mul_add, Complex.exp_add, mul_assoc]
  holomorphic := by
    have h : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) ∞ fun z : Fin 1 → ℂ => 2 * Real.pi * Complex.I * z 0 :=
      ContDiff.contMDiff (by fun_prop)
    exact Sphere.contMDiff_rot.comp ((h.comp contMDiff_fst).prodMk contMDiff_snd)
  periodic k x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w =>
      rw [Sphere.rot_coe, show 2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ) = k 0 * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, one_mul]
  effective a h := by
    have h1 := h ((1 : ℂ) : OnePoint ℂ)
    rw [Sphere.rot_coe, mul_one] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (OnePoint.coe_injective h1)
    refine ⟨fun _ => k, fun i => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h2 : (2 * Real.pi * Complex.I : ℂ) * (a 0 : ℂ) = 2 * Real.pi * Complex.I * (k : ℂ) := by
      rw [hk]; ring
    exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero h2

private theorem real_infty (a : Fin 1 → ℝ) : lineTorus.real a OnePoint.infty = OnePoint.infty := rfl

private theorem real_coe (a : Fin 1 → ℝ) (z : ℂ) : lineTorus.real a (z : OnePoint ℂ) =
    ((Complex.exp (2 * Real.pi * Complex.I * a 0) * z : ℂ) : OnePoint ℂ) := rfl

private theorem field_infty : (lineTorus.field 0 (OnePoint.infty : OnePoint ℂ) : ℂ) = 0 := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (fun a : ℝ => lineTorus.real (Pi.single 0 a) (OnePoint.infty : OnePoint ℂ)) 0 0 :=
    hasMFDerivAt_const (OnePoint.infty : OnePoint ℂ) (0 : ℝ)
  rw [TorusAction.field, h.mfderiv]; rfl

private theorem field_coe (z : ℂ) :
    (lineTorus.field 0 (z : OnePoint ℂ) : ℂ) = 2 * Real.pi * Complex.I * z := by
  have h1 : HasDerivAt (fun a : ℝ => Complex.exp (2 * Real.pi * Complex.I * a) * z)
      (2 * Real.pi * Complex.I * z) 0 := by
    have h2 := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (2 * Real.pi * Complex.I)).cexp).mul_const z
    simpa using h2
  have h3 := (OnePoint.hasMFDerivAt_coe
    (Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) * z)).comp (0 : ℝ) h1.hasFDerivAt.hasMFDerivAt
  have h4 : (fun a : ℝ => lineTorus.real (Pi.single 0 a) (z : OnePoint ℂ)) =
      ((↑) : ℂ → OnePoint ℂ) ∘ fun a : ℝ => Complex.exp (2 * Real.pi * Complex.I * a) * z := by
    funext a
    rw [real_coe, Pi.single_eq_same]; rfl
  rw [TorusAction.field, h4, h3.mfderiv]
  exact one_smul ℝ (2 * Real.pi * Complex.I * z)

private theorem preserves_lineTorus : lineTorus.Preserves OnePoint.fubiniStudyForm := by
  intro a x u w
  have h : lineTorus.real a = Sphere.rot (Complex.I * ((2 * Real.pi * a 0 : ℝ) : ℂ)) := by
    funext y
    refine congrArg (fun s => Sphere.rot s y) ?_
    push_cast; ring
  rw [h]
  exact Sphere.fubiniStudy_rot _ x u w

/-! ### Holomorphic one-forms -/

/-- The coefficient `c` of the real one-form `Re (c dz)`. -/
private def coef (A : ℂ [⋀^Fin 1]→L[ℝ] ℝ) : ℂ :=
  ((A fun _ => 1 : ℝ) : ℂ) - Complex.I * ((A fun _ => Complex.I : ℝ) : ℂ)

private theorem apply_eq_coef (A : ℂ [⋀^Fin 1]→L[ℝ] ℝ) (w : ℂ) : A (fun _ => w) = (coef A * w).re := by
  let L : ℂ →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm A
  have hL : ∀ v : ℂ, L v = A fun _ => v := fun v => rfl
  have h : L w = w.re * L 1 + w.im * L Complex.I := by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by
      simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [← hL, h, hL, hL, coef]
  simp
  ring

private theorem coef_eq {A : ℂ [⋀^Fin 1]→L[ℝ] ℝ} {c : ℂ} (h : ∀ w, A (fun _ => w) = (c * w).re) :
    coef A = c := by
  rw [coef, h, h]
  apply Complex.ext <;> simp

private theorem hasFDerivAt_apply {α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (h : Differentiable ℝ α) (v z : ℂ) :
    HasFDerivAt (fun y => α y fun _ => v) (fderiv ℝ (fun y => α y fun _ => v) z) z := by
  have h1 : Differentiable ℝ fun y => α y fun _ => v := fun y => by
    fun_prop
  exact (h1 z).hasFDerivAt

private theorem closed_symm {α : SmoothForm 𝓘(ℝ, ℂ) ℂ ℝ 1} (hα : α.IsClosed)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hA : A = α.val) (z : ℂ) :
    fderiv ℝ (fun y => A y fun _ => Complex.I) z 1 = fderiv ℝ (fun y => A y fun _ => 1) z Complex.I := by
  have hd : Differentiable ℝ A := by
    rw [hA]
    exact (isSmoothForm_modelSpace_iff.1 α.isSmoothForm).differentiable (by simp)
  have h1 : extDeriv A z = 0 := by
    rw [hA]
    exact (mextDeriv_eq_extDeriv α.val z).symm.trans (congrFun ((SmoothForm.isClosed_def _).1 hα) z)
  have h2 := extDeriv_apply_pair_of_differentiableAt (hd z) 1 Complex.I
  rw [h1] at h2
  exact (sub_eq_zero.1 h2.symm)

/-- A holomorphic one-form on the projective line vanishes. The form is given by its real part. -/
private theorem oneForm_eq_zero {η η' : SmoothForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 1} (hη : η.IsClosed)
    (hη' : η'.IsClosed) (h : ∀ x (w : ℂ), η'.val x ![w] = η.val x ![(Complex.I • w : ℂ)]) (z w : ℂ) :
    η.val (z : OnePoint ℂ) ![w] = 0 := by
  have hvec : ∀ w : ℂ, (fun _ : Fin 1 => w) = ![w] := fun w => funext fun i => by fin_cases i; rfl
  let α := SmoothForm.mpullback ((↑) : ℂ → OnePoint ℂ) OnePoint.contMDiff_coe_real η
  let α' := SmoothForm.mpullback ((↑) : ℂ → OnePoint ℂ) OnePoint.contMDiff_coe_real η'
  let β := SmoothForm.mpullback (OnePoint.invChart.symm : ℂ → OnePoint ℂ)
    OnePoint.contMDiff_invChart_symm_real η
  let αv : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := α.val
  let αv' : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := α'.val
  let βv : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := β.val
  have hαv : ∀ y v : ℂ, αv y (fun _ => v) = η.val (y : OnePoint ℂ) ![v] := fun y v => by
    rw [hvec]
    refine (SmoothForm.mpullback_apply_one _ OnePoint.contMDiff_coe_real η y v).trans ?_
    rw [(OnePoint.hasMFDerivAt_coe y).mfderiv]; rfl
  have hαv' : ∀ y v : ℂ, αv' y (fun _ => v) = αv y (fun _ => Complex.I * v) := fun y v => by
    rw [hαv, hvec]
    refine (SmoothForm.mpullback_apply_one _ OnePoint.contMDiff_coe_real η' y v).trans ?_
    rw [(OnePoint.hasMFDerivAt_coe y).mfderiv]
    exact h y v
  have hd : Differentiable ℝ αv :=
    (isSmoothForm_modelSpace_iff.1 α.isSmoothForm).differentiable (by simp)
  have hβ : Continuous βv := (isSmoothForm_modelSpace_iff.1 β.isSmoothForm).continuous
  -- The Cauchy–Riemann equations.
  have hf : Differentiable ℂ fun y => coef (αv y) := fun y => by
    have h1 := closed_symm (A := αv) (hη.mpullback _ OnePoint.contMDiff_coe_real) rfl y
    have h2 := closed_symm (A := αv') (hη'.mpullback _ OnePoint.contMDiff_coe_real) rfl y
    have h3 : (fun y => αv' y fun _ => Complex.I) = fun y => -(αv y fun _ => 1) := funext fun y => by
      rw [hαv', Complex.I_mul_I, apply_eq_coef, apply_eq_coef]; simp
    have h4 : (fun y => αv' y fun _ => (1 : ℂ)) = fun y => αv y fun _ => Complex.I := funext fun y => by
      rw [hαv', mul_one]
    have h5 : -fderiv ℝ (fun y => αv y fun _ => 1) y 1 =
        fderiv ℝ (fun y => αv y fun _ => Complex.I) y Complex.I := by
      have h6 : fderiv ℝ (fun y => αv' y fun _ => Complex.I) y 1 =
        fderiv ℝ (fun y => αv' y fun _ => 1) y Complex.I := h2
      rw [h3, h4, fderiv_fun_neg] at h6
      exact h6
    have h7 := (Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_apply hd 1 y)).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_apply hd Complex.I y)).const_mul Complex.I)
    have h8 : HasFDerivAt (fun y => coef (αv y)) _ y := h7
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h8.differentiableAt, ?_⟩
    rw [h8.fderiv]
    have h9 : fderiv ℝ (fun y => αv y fun _ => Complex.I) y 1 =
      fderiv ℝ (fun y => αv y fun _ => 1) y Complex.I := h1
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [← h5, ← h9]
    push_cast
    linear_combination (fderiv ℝ (fun y => αv y fun _ => Complex.I) y 1 : ℂ) * Complex.I_mul_I
  have hg : Continuous fun y => coef (βv y) := by
    unfold coef
    fun_prop
  have hz : coef (αv z) = 0 := by
    refine hf.eq_zero_of_eq_neg_inv_sq_smul hg.continuousAt ?_ z
    have h0 : ∀ᶠ s : ℂ in cocompact ℂ, s ≠ 0 := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Bornology.eventually_ne_cobounded 0
    filter_upwards [h0] with s hs
    have heq : ((↑) : ℂ → OnePoint ℂ) =ᶠ[𝓝 s] (OnePoint.invChart.symm : ℂ → OnePoint ℂ) ∘ fun y => y⁻¹ := by
      filter_upwards [eventually_ne_nhds hs] with y hy
      rw [Function.comp_apply, OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hy), inv_inv]
    have hinv := (hasDerivAt_inv hs).hasFDerivAt.restrictScalars ℝ
    have h1 : α.val s = TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℂ => y⁻¹) β.val s := by
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, heq.mpullback_eq,
        mpullback_comp_at hinv.differentiableAt.mdifferentiableAt
          ((OnePoint.contMDiff_invChart_symm_real (n := 1) _).mdifferentiableAt one_ne_zero)]
    refine coef_eq fun v => ?_
    have h2 : αv s (fun _ => v) = βv s⁻¹ fun _ => -(s ^ 2)⁻¹ * v := by
      rw [hvec, hvec]
      refine (congrArg (fun A : ℂ [⋀^Fin 1]→L[ℝ] ℝ => A ![v]) h1).trans ?_
      refine (TauCeti.mpullback_apply_one _ _ _ _).trans ?_
      rw [mfderiv_eq_fderiv, hinv.fderiv]
      exact congrArg (fun u : ℂ => βv s⁻¹ ![u]) (mul_comm v (-(s ^ 2)⁻¹))
    rw [h2, apply_eq_coef, smul_eq_mul]
    congr 1
    ring
  rw [← hαv, apply_eq_coef, hz, zero_mul, Complex.zero_re]

private theorem isReduced_lineTorus : lineTorus.IsReduced := by
  intro η η' h1 h2 h3 i x
  obtain rfl : i = 0 := Subsingleton.elim _ _
  induction x using OnePoint.rec with
  | infty =>
    rw [field_infty]
    exact (η.val OnePoint.infty).map_coord_zero 0 rfl
  | coe z => exact oneForm_eq_zero h1 h2 h3 z _

/-! ### The torus is maximal -/

private theorem isMaximal_lineTorus : lineTorus.IsMaximal := by
  intro r' S _ hS b
  obtain ⟨b₀, hb₀⟩ := hS fun _ => 1 / 2
  have hhalf : ∀ z : ℂ, S.real b₀ (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := fun z => by
    rw [← hb₀, real_coe]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I, neg_one_mul]
  have hhalf' : S.real b₀ OnePoint.infty = OnePoint.infty := (hb₀ _).symm
  have hcomm : ∀ c x, S.act c (S.real b₀ x) = S.real b₀ (S.act c x) := fun c x => by
    rw [TorusAction.real, TorusAction.real, ← S.act_add, ← S.act_add, add_comm]
  have hcont : ∀ x, Continuous fun z => S.act z x := fun x =>
    S.holomorphic.continuous.comp (continuous_id.prodMk continuous_const)
  -- The point `∞` is fixed, because the fixed points of the half turn are `0` and `∞`.
  have hfix : ∀ z, S.act z OnePoint.infty = OnePoint.infty := by
    have hval : ∀ z, S.act z OnePoint.infty = OnePoint.infty ∨
        S.act z OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := fun z => by
      have h1 := hcomm z OnePoint.infty
      rw [hhalf'] at h1
      generalize S.act z OnePoint.infty = y at h1 ⊢
      induction y using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe w =>
        rw [hhalf] at h1
        exact Or.inr (congrArg _ (self_eq_neg.1 (OnePoint.coe_injective h1)))
    have hset : {z | S.act z OnePoint.infty = OnePoint.infty} =
        {z | S.act z OnePoint.infty ≠ ((0 : ℂ) : OnePoint ℂ)} := by
      ext z
      constructor
      · intro h1 h2
        exact OnePoint.infty_ne_coe (0 : ℂ) (Eq.trans (Eq.symm h1) h2)
      · intro h1
        exact (hval z).resolve_right h1
    have hclopen : IsClopen {z | S.act z OnePoint.infty = OnePoint.infty} := by
      refine ⟨isClosed_eq (hcont _) continuous_const, ?_⟩
      rw [hset]
      exact isOpen_ne.preimage (hcont _)
    exact fun z => Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨0, S.act_zero _⟩) z
  have hadd : ∀ c c' x, S.real (c + c') x = S.real c (S.real c' x) := fun c c' x => by
    rw [TorusAction.real, TorusAction.real, TorusAction.real, ← S.act_add]
    congr 1
    funext i
    simp
  have hzero : ∀ x, S.real 0 x = x := fun x => by
    refine Eq.trans ?_ (S.act_zero x)
    rw [TorusAction.real]
    congr 1
  have hsmooth : ∀ c, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (S.real c) := fun c =>
    S.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  -- The elements of the torus are linear.
  have hlin : ∀ c : Fin r' → ℝ, ∃ a : ℂ, ∀ z : ℂ, S.real c (z : OnePoint ℂ) = ((a * z : ℂ) : OnePoint ℂ) := by
    intro c
    let f : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ OnePoint ℂ :=
      { toFun := S.real c
        invFun := S.real (-c)
        left_inv := fun x => by rw [← hadd, neg_add_cancel, hzero]
        right_inv := fun x => by rw [← hadd, add_neg_cancel, hzero]
        contMDiff_toFun := hsmooth c
        contMDiff_invFun := hsmooth (-c) }
    obtain ⟨a, d, -, had⟩ := f.exists_apply_coe_eq_mul_add (by simp) (hfix _)
    have had' : ∀ z : ℂ, S.real c (z : OnePoint ℂ) = ((a * z + d : ℂ) : OnePoint ℂ) := had
    have hd : d = 0 := by
      have h1 : S.real c (S.real b₀ ((0 : ℂ) : OnePoint ℂ)) = S.real b₀ (S.real c ((0 : ℂ) : OnePoint ℂ)) :=
        hcomm _ _
      rw [hhalf, neg_zero, had', hhalf, mul_zero, zero_add] at h1
      exact self_eq_neg.1 (OnePoint.coe_injective h1)
    exact ⟨a, fun z => by rw [had', hd, add_zero]⟩
  choose a ha using hlin
  have ha1 : ∀ c, S.real c ((1 : ℂ) : OnePoint ℂ) = ((a c : ℂ) : OnePoint ℂ) := fun c => by
    rw [ha, mul_one]
  have hamul : ∀ c c', a (c + c') = a c * a c' := fun c c' => OnePoint.coe_injective <| by
    rw [← ha1, hadd, ha1, ha]
  have hazero : a 0 = 1 := OnePoint.coe_injective <| by rw [← ha1, hzero]
  -- The orbit of `1` is compact in `ℂ`.
  have hacont : Continuous a := by
    have h1 : Continuous fun c : Fin r' → ℝ => S.real c ((1 : ℂ) : OnePoint ℂ) :=
      (hcont _).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
    have h2 : a = fun c => OnePoint.affineChart (S.real c ((1 : ℂ) : OnePoint ℂ)) := funext fun c => by
      rw [ha1, OnePoint.affineChart_coe]
    rw [h2]
    refine OnePoint.affineChart.continuousOn.comp_continuous h1 fun c => ?_
    rw [ha1]
    simp
  obtain ⟨C, hC⟩ : ∃ C, ∀ c, ‖a c‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin r' => isCompact_Icc (a := (0 : ℝ))
      (b := 1)).exists_bound_of_continuousOn hacont.continuousOn
    refine ⟨C, fun c => ?_⟩
    have h1 : a (fun i => (⌊c i⌋ : ℝ)) = 1 := OnePoint.coe_injective <| by
      rw [← ha1]
      refine Eq.trans ?_ (S.periodic (fun i => ⌊c i⌋) ((1 : ℂ) : OnePoint ℂ))
      rw [TorusAction.real]
      congr 1
    have h2 : a c = a fun i => Int.fract (c i) := by
      have h3 : c = (fun i => (⌊c i⌋ : ℝ)) + fun i => Int.fract (c i) := funext fun i =>
        (Int.floor_add_fract (c i)).symm
      conv_lhs => rw [h3]
      rw [hamul, h1, one_mul]
    rw [h2]
    exact hC _ fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hle : ∀ c, ‖a c‖ ≤ 1 := fun c => by
    by_contra hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 hlt)
    have hpow : ∀ k : ℕ, a (k • c) = a c ^ k := fun k => by
      induction k with
      | zero => rw [zero_smul, hazero, pow_zero]
      | succ k ih => rw [succ_nsmul, hamul, ih, pow_succ]
    refine absurd (hC (n • c)) (not_le.2 ?_)
    rwa [hpow, norm_pow]
  have hone : ‖a b‖ = 1 := by
    refine le_antisymm (hle b) ?_
    have h1 : ‖a b‖ * ‖a (-b)‖ = 1 := by
      rw [← norm_mul, ← hamul, add_neg_cancel, hazero, norm_one]
    calc (1 : ℝ) = ‖a b‖ * ‖a (-b)‖ := h1.symm
      _ ≤ ‖a b‖ * 1 := mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _)
      _ = ‖a b‖ := mul_one _
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hone
  refine ⟨fun _ => θ / (2 * Real.pi), fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact hfix _
  | coe z =>
    rw [ha, real_coe, ← hθ]
    congr 3
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp

/-! ### The moment map -/

/-- The moment map `-1 / (1 + |z|²)`. -/
private def height : OnePoint ℂ → ℝ
  | .infty => 0
  | .some z => -(1 + ‖z‖ ^ 2)⁻¹

private theorem height_infty : height OnePoint.infty = 0 := rfl

private theorem height_coe (z : ℂ) : height (z : OnePoint ℂ) = -(1 + ‖z‖ ^ 2)⁻¹ := rfl

private theorem height_invChart {x : OnePoint ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    height x = (1 + ‖OnePoint.invChart x‖ ^ 2)⁻¹ - 1 := by
  induction x using OnePoint.rec with
  | infty => rw [height_infty, OnePoint.invChart_infty]; simp
  | coe z =>
    have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hx (congrArg _ h)
    have h1 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    have h2 : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
    rw [height_coe, OnePoint.invChart_coe, norm_inv]
    field_simp
    ring

private theorem contDiff_inv_one_add : ContDiff ℝ ∞ fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹ :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun z => by positivity

private theorem contMDiff_height : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ height := by
  intro x
  by_cases hx : x = OnePoint.infty
  · have hx0 : x ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [hx]; simp
    have hR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.invChart : OnePoint ℂ → ℂ)
        (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞)
          OnePoint.invChart_mem_maximalAtlas).restrictScalars ℝ
    have hs := OnePoint.invChart.open_source.mem_nhds hx0
    refine (((contDiff_inv_one_add.sub (contDiff_const (c := (1 : ℝ)))).contMDiff.comp_contMDiffOn
      hR).contMDiffAt hs).congr_of_eventuallyEq ?_
    filter_upwards [hs] with y hy
    exact height_invChart (by simpa using hy)
  · have hx0 : x ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      simpa using hx
    have hR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.affineChart : OnePoint ℂ → ℂ)
        (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞)
          OnePoint.affineChart_mem_maximalAtlas).restrictScalars ℝ
    have hs := OnePoint.affineChart.open_source.mem_nhds hx0
    refine ((contDiff_inv_one_add.neg.contMDiff.comp_contMDiffOn
      hR).contMDiffAt hs).congr_of_eventuallyEq ?_
    filter_upwards [hs] with y hy
    induction y using OnePoint.rec with
    | infty => simp at hy
    | coe z => rw [height_coe, Function.comp_apply, OnePoint.affineChart_coe]

private theorem hasFDerivAt_inv_one_add (z : ℂ) : HasFDerivAt (fun y : ℂ => (1 + ‖y‖ ^ 2)⁻¹)
    (-((1 + ‖z‖ ^ 2) ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ z)) z :=
  (hasDerivAt_inv (by positivity : (1 + ‖z‖ ^ 2) ≠ 0)).comp_hasFDerivAt z
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1)

private theorem mvfderiv_height_infty (w : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) height (OnePoint.infty : OnePoint ℂ) w = 0 := by
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (OnePoint.infty : OnePoint ℂ) height =
      fun y : ℂ => (1 + ‖y‖ ^ 2)⁻¹ - 1 := by
    funext y
    have h0 : OnePoint.invChart.symm y ≠ ((0 : ℂ) : OnePoint ℂ) := by
      simpa using OnePoint.invChart.map_target (x := y) (by simp)
    have h1 : OnePoint.invChart (OnePoint.invChart.symm y) = y := OnePoint.invChart.right_inv (by simp)
    simp [writtenInExtChartAt, height_invChart h0, h1]
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) height (OnePoint.infty : OnePoint ℂ) (0 : ℂ →L[ℝ] ℝ) := by
    refine ⟨contMDiff_height.continuous.continuousAt, ?_⟩
    rw [h]
    have h3 : HasFDerivWithinAt (fun y : ℂ => (1 + ‖y‖ ^ 2)⁻¹ - 1) (0 : ℂ →L[ℝ] ℝ) (Set.range 𝓘(ℝ, ℂ)) 0 := by
      have h5 := ((hasFDerivAt_inv_one_add 0).sub_const 1).hasFDerivWithinAt (s := Set.range 𝓘(ℝ, ℂ))
      rwa [map_zero, smul_zero, smul_zero] at h5
    have h6 : extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) OnePoint.infty = (0 : ℂ) := by simp
    rw [h6]
    exact h3
  have h4 : mvfderiv 𝓘(ℝ, ℂ) height (OnePoint.infty : OnePoint ℂ) w =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) height (OnePoint.infty : OnePoint ℂ) w : ℝ) := rfl
  rw [h4, h2.mfderiv]; rfl

private theorem mvfderiv_height_coe (z w : ℂ) : mvfderiv 𝓘(ℝ, ℂ) height (z : OnePoint ℂ) w =
    ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (2 * inner ℝ z w) := by
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (z : OnePoint ℂ) height =
      fun y : ℂ => -(1 + ‖y‖ ^ 2)⁻¹ := by
    funext y
    simp [writtenInExtChartAt, height_coe]
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) height (z : OnePoint ℂ)
      (-(-((1 + ‖z‖ ^ 2) ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ z)) : ℂ →L[ℝ] ℝ) := by
    refine ⟨contMDiff_height.continuous.continuousAt, ?_⟩
    rw [h]
    have h3 := (hasFDerivAt_inv_one_add z).fun_neg.hasFDerivWithinAt (s := Set.range 𝓘(ℝ, ℂ))
    have h6 : extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z := by simp
    rw [h6]
    exact h3
  have h4 : mvfderiv 𝓘(ℝ, ℂ) height (z : OnePoint ℂ) w =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) height (z : OnePoint ℂ) w : ℝ) := rfl
  rw [h4, h2.mfderiv]
  change -(-((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ((2 : ℕ) • inner ℝ z w)) = _
  rw [nsmul_eq_mul]
  push_cast
  ring

private theorem isMoment_height :
    lineTorus.IsMoment OnePoint.fubiniStudyForm fun _ => ⟨height, contMDiff_height⟩ := by
  intro i x w
  obtain rfl : i = 0 := Subsingleton.elim _ _
  induction x using OnePoint.rec with
  | infty =>
    refine (mvfderiv_height_infty w).trans ?_
    rw [field_infty]
    refine Eq.symm (neg_eq_zero.2 ?_)
    exact (OnePoint.eval₂_fubiniStudyForm_infty 0 w).trans (by simp)
  | coe z =>
    refine (mvfderiv_height_coe z w).trans ?_
    rw [field_coe]
    refine Eq.symm ((congrArg Neg.neg (OnePoint.eval₂_fubiniStudyForm_coe z _ w)).trans ?_)
    rw [OnePoint.fubiniStudyDensity_def, Complex.inner]
    have h1 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    have := Real.pi_ne_zero
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, map_ofNat, Complex.re_ofNat, Complex.im_ofNat]
    field_simp
    ring

/-- The projective line with the circle of rotations and an invariant Kähler form. -/
theorem nonempty_kahlerTorus_projectiveLine : Nonempty (KahlerTorus ℂ (OnePoint ℂ) 1) :=
  ⟨{ compact := inferInstance
     connected := inferInstance
     dim_pos := by rw [finrank_self]; exact one_pos
     ω₀ := OnePoint.fubiniStudyForm
     kahler := SmoothTwoForm.isKahlerForm_iff.2
      ⟨OnePoint.isSymplectic_fubiniStudyForm.isClosed, OnePoint.compatible_fubiniStudyForm⟩
     T := lineTorus
     reduced := isReduced_lineTorus
     maximal := isMaximal_lineTorus
     preserves := preserves_lineTorus
     m := fun _ => ⟨height, contMDiff_height⟩
     moment := isMoment_height }⟩

end WeightedYTD
