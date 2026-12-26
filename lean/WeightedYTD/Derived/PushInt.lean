/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushField
public import WeightedYTD.Derived.PushBase2
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

/-!
# Tools for the weighted energy on curves: integrals

Integrals of smooth families are smooth in the parameter, the theorem of Stokes for `u d^c g`, and the
change of the form.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

section Param

variable [CompactSpace N] (β : SmoothTwoForm 𝓘(ℝ, F) N)

theorem intDiv_add {f g : N → ℝ} (hf : Continuous f) (hg : Continuous g) :
    intDiv β (fun x => f x + g x) = intDiv β f + intDiv β g := by
  unfold intDiv intPow
  rw [integralTopForm_add_smul_of_compactSpace (complexManifoldOrientation F N)
    (β.wedgePow (finrank ℂ F)).isSmoothForm hf hg]
  ring

theorem intDiv_cmul (c : ℝ) (f : N → ℝ) : intDiv β (fun x => c * f x) = c * intDiv β f := by
  unfold intDiv
  rw [intPow_smul_const]
  ring

theorem intDiv_sub' {f g : N → ℝ} (hf : Continuous f) (hg : Continuous g) :
    intDiv β (fun x => f x - g x) = intDiv β f - intDiv β g := by
  have h := intDiv_add β hf (g := fun x => (-1 : ℝ) * g x) (continuous_const.mul hg)
  rw [intDiv_cmul] at h
  calc _ = intDiv β (fun x => f x + -1 * g x) := by congr 1; funext x; ring
    _ = _ := by rw [h]; ring

theorem intDiv_sum {ι : Type*} (t : Finset ι) {f : ι → N → ℝ} (hf : ∀ i, Continuous (f i)) :
    intDiv β (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, intDiv β (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h := intDiv_cmul β 0 fun _ => 0
    simpa using h
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [intDiv_add β (hf a) (continuous_finsetSum _ fun i _ => hf i), ih]

theorem SFam.slice_cont {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) : Continuous (f s) :=
  (hf.at s).contMDiff.continuous

/-- Differentiation under the integral. -/
theorem hasDerivAt_intDiv {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) :
    HasDerivAt (fun a => intDiv β (f a)) (intDiv β (dt f s)) s := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hd := sfam_dt hf
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod
    (isCompact_univ (X := N))).exists_bound_of_continuousOn hd.continuous.continuousOn
  have hP : HasDerivAt (fun a => intPow β (f a)) (intPow β (dt f s)) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_of_seq_tendsto fun a ha => ?_
    have ha1 : Tendsto a atTop (𝓝 s) := tendsto_nhds_of_tendsto_nhdsWithin ha
    have ha2 : ∀ᶠ n in atTop, a n ≠ s := (tendsto_nhdsWithin_iff.1 ha).2
    have ha3 : ∀ᶠ n in atTop, a n ∈ Set.Icc (s - 1) (s + 1) :=
      ha1.eventually (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨n₀, hn₀⟩ := (ha2.and ha3).exists_forall_of_atTop
    have key := tendsto_intPow β (f := fun n x => (a (n + n₀) - s)⁻¹ * (f (a (n + n₀)) x - f s x))
      (g := dt f s) (C := C)
      (fun n => continuous_const.mul ((hf.slice_cont _).sub (hf.slice_cont s)))
      (hd.slice_cont s) (fun n x => ?_) isNullSet_empty' fun x _ => ?_
    · rw [← tendsto_add_atTop_iff_nat n₀]
      refine key.congr fun n => ?_
      rw [Function.comp_apply, slope_def_field, intPow_smul_const]
      have h1 := intDiv_sub' β (hf.slice_cont (a (n + n₀))) (hf.slice_cont s)
      unfold intDiv at h1
      have h2 : ((finrank ℂ F).factorial : ℝ)⁻¹ ≠ 0 := by positivity
      rw [← mul_sub] at h1
      rw [mul_left_cancel₀ h2 h1]
      ring
    · have hm := hn₀ (n + n₀) (Nat.le_add_left _ _)
      have h1 := (convex_Icc (s - 1) (s + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun a => f a x) (f' := fun a => dt f a x) (C := C)
        (fun b _ => (hasDerivAt_dt hf b x).hasDerivWithinAt) (fun b hb => hC (b, x) ⟨hb, trivial⟩)
        (x := s) (y := a (n + n₀)) ⟨by linarith, by linarith⟩ hm.2
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hm.1))]
      simpa [Real.norm_eq_abs, mul_comm] using h1
    · have h1 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_dt hf s x)).comp ha
      refine ((tendsto_add_atTop_iff_nat n₀).2 h1).congr fun n => ?_
      rw [Function.comp_apply, slope_def_field]
      ring
  exact hP.const_mul _

/-- The integral of a smooth family is a smooth function. -/
theorem contDiff_intDiv {f : ℝ → N → ℝ} (hf : SFam F f) : ContDiff ℝ ∞ fun s => intDiv β (f s) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hasDerivAt_intDiv β hf s).continuousAt)
  | succ n ih =>
    have h : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [h, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_intDiv β hf s).differentiableAt, by simp, ?_⟩
    have h2 : deriv (fun s => intDiv β (f s)) = fun s => intDiv β (dt f s) :=
      funext fun s => (hasDerivAt_intDiv β hf s).deriv
    rw [h2]
    exact ih (sfam_dt hf)

end Param

section Curve

variable (h1F : finrank ℂ F = 1) {e : F} (he : e ≠ 0)

/-- The real basis `e, ie`. -/
def rbasis : Basis (Fin 2) ℝ F :=
  (FiniteDimensional.basisSingleton (Fin 1) h1F e he).complexToReal.reindex (Equiv.uniqueProd (Fin 2) (Fin 1))

theorem rbasis_eq : (rbasis h1F he : Fin 2 → F) = ![e, Complex.I • e] := by
  funext i
  have h : (Equiv.uniqueProd (Fin 2) (Fin 1)).symm i = (0, i) := by
    apply (Equiv.uniqueProd (Fin 2) (Fin 1)).injective
    simp
  rw [rbasis, Basis.reindex_apply, h]
  fin_cases i <;> simp

include h1F he in
/-- Two forms of degree two on a complex line. -/
theorem two_form_eq (A B : F [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    (h : A ![e, Complex.I • e] = c * B ![e, Complex.I • e]) (h0 : B ![e, Complex.I • e] ≠ 0) : A = c • B := by
  have h1 := top_form_eq_smul A B (rbasis h1F he) (by rw [rbasis_eq]; exact h0)
  rw [h1, rbasis_eq, h, mul_div_assoc, div_self h0, mul_one]

theorem cast_wedgePow {n : ℕ} (hn : 2 = 2 * n) (β : SmoothTwoForm 𝓘(ℝ, F) N) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, F) N ℝ) hn β = β.wedgePow n := by
  obtain rfl : n = 1 := by omega
  have h : (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, F) N ℝ) hn β) = β := by simp
  rw [h]
  refine SmoothBundleForm.ext fun x v => ?_
  refine (ContinuousAlternatingMap.wedgePow_one_apply (E := F) (β.val x) v).symm.trans ?_
  exact (congrArg (fun A : F [⋀^Fin (2 * 1)]→L[ℝ] ℝ => A v) (SmoothForm.wedgePow_apply β 1 x)).symm

theorem cast_smul_val {n : ℕ} (hn : 2 = 2 * n) (A B : SmoothForm 𝓘(ℝ, F) N ℝ 2) (c : N → ℝ)
    (h : ∀ x, (A.val x : F [⋀^Fin 2]→L[ℝ] ℝ) = c x • (B.val x : F [⋀^Fin 2]→L[ℝ] ℝ)) :
    (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, F) N ℝ) hn A).val =
      fun x => c x • (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, F) N ℝ) hn B).val x := by
  obtain rfl : n = 1 := by omega
  funext x
  simpa using h x

variable [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N}

include h1F he in
/-- Integrals for proportional forms. -/
theorem intDiv_of_prop {γ : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (c : N → ℝ)
    (hc : ∀ x, γ.eval₂ x e (Complex.I • e : F) = c x * β.eval₂ x e (Complex.I • e : F)) (h : N → ℝ) :
    intDiv γ h = intDiv β fun x => c x * h x := by
  have hn : 2 = 2 * finrank ℂ F := by rw [h1F]
  have h1 := cast_smul_val hn γ β c fun x => two_form_eq h1F he _ _ _
    ((SmoothBundleForm.eval₂_apply γ x e (Complex.I • e)).symm.trans ((hc x).trans
      (congrArg (c x * ·) (SmoothBundleForm.eval₂_apply β x e (Complex.I • e)))))
    (((SmoothBundleForm.eval₂_apply β x e (Complex.I • e)).symm.trans_ne (kahler_pos_push hβ x he).ne'))
  rw [cast_wedgePow, cast_wedgePow] at h1
  unfold intDiv intPow
  rw [h1]
  congr 2
  funext x
  dsimp only
  rw [smul_smul, mul_comm (c x) (h x)]

theorem integral_exact [CompactSpace N] {k : ℕ} (hk : 2 = k)
    (o : Manifold.Orientation 𝓘(ℝ, F) N (Fin k)) (φ : SmoothForm 𝓘(ℝ, F) N ℝ 1) :
    integralTopForm o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, F) N ℝ) hk
      (mextDerivₗ 𝓘(ℝ, F) 1 φ)).val = 0 := by
  subst hk
  have h := SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero (n := 1) o φ
  simpa using h

omit [FiniteDimensional ℂ F] [T2Space N] in
theorem leibniz_dc (u g : SmoothFun F N) (x : N) (v w : TangentSpace 𝓘(ℝ, F) x) :
    (mextDerivₗ 𝓘(ℝ, F) 1 (SmoothForm.funSMulₗ u (realHalfDC F g))).val x ![v, w] =
      mvfderiv 𝓘(ℝ, F) u x v * (realHalfDC F g).val x ![w] -
        mvfderiv 𝓘(ℝ, F) u x w * (realHalfDC F g).val x ![v] +
          u x * (realIDelDelBar F g).val x ![v, w] := by
  rw [funSMul_realHalfDC_mextDeriv]
  simp only [mextDerivₗ_apply, Submodule.coe_add, SmoothForm.coe_wedge, SmoothForm.coe_funSMulₗ,
    SmoothForm.coe_ofFunction, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [RoughForm.wedge_apply_one_one, mextDeriv_ofFunction]
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]

include h1F he in
/-- The theorem of Stokes for `u d^c g`. -/
theorem stokes [CompactSpace N] (hβ : β.IsKahlerForm F) (u g : SmoothFun F N) :
    intDiv β (fun x => u x * Lo β g x + Ga β e u g x) = 0 := by
  have hn : 2 = 2 * finrank ℂ F := by rw [h1F]
  let η : SmoothForm 𝓘(ℝ, F) N ℝ 2 := mextDerivₗ 𝓘(ℝ, F) 1 (SmoothForm.funSMulₗ u (realHalfDC F g))
  have hv : ∀ x, η.val x ![e, Complex.I • e] =
      (Real.pi * (u x * Lo β g x + Ga β e u g x)) * β.val x ![e, Complex.I • e] := fun x => by
    have hL : η.val x ![e, Complex.I • e] = mvfderiv 𝓘(ℝ, F) u x e * (realHalfDC F g).val x ![Complex.I • e] -
        mvfderiv 𝓘(ℝ, F) u x (Complex.I • e : F) * (realHalfDC F g).val x ![e] +
          u x * (realIDelDelBar F g).val x ![e, Complex.I • e] := leibniz_dc u g x e (Complex.I • e : F)
    have hJ (v : F) : (realHalfDC F g).val x ![v] =
        -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, F) g x (Complex.I • v : F) :=
      (realHalfDC_apply g x v).trans (congrArg (fun w : F => -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, F) g x w)
        (SmoothAlmostComplexStructure.ofComplexManifold_apply x v))
    have hI : (Complex.I • (Complex.I • e) : F) = -e := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hn2 : mvfderiv 𝓘(ℝ, F) g x (Complex.I • (Complex.I • e) : F) = -mvfderiv 𝓘(ℝ, F) g x e :=
      (congrArg (mvfderiv 𝓘(ℝ, F) g x) hI).trans (map_neg (mvfderiv 𝓘(ℝ, F) g x) e)
    have hlap := laplacian_one h1F hβ g x e
    have h0 := (kahler_pos_push hβ x he).ne'
    have hB := SmoothBundleForm.eval₂_apply β x e (Complex.I • e)
    have hD := SmoothBundleForm.eval₂_apply (realIDelDelBar F g) x e (Complex.I • e)
    rw [hL, hJ, hJ, hn2]
    refine Eq.trans ?_ (congrArg (Real.pi * (u x * Lo β g x + Ga β e u g x) * ·) hB)
    rw [show (realIDelDelBar F g).val x ![e, Complex.I • e] = _ from hD.symm]
    have hl2 : (realIDelDelBar F g).eval₂ x e (Complex.I • e : F) =
        -(2⁻¹ * (laplacian β g x * β.eval₂ x e (Complex.I • e : F))) := by rw [hlap]; ring
    rw [hl2, Lo, Ga]
    have hpi := Real.pi_ne_zero
    field_simp
    ring
  have h1 := cast_smul_val hn η β (fun x => Real.pi * (u x * Lo β g x + Ga β e u g x)) fun x =>
    two_form_eq h1F he _ _ _ (hv x)
      (((SmoothBundleForm.eval₂_apply β x e (Complex.I • e)).symm.trans_ne (kahler_pos_push hβ x he).ne'))
  have h2 := integral_exact hn (complexManifoldOrientation F N) (SmoothForm.funSMulₗ u (realHalfDC F g))
  change integralTopForm _ (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, F) N ℝ) hn η).val = 0 at h2
  rw [h1, cast_wedgePow] at h2
  have h3 : intPow β (fun x => Real.pi * (u x * Lo β g x + Ga β e u g x)) = 0 := h2
  rw [intPow_smul_const] at h3
  unfold intDiv
  rw [(mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero, mul_zero]

end Curve

end WeightedYTD.Push
