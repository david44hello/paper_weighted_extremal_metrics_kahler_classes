/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.OrbitPotential
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The orbit of an invariant Kähler metric under the complex torus

For an invariant Kähler potential `w` the forms `exp(i σ a)^* ω_w` have the potentials
`w ∘ exp(i σ a) + o_σ`, where `o_σ` are the potentials of the orbit of `ω`. The private lemmas on the
action are the ones of `Proofs.OrbitPotential`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus

/-! ### The calculus of the action -/

namespace TorusAction

variable (T : TorusAction E M r)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_act (z : Fin r → ℂ) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (T.act z) :=
  T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_act_real (z : Fin r → ℂ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (T.act z) := by
  simpa only [modelWithCornersSelf_restrictScalars] using (T.contMDiff_act z).restrictScalars ℝ

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_orbit (x : M) :
    ContMDiff 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, E) ∞ fun z => T.act z x :=
  T.holomorphic.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_orbit_real (x : M) :
    ContMDiff 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) ∞ fun z => T.act z x := by
  simpa only [modelWithCornersSelf_restrictScalars] using (T.contMDiff_orbit x).restrictScalars ℝ

/-- An element of the complex torus as a biholomorphic map. -/
private def diffeo (z : Fin r → ℂ) : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M where
  toFun := T.act z
  invFun := T.act (-z)
  left_inv x := by rw [← T.act_add, neg_add_cancel, T.act_zero]
  right_inv x := by rw [← T.act_add, add_neg_cancel, T.act_zero]
  contMDiff_toFun := T.contMDiff_act z
  contMDiff_invFun := T.contMDiff_act (-z)

omit [FiniteDimensional ℂ E] in
private theorem act_comm (z w : Fin r → ℂ) (x : M) : T.act z (T.act w x) = T.act w (T.act z x) := by
  rw [← T.act_add, add_comm, T.act_add]

/-- The vector field on `M` that generates the direction `z` of the complex torus. -/
private def vel (x : M) (z : Fin r → ℂ) : E :=
  (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun w => T.act w x) 0 z : E)

omit [FiniteDimensional ℂ E] in
private theorem vel_add (x : M) (z w : Fin r → ℂ) : T.vel x (z + w) = T.vel x z + T.vel x w :=
  map_add (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun w => T.act w x) 0) z w

omit [FiniteDimensional ℂ E] in
private theorem vel_smul (x : M) (c : ℂ) (z : Fin r → ℂ) : T.vel x (c • z) = c • T.vel x z :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
    ((T.contMDiff_orbit x).mdifferentiableAt (by simp)) c z

omit [FiniteDimensional ℂ E] in
private theorem vel_eq_sum (x : M) (z : Fin r → ℂ) :
    T.vel x z = ∑ i, z i • T.vel x (Pi.single i 1) := by
  let L : (Fin r → ℂ) →ₗ[ℂ] E :=
    { toFun := T.vel x, map_add' := T.vel_add x, map_smul' := T.vel_smul x }
  refine (L.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (fun v => z i • T.vel x v) (funext fun j => ?_)
  simp [Pi.single_apply, eq_comm]

omit [FiniteDimensional ℂ E] in
/-- The velocity of the curve `t ↦ exp(z₀ + t z) x`. -/
private theorem mfderiv_curve (x : M) (z₀ z : Fin r → ℂ) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.act (z₀ + s • z) x) t (1 : ℝ) : E) =
      T.vel (T.act (z₀ + t • z) x) z := by
  have h1 : (fun s : ℝ => T.act (z₀ + s • z) x) =
      (fun w => T.act w (T.act (z₀ + t • z) x)) ∘ fun s : ℝ => (s - t) • z := by
    funext s
    simp only [Function.comp_apply, ← T.act_add]
    congr 1
    module
  have h2 : HasDerivAt (fun s : ℝ => (s - t) • z) z t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const z
  have h3 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin r → ℂ)) (I'' := 𝓘(ℝ, E))
    (y := (0 : Fin r → ℂ)) t
    ((T.contMDiff_orbit_real (T.act (z₀ + t • z) x)).mdifferentiableAt (by simp))
    h2.differentiableAt.mdifferentiableAt (by simp) (1 : ℝ)
  rw [h1]
  refine h3.trans ?_
  have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin r → ℂ) (fun s : ℝ => (s - t) • z) t (1 : ℝ) :
      Fin r → ℂ) = z := by
    rw [mfderiv_eq_fderiv]
    exact h2.deriv
  exact congrArg (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E)
    (fun w => T.act w (T.act (z₀ + t • z) x)) 0) h4

omit [FiniteDimensional ℂ E] in
private theorem field_eq_vel (i : Fin r) (x : M) : T.field i x = T.vel x (Pi.single i 1) := by
  have h := T.mfderiv_curve x 0 (Pi.single i 1) 0
  rw [zero_smul, add_zero, T.act_zero] at h
  rw [← h, field]
  congr 2
  funext a
  unfold real
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [FiniteDimensional ℂ E] in
/-- The fields that generate the action are invariant. -/
private theorem mfderiv_act_vel (w z : Fin r → ℂ) (x : M) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act w) x (T.vel x z) : E) = T.vel (T.act w x) z := by
  have h1 : (fun z' => T.act z' (T.act w x)) = T.act w ∘ fun z' => T.act z' x :=
    funext fun z' => T.act_comm z' w x
  have h2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, Fin r → ℂ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (y := x) (0 : Fin r → ℂ) ((T.contMDiff_act_real w).mdifferentiableAt (by simp))
    ((T.contMDiff_orbit_real x).mdifferentiableAt (by simp)) (T.act_zero x) z
  unfold vel
  rw [h1]
  exact h2.symm

omit [FiniteDimensional ℂ E] in
/-- The derivative of a function along the curve `t ↦ exp(z₀ + t z) x`. -/
private theorem hasDerivAt_curve (f : SmoothFun E M) (x : M) (z₀ z : Fin r → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (T.act (z₀ + s • z) x))
      (mvfderiv 𝓘(ℝ, E) f (T.act (z₀ + t • z) x) (T.vel (T.act (z₀ + t • z) x) z)) t := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.act (z₀ + s • z) x) t := by
    refine ((T.contMDiff_orbit_real x).mdifferentiableAt (by simp)).comp t ?_
    exact ((differentiableAt_id.smul_const z).const_add z₀).mdifferentiableAt
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (T.act (z₀ + t • z) x) :=
    f.contMDiff.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun s : ℝ => f (T.act (z₀ + s • z) x)) t :=
    (hf.comp t hc).differentiableAt
  have h1 := mvfderiv_comp_apply t hf hc (1 : ℝ)
  have h2 : mvfderiv 𝓘(ℝ, ℝ) (f ∘ fun s : ℝ => T.act (z₀ + s • z) x) t (1 : ℝ) =
      deriv (fun s : ℝ => f (T.act (z₀ + s • z) x)) t := by
    rw [mvfderiv_eq_fderiv]; rfl
  rw [← T.mfderiv_curve x z₀ z t, ← h1, h2]
  exact hd.hasDerivAt

end TorusAction

/-- Pullback along a holomorphic map commutes with `i ∂∂bar`. The proof is the one of
`mpullback_realIDelDelBar` in PaperLib. -/
private theorem realIDelDelBar_comp {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (φ : SmoothFun E' N) :
    SmoothForm.mpullback f hfR (realIDelDelBar E' φ) = realIDelDelBar E (φ.comp ⟨f, hfR⟩) := by
  have h1 : SmoothForm.mpullback f hfR (realHalfDC E' φ) = realHalfDC E (φ.comp ⟨f, hfR⟩) := by
    ext x v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
    have h2 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := funext fun i => by fin_cases i; rfl
    rw [h2, realHalfDC_apply,
      ← (hf.mdifferentiableAt (by simp)).mfderiv_ofComplexManifold_apply (v 0)]
    congr 1
    exact (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) _).symm
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1, h1, realIDelDelBar_def]

namespace KahlerTorus

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mdiff (f : SmoothFun E M) (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x :=
  f.contMDiff.mdifferentiableAt (by simp)

/-! ### Values of forms -/

private theorem form_eval (u : SmoothFun E M) (x : M) (v w : E) :
    (D.form u).eval₂ x v w = D.ω₀.eval₂ x v w + (ddc u).eval₂ x v w :=
  SmoothBundleForm.eval₂_add _ _ x v w

omit [FiniteDimensional ℂ E] in
private theorem eval_ddc (u : SmoothFun E M) (x : M) (v w : E) :
    (ddc u).eval₂ x v w = Real.pi⁻¹ * (realIDelDelBar E u).eval₂ x v w :=
  (SmoothForm.eval₂_smul _ _ x v w).trans (smul_eq_mul _ _)

/-- Pullback along a holomorphic map commutes with `dd^c`. -/
private theorem ddc_comp {f : M → M} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (φ : SmoothFun E M) (x : M) (v w : E) :
    (ddc (φ.comp ⟨f, hfR⟩)).eval₂ x v w =
      (ddc φ).eval₂ (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w) := by
  refine (eval_ddc _ x v w).trans ((congrArg (Real.pi⁻¹ * ·) ?_).trans (eval_ddc φ (f x) _ _).symm)
  rw [← realIDelDelBar_comp hf hfR φ]
  exact SmoothForm.eval₂_mpullback f hfR (realIDelDelBar E φ) x v w

/-- The pullback of a Kähler form under the action is a Kähler form. -/
private theorem isKahlerForm_of_act' {β β' : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E)
    (T : TorusAction E M r) (z : Fin r → ℂ)
    (h : ∀ x (y w : E), β'.eval₂ x y w = β.eval₂ (T.act z x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x w)) :
    β'.IsKahlerForm E := by
  have h1 := hβ.mpullback_diffeomorph (T.diffeo z)
  have h2 : β' = SmoothForm.mpullback (T.diffeo z)
      ((T.diffeo z).isLocalDiffeomorph.restrictScalars ℝ).contMDiff β := by
    refine SmoothBundleForm.ext_eval₂ fun x y w => ?_
    rw [SmoothForm.eval₂_mpullback]
    exact h x y w
  rw [h2]
  exact h1

/-! ### The direction `i a` -/

/-- The direction `i a` of the complex torus. -/
private def imagDir (a : Fin r → ℝ) : Fin r → ℂ := fun i => Complex.I * (a i : ℂ)

omit [FiniteDimensional ℂ E] in
private theorem imag_smul (T : TorusAction E M r) (a : Fin r → ℝ) (σ : ℝ) :
    T.imag (σ • a) = T.act (0 + σ • imagDir a) := by
  funext x
  unfold TorusAction.imag imagDir
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.real_smul]
  ring

/-- The point `(z, x)` of `ℂ × M`. -/
private def pt (z : ℂ) (x : M) : Cylinder M := (z, x)

/-- The action of `exp(i s a)` as a map on `ℂ × M`. -/
private def orbitMap (T : TorusAction E M r) (a : Fin r → ℝ) (p : Cylinder M) : M :=
  T.act (p.1 • imagDir a) p.2

private theorem contMDiff_orbitMap_real (T : TorusAction E M r) (a : Fin r → ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) ∞ (orbitMap T a) := by
  have h : ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) ∞ (orbitMap T a) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    have h1 : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, Fin r → ℂ) ∞
        fun p : ℂ × M => p.1 • imagDir a :=
      ((contDiff_id.smul contDiff_const).contMDiff (f := fun z : ℂ => z • imagDir a)).comp
        contMDiff_fst
    exact T.holomorphic.comp (h1.prodMk contMDiff_snd)
  simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars ℝ

/-- The map `(σ, x) ↦ exp(i σ a) x` is smooth. -/
private theorem contMDiff_imag (T : TorusAction E M r) (a : Fin r → ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => T.imag (p.1 • a) p.2 := by
  have hincl : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ × E) ∞
      fun p : ℝ × M => pt (p.1 : ℂ) p.2 := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ((contMDiff_orbitMap_real T a).comp hincl).congr fun p => ?_
  rw [imag_smul, zero_add]
  change _ = T.act ((p.1 : ℂ) • imagDir a) p.2
  rw [Complex.coe_smul]

omit [FiniteDimensional ℂ E] in
/-- The velocity of the direction `i a` is `∑ a_i J ξ_i`. -/
private theorem vel_imagDir (T : TorusAction E M r) (a : Fin r → ℝ) (y : M) :
    T.vel y (imagDir a) = ∑ i, a i • (Complex.I • T.field i y : E) := by
  rw [T.vel_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← T.field_eq_vel, imagDir, mul_comm, mul_smul, Complex.coe_smul]

omit [FiniteDimensional ℂ E] in
/-- The action moves `J ξ_i` to `J ξ_i`. -/
private theorem mfderiv_act_I_field (T : TorusAction E M r) (z : Fin r → ℂ) (i : Fin r) (x : M) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act z) x (Complex.I • T.field i x : E) : E) =
      Complex.I • T.field i (T.act z x) := by
  have h : ∀ y, (Complex.I • T.field i y : E) = T.vel y (Complex.I • Pi.single i 1) := fun y => by
    rw [T.vel_smul, ← T.field_eq_vel]
  rw [h, h]
  exact T.mfderiv_act_vel z _ x

/-! ### The path of potentials -/

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The potentials of the forms `exp(i σ a)^* ω_w` for an invariant Kähler potential `w`. Their time
derivative is `-2π` times the Hamiltonian of `a`, and the moment map of the transported form is the
transported moment map. -/
theorem exists_translatePath (D : KahlerTorus E M r) (a : Fin r → ℝ) (w : D.Pot) :
    ∃ W : ℝ → SmoothFun E M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => W p.1 p.2) ∧ W 0 = w.1 ∧
      (∀ σ x (y z : E), (D.form (W σ)).eval₂ x y z = (D.form w.1).eval₂ (D.T.imag (σ • a) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z)) ∧
      (∀ σ, (D.form (W σ)).IsKahlerForm E) ∧
      (∀ σ b x, W σ (D.T.real b x) = W σ x) ∧
      (∀ σ x i, D.mom (W σ) x i = D.mom w.1 (D.T.imag (σ • a) x) i) ∧
      ∀ σ x, HasDerivAt (fun s => W s x)
        (-(2 * Real.pi) * ∑ i, a i * D.mom (W σ) x i) σ := by
  obtain ⟨o, ho, ho0, hform, hinv, hder, hmom⟩ := exists_orbitPotential D a
  have hg : ∀ σ : ℝ, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (D.T.imag (σ • a)) := fun σ =>
    D.T.contMDiff_act _
  have hgR : ∀ σ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.T.imag (σ • a)) := fun σ =>
    D.T.contMDiff_act_real _
  let c : ℝ → SmoothFun E M := fun σ => w.1.comp ⟨D.T.imag (σ • a), hgR σ⟩
  let W : ℝ → SmoothFun E M := fun σ => c σ + o σ
  have hW : ∀ σ x, W σ x = w.1 (D.T.imag (σ • a) x) + o σ x := fun _ _ => rfl
  have hWform : ∀ σ x (y z : E), (D.form (W σ)).eval₂ x y z =
      (D.form w.1).eval₂ (D.T.imag (σ • a) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z) := fun σ x y z => by
    have h1 : (ddc (W σ)).eval₂ x y z = (ddc (c σ)).eval₂ x y z + (ddc (o σ)).eval₂ x y z := by
      have h2 : ddc (W σ) = ddc (c σ) + ddc (o σ) := by simp only [W, ddc, map_add, smul_add]
      rw [h2]
      exact SmoothBundleForm.eval₂_add _ _ x _ _
    have h3 := (form_eval (D := D) (o σ) x y z).symm.trans (hform σ x y z)
    have h4 := ddc_comp (hg σ) (hgR σ) w.1 x y z
    refine (form_eval (W σ) x y z).trans (Eq.trans ?_ (form_eval w.1 (D.T.imag (σ • a) x) _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· + ·) h3 h4)
    rw [h1]
    ring
  have hWmom : ∀ σ x i, D.mom (W σ) x i = D.mom w.1 (D.T.imag (σ • a) x) i := fun σ x i => by
    let v : E := Complex.I • D.T.field i x
    have h1 : mvfderiv 𝓘(ℝ, E) (W σ) x v = mvfderiv 𝓘(ℝ, E) (c σ) x v + mvfderiv 𝓘(ℝ, E) (o σ) x v :=
      DFunLike.congr_fun (mvfderiv_add (mdiff (c σ) x) (mdiff (o σ) x)) v
    have h2 : mvfderiv 𝓘(ℝ, E) (c σ) x v = mvfderiv 𝓘(ℝ, E) w.1 (D.T.imag (σ • a) x)
        (Complex.I • D.T.field i (D.T.imag (σ • a) x) : E) :=
      (mvfderiv_comp_apply x (mdiff w.1 _) ((hgR σ).mdifferentiableAt (by simp)) v).trans
        (congrArg (fun t : E => mvfderiv 𝓘(ℝ, E) w.1 (D.T.imag (σ • a) x) t)
          (mfderiv_act_I_field D.T _ i x))
    have h3 : D.m i x + -(2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E) (o σ) x v =
      D.m i (D.T.imag (σ • a) x) := hmom σ x i
    change D.m i x + -(2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E) (W σ) x v =
      D.m i (D.T.imag (σ • a) x) + -(2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E) w.1 (D.T.imag (σ • a) x)
        (Complex.I • D.T.field i (D.T.imag (σ • a) x) : E)
    rw [h1, h2, ← h3]
    ring
  refine ⟨W, (w.1.contMDiff.comp (contMDiff_imag D.T a)).add ho, ?_, hWform,
    fun σ => isKahlerForm_of_act' w.kahler D.T _ (hWform σ), fun σ b x => ?_, hWmom, fun σ x => ?_⟩
  · ext x
    have h1 : D.T.imag ((0 : ℝ) • a) x = x := by
      rw [imag_smul, zero_smul, add_zero, D.T.act_zero]
    rw [hW, h1, ho0]
    exact add_zero _
  · have h1 : D.T.imag (σ • a) (D.T.real b x) = D.T.real b (D.T.imag (σ • a) x) :=
      D.T.act_comm _ _ x
    rw [hW, hW, h1, w.invariant, hinv]
  · let y : M := D.T.imag (σ • a) x
    let K : E →ₗ[ℝ] ℝ :=
      { toFun := fun v => mvfderiv 𝓘(ℝ, E) w.1 y v
        map_add' := fun v v' => map_add (mvfderiv 𝓘(ℝ, E) w.1 y) v v'
        map_smul' := fun t v => map_smul (mvfderiv 𝓘(ℝ, E) w.1 y) t v }
    have h1 : HasDerivAt (fun s : ℝ => w.1 (D.T.imag (s • a) x)) (K (D.T.vel y (imagDir a))) σ := by
      have h2 := D.T.hasDerivAt_curve w.1 x 0 (imagDir a) σ
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s =>
        congrArg w.1 (congrFun (imag_smul D.T a s) x))).congr_deriv ?_
      exact congrArg (fun y : M => (mvfderiv 𝓘(ℝ, E) w.1 y (D.T.vel y (imagDir a)) : ℝ))
        (congrFun (imag_smul D.T a σ) x).symm
    refine (h1.add (hder σ x)).congr_deriv ?_
    have h3 : K (D.T.vel y (imagDir a)) = ∑ i, a i * K (Complex.I • D.T.field i y : E) := by
      rw [vel_imagDir]
      exact (map_sum K _ _).trans (Finset.sum_congr rfl fun i _ => map_smul K _ _)
    have h4 : ∀ i, D.mom (W σ) x i = D.m i y + -(2 * Real.pi)⁻¹ * K (Complex.I • D.T.field i y : E) :=
      hWmom σ x
    simp only [h3, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    change _ + -(2 * Real.pi) * (a i * D.m i y) = _
    field_simp
    ring

end KahlerTorus

end WeightedYTD
