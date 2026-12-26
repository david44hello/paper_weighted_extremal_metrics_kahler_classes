/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
import WeightedYTD.Proofs.TwistedSlopeGrowth
import WeightedYTD.Derived.GeoStrip
import WeightedYTD.Derived.IsoForms
import WeightedYTD.Derived.IsoAction
import Mathlib.Analysis.Convex.Deriv
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The twisted smooth ray is convex in the time

The potential of a test configuration is invariant under the rotations of the base: the difference is
harmonic on the plane and grows at most like `log |l|`. Along the holomorphic curve
`ζ ↦ (exp(i ζ a) x, e^ζ)` the form `Ω` is nonnegative, so the potential along the curve plus the orbit
potential is convex. The calculus of the action is copied from `Derived.GeoOrbit`, the lemmas on `dd^c` from
`Proofs.WeightedSlope`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Forms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℂ, F') ∞ N']

private theorem ddc_eval (u : SmoothFun F N) (x : N) (v w : F) :
    (ddc u).eval₂ x v w = Real.pi⁻¹ * (realIDelDelBar F u).eval₂ x v w :=
  (SmoothForm.eval₂_smul _ _ x v w).trans (smul_eq_mul _ _)

/-- `dd^c u` depends only on the germ of `u`. -/
private theorem ddc_congr {u w : SmoothFun F N} {x : N} (h : (u : N → ℝ) =ᶠ[𝓝 x] w) (a b : F) :
    (ddc u).eval₂ x a b = (ddc w).eval₂ x a b := by
  have h1 : ∀ᶠ y in 𝓝 x, (realHalfDC F u).val y = (realHalfDC F w).val y := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u y = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) w y := hy.mfderiv_eq
    rw [hv, realHalfDC_apply, realHalfDC_apply]
    congr 1
    exact DFunLike.congr_fun h2 _
  have h3 : (realIDelDelBar F u).val x = (realIDelDelBar F w).val x := by
    rw [coe_realIDelDelBar, coe_realIDelDelBar]
    exact mextDeriv_congr_of_eventuallyEq h1
  rw [ddc_eval, ddc_eval]
  congr 1
  refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans (Eq.trans ?_
    (SmoothBundleForm.eval₂_apply _ _ _ _).symm)
  exact DFunLike.congr_fun h3 _

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
/-- The real derivative of a holomorphic map is complex linear. -/
private theorem mfderiv_smul_I {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f) (x : N) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x (Complex.I • v : F) : F') =
      Complex.I • (show F' from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x v) :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ (hf.mdifferentiableAt (by simp)) _ _

omit [IsManifold 𝓘(ℂ, F) ∞ N] [IsManifold 𝓘(ℂ, F') ∞ N'] in
private theorem contMDiff_real_of_complex {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f := by
  simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ

private theorem kahler_pos {β : SmoothTwoForm 𝓘(ℝ, F) N} [FiniteDimensional ℂ F]
    (hβ : β.IsKahlerForm F) (x : N) {v : F} (hv : v ≠ 0) : 0 < β.eval₂ x v (Complex.I • v : F) := by
  have hJ : (SmoothAlmostComplexStructure.ofComplexManifold F N x v : F) =
      Complex.I • v := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) x v
  exact (SmoothTwoForm.tames_iff.1 hβ.tames x v hv).trans_eq
    (congrArg (fun t : F => β.eval₂ x v t) hJ)

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

/-! ### `dd^c` on the plane -/

/-- On the plane `dd^c ψ` is the Laplacian divided by `2π`. -/
private theorem ddc_plane (ψ : SmoothFun ℂ ℂ) (z : ℂ) : (ddc ψ).eval₂ z (1 : ℂ) Complex.I =
    (2 * Real.pi)⁻¹ * (fderiv ℝ (fderiv ℝ ψ) z 1 1 + fderiv ℝ (fderiv ℝ ψ) z Complex.I Complex.I) := by
  refine (ddc_eval ψ z (1 : ℂ) Complex.I).trans ((congrArg (Real.pi⁻¹ * ·)
    (GeoStrip.realIDelDelBar_line ψ z)).trans ?_)
  rw [mul_inv]
  ring

/-- `dd^c` of a function of the real part. -/
private theorem ddc_re {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ψ : SmoothFun ℂ ℂ) (hψ : ∀ z, ψ z = f z.re)
    (z : ℂ) : (ddc ψ).eval₂ z (1 : ℂ) Complex.I = (2 * Real.pi)⁻¹ * deriv (deriv f) z.re := by
  have hfun : (ψ : ℂ → ℝ) = f ∘ Complex.reCLM := funext hψ
  have hd1 : fderiv ℝ ψ = fun w : ℂ => deriv f w.re • Complex.reCLM := by
    funext w
    have h1 : HasDerivAt f (deriv f w.re) (Complex.reCLM w) :=
      (hf.differentiable (by simp) _).hasDerivAt
    rw [hfun]
    exact (h1.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt).fderiv
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hd2 : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ ψ) z a b = deriv (deriv f) z.re * a.re * b.re := fun a b => by
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) z.re) (Complex.reCLM z) :=
      (hf'.differentiable (by simp) _).hasDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => deriv f w.re • Complex.reCLM) _ z :=
      (h1.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).smul_const Complex.reCLM
    rw [hd1, h2.fderiv]
    simp
  rw [ddc_plane, hd2, hd2]
  simp

/-- A smooth function on the plane with `dd^c ψ = 0` is harmonic. -/
private theorem harmonic_of_ddc {ψ : SmoothFun ℂ ℂ} (h : ∀ z, (ddc ψ).eval₂ z (1 : ℂ) Complex.I = 0) :
    InnerProductSpace.HarmonicOnNhd ψ Set.univ := by
  intro z _
  refine ⟨(ψ.contMDiff.contDiff.of_le (by simp)).contDiffAt, Eventually.of_forall fun w => ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  have h1 := (ddc_plane ψ w).symm.trans (h w)
  have h2 : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simpa using (mul_eq_zero.1 h1).resolve_left h2

/-! ### The calculus of the action -/

namespace TorusAction

variable (T : TorusAction E M r)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_orbit (x : M) :
    ContMDiff 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, E) ∞ fun z => T.act z x :=
  T.holomorphic.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_orbit_real (x : M) :
    ContMDiff 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) ∞ fun z => T.act z x := by
  simpa only [modelWithCornersSelf_restrictScalars] using (T.contMDiff_orbit x).restrictScalars ℝ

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

omit [FiniteDimensional ℂ E] in
/-- The velocity of the complex curve `ζ ↦ exp(ζ v) x`. -/
private theorem mfderiv_complexCurve (x : M) (v : Fin r → ℂ) (ζ w : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ : ℂ => T.act (ζ • v) x) ζ w : E) =
      T.vel (T.act (ζ • v) x) (w • v) := by
  have h1 : (fun s : ℂ => T.act (s • v) x) =
      (fun w => T.act w (T.act (ζ • v) x)) ∘ fun s : ℂ => (s - ζ) • v := by
    funext s
    simp only [Function.comp_apply, ← T.act_add]
    congr 1
    module
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun s : ℂ => (s - ζ) • v)
      ((ContinuousLinearMap.id ℝ ℂ).smulRight v) ζ :=
    ((hasFDerivAt_id (𝕜 := ℝ) ζ).sub_const ζ).smul_const v
  have h3 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, Fin r → ℂ)) (I'' := 𝓘(ℝ, E))
    (y := (0 : Fin r → ℂ)) ζ
    ((T.contMDiff_orbit_real (T.act (ζ • v) x)).mdifferentiableAt (by simp))
    h2.differentiableAt.mdifferentiableAt (by simp) w
  rw [h1]
  refine h3.trans ?_
  have h4 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin r → ℂ) (fun s : ℂ => (s - ζ) • v) ζ w : Fin r → ℂ) = w • v := by
    rw [mfderiv_eq_fderiv, h2.fderiv]
    rfl
  exact congrArg (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E)
    (fun w => T.act w (T.act (ζ • v) x)) 0) h4

end TorusAction

/-! ### The potential along a holomorphic curve -/

namespace Test

variable (𝒳 : Test D)

/-- Along a holomorphic curve off the central fibre `dd^c` of the potential is the pullback of `Ω` minus the
pullback of `ω`. -/
private theorem exists_curveFun {C : ℂ → 𝒳.Y} (hC : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ C)
    (hoff : ∀ z, ¬𝒳.Central (C z)) {γ : ℂ → M} (hγ : ∀ z, 𝒳.toM (C z) = γ z) :
    ∃ ψ : SmoothFun ℂ ℂ, (∀ z, ψ z = 𝒳.pot (C z)) ∧ ∀ z v w : ℂ, (ddc ψ).eval₂ z v w =
      𝒳.Ω.eval₂ (C z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z w) -
        D.ω₀.eval₂ (γ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ z w) := by
  have hCR := contMDiff_real_of_complex hC
  obtain rfl : 𝒳.toM ∘ C = γ := funext hγ
  have hγR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (𝒳.toM ∘ C) := 𝒳.toM_contMDiff_real.comp hCR
  let ψ : SmoothFun ℂ ℂ := ⟨fun z => 𝒳.pot (C z), fun z => by
    obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (hoff z)
    exact ((G.contMDiff.comp hCR) z).congr_of_eventuallyEq ((hCR.continuous.tendsto z).eventually hG)⟩
  refine ⟨ψ, fun _ => rfl, fun z v w => ?_⟩
  obtain ⟨G, hG, hΩ⟩ := 𝒳.isPotential.off_centre _ (hoff z)
  have h1 : (ψ : ℂ → ℝ) =ᶠ[𝓝 z] G.comp ⟨C, hCR⟩ := (hCR.continuous.tendsto z).eventually hG
  have h2 := ddc_congr h1 v w
  have h3 : (ddc (G.comp ⟨C, hCR⟩)).eval₂ z v w = (ddc G).eval₂ (C z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z w) := by
    rw [← KahlerTorus.mpullback_ddc_iso hC hCR G]
    exact SmoothForm.eval₂_mpullback _ _ _ _ _ _
  let β := SmoothForm.mpullback 𝒳.toM 𝒳.toM_contMDiff_real D.ω₀
  have h4 := (hΩ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z w)).trans
    (SmoothBundleForm.eval₂_add β (ddc G) _ _ _)
  have h5 : β.eval₂ (C z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z w) = D.ω₀.eval₂ (𝒳.toM (C z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (𝒳.toM ∘ C) z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (𝒳.toM ∘ C) z w) := by
    refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
    have h6 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (𝒳.toM ∘ C) z v : E) =
        mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (C z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z v) := fun v =>
      mfderiv_comp_apply z (𝒳.toM_contMDiff_real.mdifferentiableAt (by simp))
        (hCR.mdifferentiableAt (by simp)) v
    exact (congrArg₂ (fun s t : E => D.ω₀.eval₂ (𝒳.toM (C z)) s t) (h6 v) (h6 w)).symm
  refine (h2.trans h3).trans ?_
  have h7 : ∀ p q s t : ℝ, p = q + s → q = t → s = p - t := fun p q s t h h' => by rw [h, h']; ring
  exact h7 _ _ _ _ h4 h5

private theorem not_central_pt (x : M) (l : ℂ) : ¬𝒳.Central (𝒳.point x l) := by
  by_cases hl : l = 0 <;> simp [SncModel.Central, 𝒳.base_point, hl]

/-- The potential is invariant under the rotations of the base. -/
theorem pot_point_rotate (x : M) (θ : ℝ) (l : ℂ) :
    𝒳.pot (𝒳.point x (Complex.exp (Complex.I * θ) * l)) = 𝒳.pot (𝒳.point x l) := by
  let g : 𝒳.Y → 𝒳.Y := 𝒳.lift (fun i => ((0 : Fin r → ℝ) i : ℂ)) (Complex.I * ((-θ : ℝ) : ℂ))
  have hg : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ g :=
    contMDiff_real_of_complex (𝒳.lift_holomorphic.comp
      (f := fun y => (((fun i => ((0 : Fin r → ℝ) i : ℂ)), Complex.I * ((-θ : ℝ) : ℂ)), y))
      (contMDiff_const.prodMk contMDiff_id))
  let C : ℂ → 𝒳.Y := fun l => 𝒳.point x l
  have hC : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ C :=
    𝒳.point_holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  let C' : ℂ → 𝒳.Y := fun l => 𝒳.point x (Complex.exp (Complex.I * θ) * l)
  have hC' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ C' :=
    hC.comp (f := fun l : ℂ => Complex.exp (Complex.I * θ) * l)
      (contDiff_const.mul contDiff_id).contMDiff
  have hcomp : C' = g ∘ C := funext fun l => by
    change _ = 𝒳.lift _ _ (𝒳.point x l)
    rw [𝒳.lift_point]
    have h1 : D.T.act (fun i => ((0 : Fin r → ℝ) i : ℂ)) x = x := by
      refine Eq.trans ?_ (D.T.act_zero x)
      congr 1
    have h2 : -(Complex.I * ((-θ : ℝ) : ℂ)) = Complex.I * θ := by push_cast; ring
    rw [h1, h2]
  obtain ⟨ψ, hψ, hψd⟩ := 𝒳.exists_curveFun hC (fun z => 𝒳.not_central_pt x z) (γ := fun _ => x)
    fun z => 𝒳.toM_point x z
  obtain ⟨ψ', hψ', hψd'⟩ := 𝒳.exists_curveFun hC' (fun z => 𝒳.not_central_pt x _) (γ := fun _ => x)
    fun z => 𝒳.toM_point x _
  have hCR := contMDiff_real_of_complex hC
  have hinv : ∀ z v w : ℂ, (ddc ψ').eval₂ z v w = (ddc ψ).eval₂ z v w := fun z v w => by
    refine (hψd' z v w).trans (Eq.trans ?_ (hψd z v w).symm)
    refine congrArg (· - _) ?_
    have h1 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C' z v : E × ℂ) =
        mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) g (C z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C z v) := fun v => by
      rw [hcomp]
      exact mfderiv_comp_apply z (hg.mdifferentiableAt (by simp)) (hCR.mdifferentiableAt (by simp)) v
    refine (congrArg₂ (fun s t : E × ℂ => 𝒳.Ω.eval₂ (C' z) s t) (h1 v) (h1 w)).trans ?_
    refine (SmoothForm.eval₂_congr_basePoint 𝒳.Ω (congrFun hcomp z) _ _).trans ?_
    exact 𝒳.invariant 0 (-θ) (C z) _ _
  let φ : SmoothFun ℂ ℂ := ψ' - ψ
  have hφ : ∀ z, φ z = 𝒳.pot (C' z) - 𝒳.pot (C z) := fun z => congrArg₂ (· - ·) (hψ' z) (hψ z)
  have hφd : ∀ z : ℂ, (ddc φ).eval₂ z (1 : ℂ) Complex.I = 0 := fun z => by
    have h1 : ddc φ = ddc ψ' - ddc ψ := by simp only [φ, ddc, map_sub, smul_sub]
    rw [h1]
    exact (SmoothBundleForm.eval₂_sub _ _ _ _ _).trans (sub_eq_zero.2 (hinv z 1 Complex.I))
  obtain ⟨c, K, hc, hK, hb⟩ := 𝒳.exists_pot_growth
  have hrot : ∀ z : ℂ, ‖Complex.exp (Complex.I * θ) * z‖ = ‖z‖ := fun z => by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hφb : ∀ z, |φ z| ≤ (2 * c) * max 0 (Real.log ‖z‖) + 2 * K := fun z => by
    have h1 := hb x (Complex.exp (Complex.I * θ) * z)
    have h2 := hb x z
    rw [hrot] at h1
    rw [hφ]
    refine (abs_sub _ _).trans ?_
    linarith
  have h1 := eq_of_harmonic_of_log_growth (harmonic_of_ddc hφd) hφb l 0
  rw [hφ, hφ] at h1
  simp only [C, C', mul_zero, sub_self] at h1
  exact sub_eq_zero.1 h1

end Test

/-! ### Convexity along the twist -/

/-- The twisted smooth ray plus the orbit potential is convex in the time. -/
theorem Test.convexOn_twist (𝒳 : Test D) {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) (a : Fin r → ℝ) (x : M)
    {ℓ : ℝ → ℝ} (hℓ : ∀ σ, HasDerivAt ℓ
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ) :
    ConvexOn ℝ Set.univ fun s => (P s).1 (D.T.imag (s • a) x) + ℓ s := by
  let v : Fin r → ℂ := fun i => Complex.I * (a i : ℂ)
  let γ : ℂ → M := fun ζ => D.T.act (ζ • v) x
  have himag : ∀ s : ℝ, D.T.imag (s • a) x = D.T.act (s • v) x := fun s => by
    unfold TorusAction.imag
    congr 1
    funext i
    simp only [v, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have hγ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ γ :=
    D.T.holomorphic.comp (f := fun ζ : ℂ => (ζ • v, x))
      ((contDiff_id.smul contDiff_const).contMDiff.prodMk contMDiff_const)
  let C : ℂ → 𝒳.Y := fun ζ => 𝒳.point (γ ζ) (Complex.exp ζ)
  have hC : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ C :=
    𝒳.point_holomorphic.comp (hγ.prodMk Complex.contDiff_exp.contMDiff)
  obtain ⟨ψ, hψ, hψd⟩ := 𝒳.exists_curveFun hC (fun z => 𝒳.not_central_pt _ _) (γ := γ)
    fun z => 𝒳.toM_point _ _
  let f : ℝ → ℝ := fun s => (P s).1 (D.T.imag (s • a) x)
  -- the potential along the curve depends only on the real part
  have hψf : ∀ ζ, ψ ζ = f ζ.re := fun ζ => by
    have h1 : Complex.exp ζ = Complex.exp (Complex.I * ζ.im) * (Real.exp ζ.re : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [mul_comm, add_comm]
      exact (Complex.re_add_im ζ).symm
    have h2 : γ ζ = D.T.real (-ζ.im • a) (D.T.imag (ζ.re • a) x) := by
      unfold TorusAction.imag TorusAction.real
      rw [← D.T.act_add]
      change D.T.act (ζ • v) x = _
      congr 1
      funext i
      simp only [v, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      refine Complex.ext ?_ ?_ <;> simp
    rw [hψ]
    change 𝒳.pot (𝒳.point (γ ζ) (Complex.exp ζ)) = _
    rw [h1, 𝒳.pot_point_rotate]
    have h3 : 𝒳.pot (𝒳.point (γ ζ) (Real.exp ζ.re : ℂ)) = (P ζ.re).1 (γ ζ) := (hP ζ.re (γ ζ)).symm
    rw [h3, h2]
    exact (P ζ.re).invariant _ _
  have hf : ContDiff ℝ ∞ f := by
    have h1 : f = ψ ∘ Complex.ofRealCLM := funext fun t => by simp [hψf]
    rw [h1]
    exact ψ.contMDiff.contDiff.comp Complex.ofRealCLM.contDiff
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  -- the second derivative of the orbit potential
  let V : ℝ → E := fun s => D.T.vel (γ s) v
  let q : ℝ → ℝ := fun s => D.ω₀.eval₂ (γ s) (V s) (Complex.I • V s : E)
  have hℓ' : deriv ℓ = fun σ => -(2 * Real.pi) * ∑ i, a i * D.m i (D.T.act (0 + σ • v) x) :=
    funext fun σ => by
      rw [(hℓ σ).deriv]
      simp only [himag, zero_add]
  have hγr : ∀ s : ℝ, D.T.act (0 + s • v) x = γ s := fun s => by
    rw [zero_add]
    change _ = D.T.act ((s : ℂ) • v) x
    rw [Complex.coe_smul]
  have hℓ'' : ∀ s, HasDerivAt (deriv ℓ) (2 * Real.pi * q s) s := fun s => by
    rw [hℓ']
    have h1 : HasDerivAt (fun σ : ℝ => -(2 * Real.pi) * ∑ i, a i * D.m i (D.T.act (0 + σ • v) x))
        (-(2 * Real.pi) * ∑ i, a i * -D.ω₀.eval₂ (γ s) (D.T.field i (γ s)) (V s)) s := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).const_mul _
      refine HasDerivAt.const_mul (a i) ?_
      refine (D.T.hasDerivAt_curve (D.m i) x 0 v s).congr_deriv ?_
      rw [hγr]
      exact D.moment i (γ s) (V s)
    refine h1.congr_deriv ?_
    -- the sum of the fields is `-I V`
    let K : E →ₗ[ℝ] ℝ :=
      { toFun := fun w => D.ω₀.eval₂ (γ s) w (V s)
        map_add' := fun w w' => SmoothBundleForm.eval₂_add_left _ _ _ _ _
        map_smul' := fun c w => SmoothBundleForm.eval₂_smul_left _ _ _ _ _ }
    have h2 : ∑ i, a i • D.T.field i (γ s) = -(Complex.I • V s) := by
      have h3 : D.T.vel (γ s) (fun i => (a i : ℂ)) = ∑ i, a i • D.T.field i (γ s) := by
        rw [D.T.vel_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [D.T.field_eq_vel, Complex.coe_smul]
      have h4 : (fun i => (a i : ℂ)) = (-Complex.I) • v := funext fun i => by
        simp only [v, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        simp
      rw [← h3, h4, D.T.vel_smul, neg_smul]
    have h3 : ∑ i, a i * D.ω₀.eval₂ (γ s) (D.T.field i (γ s)) (V s) = q s := by
      have h4 : K (∑ i, a i • D.T.field i (γ s)) = ∑ i, a i * K (D.T.field i (γ s)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul K _ _
      have h5 : K (-(Complex.I • V s)) = q s := by
        rw [map_neg]
        exact (congrArg Neg.neg (SmoothBundleForm.eval₂_swap D.ω₀ (γ s) (Complex.I • V s : E) (V s))).trans
          (neg_neg _)
      exact h4.symm.trans ((congrArg K h2).trans h5)
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [h3]
    ring
  -- the form along the curve is nonnegative
  have hpos : ∀ s, 0 ≤ (2 * Real.pi)⁻¹ * deriv (deriv f) s + q s := fun s => by
    have h1 := (ddc_re hf ψ hψf (s : ℂ)).symm.trans (hψd (s : ℂ) 1 Complex.I)
    rw [Complex.ofReal_re] at h1
    let Z : E × ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C (s : ℂ) (1 : ℂ)
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C (s : ℂ) Complex.I : E × ℂ) = Complex.I • Z := by
      have h3 := mfderiv_smul_I hC (s : ℂ) (1 : ℂ)
      rwa [smul_eq_mul, mul_one] at h3
    have h4 : 0 ≤ 𝒳.Ω.eval₂ (C s) Z (Complex.I • Z : E × ℂ) := by
      by_cases hZ : Z = 0
      · rw [hZ]
        exact (SmoothBundleForm.eval₂_zero_left _ _ _).ge
      · exact (kahler_pos 𝒳.kahler (C s) hZ).le
    have h5 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ (s : ℂ) (1 : ℂ) : E) = V s := by
      refine (D.T.mfderiv_complexCurve x v (s : ℂ) 1).trans ?_
      rw [one_smul]
    have h6 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ (s : ℂ) Complex.I : E) = Complex.I • V s :=
      (D.T.mfderiv_complexCurve x v (s : ℂ) Complex.I).trans (D.T.vel_smul _ _ _)
    have h7 : D.ω₀.eval₂ (γ s) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ (s : ℂ) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ (s : ℂ) Complex.I) = q s :=
      congrArg₂ (fun s' t : E => D.ω₀.eval₂ (γ s) s' t) h5 h6
    have h8 : 0 ≤ 𝒳.Ω.eval₂ (C s) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C (s : ℂ) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℂ) C (s : ℂ) Complex.I) :=
      h4.trans_eq (congrArg (fun t : E × ℂ => 𝒳.Ω.eval₂ (C s) Z t) h2.symm)
    have h9 : ∀ A B p t : ℝ, p = A - B → B = t → 0 ≤ A → 0 ≤ p + t := fun A B p t h h' h'' => by
      rw [h, h']; linarith
    exact h9 _ _ _ _ h1 h7 h8
  have hd1 : ∀ s, HasDerivAt (fun s => f s + ℓ s) (deriv f s + deriv ℓ s) s := fun s =>
    ((hf.differentiable (by simp) s).hasDerivAt).add ((hℓ s).differentiableAt.hasDerivAt)
  have hd1' : (deriv fun s => f s + ℓ s) = fun s => deriv f s + deriv ℓ s := funext fun s => (hd1 s).deriv
  have hd2 : ∀ s, HasDerivAt (fun s => deriv f s + deriv ℓ s) (deriv (deriv f) s + 2 * Real.pi * q s) s :=
    fun s => ((hf'.differentiable (by simp) s).hasDerivAt).add (hℓ'' s)
  refine Monotone.convexOn_univ_of_deriv (fun s => (hd1 s).differentiableAt) ?_
  rw [hd1']
  refine monotone_of_deriv_nonneg (fun s => (hd2 s).differentiableAt) fun s => ?_
  rw [(hd2 s).deriv]
  have h1 := mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (hpos s)
  have h2 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * deriv (deriv f) s + q s) =
      deriv (deriv f) s + 2 * Real.pi * q s := by
    have := Real.pi_ne_zero
    field_simp
  rwa [h2] at h1

end WeightedYTD
