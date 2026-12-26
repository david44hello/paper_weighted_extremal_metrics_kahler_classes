/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushTotal

/-!
# Tools for the weighted energy on curves: the form of a test configuration in coordinates

The components of `Ω`, the trace of the round form, Laplacians and the scalar curvature of the total
space, in terms of the operators on the curve.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r} (𝒳 : Test D)

section Base

/-- The derivative of the coordinate of the base. -/
theorem base_dP (x₀ : M) (ζ : UU E x₀) (a : E × ℂ) :
    𝒳.baseDeriv (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) = a.2 * -Complex.exp (-ζ.val.2) := by
  have hne := 𝒳.base_point_ne (Complex.exp_ne_zero ζ.val.2) ((extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1)
  have h1 := mfderiv_comp_apply (x := ζ) (g := fun p => coordZero (𝒳.base p)) (f := Phi 𝒳 x₀)
    ((𝒳.contMDiffAt_tau hne).mdifferentiableAt (by simp))
    ((Phi_holo 𝒳 x₀).mdifferentiable (by simp) ζ) a
  have h2 : (fun p => coordZero (𝒳.base p)) ∘ Phi 𝒳 x₀ =
      (fun y : E × ℂ => Complex.exp (-y.2)) ∘ Subtype.val := funext fun ζ' => by
    refine (𝒳.coordZero_point (Complex.exp_ne_zero _) _).trans ?_
    exact (Complex.exp_neg _).symm
  have hd : HasFDerivAt (𝕜 := ℂ) (fun y : E × ℂ => Complex.exp (-y.2))
      (Complex.exp (-ζ.val.2) • -ContinuousLinearMap.snd ℂ E ℂ) ζ.val :=
    (hasFDerivAt_snd.neg).cexp
  have hc : MDifferentiableAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun y : E × ℂ => Complex.exp (-y.2)) ζ.val :=
    hd.differentiableAt.mdifferentiableAt
  have hv : MDifferentiableAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Subtype.val : UU E x₀ → E × ℂ) ζ :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _
  have h3 := mfderiv_comp_apply (x := ζ) hc hv a
  have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℂ, E × ℂ)) ζ a
  have h5' : fderiv ℂ (fun y : E × ℂ => Complex.exp (-y.2)) ζ.val a = a.2 * -Complex.exp (-ζ.val.2) := by
    rw [hd.fderiv]
    simp [mul_comm]
  have h5 : (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun y : E × ℂ => Complex.exp (-y.2)) ζ.val a : ℂ) =
      a.2 * -Complex.exp (-ζ.val.2) := by
    rw [mfderiv_eq_fderiv]
    exact h5'
  rw [h2] at h1
  have h6 : 𝒳.baseDeriv (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) =
      mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun p => coordZero (𝒳.base p)) (Phi 𝒳 x₀ ζ)
        (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Phi 𝒳 x₀) ζ a) :=
    congrArg (𝒳.baseDeriv (Phi 𝒳 x₀ ζ)) (dP_complex 𝒳 x₀ ζ a)
  refine h6.trans (h1.symm.trans (h3.trans ?_))
  exact (congrArg (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun y : E × ℂ => Complex.exp (-y.2)) ζ.val) h4).trans h5

/-- The derivative of the coordinates is injective. -/
theorem dP_inj (x₀ : M) (ζ : UU E x₀) {a : E × ℂ} (h : dP 𝒳 x₀ ζ a = 0) : a = 0 := by
  have h1 := base_dP 𝒳 x₀ ζ a
  have h2 := dtoM_dP 𝒳 x₀ ζ a
  have h3 : 𝒳.baseDeriv (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) = 0 := by rw [h, map_zero]
  have h4 : (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) : E) = 0 :=
    (congrArg (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (Phi 𝒳 x₀ ζ)) h).trans (map_zero _)
  rw [h3] at h1
  rw [h4] at h2
  refine Prod.ext ?_ ?_
  · by_contra h5
    exact symmDeriv_ne_zero x₀ (mem_UU ζ) h5 h2.symm
  · exact (mul_eq_zero.1 h1.symm).resolve_right (neg_ne_zero.2 (Complex.exp_ne_zero _))

theorem dP_invertible (x₀ : M) (ζ : UU E x₀) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Phi 𝒳 x₀) ζ).IsInvertible := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let L : E × ℂ →L[ℝ] E × ℂ := mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Phi 𝒳 x₀) ζ
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun a h => dP_inj 𝒳 x₀ ζ h
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun a => rfl⟩

/-- The two coordinate vectors are independent and span. -/
theorem frame_indep {e : E} (he : e ≠ 0) (x₀ : M) (ζ : UU E x₀) (a b : ℂ)
    (h : a • dP 𝒳 x₀ ζ (e, 0) + b • dP 𝒳 x₀ ζ (0, 1) = 0) : a = 0 ∧ b = 0 := by
  rw [← dP_smul, ← dP_smul, ← dP_add] at h
  have h1 := dP_inj 𝒳 x₀ ζ h
  have h2 : a • e = 0 := by simpa using congrArg Prod.fst h1
  have h3 : b = 0 := by simpa using congrArg Prod.snd h1
  exact ⟨(smul_eq_zero.1 h2).resolve_right he, h3⟩

theorem frame_span (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) (x₀ : M) (ζ : UU E x₀) (w : E × ℂ) :
    ∃ a b : ℂ, w = a • dP 𝒳 x₀ ζ (e, 0) + b • dP 𝒳 x₀ ζ (0, 1) := by
  obtain ⟨A, hA⟩ := dP_invertible 𝒳 x₀ ζ
  let v : E × ℂ := A.symm w
  have hv : dP 𝒳 x₀ ζ v = w := by
    have h2 : dP 𝒳 x₀ ζ v = A v := (congrArg (fun L : E × ℂ →L[ℝ] E × ℂ => L v) hA).symm
    exact h2.trans (A.apply_symm_apply w)
  obtain ⟨c, hc⟩ := exists_smul_eq h1 he v.1
  refine ⟨c, v.2, ?_⟩
  rw [← dP_smul, ← dP_smul, ← dP_add, ← hv]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [hc]

end Base

section Form

variable (hrot : ∀ x l, 𝒳.pot (𝒳.point x l) = 𝒳.pot (𝒳.point x (‖l‖ : ℂ)))

theorem ray_fam : SFam E 𝒳.ray := 𝒳.contMDiff_ray

include hrot in
theorem pot_Phi (x₀ : M) (ζ : UU E x₀) : 𝒳.pot (Phi 𝒳 x₀ ζ) = fh 𝒳.ray x₀ (Lc E ζ.val) := by
  rw [Phi, hrot, Complex.norm_exp]
  rfl

include hrot in
/-- The form in coordinates. -/
theorem Omega_dP (x₀ : M) (ζ : UU E x₀) (a b : E × ℂ) :
    𝒳.Ω.eval₂ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) (dP 𝒳 x₀ ζ b) =
      D.ω₀.eval₂ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1) (symmDeriv x₀ ζ.val.1 a.1) (symmDeriv x₀ ζ.val.1 b.1) +
        Real.pi⁻¹ * (realIDelDelBar (E × ℂ) (uh (fh_smooth (ray_fam 𝒳) x₀))).eval₂ ζ a b := by
  obtain ⟨G, hG, hΩ⟩ := 𝒳.isPotential.off_centre _ (Phi_not_central 𝒳 x₀ ζ)
  have h1 := hΩ (dP 𝒳 x₀ ζ a) (dP 𝒳 x₀ ζ b)
  have h2 := SmoothBundleForm.eval₂_add (SmoothForm.mpullback 𝒳.toM 𝒳.toM_contMDiff_real D.ω₀) (ddc G)
    (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) (dP 𝒳 x₀ ζ b)
  refine h1.trans (h2.trans (congrArg₂ (· + ·) ?_ ?_))
  · refine (SmoothForm.eval₂_mpullback _ 𝒳.toM_contMDiff_real D.ω₀ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a)
      (dP 𝒳 x₀ ζ b)).trans ?_
    have h3 : 𝒳.toM (Phi 𝒳 x₀ ζ) = (extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1 := toM_Phi 𝒳 x₀ ζ
    have h4 : ∀ (y y' : M) (_ : y = y') (u v u' v' : E) (_ : u = u') (_ : v = v'),
        D.ω₀.eval₂ y u v = D.ω₀.eval₂ y' u' v' := by
      rintro y _ rfl u v _ _ rfl rfl; rfl
    exact h4 _ _ h3 _ _ _ _ (dtoM_dP 𝒳 x₀ ζ a) (dtoM_dP 𝒳 x₀ ζ b)
  · rw [ddc_eval]
    congr 1
    refine (ddbar_dP 𝒳 G x₀ ζ a b).trans ?_
    have h5 : (G.comp ⟨Phi 𝒳 x₀, Phi_real 𝒳 x₀⟩ : UU E x₀ → ℝ) =ᶠ[𝓝 ζ] uh (fh_smooth (ray_fam 𝒳) x₀) := by
      filter_upwards [(Phi_real 𝒳 x₀).continuous.tendsto ζ |>.eventually hG] with ζ' h6
      exact h6.symm.trans (pot_Phi 𝒳 hrot x₀ ζ')
    have h7 := ddc_congr h5 a b
    rw [ddc_eval, ddc_eval] at h7
    exact mul_left_cancel₀ (inv_ne_zero Real.pi_ne_zero) h7

end Form

section Values

variable [T2Space M]

/-- The density of the forms of the ray. -/
def rhoF : ℝ → M → ℝ := fun s x => 1 + Lo D.ω₀ (𝒳.ray s) x

/-- The geodesic expression of the ray. -/
def kapF (e : E) : ℝ → M → ℝ := fun s x =>
  dt (dt 𝒳.ray) s x - Ga D.ω₀ e (dt 𝒳.ray s) (dt 𝒳.ray s) x / rhoF 𝒳 s x

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0)
  (hrot : ∀ x l, 𝒳.pot (𝒳.point x l) = 𝒳.pot (𝒳.point x (‖l‖ : ℂ)))

/-- The point of the curve below a point of the coordinate domain. -/
def bpt (x₀ : M) (ζ : UU E x₀) : M := (extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1

include h1 he in
theorem sfam_rho : SFam E (rhoF 𝒳) := (SFam.cst 1).add (sfam_Lo h1 D.kahler he (ray_fam 𝒳))

theorem pd_dt_eqOn {g : ℝ → M → ℝ} (hg : SFam E g) (x₀ : M) :
    Set.EqOn (pd (1, 0) (fh g x₀)) (fh (dt g) x₀) (dom E x₀) := fun _ hy => pd_fst hg hy.2

/-- Second derivatives in the parameter. -/
theorem pd_tt {g : ℝ → M → ℝ} (hg : SFam E g) (x₀ : M) (ζ : UU E x₀) :
    pd (1, 0) (pd (1, 0) (fh g x₀)) (Lc E ζ.val) = dt (dt g) ζ.val.2.re (bpt x₀ ζ) := by
  rw [pd_congr (isOpen_dom x₀) (pd_dt_eqOn hg x₀) _ (Lc_mem ζ)]
  exact pd_fst (sfam_dt hg) (mem_UU ζ)

theorem pd_tv {g : ℝ → M → ℝ} (hg : SFam E g) (x₀ : M) (ζ : UU E x₀) (v : E) :
    pd (1, 0) (pd (0, v) (fh g x₀)) (Lc E ζ.val) = pd (0, v) (fh (dt g) x₀) (Lc E ζ.val) := by
  rw [pd_comm (isOpen_dom x₀) (fh_smooth hg x₀) (Lc_mem ζ),
    pd_congr (isOpen_dom x₀) (pd_dt_eqOn hg x₀) _ (Lc_mem ζ)]

include h1 he in
theorem Lo_pt {g : ℝ → M → ℝ} (hg : SFam E g) (x₀ : M) (ζ : UU E x₀) :
    pd (0, e) (pd (0, e) (fh g x₀)) (Lc E ζ.val) +
      pd (0, Complex.I • e) (pd (0, Complex.I • e) (fh g x₀)) (Lc E ζ.val) =
        2 * Real.pi * dens D.ω₀ e x₀ ζ.val.1 * Lo D.ω₀ (g ζ.val.2.re) (bpt x₀ ζ) := by
  have h := Lo_fam h1 D.kahler he hg x₀ (Lc_mem ζ)
  have h0 := (dens_pos D.kahler he x₀ (mem_UU ζ)).ne'
  have h2 : Lo D.ω₀ (g ζ.val.2.re) (bpt x₀ ζ) = _ := h
  rw [h2]
  change _ = 2 * Real.pi * dens D.ω₀ e x₀ ζ.val.1 * ((2 * Real.pi)⁻¹ * (_ / dens D.ω₀ e x₀ ζ.val.1))
  have := Real.pi_ne_zero
  field_simp

include h1 he in
theorem Ga_pt {g k : ℝ → M → ℝ} (hg : SFam E g) (hk : SFam E k) (x₀ : M) (ζ : UU E x₀) :
    pd (1, 0) (pd (0, e) (fh g x₀)) (Lc E ζ.val) * pd (1, 0) (pd (0, e) (fh k x₀)) (Lc E ζ.val) +
      pd (1, 0) (pd (0, Complex.I • e) (fh g x₀)) (Lc E ζ.val) *
        pd (1, 0) (pd (0, Complex.I • e) (fh k x₀)) (Lc E ζ.val) =
        2 * Real.pi * dens D.ω₀ e x₀ ζ.val.1 *
          Ga D.ω₀ e (dt g ζ.val.2.re) (dt k ζ.val.2.re) (bpt x₀ ζ) := by
  have h := Ga_fam h1 D.kahler he (sfam_dt hg) (sfam_dt hk) x₀ (Lc_mem ζ)
  have h0 := (dens_pos D.kahler he x₀ (mem_UU ζ)).ne'
  have h2 : Ga D.ω₀ e (dt g ζ.val.2.re) (dt k ζ.val.2.re) (bpt x₀ ζ) = _ := h
  rw [h2, pd_tv hg, pd_tv hg, pd_tv hk, pd_tv hk]
  change _ = 2 * Real.pi * dens D.ω₀ e x₀ ζ.val.1 * ((2 * Real.pi)⁻¹ * (_ / dens D.ω₀ e x₀ ζ.val.1))
  have := Real.pi_ne_zero
  field_simp

include hrot h1 he in
/-- The four components of `Ω` in coordinates. -/
theorem Omega_values (x₀ : M) (ζ : UU E x₀) :
    𝒳.Ω.eval₂ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ (e, 0)) (Complex.I • dP 𝒳 x₀ ζ (e, 0) : E × ℂ) =
        dens D.ω₀ e x₀ ζ.val.1 * rhoF 𝒳 ζ.val.2.re (bpt x₀ ζ) ∧
      𝒳.Ω.eval₂ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ (0, 1)) (Complex.I • dP 𝒳 x₀ ζ (0, 1) : E × ℂ) =
        (2 * Real.pi)⁻¹ * dt (dt 𝒳.ray) ζ.val.2.re (bpt x₀ ζ) ∧
      𝒳.Ω.eval₂ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ (e, 0)) (Complex.I • dP 𝒳 x₀ ζ (0, 1) : E × ℂ) =
        (2 * Real.pi)⁻¹ * pd (1, 0) (pd (0, e) (fh 𝒳.ray x₀)) (Lc E ζ.val) ∧
      𝒳.Ω.eval₂ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ (e, 0)) (dP 𝒳 x₀ ζ (0, 1)) =
        (2 * Real.pi)⁻¹ * pd (1, 0) (pd (0, Complex.I • e) (fh 𝒳.ray x₀)) (Lc E ζ.val) := by
  have hz : ∀ u : E, D.ω₀.eval₂ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1) u (0 : E) = 0 := fun u => by
    have h := SmoothBundleForm.eval₂_smul_right D.ω₀ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1) (0 : ℝ) u (0 : E)
    have h' : ((0 : ℝ) • (0 : E)) = 0 := zero_smul _ _
    exact ((congrArg (fun t : E => D.ω₀.eval₂ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1) u t) h').symm.trans h).trans
      (zero_mul _)
  obtain ⟨v1, v2, v3, v4⟩ := uh_ddbar (fh_smooth (ray_fam 𝒳) x₀) ζ e
  have key (a b : E × ℂ) := Omega_dP 𝒳 hrot x₀ ζ a b
  have l0 : symmDeriv x₀ ζ.val.1 ((0, 1) : E × ℂ).1 = 0 := map_zero _
  have l0' : symmDeriv x₀ ζ.val.1 (Complex.I • ((0, 1) : E × ℂ)).1 = 0 := by simp
  have hpi := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← dP_smul_I, key, v1, Lo_pt h1 he (ray_fam 𝒳), rhoF]
    have hW : D.ω₀.eval₂ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1) (symmDeriv x₀ ζ.val.1 ((e, 0) : E × ℂ).1 : E)
        (symmDeriv x₀ ζ.val.1 (Complex.I • ((e, 0) : E × ℂ)).1 : E) = dens D.ω₀ e x₀ ζ.val.1 := by
      rw [dens_eval D.ω₀ e x₀ (mem_UU ζ), Prod.smul_fst, map_smul]
    rw [hW]
    field_simp
  · rw [← dP_smul_I, key, v2, l0', hz, pd_tt (ray_fam 𝒳)]
    field_simp
    ring
  · rw [← dP_smul_I, key, v3, l0', hz]
    field_simp
    ring
  · rw [key, v4, l0, hz]
    field_simp
    ring

include hrot h1 he in
theorem dfr_value (x₀ : M) (ζ : UU E x₀) :
    dfr 𝒳.Ω (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ (e, 0)) (dP 𝒳 x₀ ζ (0, 1)) = (2 * Real.pi)⁻¹ *
      (dens D.ω₀ e x₀ ζ.val.1 * (rhoF 𝒳 ζ.val.2.re (bpt x₀ ζ) * dt (dt 𝒳.ray) ζ.val.2.re (bpt x₀ ζ) -
        Ga D.ω₀ e (dt 𝒳.ray ζ.val.2.re) (dt 𝒳.ray ζ.val.2.re) (bpt x₀ ζ))) := by
  obtain ⟨v1, v2, v3, v4⟩ := Omega_values 𝒳 h1 he hrot x₀ ζ
  have hG := Ga_pt (D := D) h1 he (ray_fam 𝒳) (ray_fam 𝒳) x₀ ζ
  have hpi := Real.pi_ne_zero
  unfold dfr
  rw [v1, v2, v3, v4]
  field_simp
  linear_combination -hG

include hrot h1 he in
theorem rho_pos (s : ℝ) (x : M) : 0 < rhoF 𝒳 s x := by
  let ζ : UU E x := ⟨(extChartAt 𝓘(ℝ, E) x x, (s : ℂ)), mem_extChartAt_target x, trivial⟩
  have hb : bpt x ζ = x := extChartAt_to_inv x
  have hs : ζ.val.2.re = s := Complex.ofReal_re s
  obtain ⟨v1, -, -, -⟩ := Omega_values 𝒳 h1 he hrot x ζ
  have hn : dP 𝒳 x ζ (e, 0) ≠ 0 := fun h => he (congrArg Prod.fst (dP_inj 𝒳 x ζ h))
  have h2 := kahler_pos_push 𝒳.kahler (Phi 𝒳 x ζ) hn
  rw [v1, hb, hs] at h2
  exact (mul_pos_iff_of_pos_left (dens_pos D.kahler he x (mem_UU ζ))).1 h2

include hrot h1 he in
theorem rho_kap (s : ℝ) (x : M) : rhoF 𝒳 s x * kapF 𝒳 e s x =
    rhoF 𝒳 s x * dt (dt 𝒳.ray) s x - Ga D.ω₀ e (dt 𝒳.ray s) (dt 𝒳.ray s) x := by
  have := (rho_pos 𝒳 h1 he hrot s x).ne'
  unfold kapF
  field_simp

include hrot h1 he in
theorem kap_pos (s : ℝ) (x : M) : 0 < kapF 𝒳 e s x := by
  let ζ : UU E x := ⟨(extChartAt 𝓘(ℝ, E) x x, (s : ℂ)), mem_extChartAt_target x, trivial⟩
  have hb : bpt x ζ = x := extChartAt_to_inv x
  have hs : ζ.val.2.re = s := Complex.ofReal_re s
  have h2 := dfr_pos 𝒳.kahler (Phi 𝒳 x ζ) (frame_indep 𝒳 he x ζ)
  rw [dfr_value 𝒳 h1 he hrot, hb, hs, ← rho_kap 𝒳 h1 he hrot] at h2
  have h3 := (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)).1 h2
  have h4 := (mul_pos_iff_of_pos_left (dens_pos D.kahler he x (mem_UU ζ))).1 h3
  exact (mul_pos_iff_of_pos_left (rho_pos 𝒳 h1 he hrot s x)).1 h4

include hrot h1 he in
theorem sfam_kap : SFam E (kapF 𝒳 e) := by
  have hp := ray_fam 𝒳
  have hr := sfam_rho 𝒳 h1 he
  exact ((sfam_dt (sfam_dt hp)).sub ((sfam_Ga h1 D.kahler he (sfam_dt hp) (sfam_dt hp)).mul
    (hr.inv fun s x => (rho_pos 𝒳 h1 he hrot s x).ne'))).congr fun s x => by
      rw [kapF, div_eq_mul_inv]

/-- The coordinate frame of the model. -/
def modelBasis (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) : Basis (Fin 2) ℂ (E × ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (b := ![((e, 0) : E × ℂ), (0, 1)])
    (LinearIndependent.pair_iff.2 fun a b h => by
      have h2 : a • e = 0 := by simpa using congrArg Prod.fst h
      have h3 : b = 0 := by simpa using congrArg Prod.snd h
      exact ⟨(smul_eq_zero.1 h2).resolve_right he, h3⟩)
    (by rw [Module.finrank_prod, h1]; simp)

theorem modelBasis_eq (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) :
    modelBasis h1 he 0 = ((e, 0) : E × ℂ) ∧ modelBasis h1 he 1 = ((0, 1) : E × ℂ) := by
  constructor <;> simp [modelBasis]

include h1 in
theorem finrank_total : finrank ℂ (E × ℂ) = 2 := by rw [Module.finrank_prod, h1]; simp

/-- The Laplacian of the total space on a function of `(s, z)`, before the division by the determinant. -/
def Qh (𝒳 : Test D) (e : E) (x₀ : M) (h : ℝ × E → ℝ) (ζ : UU E x₀) : ℝ :=
  dt (dt 𝒳.ray) ζ.val.2.re (bpt x₀ ζ) * (pd (0, e) (pd (0, e) h) (Lc E ζ.val) +
      pd (0, Complex.I • e) (pd (0, Complex.I • e) h) (Lc E ζ.val)) +
    2 * Real.pi * dens D.ω₀ e x₀ ζ.val.1 * rhoF 𝒳 ζ.val.2.re (bpt x₀ ζ) *
      pd (1, 0) (pd (1, 0) h) (Lc E ζ.val) -
    2 * (pd (1, 0) (pd (0, e) (fh 𝒳.ray x₀)) (Lc E ζ.val) * pd (1, 0) (pd (0, e) h) (Lc E ζ.val) +
      pd (1, 0) (pd (0, Complex.I • e) (fh 𝒳.ray x₀)) (Lc E ζ.val) *
        pd (1, 0) (pd (0, Complex.I • e) h) (Lc E ζ.val))

include hrot h1 he in
/-- The Laplacian of a function on the total space. -/
theorem laplacian_Qh (f : SmoothFun (E × ℂ) 𝒳.Y) (x₀ : M) {h : ℝ × E → ℝ} (hh : ContDiffOn ℝ ∞ h (dom E x₀))
    (hf : ∀ ζ : UU E x₀, f (Phi 𝒳 x₀ ζ) = h (Lc E ζ.val)) (ζ : UU E x₀) :
    laplacian 𝒳.Ω f (Phi 𝒳 x₀ ζ) * (dens D.ω₀ e x₀ ζ.val.1 * (rhoF 𝒳 ζ.val.2.re (bpt x₀ ζ) *
      kapF 𝒳 e ζ.val.2.re (bpt x₀ ζ))) = -Qh 𝒳 e x₀ h ζ := by
  have h2 := laplacian_two (finrank_total h1) 𝒳.kahler f (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ (e, 0)) (dP 𝒳 x₀ ζ (0, 1))
  obtain ⟨v1, v2, v3, v4⟩ := Omega_values 𝒳 h1 he hrot x₀ ζ
  obtain ⟨w1, w2, w3, w4⟩ := uh_ddbar hh ζ e
  have hc : (f.comp ⟨Phi 𝒳 x₀, Phi_real 𝒳 x₀⟩ : SmoothFun (E × ℂ) (UU E x₀)) = uh hh :=
    ContMDiffMap.ext fun ζ' => hf ζ'
  have hd (a b : E × ℂ) : (realIDelDelBar (E × ℂ) f).eval₂ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) (dP 𝒳 x₀ ζ b) =
      (realIDelDelBar (E × ℂ) (uh hh)).eval₂ ζ a b := by rw [ddbar_dP, hc]
  rw [dfr_value 𝒳 h1 he hrot, v1, v2, v3, v4, ← dP_smul_I, ← dP_smul_I, hd, hd, hd, hd, w1, w2, w3, w4,
    ← rho_kap 𝒳 h1 he hrot] at h2
  have hpi := Real.pi_ne_zero
  unfold Qh
  field_simp at h2 ⊢
  linear_combination h2

include hrot h1 he in
/-- The Laplacian of an invariant function on the total space in terms of the curve. -/
theorem total_laplacian (f : SmoothFun (E × ℂ) 𝒳.Y) {g : ℝ → M → ℝ} (hg : SFam E g)
    (hf : ∀ x (w : ℂ), f (𝒳.point x (Complex.exp w)) = g w.re x) (w : ℂ) (x : M) :
    laplacian 𝒳.Ω f (𝒳.point x (Complex.exp w)) * (rhoF 𝒳 w.re x * kapF 𝒳 e w.re x) =
      -(2 * Real.pi * (rhoF 𝒳 w.re x * dt (dt g) w.re x + dt (dt 𝒳.ray) w.re x * Lo D.ω₀ (g w.re) x -
        2 * Ga D.ω₀ e (dt 𝒳.ray w.re) (dt g w.re) x)) := by
  let ζ : UU E x := ⟨(extChartAt 𝓘(ℝ, E) x x, w), mem_extChartAt_target x, trivial⟩
  have hb : bpt x ζ = x := extChartAt_to_inv x
  have hs : ζ.val.2.re = w.re := rfl
  have hP : Phi 𝒳 x ζ = 𝒳.point x (Complex.exp w) :=
    congrArg (fun y => 𝒳.point y (Complex.exp w)) hb
  have h2 := laplacian_Qh 𝒳 h1 he hrot f x (fh_smooth hg x) (fun ζ' => hf _ _) ζ
  have h3 := Lo_pt (D := D) h1 he hg x ζ
  have h4 := Ga_pt (D := D) h1 he (ray_fam 𝒳) hg x ζ
  have h5 := pd_tt hg x ζ
  have h0 := (dens_pos D.kahler he x (mem_UU ζ)).ne'
  rw [Qh, h3, h4, h5, hP, hb, hs] at h2
  apply mul_left_cancel₀ h0
  linear_combination h2

include hrot h1 he in
/-- The scalar curvature of the total space in terms of the curve. -/
theorem total_scal (w : ℂ) (x : M) :
    let psi : ℝ → M → ℝ := fun s x => Real.log (rhoF 𝒳 s x) + Real.log (kapF 𝒳 e s x)
    scal 𝒳.Ω (𝒳.point x (Complex.exp w)) * (rhoF 𝒳 w.re x * kapF 𝒳 e w.re x) =
      scal D.ω₀ x * dt (dt 𝒳.ray) w.re x - 2 * Real.pi * (rhoF 𝒳 w.re x * dt (dt psi) w.re x +
        dt (dt 𝒳.ray) w.re x * Lo D.ω₀ (psi w.re) x - 2 * Ga D.ω₀ e (dt 𝒳.ray w.re) (dt psi w.re) x) := by
  intro psi
  have hr := rho_pos 𝒳 h1 he hrot
  have hk := kap_pos 𝒳 h1 he hrot
  have hpsi : SFam E psi := ((sfam_rho 𝒳 h1 he).log fun s x => (hr s x).ne').add
    ((sfam_kap 𝒳 h1 he hrot).log fun s x => (hk s x).ne')
  let ζ : UU E x := ⟨(extChartAt 𝓘(ℝ, E) x x, w), mem_extChartAt_target x, trivial⟩
  have hb : bpt x ζ = x := extChartAt_to_inv x
  have hs : ζ.val.2.re = w.re := rfl
  have hP : Phi 𝒳 x ζ = 𝒳.point x (Complex.exp w) :=
    congrArg (fun y => 𝒳.point y (Complex.exp w)) hb
  have hO := isOpen_dom (F := E) x
  have hW := dens_fam_smooth (β := D.ω₀) (e := e) x
  have hW0 : ∀ q ∈ dom E x, 0 < dens D.ω₀ e x q.2 := fun q hq => dens_pos D.kahler he x hq.2
  have hlW : ContDiffOn ℝ ∞ (fun q : ℝ × E => Real.log (dens D.ω₀ e x q.2)) (dom E x) :=
    hW.log fun q hq => (hW0 q hq).ne'
  -- the logarithm of the determinant
  let h : ℝ × E → ℝ := fun q => (Real.log (dens D.ω₀ e x q.2) + fh psi x q) + Real.log (2 * Real.pi)⁻¹
  have hh1 := hlW.add (fh_smooth hpsi x)
  have hh : ContDiffOn ℝ ∞ h (dom E x) := hh1.add contDiffOn_const
  let γ : SmoothTwoForm 𝓘(ℝ, E × ℂ) (UU E x) := SmoothForm.mpullback (Phi 𝒳 x) (Phi_real 𝒳 x) 𝒳.Ω
  have hγ (ζ' : UU E x) (a b : E × ℂ) : γ.eval₂ ζ' a b =
      𝒳.Ω.eval₂ (Phi 𝒳 x ζ') (dP 𝒳 x ζ' a) (dP 𝒳 x ζ' b) :=
    SmoothForm.eval₂_mpullback _ (Phi_real 𝒳 x) 𝒳.Ω ζ' a b
  have hK : γ.IsKahlerForm (E × ℂ) := isKahlerForm_of_eval (𝒳.kahler.isClosed.mpullback _ _)
    (fun ζ' a b => by
      rw [hγ, hγ, dP_smul_I, dP_smul_I]; exact kahler_I_I 𝒳.kahler _ _ _)
    (fun ζ' a ha => by
      rw [hγ, dP_smul_I]
      exact kahler_pos_push 𝒳.kahler _ fun h0 => ha (dP_inj 𝒳 x ζ' h0))
  have hdfr (ζ' : UU E x) : dfr γ ζ' ((e, 0) : E × ℂ) ((0, 1) : E × ℂ) =
      dfr 𝒳.Ω (Phi 𝒳 x ζ') (dP 𝒳 x ζ' (e, 0)) (dP 𝒳 x ζ' (0, 1)) := by
    unfold dfr
    rw [hγ, hγ, hγ, hγ, dP_smul_I, dP_smul_I]
  obtain ⟨m0, m1⟩ := modelBasis_eq h1 he
  have hKl : ∀ ζ' : UU E x, uh hh ζ' = Real.log (dfr γ ζ' (modelBasis h1 he 0) (modelBasis h1 he 1)) := by
    intro ζ'
    have hr' := hr ζ'.val.2.re (bpt x ζ')
    have hk' := hk ζ'.val.2.re (bpt x ζ')
    have hw' : 0 < dens D.ω₀ e x ζ'.val.1 := hW0 _ (Lc_mem ζ')
    have hpi' : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    rw [m0, m1, hdfr, dfr_value 𝒳 h1 he hrot, ← rho_kap 𝒳 h1 he hrot, Real.log_mul hpi'
      (mul_pos hw' (mul_pos hr' hk')).ne', Real.log_mul hw'.ne'
        (mul_pos hr' hk').ne', Real.log_mul hr'.ne' hk'.ne', uh_apply, add_comm]
    rfl
  have e1 := open_scal (modelBasis h1 he) hK ζ (uh hh) hKl
  have e2 := scal_pull 𝒳.kahler hK (Phi_holo 𝒳 x) (dP_invertible 𝒳 x) (fun ζ' a b => hγ ζ' a b) ζ
  have e3 := laplacian_two (finrank_total h1) hK (uh hh) ζ ((e, 0) : E × ℂ) ((0, 1) : E × ℂ)
  obtain ⟨v1, v2, v3, v4⟩ := Omega_values 𝒳 h1 he hrot x ζ
  obtain ⟨w1, w2, w3, w4⟩ := uh_ddbar hh ζ e
  rw [← e1, e2, hdfr, dfr_value 𝒳 h1 he hrot, hγ, hγ, hγ, hγ, dP_smul_I, dP_smul_I, v1, v2, v3, v4,
    w1, w2, w3, w4, ← rho_kap 𝒳 h1 he hrot] at e3
  -- derivatives of the logarithm
  have hm := Lc_mem ζ
  have hfs := fh_smooth hpsi x
  have g0 (a : ℝ × E) {q : ℝ × E} (hq : q ∈ dom E x) : pd a h q =
      pd a (fun q : ℝ × E => Real.log (dens D.ω₀ e x q.2)) q + pd a (fh psi x) q := by
    have := pd_add hO hh1 (contDiffOn_const (c := Real.log (2 * Real.pi)⁻¹)) a hq
    rw [pd_const, add_zero, pd_add hO hlW hfs a hq] at this
    exact this
  have g1 (a b : ℝ × E) : pd a (pd b h) (Lc E ζ.val) =
      pd a (pd b fun q : ℝ × E => Real.log (dens D.ω₀ e x q.2)) (Lc E ζ.val) +
        pd a (pd b (fh psi x)) (Lc E ζ.val) := by
    rw [pd_congr hO (fun q hq => g0 b hq) a hm, pd_add hO (smooth_pd hO hlW b) (smooth_pd hO hfs b) a hm]
  have hlW1 := (dens_smooth D.ω₀ e x).log fun w hw => (dens_pos D.kahler he x hw).ne'
  have z0 : Set.EqOn (pd (1, 0) fun q : ℝ × E => Real.log (dens D.ω₀ e x q.2)) (fun _ => 0) (dom E x) := by
    intro q hq
    have h3 : DifferentiableAt ℝ (fun z => Real.log (dens D.ω₀ e x z)) q.2 :=
      smooth_diff (isOpen_extChartAt_target x) hlW1 hq.2
    have h4 := congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (1, 0)) (h3.hasFDerivAt.comp q hasFDerivAt_snd).fderiv
    refine Eq.trans h4 ?_
    simp
  have z1 (a : ℝ × E) : pd (1, 0) (pd a fun q : ℝ × E => Real.log (dens D.ω₀ e x q.2)) (Lc E ζ.val) = 0 := by
    rw [pd_comm hO hlW hm, pd_congr hO z0 a hm, pd_const]
  have z2 : pd (0, e) (pd (0, e) fun q : ℝ × E => Real.log (dens D.ω₀ e x q.2)) (Lc E ζ.val) +
      pd (0, Complex.I • e) (pd (0, Complex.I • e) fun q : ℝ × E => Real.log (dens D.ω₀ e x q.2)) (Lc E ζ.val) =
        -(scal D.ω₀ (bpt x ζ) * dens D.ω₀ e x ζ.val.1) := by
    have h3 := scal_chart h1 D.kahler he x (mem_UU ζ)
    have h4 := pd_pd_snd hlW (s := ζ.val.2.re) (mem_UU ζ) e e
    have h5 := pd_pd_snd hlW (s := ζ.val.2.re) (mem_UU ζ) (Complex.I • e) (Complex.I • e)
    rw [Lc_apply, h4, h5]
    have h6 : scal D.ω₀ (bpt x ζ) * dens D.ω₀ e x ζ.val.1 = _ := h3
    rw [h6, neg_neg]
    rfl
  have h3 := Lo_pt (D := D) h1 he hpsi x ζ
  have h4 := Ga_pt (D := D) h1 he (ray_fam 𝒳) hpsi x ζ
  have h5 := pd_tt hpsi x ζ
  rw [g1, g1, g1, g1, g1, z1, z1, z1, h5] at e3
  rw [hb, hs] at e3 h3 h4
  rw [hb] at z2
  rw [hP] at e3
  have h0 := (dens_pos D.kahler he x (mem_UU ζ)).ne'
  have hpi := Real.pi_ne_zero
  apply mul_left_cancel₀ h0
  field_simp at e3
  linear_combination e3 - dt (dt 𝒳.ray) w.re x * z2 - dt (dt 𝒳.ray) w.re x * h3 + 2 * h4

include hrot h1 he in
/-- The trace of the round form. -/
theorem total_trace (s : ℝ) (x : M) : Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ))) =
    Real.log (4 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2) + Real.log (2 * Real.pi) -
      Real.log (kapF 𝒳 e s x) := by
  have hr := rho_pos 𝒳 h1 he hrot s x
  have hk := kap_pos 𝒳 h1 he hrot s x
  let ζ : UU E x := ⟨(extChartAt 𝓘(ℝ, E) x x, (s : ℂ)), mem_extChartAt_target x, trivial⟩
  have hb : bpt x ζ = x := extChartAt_to_inv x
  have hs : ζ.val.2.re = s := Complex.ofReal_re s
  have hP : Phi 𝒳 x ζ = 𝒳.point x (Real.exp s : ℂ) := by
    rw [Complex.ofReal_exp]
    exact congrArg (fun y => 𝒳.point y (Complex.exp (s : ℂ))) hb
  have hW := dens_pos D.kahler he x (mem_UU ζ)
  have h2 := sSup_comb 𝒳.kahler (Phi 𝒳 x ζ) (frame_indep 𝒳 he x ζ) (frame_span 𝒳 h1 he x ζ)
    (𝒳.baseDeriv (Phi 𝒳 x ζ)) (-Complex.exp (-ζ.val.2)) (fun a b => by
      rw [map_add, map_smul, map_smul, base_dP, base_dP]; simp)
  obtain ⟨v1, -, -, -⟩ := Omega_values 𝒳 h1 he hrot x ζ
  rw [v1, dfr_value 𝒳 h1 he hrot, ← rho_kap 𝒳 h1 he hrot, hb, hs, hP] at h2
  have hn : ‖-Complex.exp (-ζ.val.2)‖ = Real.exp (-s) := by
    rw [norm_neg, Complex.norm_exp]; simp [ζ]
  have hc : ‖coordZero (𝒳.base (𝒳.point x (Real.exp s : ℂ)))‖ = Real.exp (-s) := by
    rw [𝒳.coordZero_point (by exact_mod_cast (Real.exp_pos s).ne'), norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), Real.exp_neg]
  have hB : 𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ)) =
      4 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 * (2 * Real.pi) / kapF 𝒳 e s x := by
    unfold Test.baseTrace
    rw [hc]
    refine (congrArg (4 / (1 + Real.exp (-s) ^ 2) ^ 2 * ·) h2).trans ?_
    rw [hn]
    have hE : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hE, Real.exp_neg]
    have h3 := (Real.exp_pos s).ne'
    have h4 : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
    have h5 : 1 + Real.exp s ^ 2 ≠ 0 := by positivity
    have hpi := Real.pi_ne_zero
    have hr' := hr.ne'
    have hk' := hk.ne'
    have hW' := hW.ne'
    field_simp
    ring
  rw [hB, Real.log_div (by positivity) hk.ne', Real.log_mul (by positivity) (by positivity)]

end Values

end WeightedYTD.Push
