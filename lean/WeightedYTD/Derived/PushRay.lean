/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushEnergy

/-!
# Tools for the weighted energy on curves: the energy along the smooth ray

The derivative of the weighted energy along the smooth ray of a test configuration, written with the
reference form.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r} (𝒳 : Test D)

open KahlerTorus Published

theorem ray_inv (s : ℝ) : Inv D (𝒳.ray s) := fun a x => 𝒳.slice_invariant (Real.exp s : ℂ) a x

theorem mom_eq_mos (i : Fin r) (s : ℝ) (x : M) :
    𝒳.mom i (𝒳.point x (Real.exp s : ℂ)) = mos D 𝒳.ray i s x := by
  rw [← 𝒳.mom_slice, mos, Xo, KahlerTorus.mom, dcAt, neg_mul]
  rfl

section Form

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0)

include h1 in
/-- The density of a form `ω + dd^c u`. -/
theorem form_dens (u : SmoothFun E M) (x : M) (v : E) :
    (D.form u).eval₂ x v (Complex.I • v : E) =
      (1 + Lo D.ω₀ u x) * D.ω₀.eval₂ x v (Complex.I • v : E) := by
  have h2 := laplacian_one h1 D.kahler u x v
  rw [form_eval, ddc_eval, Lo]
  have hpi := Real.pi_ne_zero
  field_simp
  linear_combination h2

include h1 in
theorem slice_dens (s : ℝ) (x : M) (v : E) :
    (D.form (𝒳.slice (Real.exp s : ℂ))).eval₂ x v (Complex.I • v : E) =
      rhoF 𝒳 s x * D.ω₀.eval₂ x v (Complex.I • v : E) := form_dens h1 (𝒳.slice (Real.exp s : ℂ)) x v

include h1 he in
/-- Integrals for the forms of the ray. -/
theorem intDiv_slice (s : ℝ) (h : M → ℝ) : intDiv (D.form (𝒳.slice (Real.exp s : ℂ))) h =
    intDiv D.ω₀ fun x => rhoF 𝒳 s x * h x :=
  intDiv_of_prop h1 he D.kahler _ (fun x => slice_dens 𝒳 h1 s x e) h

include h1 he in
/-- Laplacians for the forms of the ray. -/
theorem rho_laplacian (s : ℝ) (f : SmoothFun E M) (x : M) :
    rhoF 𝒳 s x * laplacian (D.form (𝒳.slice (Real.exp s : ℂ))) f x = -(2 * Real.pi * Lo D.ω₀ f x) := by
  have h2 := laplacian_one h1 (𝒳.isKahlerForm_slice (Real.exp s : ℂ)) f x e
  have h3 := laplacian_one h1 D.kahler f x e
  rw [slice_dens 𝒳 h1, ← h3] at h2
  have h0 := (kahler_pos_push D.kahler x he).ne'
  have hpi := Real.pi_ne_zero
  have h4 : rhoF 𝒳 s x * laplacian (D.form (𝒳.slice (Real.exp s : ℂ))) f x = laplacian D.ω₀ f x := by
    apply mul_right_cancel₀ h0
    linear_combination h2
  rw [h4, Lo]
  field_simp

include h1 he in
/-- The scalar curvature of the forms of the ray. -/
theorem rho_scal (hr0 : ∀ s x, 0 < rhoF 𝒳 s x) (s : ℝ) (x : M) :
    rhoF 𝒳 s x * scal (D.form (𝒳.slice (Real.exp s : ℂ))) x =
      scal D.ω₀ x - 2 * Real.pi * Lo D.ω₀ (fun y => Real.log (rhoF 𝒳 s y)) x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hx : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x := extChartAt_to_inv x
  have hl := (sfam_rho 𝒳 h1 he).log fun s x => (hr0 s x).ne'
  have hW := dens_smooth D.ω₀ e x
  have hW0 : ∀ y ∈ (extChartAt 𝓘(ℝ, E) x).target, 0 < dens D.ω₀ e x y := fun y hy =>
    dens_pos D.kahler he x hy
  have hlW := hW.log fun y hy => (hW0 y hy).ne'
  have a1 := scal_chart h1 (𝒳.isKahlerForm_slice (Real.exp s : ℂ)) he x hz
  have a2 := scal_chart h1 D.kahler he x hz
  have a3 := Lo_chart h1 D.kahler he (hl.at s) x hz
  have hd : ∀ y ∈ (extChartAt 𝓘(ℝ, E) x).target, dens (D.form (𝒳.slice (Real.exp s : ℂ))) e x y =
      rhoF 𝒳 s ((extChartAt 𝓘(ℝ, E) x).symm y) * dens D.ω₀ e x y := fun y hy => by
    rw [dens_eval _ e x hy, dens_eval _ e x hy]; exact slice_dens 𝒳 h1 s _ _
  have hlog : Set.EqOn (fun y => Real.log (dens (D.form (𝒳.slice (Real.exp s : ℂ))) e x y))
      (fun y => inChart (hl.at s) x y + Real.log (dens D.ω₀ e x y)) (extChartAt 𝓘(ℝ, E) x).target := by
    intro y hy
    dsimp only
    rw [hd y hy, Real.log_mul (hr0 _ _).ne' (hW0 y hy).ne']
    rfl
  have hc := contDiffOn_inChart (hl.at s) x
  have h2 (v : E) := pd_congr hO (pd_congr hO hlog v) v hz
  have h0 := (hW0 _ hz).ne'
  rw [hx] at a1 a2 a3
  rw [hd _ hz, hx, lap, h2, h2, pd_pd_add hO hc hlW _ _ hz, pd_pd_add hO hc hlW _ _ hz] at a1
  rw [lap] at a2 a3
  have a4 : Lo D.ω₀ (fun y => Real.log (rhoF 𝒳 s y)) x = _ := a3
  have hpi := Real.pi_ne_zero
  apply mul_right_cancel₀ h0
  rw [a4]
  field_simp
  linear_combination a1 - a2

/-- The moment property for the forms of the ray. -/
theorem slice_moment (s : ℝ) (i : Fin r) (x : M) (w : E) :
    mvfderiv 𝓘(ℝ, E) (mos D 𝒳.ray i s) x w =
      -(D.form (𝒳.slice (Real.exp s : ℂ))).eval₂ x (D.T.field i x) w := by
  have h2 : mos D 𝒳.ray i s = (𝒳.mom i : 𝒳.Y → ℝ) ∘ fun x => 𝒳.point x (Real.exp s : ℂ) :=
    funext fun y => (mom_eq_mos 𝒳 i s y).symm
  have h3 := mvfderiv_comp_apply x ((𝒳.mom i).contMDiff.mdifferentiable (by simp) (𝒳.point x (Real.exp s : ℂ)))
    ((𝒳.contMDiff_point_real (Real.exp s : ℂ)).mdifferentiable (by simp) x) w
  have h4 := 𝒳.moment i (𝒳.point x (Real.exp s : ℂ))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℂ) (fun x => 𝒳.point x (Real.exp s : ℂ)) x w)
  have h5 := 𝒳.form_slice (Real.exp s : ℂ) x (D.T.field i x) w
  have h6 := 𝒳.mfderiv_point_field (Real.exp s : ℂ) i x
  rw [h2]
  refine h3.trans (h4.trans (congrArg Neg.neg ?_))
  refine Eq.trans ?_ h5.symm
  exact congrArg (fun t : E × ℂ => 𝒳.Ω.eval₂ (𝒳.point x (Real.exp s : ℂ)) t _) h6.symm

end Form

section Energy

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) (hr0 : ∀ s x, 0 < rhoF 𝒳 s x)
  (hV : FirstVariation D) {v q f g : (Fin r → ℝ) → ℝ} {O O' : Set (Fin r → ℝ)}

theorem mos_mem (hV : FirstVariation D) (s : ℝ) (x : M) : (fun i => mos D 𝒳.ray i s x) ∈ D.polytope := by
  have h := 𝒳.mom_point_mem hV (Real.exp s : ℂ) x
  simpa only [mom_eq_mos] using h

include h1 he hr0 hV in
/-- The weighted scalar curvature of the forms of the ray. -/
theorem rho_scalV (hf : ContDiff ℝ ∞ f) (hO : IsOpen O) (hsub : D.polytope ⊆ O) (hfv : Set.EqOn f v O)
    (hv : ContDiffOn ℝ ∞ v O) (s : ℝ) (x : M) :
    rhoF 𝒳 s x * D.scalPot v (𝒳.slice (Real.exp s : ℂ)) x =
      wt D f 𝒳.ray s x * (Rf D h1 he x - 2 * Real.pi * Lo D.ω₀ (fun y => Real.log (rhoF 𝒳 s y)) x) -
        2 * Real.pi * Lo D.ω₀ (wt D f 𝒳.ray s) x - 2 * Real.pi * SS D f 𝒳.ray s x := by
  have hp := ray_fam 𝒳
  have hm := fun i => sfam_mos D h1 he hp i
  have hw := sfam_wt D h1 he hp hf
  have hmem : ∀ x, (fun i => mos D 𝒳.ray i s x) ∈ O := fun x => hsub (mos_mem 𝒳 hV s x)
  have h2 := scalV_eq (𝒳.isKahlerForm_slice (Real.exp s : ℂ)) (ξ := D.T.field) (m := fun i => (hm i).at s)
    (fun i x w => slice_moment 𝒳 s i x w) hO hv hmem (hw.at s) (fun x => hfv (hmem x)) x
  have h3 : D.scalPot v (𝒳.slice (Real.exp s : ℂ)) x =
      scalV (D.form (𝒳.slice (Real.exp s : ℂ))) D.T.field (fun y i => (hm i).at s y) v x := by
    unfold KahlerTorus.scalPot
    congr 1
    funext y i
    rw [𝒳.mom_slice, mom_eq_mos]; rfl
  have hpar (i : Fin r) : par i v (fun i => mos D 𝒳.ray i s x) = wt D (par i f) 𝒳.ray s x :=
    (pd_congr hO hfv _ (hmem x)).symm
  have h4 (i : Fin r) := rho_laplacian 𝒳 h1 he s ((hm i).at s) x
  have h5 := rho_laplacian 𝒳 h1 he s (hw.at s) x
  have h6 := rho_scal 𝒳 h1 he hr0 s x
  have h7 : v (fun i => (hm i).at s x) = wt D f 𝒳.ray s x := (hfv (hmem x)).symm
  rw [h3, h2, h7, mul_add, mul_add, h5, Rf_apply, ← h6, SS, Finset.mul_sum, Finset.mul_sum]
  have h8 (i : Fin r) : rhoF 𝒳 s x * (par i v (fun i => (hm i).at s x) *
      laplacian (D.form (𝒳.slice (Real.exp s : ℂ))) ((hm i).at s) x) =
        -(2 * Real.pi * (wt D (par i f) 𝒳.ray s x * Lo D.ω₀ (mos D 𝒳.ray i s) x)) := by
    have h9 : par i v (fun i => (hm i).at s x) = wt D (par i f) 𝒳.ray s x := hpar i
    have h10 := h4 i
    rw [SFam.coe_at] at h10 ⊢
    rw [h9]
    linear_combination wt D (par i f) 𝒳.ray s x * h10
  rw [Finset.sum_congr rfl fun i _ => h8 i, Finset.sum_neg_distrib, SFam.coe_at]
  ring

/-- The integrand of the derivative of the energy. -/
def GG (f g : (Fin r → ℝ) → ℝ) : ℝ → M → ℝ := fun s x => dt 𝒳.ray s x * (wt D g 𝒳.ray s x * rhoF 𝒳 s x -
  (wt D f 𝒳.ray s x * (Rf D h1 he x - 2 * Real.pi * Lo D.ω₀ (fun y => Real.log (rhoF 𝒳 s y)) x) -
    2 * Real.pi * Lo D.ω₀ (wt D f 𝒳.ray s) x - 2 * Real.pi * SS D f 𝒳.ray s x))

include hr0 hV in
/-- The derivative of the weighted energy along the ray. -/
theorem hasDerivAt_mabuchi (hvP : D.IsPosWeight v) (hqP : D.IsWeight q) (hf : ContDiff ℝ ∞ f)
    (hO : IsOpen O) (hsub : D.polytope ⊆ O) (hfv : Set.EqOn f v O) (hv : ContDiffOn ℝ ∞ v O)
    (hsub' : D.polytope ⊆ O') (hgq : Set.EqOn g q O') {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) (s₀ : ℝ) :
    HasDerivAt (fun s => D.mabuchi v q (P s).1) (intDiv D.ω₀ (GG 𝒳 h1 he f g s₀)) s₀ := by
  let γ : D.SmoothPath (P (s₀ - 1)) (P (s₀ + 1)) :=
    { toFun := fun t => (P (s₀ - 1 + 2 * t)).1
      smooth := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
            fun p : ℝ × M => (s₀ - 1 + 2 * p.1, p.2) :=
          (contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd
        exact (𝒳.contMDiff_ray.comp h1).congr fun p => hP _ _
      mem := fun t _ => ⟨(P _).kahler, (P _).invariant⟩
      source := by simp
      target := by congr 2; ring }
  have hd := (hV v q hvP hqP _ _ γ (1 / 2) ⟨by norm_num, by norm_num⟩).hasDerivAt
    (Icc_mem_nhds (by norm_num) (by norm_num))
  have hs : s₀ - 1 + 2 * (1 / 2) = s₀ := by ring
  have hγ : γ.toFun (1 / 2) = 𝒳.slice (Real.exp s₀ : ℂ) := by
    change (P (s₀ - 1 + 2 * (1 / 2))).1 = _
    rw [hs, hP.val_eq]
  have hdt (x : M) : deriv (fun t => γ.toFun t x) (1 / 2) = 2 * dt 𝒳.ray s₀ x := by
    have h3 : (fun t => γ.toFun t x) = fun t => 𝒳.ray (s₀ - 1 + 2 * t) x := funext fun t => hP _ x
    have h4 : HasDerivAt (fun t : ℝ => s₀ - 1 + 2 * t) 2 (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_add (s₀ - 1)
    have h5 : HasDerivAt (fun a => 𝒳.ray a x) (dt 𝒳.ray s₀ x) (s₀ - 1 + 2 * (1 / 2)) := by
      rw [hs]; exact hasDerivAt_dt (ray_fam 𝒳) s₀ x
    rw [h3]
    exact ((h5.comp (1 / 2) h4).deriv).trans (mul_comm _ _)
  rw [hγ] at hd
  have h6 : intDiv (D.form (𝒳.slice (Real.exp s₀ : ℂ))) (fun x => deriv (fun t => γ.toFun t x) (1 / 2) *
      (q (D.mom (𝒳.slice (Real.exp s₀ : ℂ)) x) - D.scalPot v (𝒳.slice (Real.exp s₀ : ℂ)) x)) =
        2 * intDiv D.ω₀ (GG 𝒳 h1 he f g s₀) := by
    rw [intDiv_slice 𝒳 h1 he, ← intDiv_cmul]
    congr 1
    funext x
    have h7 := rho_scalV 𝒳 h1 he hr0 hV hf hO hsub hfv hv s₀ x
    have h8 : q (D.mom (𝒳.slice (Real.exp s₀ : ℂ)) x) = wt D g 𝒳.ray s₀ x := by
      have h9 : D.mom (𝒳.slice (Real.exp s₀ : ℂ)) x = fun i => mos D 𝒳.ray i s₀ x :=
        funext fun i => by rw [𝒳.mom_slice, mom_eq_mos]
      rw [h9]
      exact (hgq (hsub' (mos_mem 𝒳 hV s₀ x))).symm
    rw [hdt, h8, GG]
    linear_combination (-2 * dt 𝒳.ray s₀ x) * h7
  rw [h6] at hd
  have h10 : HasDerivAt (fun s : ℝ => (s - (s₀ - 1)) / 2) (1 / 2) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const (s₀ - 1)).div_const 2
  have h11 : (s₀ - (s₀ - 1)) / 2 = 1 / 2 := by ring
  have h12 := HasDerivAt.comp s₀ (h := fun s : ℝ => (s - (s₀ - 1)) / 2) (by rw [h11]; exact hd) h10
  have h13 : (fun s => D.mabuchi v q (γ.toFun s)) ∘ (fun s : ℝ => (s - (s₀ - 1)) / 2) =
      fun s => D.mabuchi v q (P s).1 := funext fun s => by
    change D.mabuchi v q (P (s₀ - 1 + 2 * ((s - (s₀ - 1)) / 2))).1 = _
    congr 3; ring
  rw [h13] at h12
  refine h12.congr_deriv ?_
  ring

end Energy

end WeightedYTD.Push
