/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushRay

/-!
# Tools for the weighted energy on curves: the second derivative along the ray

The second derivative of the modified energy along the smooth ray is the integral over the curve of the
density on the total space in the formula of Lahdili.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

section Deriv

variable (ξ : M → E)

theorem Xo_mul {u g : M → ℝ} {x : M} (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) :
    Xo ξ (fun y => u y * g y) x = u x * Xo ξ g x + g x * Xo ξ u x := by
  have h := mvf_mul (F := E) hu hg (Complex.I • ξ x : E)
  unfold Xo
  rw [h]; ring

theorem Xo_add {u g : M → ℝ} {x : M} (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) :
    Xo ξ (fun y => u y + g y) x = Xo ξ u x + Xo ξ g x := by
  have h := mvf_add (F := E) hu hg (Complex.I • ξ x : E)
  unfold Xo
  rw [h]; ring

theorem Xo_cst (c : ℝ) (x : M) : Xo ξ (fun _ => c) x = 0 := by
  have h : mvfderiv 𝓘(ℝ, E) (fun _ : M => c) x (Complex.I • ξ x : E) = 0 := by
    rw [mvfderiv_const]; rfl
  unfold Xo
  rw [h]; ring

theorem Xo_log {u : M → ℝ} {x : M} (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x) (h0 : u x ≠ 0) :
    u x * Xo ξ (fun y => Real.log (u y)) x = Xo ξ u x := by
  have h := mvf_log hu h0 (Complex.I • ξ x : E)
  unfold Xo
  rw [← h]; ring

end Deriv

section Square

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0)

include h1 he in
/-- The square identity for an invariant function. -/
theorem sq_identity (u : SmoothFun E M) (hu : Inv D u) (i : Fin r) (x : M) :
    2 * (Lo D.ω₀ u x * Xo (D.T.field i) u x) = nu D h1 he i x * Ga D.ω₀ e u u x +
      Xo (D.T.field i) (Ga D.ω₀ e u u) x := by
  have hcu := SFam.const u
  have hX := (sfam_Xo D h1 he hcu i).at 0
  have hLf := sfam_Lo h1 D.kahler he hcu
  have hGf := sfam_Ga h1 D.kahler he hcu hcu
  let Xu : SmoothFun E M := (sfam_Xo D h1 he hcu i).at 0
  let Lu : SmoothFun E M := hLf.at 0
  let Gu : SmoothFun E M := hGf.at 0
  let u2 : SmoothFun E M := u * u
  let Xu2 : SmoothFun E M := (sfam_Xo D h1 he (SFam.const u2) i).at 0
  let Lu2 : SmoothFun E M := (sfam_Lo h1 D.kahler he (SFam.const u2)).at 0
  have md (w : SmoothFun E M) (y : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) w y :=
    w.contMDiff.mdifferentiable (by simp) y
  have a1 := Lo_Xo h1 D.kahler he (D.T.field_holomorphic i) (D.moment i) u Xu Lu (fun _ => rfl) (fun _ => rfl) x
  have a2 := Lo_Xo h1 D.kahler he (D.T.field_holomorphic i) (D.moment i) u2 Xu2 Lu2 (fun _ => rfl)
    (fun _ => rfl) x
  have b1 : ∀ y, Xu2 y = 2 * (u y * Xu y) := fun y => by
    have h := Xo_mul (D.T.field i) (md u y) (md u y)
    change Xo (D.T.field i) (fun y => u y * u y) y = 2 * (u y * Xo (D.T.field i) u y)
    rw [h]; ring
  have b2 : ∀ y, Lu2 y = 2 * (u y * Lu y) + 2 * Gu y := fun y => by
    have h := Lo_mul h1 D.kahler he u u y
    change Lo D.ω₀ (fun y => u y * u y) y = 2 * (u y * Lo D.ω₀ u y) + 2 * Ga D.ω₀ e u u y
    rw [h]; ring
  have c1 : Lo D.ω₀ Xu2 x = 2 * (u x * Lo D.ω₀ Xu x + Xu x * Lo D.ω₀ u x + 2 * Ga D.ω₀ e u Xu x) := by
    have h3 : (Xu2 : M → ℝ) = fun y => (u * Xu) y + (u * Xu) y := funext fun y => by
      rw [b1]; change _ = u y * Xu y + u y * Xu y; ring
    rw [h3, Lo_add D h1 he (u * Xu) (u * Xu)]
    have h4 : Lo D.ω₀ (u * Xu : SmoothFun E M) x = _ := Lo_mul h1 D.kahler he u Xu x
    rw [h4]; ring
  have c2 : Xo (D.T.field i) Lu2 x = 2 * (u x * Xo (D.T.field i) Lu x + Lu x * Xo (D.T.field i) u x) +
      2 * Xo (D.T.field i) Gu x := by
    have XS (a b : SmoothFun E M) : Xo (D.T.field i) (a + b : SmoothFun E M) x =
        Xo (D.T.field i) a x + Xo (D.T.field i) b x := Xo_add (D.T.field i) (md a x) (md b x)
    have h3 : Lu2 = (u * Lu + u * Lu) + (Gu + Gu) := ContMDiffMap.ext fun y => by
      rw [b2]; change _ = u y * Lu y + u y * Lu y + (Gu y + Gu y); ring
    rw [h3, XS, XS, XS]
    have h4 : Xo (D.T.field i) (u * Lu : SmoothFun E M) x = _ := Xo_mul (D.T.field i) (md u x) (md Lu x)
    rw [h4]; ring
  have d1 : Ga D.ω₀ e u Xu x = Lo D.ω₀ u x * Xo (D.T.field i) u x := by
    rw [Ga_comm]
    exact Ga_Xo_inv h1 D.kahler he (D.T.field_holomorphic i) (inv_field D hu i) Xu u (fun _ => rfl) x
  have e1 : Lo D.ω₀ u2 x = 2 * (u x * Lo D.ω₀ u x) + 2 * Ga D.ω₀ e u u x := b2 x
  have e2 : Xu x = Xo (D.T.field i) u x := rfl
  have e3 : Lu x = Lo D.ω₀ u x := rfl
  have e4 : Lo D.ω₀ (D.m i) x = nu D h1 he i x := rfl
  have e5 : Xo (D.T.field i) Gu x = Xo (D.T.field i) (Ga D.ω₀ e u u) x := rfl
  rw [c1, c2, a1, e1, d1, e2, e3, e4, e5] at a2
  linear_combination (1 / 2 : ℝ) * a2

end Square

section Ray

variable (𝒳 : Test D) (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0)
  (hrot : ∀ x l, 𝒳.pot (𝒳.point x l) = 𝒳.pot (𝒳.point x (‖l‖ : ℂ)))

/-- The logarithm of the determinant along the ray. -/
def psiF (e : E) : ℝ → M → ℝ := fun s x => Real.log (rhoF 𝒳 s x) + Real.log (kapF 𝒳 e s x)

include h1 he in
theorem dt_Xo {p : ℝ → M → ℝ} (hp : SFam E p) (i : Fin r) (s : ℝ) (x : M) :
    dt (fun s x => Xo (D.T.field i) (p s) x) s x = Xo (D.T.field i) (dt p s) x := by
  have h2 : (fun s x => Xo (D.T.field i) (p s) x) = fun s x => mos D p i s x - D.m i x :=
    funext fun s => funext fun x => by rw [mos]; ring
  rw [h2, dt_sub (sfam_mos D h1 he hp i) (SFam.const (D.m i)), dt_const, dt_mos D h1 he hp, sub_zero]

include hrot in
/-- The Laplacian of the moment map on the total space, in terms of the curve. -/
theorem moment_total (i : Fin r) (s : ℝ) (x : M) :
    rhoF 𝒳 s x * dt (dt (mos D 𝒳.ray i)) s x + dt (dt 𝒳.ray) s x * Lo D.ω₀ (mos D 𝒳.ray i s) x -
      2 * Ga D.ω₀ e (dt 𝒳.ray s) (dt (mos D 𝒳.ray i) s) x =
        rhoF 𝒳 s x * kapF 𝒳 e s x * (nu D h1 he i x + Xo (D.T.field i) (psiF 𝒳 e s) x) := by
  have hp := ray_fam 𝒳
  have hp1 := sfam_dt hp
  have hp2 := sfam_dt hp1
  have hr := rho_pos 𝒳 h1 he hrot
  have hk := kap_pos 𝒳 h1 he hrot
  have hrf := sfam_rho 𝒳 h1 he
  have hkf := sfam_kap 𝒳 h1 he hrot
  have hG := sfam_Ga h1 D.kahler he hp1 hp1
  have hL := sfam_Lo h1 D.kahler he hp
  have i1 := inv_dt D (ray_inv 𝒳) s
  have hd1 : dt (mos D 𝒳.ray i) = fun s x => Xo (D.T.field i) (dt 𝒳.ray s) x :=
    funext fun s => funext fun x => dt_mos D h1 he hp i s x
  have hsq := sq_identity h1 he (hp1.at s) i1 i x
  have hX1 := sfam_Xo D h1 he hp1 i
  have hG1 : Ga D.ω₀ e (dt 𝒳.ray s) (fun x => Xo (D.T.field i) (dt 𝒳.ray s) x) x =
      Lo D.ω₀ (dt 𝒳.ray s) x * Xo (D.T.field i) (dt 𝒳.ray s) x := by
    rw [Ga_comm]
    exact Ga_Xo_inv h1 D.kahler he (D.T.field_holomorphic i) (u := hp1.at s) (inv_field D i1 i) (hX1.at s)
      (hp1.at s) (fun _ => rfl) x
  -- the derivation of the logarithm of the determinant
  have hdet : (fun y => rhoF 𝒳 s y * kapF 𝒳 e s y) = fun y => rhoF 𝒳 s y * dt (dt 𝒳.ray) s y +
      (-1 : ℝ) * Ga D.ω₀ e (dt 𝒳.ray s) (dt 𝒳.ray s) y := funext fun y => by
    rw [rho_kap 𝒳 h1 he hrot]; ring
  have k1 := Xo_mul (D.T.field i) (hrf.mdiff s x) (hkf.mdiff s x)
  have k2 := Xo_add (D.T.field i) ((hrf.mul hp2).mdiff s x) (((SFam.cst (-1)).mul hG).mdiff s x)
  have k3 := Xo_mul (D.T.field i) (hrf.mdiff s x) (hp2.mdiff s x)
  have k4 := Xo_mul (D.T.field i) ((SFam.cst (N := M) (F := E) (-1)).mdiff s x) (hG.mdiff s x)
  have k5 := Xo_cst (D.T.field i) (-1) x
  have k6 := Xo_log (D.T.field i) (hrf.mdiff s x) (hr s x).ne'
  have k7 := Xo_log (D.T.field i) (hkf.mdiff s x) (hk s x).ne'
  have k8 := Xo_add (D.T.field i) ((hrf.log fun s x => (hr s x).ne').mdiff s x)
    ((hkf.log fun s x => (hk s x).ne').mdiff s x)
  have k9 : Xo (D.T.field i) (rhoF 𝒳 s) x = Xo (D.T.field i) (fun y => Lo D.ω₀ (𝒳.ray s) y) x := by
    refine (Xo_add (D.T.field i) (u := fun _ => 1) mdifferentiableAt_const (hL.mdiff s x)).trans ?_
    rw [Xo_cst, zero_add]
  rw [hdet, k2, k3, k4, k5] at k1
  have hrk := rho_kap 𝒳 h1 he hrot s x
  have hLm := Lo_mos D h1 he hp s i x
  have hpsi : Xo (D.T.field i) (psiF 𝒳 e s) x = _ := k8
  have hrh : rhos D 𝒳.ray s x = rhoF 𝒳 s x := rfl
  rw [hd1, dt_Xo h1 he hp1, hG1, hLm, hpsi, hrh, ← k9]
  simp only [SFam.coe_at] at hsq
  linear_combination (-1 : ℝ) * hsq + k1 - kapF 𝒳 e s x * k6 - rhoF 𝒳 s x * k7 - nu D h1 he i x * hrk

include hrot in
theorem mom_rot (i : Fin r) (x : M) (w : ℂ) :
    𝒳.mom i (𝒳.point x (Complex.exp w)) = mos D 𝒳.ray i w.re x := by
  rw [← mom_eq_mos, ← 𝒳.mom_slice, ← 𝒳.mom_slice]
  have h : 𝒳.slice (Complex.exp w) = 𝒳.slice (Real.exp w.re : ℂ) := ContMDiffMap.ext fun y => by
    refine (hrot y _).trans ?_
    rw [Complex.norm_exp]; rfl
  rw [h]

/-- The density on the total space in the formula of Lahdili. -/
def RY (v q : (Fin r → ℝ) → ℝ) (y : 𝒳.Y) : ℝ :=
  q (fun i => 𝒳.mom i y) - scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y +
    laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y

/-- The integrand of the second derivative. -/
def KK (e : E) (f g : (Fin r → ℝ) → ℝ) : ℝ → M → ℝ := fun s x =>
  rhoF 𝒳 s x * kapF 𝒳 e s x * wt D g 𝒳.ray s x - wt D f 𝒳.ray s x * (Rf D h1 he x * dt (dt 𝒳.ray) s x -
    2 * Real.pi * (rhoF 𝒳 s x * dt (dt (psiF 𝒳 e)) s x + dt (dt 𝒳.ray) s x * Lo D.ω₀ (psiF 𝒳 e s) x -
      2 * Ga D.ω₀ e (dt (psiF 𝒳 e) s) (dt 𝒳.ray s) x)) +
    2 * Real.pi * (rhoF 𝒳 s x * kapF 𝒳 e s x * bb D h1 he f 𝒳.ray s x +
      kapF 𝒳 e s x * Ga D.ω₀ e (wt D f 𝒳.ray s) (psiF 𝒳 e s) x)

variable (hV : FirstVariation D) {v q f g : (Fin r → ℝ) → ℝ} {O O' : Set (Fin r → ℝ)}

include hrot hV in
/-- The density on the total space in terms of the curve. -/
theorem density_total (hf : ContDiff ℝ ∞ f)
    (hO : IsOpen O) (hsub : D.polytope ⊆ O) (hfv : Set.EqOn f v O) (hv : ContDiffOn ℝ ∞ v O)
    (hsub' : D.polytope ⊆ O') (hgq : Set.EqOn g q O') (w : ℂ) (x : M) :
    rhoF 𝒳 w.re x * kapF 𝒳 e w.re x * RY 𝒳 v q (𝒳.point x (Complex.exp w)) = KK 𝒳 h1 he e f g w.re x := by
  set s := w.re with hsd
  have hp := ray_fam 𝒳
  have hr := rho_pos 𝒳 h1 he hrot
  have hk := kap_pos 𝒳 h1 he hrot
  have hpsi : SFam E (psiF 𝒳 e) := ((sfam_rho 𝒳 h1 he).log fun s x => (hr s x).ne').add
    ((sfam_kap 𝒳 h1 he hrot).log fun s x => (hk s x).ne')
  have hmem : ∀ y, (fun i => 𝒳.mom i y) ∈ O := fun y => hsub (𝒳.mom_mem hV y)
  let W : SmoothFun (E × ℂ) 𝒳.Y := ⟨fun y => v fun i => 𝒳.mom i y,
    𝒳.contMDiff_weight hV ⟨O, hO, hsub, hv⟩⟩
  set y := 𝒳.point x (Complex.exp w) with hy
  have h2 := scalV_eq 𝒳.kahler (ξ := 𝒳.field) (m := 𝒳.mom) 𝒳.moment hO hv hmem W (fun _ => rfl) y
  have hmy : (fun i => 𝒳.mom i y) = fun i => mos D 𝒳.ray i s x := funext fun i => mom_rot 𝒳 hrot i x w
  have hm2 : (fun i => mos D 𝒳.ray i s x) ∈ O := by rw [← hmy]; exact hmem y
  have hm3 : (fun i => mos D 𝒳.ray i s x) ∈ O' := hsub' (mos_mem 𝒳 hV s x)
  have hpar (i : Fin r) : par i v (fun i => 𝒳.mom i y) = wt D (par i f) 𝒳.ray s x := by
    rw [hmy]; exact (pd_congr hO hfv _ hm2).symm
  have hvf : v (fun i => 𝒳.mom i y) = wt D f 𝒳.ray s x := by rw [hmy]; exact (hfv hm2).symm
  have hqg : q (fun i => 𝒳.mom i y) = wt D g 𝒳.ray s x := by rw [hmy]; exact (hgq hm3).symm
  have h3 := total_scal 𝒳 h1 he hrot w x
  have h4 (i : Fin r) := total_laplacian 𝒳 h1 he hrot (𝒳.mom i) (sfam_mos D h1 he hp i)
    (fun x w => mom_rot 𝒳 hrot i x w) w x
  have h5 (i : Fin r) := moment_total 𝒳 h1 he hrot i s x
  have h6 := Ga_wt D h1 he hp (ray_inv 𝒳) hf s (hpsi.at s) x
  rw [SFam.coe_at] at h6
  have hW : laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y = laplacian 𝒳.Ω W y := rfl
  have hsum : rhoF 𝒳 s x * kapF 𝒳 e s x * ∑ i, par i v (fun i => 𝒳.mom i y) * laplacian 𝒳.Ω (𝒳.mom i) y =
      -(2 * Real.pi * (rhoF 𝒳 s x * kapF 𝒳 e s x * bb D h1 he f 𝒳.ray s x +
        kapF 𝒳 e s x * Ga D.ω₀ e (wt D f 𝒳.ray s) (psiF 𝒳 e s) x)) := by
    rw [h6, bb, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h7 := h4 i
    rw [← hy, h5 i] at h7
    rw [hpar]
    have hrh : rhos D 𝒳.ray s x = rhoF 𝒳 s x := rfl
    rw [hrh]
    linear_combination wt D (par i f) 𝒳.ray s x * h7
  have h8 : scal 𝒳.Ω y * (rhoF 𝒳 s x * kapF 𝒳 e s x) = scal D.ω₀ x * dt (dt 𝒳.ray) s x -
      2 * Real.pi * (rhoF 𝒳 s x * dt (dt (psiF 𝒳 e)) s x + dt (dt 𝒳.ray) s x * Lo D.ω₀ (psiF 𝒳 e s) x -
        2 * Ga D.ω₀ e (dt 𝒳.ray s) (dt (psiF 𝒳 e) s) x) := h3
  have hc := Ga_comm D.ω₀ e (dt (psiF 𝒳 e) s) (dt 𝒳.ray s) x
  rw [RY, h2, hW, hvf, hqg, KK, Rf_apply, hc]
  linear_combination (-wt D f 𝒳.ray s x) * h8 - hsum

/-- The explicit part of the logarithm of the trace. -/
def cc (s : ℝ) : ℝ := Real.log (4 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2) + Real.log (2 * Real.pi)

include h1 he hV in
/-- The weighted volume of the forms of the ray. -/
theorem mass_ray (hf : ContDiff ℝ ∞ f) (hsub : D.polytope ⊆ O) (hfv : Set.EqOn f v O) (s : ℝ) :
    intDiv D.ω₀ (fun x => wt D f 𝒳.ray s x * rhoF 𝒳 s x) = intDiv D.ω₀ fun x => v fun i => D.m i x := by
  let p : ℝ → M → ℝ := fun t x => t * 𝒳.ray s x
  have hp : SFam E p := by
    have h2 : SFam E fun (t : ℝ) (_ : M) => t := contMDiff_fst
    exact h2.mul (SFam.const ((ray_fam 𝒳).at s))
  have hi : ∀ t, Inv D (p t) := fun t a x => by
    change t * 𝒳.ray s (D.T.real a x) = t * 𝒳.ray s x
    rw [ray_inv 𝒳 s a x]
  have h2 := mass_const D h1 he hp hi hf 1 0
  have hp1 : p 1 = 𝒳.ray s := funext fun x => one_mul _
  have hp0 : p 0 = fun _ => 0 := funext fun x => zero_mul _
  have hL0 (x : M) : Lo D.ω₀ (fun _ => (0 : ℝ)) x = 0 := by
    have h3 := laplacian_one h1 D.kahler (0 : SmoothFun E M) x e
    have h4 : (realIDelDelBar E (0 : SmoothFun E M)).eval₂ x e (Complex.I • e : E) = 0 := by
      rw [map_zero]
      have h5 := SmoothForm.eval₂_smul (0 : ℝ) (0 : SmoothTwoForm 𝓘(ℝ, E) M) x e (Complex.I • e : E)
      rw [zero_smul] at h5
      exact h5.trans (zero_smul ℝ _)
    rw [h4, mul_zero, neg_zero] at h3
    have h5 := (mul_eq_zero.1 h3).resolve_right (kahler_pos_push D.kahler x he).ne'
    have h6 : laplacian D.ω₀ (fun _ => (0 : ℝ)) x = 0 := h5
    rw [Lo, h6]; ring
  have e1 : (fun x => wt D f p 1 x * rhos D p 1 x) = fun x => wt D f 𝒳.ray s x * rhoF 𝒳 s x :=
    funext fun x => by simp only [wt, mos, rhos, hp1]; rfl
  have e0 : (fun x => wt D f p 0 x * rhos D p 0 x) = fun x => v fun i => D.m i x := funext fun x => by
    simp only [wt, mos, rhos, hp0, hL0, Xo_cst, add_zero, mul_one]
    exact hfv (hsub ⟨x, rfl⟩)
  rw [← e1, h2, e0]

include hrot h1 he hV in
/-- The modified energy along the ray. -/
theorem modified_eq (hf : ContDiff ℝ ∞ f) (hsub : D.polytope ⊆ O) (hfv : Set.EqOn f v O)
    {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) (s : ℝ) :
    𝒳.modifiedMabuchi v q P s = (2 * Real.pi)⁻¹ * D.mabuchi v q (P s).1 +
      intDiv D.ω₀ (fun x => Real.log (kapF 𝒳 e s x) * (wt D f 𝒳.ray s x * rhoF 𝒳 s x)) -
        cc s * intDiv D.ω₀ fun x => v fun i => D.m i x := by
  have hk := kap_pos 𝒳 h1 he hrot
  have hkf := (sfam_kap 𝒳 h1 he hrot).log fun s x => (hk s x).ne'
  have hw := sfam_wt D h1 he (ray_fam 𝒳) hf
  have hr := sfam_rho 𝒳 h1 he
  unfold Test.modifiedMabuchi
  rw [hP.val_eq, intDiv_slice 𝒳 h1 he, ← mass_ray 𝒳 h1 he hV hf hsub hfv s, ← intDiv_cmul]
  have h2 : (fun x => rhoF 𝒳 s x * (Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ))) *
      v (D.mom (𝒳.slice (Real.exp s : ℂ)) x))) = fun x => cc s * (wt D f 𝒳.ray s x * rhoF 𝒳 s x) -
        Real.log (kapF 𝒳 e s x) * (wt D f 𝒳.ray s x * rhoF 𝒳 s x) := funext fun x => by
    have h3 : D.mom (𝒳.slice (Real.exp s : ℂ)) x = fun i => mos D 𝒳.ray i s x :=
      funext fun i => by rw [𝒳.mom_slice, mom_eq_mos]
    have h4 : v (fun i => mos D 𝒳.ray i s x) = wt D f 𝒳.ray s x := (hfv (hsub (mos_mem 𝒳 hV s x))).symm
    rw [h3, h4, total_trace 𝒳 h1 he hrot, cc]; ring
  rw [h2, intDiv_sub' D.ω₀ (f := fun x => cc s * (wt D f 𝒳.ray s x * rhoF 𝒳 s x))
    (continuous_const.mul ((hw.mul hr).slice_cont s)) ((hkf.mul (hw.mul hr)).slice_cont s)]
  ring

theorem hasDerivAt_cc (s : ℝ) : HasDerivAt cc (2 - 4 * Real.exp (2 * s) / (1 + Real.exp (2 * s))) s := by
  have h2 : cc = fun s => Real.log 4 + 2 * s - 2 * Real.log (1 + Real.exp (2 * s)) + Real.log (2 * Real.pi) :=
    funext fun s => by
      have h3 : (0 : ℝ) < 1 + Real.exp (2 * s) := by positivity
      rw [cc, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow]
      push_cast; ring
  have h3 : (1 : ℝ) + Real.exp (2 * s) ≠ 0 := by positivity
  have h4 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * s) * 2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).exp
  have h5 := ((h4.const_add 1).log h3).const_mul 2
  have h6 := ((((hasDerivAt_id s).const_mul 2).const_add (Real.log 4)).sub h5).add_const (Real.log (2 * Real.pi))
  rw [h2]
  refine h6.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_cc' (s : ℝ) :
    HasDerivAt (fun s => 2 - 4 * Real.exp (2 * s) / (1 + Real.exp (2 * s)))
      (-(8 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2)) s := by
  have h3 : (1 : ℝ) + Real.exp (2 * s) ≠ 0 := by positivity
  have h4 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * s) * 2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).exp
  have h5 := ((h4.const_mul 4).div (h4.const_add 1) h3).const_sub 2
  refine h5.congr_deriv ?_
  field_simp
  ring

include hrot in
theorem sfam_GG (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : SFam E (GG 𝒳 h1 he f g) := by
  have hp := ray_fam 𝒳
  have hr := sfam_rho 𝒳 h1 he
  have hw := sfam_wt D h1 he hp hf
  have hlam := hr.log fun s x => (rho_pos 𝒳 h1 he hrot s x).ne'
  exact (sfam_dt hp).mul (((sfam_wt D h1 he hp hg).mul hr).sub (((hw.mul ((SFam.const (Rf D h1 he)).sub
    ((SFam.cst (2 * Real.pi)).mul (sfam_Lo h1 D.kahler he hlam)))).sub
      ((SFam.cst (2 * Real.pi)).mul (sfam_Lo h1 D.kahler he hw))).sub
        ((SFam.cst (2 * Real.pi)).mul (sfam_SS D h1 he hp hf))))

include hrot h1 he hV in
/-- The modified energy is smooth along the ray, with the density of the formula as second derivative. -/
theorem modified_second (hvP : D.IsPosWeight v) (hqP : D.IsWeight q) {P : ℝ → D.Pot}
    (hP : 𝒳.IsSmoothRay P) : ContDiff ℝ ∞ (𝒳.modifiedMabuchi v q P) ∧
      ∀ s, deriv (deriv (𝒳.modifiedMabuchi v q P)) s = (2 * Real.pi)⁻¹ * intDiv D.ω₀ (fun x =>
        rhoF 𝒳 s x * kapF 𝒳 e s x * RY 𝒳 v q (𝒳.point x (Real.exp s : ℂ))) +
          8 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 * intDiv D.ω₀ fun x => v fun i => D.m i x := by
  obtain ⟨f, hf, O, hO, hsub, hfv, hv⟩ := exists_global_weight D hvP.1
  obtain ⟨g, hg, O', hO', hsub', hgq, hq⟩ := exists_global_weight D hqP
  have hp := ray_fam 𝒳
  have hr0 := rho_pos 𝒳 h1 he hrot
  have hk0 := kap_pos 𝒳 h1 he hrot
  have hr := sfam_rho 𝒳 h1 he
  have hk := sfam_kap 𝒳 h1 he hrot
  have hw := sfam_wt D h1 he hp hf
  have hC : SFam E fun s x => Real.log (kapF 𝒳 e s x) * (wt D f 𝒳.ray s x * rhoF 𝒳 s x) :=
    (hk.log fun s x => (hk0 s x).ne').mul (hw.mul hr)
  have hGG := sfam_GG 𝒳 h1 he hrot hf hg
  have cC := contDiff_intDiv D.ω₀ hC
  have cG := contDiff_intDiv D.ω₀ hGG
  set V := intDiv D.ω₀ fun x => v fun i => D.m i x with hVd
  let C : ℝ → ℝ := fun s => intDiv D.ω₀ fun x => Real.log (kapF 𝒳 e s x) * (wt D f 𝒳.ray s x * rhoF 𝒳 s x)
  have hd (s : ℝ) : HasDerivAt (𝒳.modifiedMabuchi v q P) ((2 * Real.pi)⁻¹ * intDiv D.ω₀ (GG 𝒳 h1 he f g s) +
      deriv C s - (2 - 4 * Real.exp (2 * s) / (1 + Real.exp (2 * s))) * V) s := by
    have h2 : 𝒳.modifiedMabuchi v q P = fun s => (2 * Real.pi)⁻¹ * D.mabuchi v q (P s).1 + C s - cc s * V :=
      funext fun s => modified_eq 𝒳 h1 he hrot hV hf hsub hfv hP s
    rw [h2]
    exact (((hasDerivAt_mabuchi 𝒳 h1 he hr0 hV hvP hqP hf hO hsub hfv hv hsub' hgq hP s).const_mul _).add
      ((cC.differentiable (by simp)) s).hasDerivAt).sub ((hasDerivAt_cc s).mul_const V)
  have hd' : deriv (𝒳.modifiedMabuchi v q P) = fun s => (2 * Real.pi)⁻¹ * intDiv D.ω₀ (GG 𝒳 h1 he f g s) +
      deriv C s - (2 - 4 * Real.exp (2 * s) / (1 + Real.exp (2 * s))) * V := funext fun s => (hd s).deriv
  have cC' : ContDiff ℝ ∞ (deriv C) := (contDiff_infty_iff_deriv.1 cC).2
  have cE : ContDiff ℝ ∞ fun s : ℝ => 2 - 4 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) := by
    have h3 : ContDiff ℝ ∞ fun s : ℝ => Real.exp (2 * s) := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.sub ((contDiff_const.mul h3).div (contDiff_const.add h3) fun s => by positivity)
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, ?_⟩, fun s => ?_⟩
  · rw [hd']
    exact ((contDiff_const.mul cG).add cC').sub (cE.mul contDiff_const)
  · have h5 := (((cG.differentiable (by simp)) s).hasDerivAt.const_mul (2 * Real.pi)⁻¹).add
      ((cC'.differentiable (by simp)) s).hasDerivAt
    have h6 := h5.sub ((hasDerivAt_cc' s).mul_const V)
    rw [hd', show deriv (fun s => (2 * Real.pi)⁻¹ * intDiv D.ω₀ (GG 𝒳 h1 he f g s) +
      deriv C s - (2 - 4 * Real.exp (2 * s) / (1 + Real.exp (2 * s))) * V) s = _ from h6.deriv]
    have h7 := second_variation h1 D.kahler he (Rf D h1 he) hp hr hk hw (sfam_wt D h1 he hp hg)
      (sfam_bb D h1 he hp hf) (sfam_SS D h1 he hp hf) hr0 hk0 (dt_rhos D h1 he hp)
      (rhos_dt_wt D h1 he hp (ray_inv 𝒳) hf) (rhos_dt_wt D h1 he hp (ray_inv 𝒳) hg)
      (fact4 D h1 he hp (ray_inv 𝒳) hf) (fact5 D h1 he hp (ray_inv 𝒳) hr0 hf)
      (fact6 D h1 he hp (ray_inv 𝒳) hf) (rho_kap 𝒳 h1 he hrot) s
    have h8 : (fun x => rhoF 𝒳 s x * kapF 𝒳 e s x * RY 𝒳 v q (𝒳.point x (Real.exp s : ℂ))) =
        KK 𝒳 h1 he e f g s := funext fun x => by
      have h := density_total 𝒳 h1 he hrot hV hf hO hsub hfv hv hsub' hgq (s : ℂ) x
      rw [← Complex.ofReal_exp, Complex.ofReal_re] at h
      exact h
    have h9 : (2 * Real.pi)⁻¹ * deriv (fun s => intDiv D.ω₀ (GG 𝒳 h1 he f g s)) s + deriv (deriv C) s =
        (2 * Real.pi)⁻¹ * intDiv D.ω₀ (KK 𝒳 h1 he e f g s) := h7
    rw [h8, ← h9]
    ring

end Ray

end WeightedYTD.Push
