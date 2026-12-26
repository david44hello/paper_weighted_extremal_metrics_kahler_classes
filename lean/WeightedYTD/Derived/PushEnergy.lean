/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushFacts
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Tools for the weighted energy on curves: families of invariant potentials

Moment maps and weights along a smooth family of invariant functions, with weights that are smooth on
the whole space.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} (D : KahlerTorus E M r)

/-- Invariance under the compact torus. -/
def Inv (u : M → ℝ) : Prop := ∀ a x, u (D.T.real a x) = u x

/-- An invariant function is constant along the fields. -/
theorem inv_field {u : SmoothFun E M} (hu : Inv D u) (i : Fin r) (x : M) :
    mvfderiv 𝓘(ℝ, E) u x (D.T.field i x) = 0 := by
  let c : ℝ → M := fun a => D.T.real (Pi.single i a) x
  have hc0 : c 0 = x := by
    change D.T.act (fun j => ((Pi.single i (0 : ℝ) : Fin r → ℝ) j : ℂ)) x = x
    rw [show (fun j => ((Pi.single i (0 : ℝ) : Fin r → ℝ) j : ℂ)) = 0 from funext fun j => by simp]
    exact D.T.act_zero x
  have hc := D.T.mdifferentiableAt_curve i x
  have h1 := mvfderiv_comp_apply (0 : ℝ) (u.contMDiff.mdifferentiable (by simp) (c 0)) hc (1 : ℝ)
  have h2 : (u : M → ℝ) ∘ c = fun _ => u x := funext fun a => hu _ x
  have h3 : mvfderiv 𝓘(ℝ, ℝ) ((u : M → ℝ) ∘ c) (0 : ℝ) (1 : ℝ) = 0 := by
    rw [h2, mvfderiv_const]; rfl
  have h4 : ∀ (y : M) (_ : y = x) (v : E), mvfderiv 𝓘(ℝ, E) u y v = mvfderiv 𝓘(ℝ, E) u x v := by
    rintro _ rfl v; rfl
  exact (h4 _ hc0 _).symm.trans (h1.symm.trans h3)

theorem inv_dt {p : ℝ → M → ℝ} (hp : ∀ s, Inv D (p s)) (s : ℝ) : Inv D (dt p s) := fun a x => by
  unfold dt
  congr 1
  exact funext fun b => hp b a x

variable [T2Space M]

/-- The moment map of a family. -/
def mos (p : ℝ → M → ℝ) (i : Fin r) : ℝ → M → ℝ := fun s x => D.m i x + Xo (D.T.field i) (p s) x

/-- The density of a family. -/
def rhos (p : ℝ → M → ℝ) : ℝ → M → ℝ := fun s x => 1 + Lo D.ω₀ (p s) x

/-- A weight along a family. -/
def wt (f : (Fin r → ℝ) → ℝ) (p : ℝ → M → ℝ) : ℝ → M → ℝ := fun s x => f fun i => mos D p i s x

section Facts

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) {p : ℝ → M → ℝ} (hp : SFam E p)
  (hi : ∀ s, Inv D (p s)) {f : (Fin r → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)

include h1 he in
omit [T2Space M] in
theorem Xo_eq [T2Space M] (i : Fin r) (u : SmoothFun E M) (x : M) :
    Xo (D.T.field i) u x = Ga D.ω₀ e (D.m i) u x :=
  (Ga_moment h1 D.kahler he (D.moment i) u x).symm

include h1 he hp in
theorem sfam_mos (i : Fin r) : SFam E (mos D p i) :=
  ((SFam.const (D.m i)).add (sfam_Ga h1 D.kahler he (SFam.const (D.m i)) hp)).congr fun s x => by
    rw [mos, ← SFam.coe_at hp s, Xo_eq D h1 he]

include h1 he hp in
theorem sfam_Xo (i : Fin r) : SFam E fun s => Xo (D.T.field i) (p s) :=
  (sfam_Ga h1 D.kahler he (SFam.const (D.m i)) hp).congr fun s x => Xo_eq D h1 he i (hp.at s) x

include h1 he hp in
theorem sfam_rhos : SFam E (rhos D p) := (SFam.cst 1).add (sfam_Lo h1 D.kahler he hp)

include h1 he hp in
theorem dt_mos (i : Fin r) (s : ℝ) (x : M) : dt (mos D p i) s x = Xo (D.T.field i) (dt p s) x := by
  have h2 : mos D p i = fun s x => D.m i x + Ga D.ω₀ e (D.m i) (p s) x := funext fun s => funext fun x => by
    rw [mos, ← SFam.coe_at hp s, Xo_eq D h1 he]
  rw [h2, dt_add (SFam.const (D.m i)) (sfam_Ga h1 D.kahler he (SFam.const (D.m i)) hp), dt_const,
    dt_Ga h1 D.kahler he (SFam.const (D.m i)) hp]
  have h3 : Ga D.ω₀ e (dt (fun _ x => D.m i x) s) (p s) x = 0 := by
    have : dt (fun (_ : ℝ) x => D.m i x) s = fun _ => 0 := funext fun x => dt_const _ s x
    rw [this]
    unfold Ga
    have h4 (v : E) : mvfderiv 𝓘(ℝ, E) (fun _ : M => (0 : ℝ)) x v = 0 := by
      rw [mvfderiv_const]; rfl
    rw [h4, h4]; simp
  rw [h3, ← SFam.coe_at (sfam_dt hp) s, Xo_eq D h1 he]
  ring

include h1 he hp in
theorem dt_rhos (s : ℝ) (x : M) : dt (rhos D p) s x = Lo D.ω₀ (dt p s) x := by
  unfold rhos
  rw [dt_add (SFam.cst 1) (sfam_Lo h1 D.kahler he hp), dt_const (fun _ => 1), dt_Lo h1 D.kahler he hp, zero_add]

include h1 he hp hi in
theorem Ga_mos (i : Fin r) (s : ℝ) (g : SmoothFun E M) (x : M) :
    Ga D.ω₀ e (mos D p i s) g x = rhos D p s x * Xo (D.T.field i) g x := by
  have hX := sfam_Xo D h1 he hp i
  have h2 : Ga D.ω₀ e (mos D p i s) g x = Ga D.ω₀ e (D.m i) g x + Ga D.ω₀ e (hX.at s) g x :=
    Ga_add_left D.ω₀ e g ((D.m i).contMDiff.mdifferentiable (by simp) x) (hX.mdiff s x)
  rw [h2, ← Xo_eq D h1 he, Ga_Xo_inv h1 D.kahler he (D.T.field_holomorphic i) (u := hp.at s)
    (inv_field D (u := hp.at s) (hi s) i) (hX.at s) g (fun _ => rfl) x, SFam.coe_at, rhos]
  ring

include h1 he hp hf in
theorem sfam_wt : SFam E (wt D f p) := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin r → ℝ) ∞ fun q : ℝ × M => fun i => mos D p i q.1 q.2 :=
    contMDiff_pi_module_iff.mpr fun i => sfam_mos D h1 he hp i
  exact hf.contMDiff.comp h2

include h1 he hp hf in
theorem dt_wt (s : ℝ) (x : M) : dt (wt D f p) s x =
    ∑ i, wt D (par i f) p s x * Xo (D.T.field i) (dt p s) x := by
  have h2 : HasDerivAt (fun a i => mos D p i a x) (fun i => Xo (D.T.field i) (dt p s) x) s :=
    hasDerivAt_pi.2 fun i => by
      rw [← dt_mos D h1 he hp]; exact hasDerivAt_dt (sfam_mos D h1 he hp i) s x
  have h3 := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h2
  exact h3.deriv.trans (fderiv_eq_sum (O := Set.univ) _ _)

include h1 he hp hf in
theorem mvf_wt (s : ℝ) (x : M) (w : E) : mvfderiv 𝓘(ℝ, E) (wt D f p s) x w =
    ∑ i, wt D (par i f) p s x * mvfderiv 𝓘(ℝ, E) (mos D p i s) x w := by
  have hw := sfam_wt D h1 he hp hf
  have hm := fun i => sfam_mos D h1 he hp i
  have hx : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x := extChartAt_to_inv x
  have h2 := pd_weight (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x) isOpen_univ hf.contDiffOn
    (fun i => contDiffOn_inChart ((hm i).at s) x) (fun _ _ => Set.mem_univ _) w (mem_extChartAt_target x)
  have h3 := mvf_self (hw.at s) x w
  refine h3.symm.trans (h2.trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 := mvf_self ((hm i).at s) x w
  refine congrArg₂ (· * ·) ?_ h4
  exact congrArg (fun y => par i f fun i => mos D p i s y) hx

include h1 he hp hf in
theorem Ga_wt' (s : ℝ) (g : M → ℝ) (x : M) : Ga D.ω₀ e (wt D f p s) g x =
    ∑ i, wt D (par i f) p s x * Ga D.ω₀ e (mos D p i s) g x := by
  unfold Ga
  rw [mvf_wt D h1 he hp hf, mvf_wt D h1 he hp hf, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

include h1 he hp hi hf in
theorem Ga_wt (s : ℝ) (g : SmoothFun E M) (x : M) : Ga D.ω₀ e (wt D f p s) g x =
    rhos D p s x * ∑ i, wt D (par i f) p s x * Xo (D.T.field i) g x := by
  rw [Ga_wt' D h1 he hp hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Ga_mos D h1 he hp hi]; ring

include h1 he hp hi hf in
theorem rhos_dt_wt (s : ℝ) (x : M) :
    rhos D p s x * dt (wt D f p) s x = Ga D.ω₀ e (wt D f p s) (dt p s) x := by
  rw [dt_wt D h1 he hp hf]
  exact (Ga_wt D h1 he hp hi hf s ((sfam_dt hp).at s) x).symm

theorem par_contDiff (hf : ContDiff ℝ ∞ f) (i : Fin r) : ContDiff ℝ ∞ (par i f) :=
  contDiffOn_univ.1 (par_smooth isOpen_univ hf.contDiffOn i)

include h1 he hp hi hf in
/-- The weighted volume does not change. -/
theorem mass_const [CompactSpace M] (s t : ℝ) :
    intDiv D.ω₀ (fun x => wt D f p s x * rhos D p s x) = intDiv D.ω₀ fun x => wt D f p t x * rhos D p t x := by
  have hw := sfam_wt D h1 he hp hf
  have hr := sfam_rhos D h1 he hp
  have h2 : ∀ s, HasDerivAt (fun s => intDiv D.ω₀ fun x => wt D f p s x * rhos D p s x) 0 s := fun s => by
    have h3 := hasDerivAt_intDiv D.ω₀ (hw.mul hr) s
    have h4 : dt (fun s x => wt D f p s x * rhos D p s x) s =
        fun x => wt D f p s x * Lo D.ω₀ (dt p s) x + Ga D.ω₀ e (wt D f p s) (dt p s) x := funext fun x => by
      rw [dt_mul hw hr, dt_rhos D h1 he hp, ← rhos_dt_wt D h1 he hp hi hf]; ring
    rw [h4, stokes_fam h1 D.kahler he hw (sfam_dt hp)] at h3
    exact h3
  exact is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) s t

end Facts

section Second

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) {p : ℝ → M → ℝ} (hp : SFam E p)
  (hi : ∀ s, Inv D (p s)) (hr0 : ∀ s x, 0 < rhos D p s x) {f : (Fin r → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)

/-- The function `dd^c m_i / ω`. -/
def nu (i : Fin r) : SmoothFun E M := (sfam_Lo h1 D.kahler he (SFam.const (D.m i))).at 0

/-- The scalar curvature of `ω` as a smooth function. -/
def Rf : SmoothFun E M :=
  (sfam_of_rep (F := E) (f := fun _ x => scal D.ω₀ x) fun x₀ => by
    have hO := isOpen_dom (F := E) x₀
    have hO2 := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀
    have hW := dens_smooth D.ω₀ e x₀
    have h0 : ∀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target, dens D.ω₀ e x₀ y ≠ 0 := fun y hy =>
      (dens_pos D.kahler he x₀ hy).ne'
    have hl := hW.log h0
    have h2 : ContDiffOn ℝ ∞ (fun z => -lap e (fun w => Real.log (dens D.ω₀ e x₀ w)) z / dens D.ω₀ e x₀ z)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      (((smooth_pd hO2 (smooth_pd hO2 hl _) _).add (smooth_pd hO2 (smooth_pd hO2 hl _) _)).neg).div hW h0
    refine (h2.comp contDiffOn_snd fun (q : ℝ × E) (hq : q ∈ dom E x₀) => hq.2).congr fun q hq => ?_
    exact eq_div_of_mul_eq (h0 _ hq.2) (scal_chart h1 D.kahler he x₀ hq.2)).at 0

theorem Rf_apply (x : M) : Rf D h1 he x = scal D.ω₀ x := rfl

/-- The weighted sum of the functions `dd^c m_i / ω`. -/
def bb (f : (Fin r → ℝ) → ℝ) (p : ℝ → M → ℝ) : ℝ → M → ℝ :=
  fun s x => ∑ i, wt D (par i f) p s x * nu D h1 he i x

/-- The weighted sum of the Laplacians of the moment maps. -/
def SS (f : (Fin r → ℝ) → ℝ) (p : ℝ → M → ℝ) : ℝ → M → ℝ :=
  fun s x => ∑ i, wt D (par i f) p s x * Lo D.ω₀ (mos D p i s) x

include hp hf in
theorem sfam_bb : SFam E (bb D h1 he f p) :=
  SFam.sum _ fun i => (sfam_wt D h1 he hp (par_contDiff hf i)).mul (SFam.const (nu D h1 he i))

include h1 he hp hf in
theorem sfam_SS : SFam E (SS D f p) :=
  SFam.sum _ fun i => (sfam_wt D h1 he hp (par_contDiff hf i)).mul (sfam_Lo h1 D.kahler he (sfam_mos D h1 he hp i))

theorem mvf_sum {ι : Type*} (t : Finset ι) {u : ι → M → ℝ} {x : M}
    (hu : ∀ i, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u i) x) (w : E) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ t, u i y) x ∧
      mvfderiv 𝓘(ℝ, E) (fun y => ∑ i ∈ t, u i y) x w = ∑ i ∈ t, mvfderiv 𝓘(ℝ, E) (u i) x w := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, by rw [mvfderiv_const]; rfl⟩
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(hu a).add ih.1, (mvf_add (hu a) ih.1 w).trans (by rw [ih.2])⟩

theorem mvf_log {u : M → ℝ} {x : M} (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x) (h0 : u x ≠ 0) (w : E) :
    u x * mvfderiv 𝓘(ℝ, E) (fun y => Real.log (u y)) x w = mvfderiv 𝓘(ℝ, E) u x w := by
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.log (u x) :=
    (Real.differentiableAt_log h0).mdifferentiableAt
  have h2 := mvfderiv_comp_apply x hl hu w
  have h3 : mvfderiv 𝓘(ℝ, ℝ) Real.log (u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x w) =
      (u x)⁻¹ * mvfderiv 𝓘(ℝ, E) u x w := by
    rw [mvfderiv_eq_fderiv, (Real.hasDerivAt_log h0).hasFDerivAt.fderiv]
    exact mul_comm _ _
  have h4 : mvfderiv 𝓘(ℝ, E) (fun y => Real.log (u y)) x w = (u x)⁻¹ * mvfderiv 𝓘(ℝ, E) u x w := h2.trans h3
  rw [h4, mul_inv_cancel_left₀ h0]

include h1 he in
theorem Lo_add (u g : SmoothFun E M) (x : M) :
    Lo D.ω₀ (fun y => u y + g y) x = Lo D.ω₀ u x + Lo D.ω₀ g x := by
  have h2 := laplacian_one h1 D.kahler (u + g) x e
  have h3 := laplacian_one h1 D.kahler u x e
  have h4 := laplacian_one h1 D.kahler g x e
  have h5 : (realIDelDelBar E (u + g)).eval₂ x e (Complex.I • e : E) =
      (realIDelDelBar E u).eval₂ x e (Complex.I • e : E) + (realIDelDelBar E g).eval₂ x e (Complex.I • e : E) := by
    rw [map_add]; exact SmoothBundleForm.eval₂_add _ _ x _ _
  have h0 := (kahler_pos_push D.kahler x he).ne'
  have h6 : laplacian D.ω₀ (u + g) x = laplacian D.ω₀ u x + laplacian D.ω₀ g x := by
    apply mul_right_cancel₀ h0
    refine h2.trans ?_
    rw [add_mul, h3, h4, h5]; ring
  change -((2 * Real.pi)⁻¹ * laplacian D.ω₀ (u + g) x) = _
  rw [h6, Lo, Lo]; ring

theorem Ga_sum_left {n : ℕ} {u : Fin n → M → ℝ} (g : M → ℝ) {x : M}
    (hu : ∀ i, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u i) x) :
    Ga D.ω₀ e (fun y => ∑ i, u i y) g x = ∑ i, Ga D.ω₀ e (u i) g x := by
  have h2 (w : E) : mvfderiv 𝓘(ℝ, E) (fun y => ∑ i, u i y) x w = ∑ i, mvfderiv 𝓘(ℝ, E) (u i) x w :=
    (mvf_sum Finset.univ hu w).2
  unfold Ga
  rw [h2, h2, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]

include hp hi hf in
theorem fact4 (s : ℝ) (x : M) : rhos D p s x * dt (bb D h1 he f p) s x =
    Ga D.ω₀ e (bb D h1 he f p s) (dt p s) x + (2 * Real.pi)⁻¹ * Rf D h1 he x * dt (wt D f p) s x := by
  have hw := fun i => sfam_wt D h1 he hp (par_contDiff hf i)
  have hd1 : HasDerivAt (fun a => bb D h1 he f p a x) (∑ i, dt (wt D (par i f) p) s x * nu D h1 he i x) s :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_dt (hw i) s x).mul_const _
  have hd2 : dt (bb D h1 he f p) s x = _ := hd1.deriv
  have hg : Ga D.ω₀ e (bb D h1 he f p s) (dt p s) x = ∑ i, (wt D (par i f) p s x *
      Ga D.ω₀ e (nu D h1 he i) (dt p s) x + nu D h1 he i x * Ga D.ω₀ e (wt D (par i f) p s) (dt p s) x) := by
    refine (Ga_sum_left D (dt p s) fun i => ((hw i).mul (SFam.const (nu D h1 he i))).mdiff s x).trans ?_
    exact Finset.sum_congr rfl fun i _ => Ga_mul_left D.ω₀ e _ ((hw i).mdiff s x)
      ((nu D h1 he i).contMDiff.mdifferentiable (by simp) x)
  have hn (i : Fin r) : Ga D.ω₀ e (nu D h1 he i) (dt p s) x =
      -((2 * Real.pi)⁻¹ * scal D.ω₀ x * Xo (D.T.field i) (dt p s) x) :=
    Ga_Lo_moment h1 D.kahler he (D.T.field_holomorphic i) (D.moment i) (nu D h1 he i) ((sfam_dt hp).at s)
      (fun _ => rfl) x
  rw [hd2, hg, dt_wt D h1 he hp hf, Rf_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hn, ← rhos_dt_wt D h1 he hp hi (par_contDiff hf i)]
  ring

include h1 he hp in
/-- The Laplacian of the moment map of a family. -/
theorem Lo_mos (s : ℝ) (i : Fin r) (x : M) : Lo D.ω₀ (mos D p i s) x =
    rhos D p s x * nu D h1 he i x + Xo (D.T.field i) (fun y => Lo D.ω₀ (p s) y) x := by
  have hL := sfam_Lo h1 D.kahler he hp
  have hX := sfam_Xo D h1 he hp i
  have h3 := Lo_Xo h1 D.kahler he (D.T.field_holomorphic i) (D.moment i) (hp.at s) (hX.at s) (hL.at s)
    (fun _ => rfl) (fun _ => rfl) x
  have h5 : Lo D.ω₀ (mos D p i s) x = Lo D.ω₀ (D.m i) x + Lo D.ω₀ (hX.at s) x :=
    Lo_add D h1 he (D.m i) (hX.at s) x
  rw [h5, h3, rhos]
  change _ = (1 + Lo D.ω₀ (p s) x) * Lo D.ω₀ (D.m i) x + _
  simp only [SFam.coe_at]
  ring

include hp hi hr0 hf in
theorem fact5 (s : ℝ) (x : M) : SS D f p s x = rhos D p s x * bb D h1 he f p s x +
    Ga D.ω₀ e (wt D f p s) (fun y => Real.log (rhos D p s y)) x := by
  have hr := sfam_rhos D h1 he hp
  have hl := hr.log fun s x => (hr0 s x).ne'
  have hL := sfam_Lo h1 D.kahler he hp
  have h6 (i : Fin r) : rhos D p s x * Xo (D.T.field i) (fun y => Real.log (rhos D p s y)) x =
      Xo (D.T.field i) (fun y => Lo D.ω₀ (p s) y) x := by
    have h7 := mvf_log (hr.mdiff s x) (hr0 s x).ne' (Complex.I • D.T.field i x : E)
    have h8 : mvfderiv 𝓘(ℝ, E) (rhos D p s) x (Complex.I • D.T.field i x : E) =
        mvfderiv 𝓘(ℝ, E) (fun y => Lo D.ω₀ (p s) y) x (Complex.I • D.T.field i x : E) := by
      refine (mvf_add (u := fun _ => 1) mdifferentiableAt_const (hL.mdiff s x) _).trans ?_
      have h9 : mvfderiv 𝓘(ℝ, E) (fun _ : M => (1 : ℝ)) x (Complex.I • D.T.field i x : E) = 0 := by
        rw [mvfderiv_const]; rfl
      rw [h9, zero_add]
    unfold Xo
    rw [← h8, ← h7]; ring
  have h7 := Ga_wt D h1 he hp hi hf s (hl.at s) x
  rw [SFam.coe_at] at h7
  rw [h7, SS, bb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lo_mos D h1 he hp]
  linear_combination -(wt D (par i f) p s x) * h6 i

include h1 he hp hi hf in
theorem fact6 (s : ℝ) (x : M) (g : SmoothFun E M) :
    Ga D.ω₀ e (wt D f p s) (dt p s) x * Ga D.ω₀ e g (dt p s) x =
      Ga D.ω₀ e (dt p s) (dt p s) x * Ga D.ω₀ e (wt D f p s) g x := by
  have hd := (sfam_dt hp).at s
  have h2 := Ga_wt D h1 he hp hi hf s ((sfam_dt hp).at s) x
  have h3 := Ga_wt D h1 he hp hi hf s g x
  rw [SFam.coe_at] at h2
  rw [h2, h3, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 := parallel h1 D.kahler he (D.moment i) (u := (sfam_dt hp).at s)
    (inv_field D (inv_dt D hi s) i) g x
  have h5 := Xo_eq D h1 he i ((sfam_dt hp).at s) x
  have h6 := Xo_eq D h1 he i g x
  rw [SFam.coe_at] at h4 h5
  rw [h5, h6]
  linear_combination (rhos D p s x * wt D (par i f) p s x) * h4

end Second

/-- A weight agrees near the polytope with a function that is smooth everywhere. -/
theorem exists_global_weight [CompactSpace M] {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    ∃ f : (Fin r → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ ∃ O : Set (Fin r → ℝ), IsOpen O ∧ D.polytope ⊆ O ∧
      Set.EqOn f v O ∧ ContDiffOn ℝ ∞ v O := by
  obtain ⟨O, hO, hsub, hvO⟩ := hv
  have hK := KahlerTorus.isCompact_polytope (D := D)
  obtain ⟨t, ht, hKt, htO⟩ := exists_compact_between hK hO hsub
  obtain ⟨χ, h2, h3, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, Fin r → ℝ) hK.isClosed hKt
  obtain ⟨O', hO', hKO', h4⟩ := eventually_nhdsSet_iff_exists.1 h2
  refine ⟨fun y => χ y * v y, ?_, O' ∩ O, hO'.inter hO, Set.subset_inter hKO' hsub, fun y hy => ?_,
    hvO.mono Set.inter_subset_right⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O
    · exact (χ.contMDiff.contDiff.contDiffAt).mul (hvO.contDiffAt (hO.mem_nhds hy))
    · have h5 : (fun y => χ y * v y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [ht.isClosed.isOpen_compl.mem_nhds fun h => hy (htO h)] with z hz
        rw [h3 z hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h5
  · simp only
    rw [h4 y hy.1, one_mul]

end WeightedYTD.Push
