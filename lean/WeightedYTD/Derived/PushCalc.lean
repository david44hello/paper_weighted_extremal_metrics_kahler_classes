/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushScal

/-!
# Tools for the weighted energy on curves: smooth families of functions

A family is a function on `ℝ × M`. The operators `Lo` (the function `dd^c u / ω`), `Ga` (the function
`du ∧ d^c g / ω`) and `dt` act on smooth families, and `dt` commutes with the others.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

variable (F) in
/-- A smooth family of functions. -/
def SFam (f : ℝ → N → ℝ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => f p.1 p.2

/-- The member of a smooth family. -/
def SFam.at {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) : SmoothFun F N :=
  ⟨f s, hf.comp (contMDiff_const.prodMk contMDiff_id)⟩

@[simp] theorem SFam.at_apply {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) (x : N) : hf.at s x = f s x := rfl

@[simp] theorem SFam.coe_at {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) : (hf.at s : N → ℝ) = f s := rfl

theorem SFam.add {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) : SFam F fun s x => f s x + g s x :=
  ContMDiff.add hf hg

theorem SFam.sub {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) : SFam F fun s x => f s x - g s x :=
  ContMDiff.sub hf hg

theorem SFam.mul {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) : SFam F fun s x => f s x * g s x :=
  ContMDiff.mul hf hg

theorem SFam.const (u : SmoothFun F N) : SFam F fun _ x => u x := u.contMDiff.comp contMDiff_snd

theorem SFam.cst (c : ℝ) : SFam (N := N) F fun _ _ => c := contMDiff_const

theorem SFam.sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → N → ℝ} (hf : ∀ i, SFam F (f i)) :
    SFam F fun s x => ∑ i ∈ t, f i s x := contMDiff_finsetSum fun i _ => hf i

theorem SFam.inv {f : ℝ → N → ℝ} (hf : SFam F f) (h0 : ∀ s x, f s x ≠ 0) : SFam F fun s x => (f s x)⁻¹ :=
  fun p => ((contDiffAt_inv ℝ (h0 p.1 p.2)).contMDiffAt).comp p (hf p)

theorem SFam.log {f : ℝ → N → ℝ} (hf : SFam F f) (h0 : ∀ s x, f s x ≠ 0) :
    SFam F fun s x => Real.log (f s x) :=
  fun p => ((Real.contDiffAt_log.2 (h0 p.1 p.2)).contMDiffAt).comp p (hf p)

theorem SFam.continuous {f : ℝ → N → ℝ} (hf : SFam F f) : Continuous fun p : ℝ × N => f p.1 p.2 :=
  ContMDiff.continuous hf

/-- The derivative in the parameter. -/
def dt (f : ℝ → N → ℝ) : ℝ → N → ℝ := fun s x => deriv (fun a => f a x) s

/-! ### Families in a chart -/

/-- A family in the preferred chart at `x₀`. -/
def fh (f : ℝ → N → ℝ) (x₀ : N) : ℝ × F → ℝ := fun p => f p.1 ((extChartAt 𝓘(ℝ, F) x₀).symm p.2)

variable (F) in
/-- The domain of the chart at `x₀` times the parameter space. -/
def dom (x₀ : N) : Set (ℝ × F) := Set.univ ×ˢ (extChartAt 𝓘(ℝ, F) x₀).target

theorem isOpen_dom (x₀ : N) : IsOpen (dom F x₀) := isOpen_univ.prod (isOpen_extChartAt_target x₀)

theorem mem_dom {x₀ : N} {s : ℝ} {z : F} : (s, z) ∈ dom F x₀ ↔ z ∈ (extChartAt 𝓘(ℝ, F) x₀).target := by
  simp [dom]

theorem fh_smooth {f : ℝ → N → ℝ} (hf : SFam F f) (x₀ : N) : ContDiffOn ℝ ∞ (fh f x₀) (dom F x₀) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞
      (fun p : ℝ × F => (p.1, (extChartAt 𝓘(ℝ, F) x₀).symm p.2)) (dom F x₀) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun p hp => hp.2)
  exact (ContMDiff.comp_contMDiffOn hf h1).contDiffOn

/-- Families are smooth when they are smooth in every chart. -/
theorem sfam_of_rep {f : ℝ → N → ℝ}
    (h : ∀ x₀ : N, ContDiffOn ℝ ∞ (fh f x₀) (dom F x₀)) : SFam F f := by
  rintro ⟨s, x⟩
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, F)) x
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ × F) ∞
      (fun p : ℝ × N => (p.1, extChartAt 𝓘(ℝ, F) x p.2)) (s, x) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffAt_fst.prodMk (contMDiffAt_extChartAt.comp (s, x) contMDiffAt_snd)
  have hm : (s, extChartAt 𝓘(ℝ, F) x x) ∈ dom F x := mem_dom.2 (mem_extChartAt_target x)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) ∞ (fh f x) (s, extChartAt 𝓘(ℝ, F) x x) :=
    ((h x).contDiffAt ((isOpen_dom x).mem_nhds hm)).contMDiffAt
  refine (h2.comp (s, x) h1).congr_of_eventuallyEq ?_
  have h3 : {p : ℝ × N | p.2 ∈ (extChartAt 𝓘(ℝ, F) x).source} ∈ 𝓝 (s, x) :=
    ((isOpen_extChartAt_source x).preimage continuous_snd).mem_nhds hx
  filter_upwards [h3] with p hp
  simp only [Function.comp, fh]
  rw [(extChartAt 𝓘(ℝ, F) x).left_inv hp]

theorem pd_fst {f : ℝ → N → ℝ} (hf : SFam F f) {x₀ : N} {s : ℝ} {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    pd (1, 0) (fh f x₀) (s, z) = dt f s ((extChartAt 𝓘(ℝ, F) x₀).symm z) := by
  have h1 := (smooth_diff (isOpen_dom x₀) (fh_smooth hf x₀) (mem_dom (s := s).2 hz)).hasFDerivAt
  have h2 : HasDerivAt (fun a : ℝ => ((a, z) : ℝ × F)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  exact (h1.comp_hasDerivAt s h2).deriv.symm

/-- Derivatives along the fibre. -/
theorem pd_snd {G : ℝ × F → ℝ} {x₀ : N} (hG : ContDiffOn ℝ ∞ G (dom F x₀)) {s : ℝ} {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    pd (0, v) G (s, z) = pd v (fun w => G (s, w)) z := by
  have h1 := (smooth_diff (isOpen_dom x₀) hG (mem_dom (s := s).2 hz)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : F => ((s, w) : ℝ × F)) ((0 : F →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ F)) z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  have h3 := congrArg (fun L : F →L[ℝ] ℝ => L v) (h1.comp z h2).fderiv
  rw [pd_apply, pd_apply]
  refine Eq.trans ?_ h3.symm
  simp

theorem pd_pd_snd {G : ℝ × F → ℝ} {x₀ : N} (hG : ContDiffOn ℝ ∞ G (dom F x₀)) {s : ℝ} {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v w : F) :
    pd (0, v) (pd (0, w) G) (s, z) = pd v (pd w fun y => G (s, y)) z := by
  rw [pd_snd (smooth_pd (isOpen_dom x₀) hG (0, w)) hz]
  exact pd_congr (isOpen_extChartAt_target x₀) (fun y hy => pd_snd hG hy w) v hz

theorem sfam_dt {f : ℝ → N → ℝ} (hf : SFam F f) : SFam F (dt f) :=
  sfam_of_rep fun x₀ => (smooth_pd (isOpen_dom x₀) (fh_smooth hf x₀) (1, 0)).congr
    fun _ hp => (pd_fst hf hp.2).symm

theorem hasDerivAt_dt {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) (x : N) :
    HasDerivAt (fun a => f a x) (dt f s x) s := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun a : ℝ => f a x :=
    ContMDiff.comp hf (contMDiff_id.prodMk contMDiff_const)
  exact ((contMDiff_iff_contDiff.1 h).differentiable (by simp) s).hasDerivAt

theorem dt_add {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) (s : ℝ) (x : N) :
    dt (fun s x => f s x + g s x) s x = dt f s x + dt g s x :=
  ((hasDerivAt_dt hf s x).add (hasDerivAt_dt hg s x)).deriv

theorem dt_sub {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) (s : ℝ) (x : N) :
    dt (fun s x => f s x - g s x) s x = dt f s x - dt g s x :=
  ((hasDerivAt_dt hf s x).sub (hasDerivAt_dt hg s x)).deriv

theorem dt_mul {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) (s : ℝ) (x : N) :
    dt (fun s x => f s x * g s x) s x = dt f s x * g s x + f s x * dt g s x :=
  ((hasDerivAt_dt hf s x).mul (hasDerivAt_dt hg s x)).deriv

theorem dt_const (u : N → ℝ) (s : ℝ) (x : N) : dt (fun _ x => u x) s x = 0 := deriv_const _ _

theorem dt_log {f : ℝ → N → ℝ} (hf : SFam F f) (h0 : ∀ s x, f s x ≠ 0) (s : ℝ) (x : N) :
    dt (fun s x => Real.log (f s x)) s x = dt f s x / f s x :=
  ((hasDerivAt_dt hf s x).log (h0 s x)).deriv

/-! ### The operators -/

section Operators

variable [FiniteDimensional ℂ F] [T2Space N] (β : SmoothTwoForm 𝓘(ℝ, F) N) (e : F)

/-- The function `dd^c u / β` on a curve. -/
def Lo (u : N → ℝ) (x : N) : ℝ := -((2 * Real.pi)⁻¹ * laplacian β u x)

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N] in
/-- The function `du ∧ d^c g / β` on a curve. -/
def Ga (u g : N → ℝ) (x : N) : ℝ :=
  (2 * Real.pi)⁻¹ * (mvfderiv 𝓘(ℝ, F) u x e * mvfderiv 𝓘(ℝ, F) g x e +
    mvfderiv 𝓘(ℝ, F) u x (Complex.I • e : F) * mvfderiv 𝓘(ℝ, F) g x (Complex.I • e : F)) /
      β.eval₂ x e (Complex.I • e : F)

variable {β e} (h1F : finrank ℂ F = 1) (hβ : β.IsKahlerForm F) (he : e ≠ 0)

include h1F hβ he

theorem Lo_chart (u : SmoothFun F N) (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    Lo β u ((extChartAt 𝓘(ℝ, F) x₀).symm z) =
      (2 * Real.pi)⁻¹ * (lap e (inChart u x₀) z / dens β e x₀ z) := by
  have h := laplacian_chart h1F hβ u e x₀ hz
  have h0 := (dens_pos hβ he x₀ hz).ne'
  rw [Lo, eq_div_of_mul_eq h0 h]
  ring

/-- The product of two differentials does not depend on the vector. -/
theorem Ga_eq (u g : N → ℝ) (x : N) {v : F} (hv : v ≠ 0) : Ga β e u g x = Ga β v u g x := by
  obtain ⟨c, hc⟩ := exists_smul_eq h1F hv e
  have h2 : (c • v : F) = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h3 : (Complex.I • (c • v) : F) = c.re • (Complex.I • v) + (-c.im) • v := by
    rw [h2, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, smul_smul Complex.I,
      Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul]
  have h4 (w : N → ℝ) : mvfderiv 𝓘(ℝ, F) w x (c • v : F) =
      c.re * mvfderiv 𝓘(ℝ, F) w x v + c.im * mvfderiv 𝓘(ℝ, F) w x (Complex.I • v : F) := by
    refine (congrArg (mvfderiv 𝓘(ℝ, F) w x) h2).trans ?_
    refine (map_add (mvfderiv 𝓘(ℝ, F) w x) (c.re • v : F) (c.im • (Complex.I • v) : F)).trans ?_
    exact congrArg₂ (· + ·) (map_smul (mvfderiv 𝓘(ℝ, F) w x) c.re v)
      (map_smul (mvfderiv 𝓘(ℝ, F) w x) c.im (Complex.I • v : F))
  have h5 (w : N → ℝ) : mvfderiv 𝓘(ℝ, F) w x (Complex.I • (c • v) : F) =
      c.re * mvfderiv 𝓘(ℝ, F) w x (Complex.I • v : F) + -c.im * mvfderiv 𝓘(ℝ, F) w x v := by
    refine (congrArg (mvfderiv 𝓘(ℝ, F) w x) h3).trans ?_
    refine (map_add (mvfderiv 𝓘(ℝ, F) w x) (c.re • (Complex.I • v) : F) ((-c.im) • v : F)).trans ?_
    exact congrArg₂ (· + ·) (map_smul (mvfderiv 𝓘(ℝ, F) w x) c.re (Complex.I • v : F))
      (map_smul (mvfderiv 𝓘(ℝ, F) w x) (-c.im) v)
  have hp := (kahler_pos_push hβ x hv).ne'
  have hq : c.re ^ 2 + c.im ^ 2 ≠ 0 := by
    intro h
    have hr : c.re = 0 := by nlinarith [sq_nonneg c.re, sq_nonneg c.im]
    have hi : c.im = 0 := by nlinarith [sq_nonneg c.re, sq_nonneg c.im]
    exact he (by rw [hc, show c = 0 from Complex.ext hr hi, zero_smul])
  unfold Ga
  rw [hc, h4, h4, h5, h5, sq_eval (kahler_I_I hβ) x c v]
  field_simp
  ring

theorem Ga_chart (u g : SmoothFun F N) (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    Ga β e u g ((extChartAt 𝓘(ℝ, F) x₀).symm z) =
      (2 * Real.pi)⁻¹ * ((pd e (inChart u x₀) z * pd e (inChart g x₀) z +
        pd (Complex.I • e) (inChart u x₀) z * pd (Complex.I • e) (inChart g x₀) z) / dens β e x₀ z) := by
  rw [Ga_eq h1F hβ he u g _ (symmDeriv_ne_zero x₀ hz he), Ga, dens_eval β e x₀ hz]
  simp only [pd_apply, mvfderiv_chart' _ x₀ hz, map_smul]
  ring

theorem Lo_fam {f : ℝ → N → ℝ} (hf : SFam F f) (x₀ : N) {p : ℝ × F} (hp : p ∈ dom F x₀) :
    fh (fun s => Lo β (f s)) x₀ p = (2 * Real.pi)⁻¹ * ((pd (0, e) (pd (0, e) (fh f x₀)) p +
      pd (0, Complex.I • e) (pd (0, Complex.I • e) (fh f x₀)) p) / dens β e x₀ p.2) := by
  obtain ⟨s, z⟩ := p
  have hz := mem_dom.1 hp
  rw [pd_pd_snd (fh_smooth hf x₀) hz, pd_pd_snd (fh_smooth hf x₀) hz]
  exact Lo_chart h1F hβ he (hf.at s) x₀ hz

theorem Ga_fam {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) (x₀ : N) {p : ℝ × F}
    (hp : p ∈ dom F x₀) : fh (fun s => Ga β e (f s) (g s)) x₀ p =
      (2 * Real.pi)⁻¹ * ((pd (0, e) (fh f x₀) p * pd (0, e) (fh g x₀) p +
        pd (0, Complex.I • e) (fh f x₀) p * pd (0, Complex.I • e) (fh g x₀) p) / dens β e x₀ p.2) := by
  obtain ⟨s, z⟩ := p
  have hz := mem_dom.1 hp
  rw [pd_snd (fh_smooth hf x₀) hz, pd_snd (fh_smooth hf x₀) hz, pd_snd (fh_smooth hg x₀) hz,
    pd_snd (fh_smooth hg x₀) hz]
  exact Ga_chart h1F hβ he (hf.at s) (hg.at s) x₀ hz

omit h1F hβ he in
theorem dens_fam_smooth (x₀ : N) : ContDiffOn ℝ ∞ (fun p : ℝ × F => dens β e x₀ p.2) (dom F x₀) :=
  (dens_smooth β e x₀).comp contDiffOn_snd fun _ hp => hp.2

theorem sfam_Lo {f : ℝ → N → ℝ} (hf : SFam F f) : SFam F fun s => Lo β (f s) :=
  sfam_of_rep fun x₀ => by
    have hO := isOpen_dom (F := F) x₀
    have h := fh_smooth hf x₀
    exact (contDiffOn_const.mul (((smooth_pd hO (smooth_pd hO h _) _).add
      (smooth_pd hO (smooth_pd hO h _) _)).div (dens_fam_smooth x₀)
        fun p hp => (dens_pos hβ he x₀ hp.2).ne')).congr fun p hp => Lo_fam h1F hβ he hf x₀ hp

theorem sfam_Ga {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) :
    SFam F fun s => Ga β e (f s) (g s) :=
  sfam_of_rep fun x₀ => by
    have hO := isOpen_dom (F := F) x₀
    have h := fh_smooth hf x₀
    have h' := fh_smooth hg x₀
    exact (contDiffOn_const.mul ((((smooth_pd hO h _).mul (smooth_pd hO h' _)).add
      ((smooth_pd hO h _).mul (smooth_pd hO h' _))).div (dens_fam_smooth x₀)
        fun p hp => (dens_pos hβ he x₀ hp.2).ne')).congr fun p hp => Ga_fam h1F hβ he hf hg x₀ hp

end Operators

end WeightedYTD.Push
