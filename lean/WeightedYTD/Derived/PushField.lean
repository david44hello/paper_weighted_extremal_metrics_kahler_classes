/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushCalc

/-!
# Tools for the weighted energy on curves: Hamiltonian fields

The derivation `Xo` of a holomorphic field, its commutator with the Laplacian and the moment map of the
Ricci form. The parameter derivative commutes with all operators.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

section Time

variable [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} {e : F} (h1F : finrank ℂ F = 1)
  (hβ : β.IsKahlerForm F) (he : e ≠ 0)

include hβ he in
theorem pd_time_div {G : ℝ × F → ℝ} {x₀ : N} (hG : ContDiffOn ℝ ∞ G (dom F x₀)) (c : ℝ) {p : ℝ × F}
    (hp : p ∈ dom F x₀) : pd (1, 0) (fun q => c * (G q / dens β e x₀ q.2)) p =
      c * (pd (1, 0) G p / dens β e x₀ p.2) := by
  have hO := isOpen_dom (F := F) x₀
  have hW := dens_fam_smooth (β := β) (e := e) x₀
  have h0 : ∀ q ∈ dom F x₀, dens β e x₀ q.2 ≠ 0 := fun q hq => (dens_pos hβ he x₀ hq.2).ne'
  have h1 : pd (1, 0) (fun q : ℝ × F => dens β e x₀ q.2) p = 0 := by
    have h2 : DifferentiableAt ℝ (dens β e x₀) p.2 :=
      smooth_diff (isOpen_extChartAt_target x₀) (dens_smooth β e x₀) hp.2
    have h3 := congrArg (fun L : ℝ × F →L[ℝ] ℝ => L (1, 0)) (h2.hasFDerivAt.comp p hasFDerivAt_snd).fderiv
    rw [pd_apply]
    refine Eq.trans h3 ?_
    simp
  rw [pd_const_mul (f := fun q => G q / dens β e x₀ q.2) hO (hG.div hW h0) c _ hp,
    pd_div hO hG hW h0 _ hp, h1]
  have := h0 p hp
  field_simp
  ring

include h1F hβ he

theorem dt_Lo {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) (x : N) :
    dt (fun s => Lo β (f s)) s x = Lo β (dt f s) x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hO := isOpen_dom (F := F) x
  have h := fh_smooth hf x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have hp : (s, extChartAt 𝓘(ℝ, F) x x) ∈ dom F x := mem_dom.2 hz
  have e1 := pd_fst (sfam_Lo h1F hβ he hf) (s := s) hz
  have e2 := Lo_fam h1F hβ he (sfam_dt hf) x hp
  rw [hx] at e1
  simp only [fh, hx] at e2
  have e3 : ∀ v : F, pd (1, 0) (pd (0, v) (pd (0, v) (fh f x))) (s, extChartAt 𝓘(ℝ, F) x x) =
      pd (0, v) (pd (0, v) (fh (dt f) x)) (s, extChartAt 𝓘(ℝ, F) x x) := fun v => by
    rw [pd_comm hO (smooth_pd hO h _) hp, pd_congr hO (fun y hy => pd_comm hO h hy (1, 0) (0, v)) _ hp,
      pd_congr hO (pd_congr hO (fun y hy => pd_fst hf hy.2) (0, v)) _ hp]
    rfl
  rw [← e1, pd_congr hO (fun q hq => Lo_fam h1F hβ he hf x hq) _ hp,
    pd_time_div hβ he ((smooth_pd hO (smooth_pd hO h _) _).add (smooth_pd hO (smooth_pd hO h _) _)) _ hp,
    pd_add hO (smooth_pd hO (smooth_pd hO h _) _) (smooth_pd hO (smooth_pd hO h _) _) _ hp, e3, e3]
  exact e2.symm

theorem dt_Ga {f g : ℝ → N → ℝ} (hf : SFam F f) (hg : SFam F g) (s : ℝ) (x : N) :
    dt (fun s => Ga β e (f s) (g s)) s x = Ga β e (dt f s) (g s) x + Ga β e (f s) (dt g s) x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hO := isOpen_dom (F := F) x
  have h := fh_smooth hf x
  have h' := fh_smooth hg x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have hp : (s, extChartAt 𝓘(ℝ, F) x x) ∈ dom F x := mem_dom.2 hz
  have e1 := pd_fst (sfam_Ga h1F hβ he hf hg) (s := s) hz
  have e2 := Ga_fam h1F hβ he (sfam_dt hf) hg x hp
  have e2' := Ga_fam h1F hβ he hf (sfam_dt hg) x hp
  rw [hx] at e1
  simp only [fh, hx] at e2 e2'
  have e3 : ∀ (f : ℝ → N → ℝ) (_ : SFam F f) (v : F), pd (1, 0) (pd (0, v) (fh f x))
      (s, extChartAt 𝓘(ℝ, F) x x) = pd (0, v) (fh (dt f) x) (s, extChartAt 𝓘(ℝ, F) x x) :=
    fun f hf v => by
      rw [pd_comm hO (fh_smooth hf x) hp, pd_congr hO (fun y hy => pd_fst hf hy.2) _ hp]
      rfl
  rw [← e1, pd_congr hO (fun q hq => Ga_fam h1F hβ he hf hg x hq) _ hp,
    pd_time_div hβ he (((smooth_pd hO h _).mul (smooth_pd hO h' _)).add
      ((smooth_pd hO h _).mul (smooth_pd hO h' _))) _ hp,
    pd_add hO ((smooth_pd hO h _).mul (smooth_pd hO h' _)) ((smooth_pd hO h _).mul (smooth_pd hO h' _)) _ hp,
    pd_mul hO (smooth_pd hO h _) (smooth_pd hO h' _) _ hp,
    pd_mul hO (smooth_pd hO h _) (smooth_pd hO h' _) _ hp, e3 f hf, e3 f hf, e3 g hg, e3 g hg]
  refine Eq.trans ?_ (congrArg₂ (· + ·) e2 e2').symm
  simp only [fh]
  ring

/-- The product rule for the Laplacian. -/
theorem Lo_mul (u g : SmoothFun F N) (x : N) :
    Lo β (fun y => u y * g y) x = u x * Lo β g x + g x * Lo β u x + 2 * Ga β e u g x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have a1 := Lo_chart h1F hβ he (u * g) x hz
  have a2 := Lo_chart h1F hβ he u x hz
  have a3 := Lo_chart h1F hβ he g x hz
  have a4 := Ga_chart h1F hβ he u g x hz
  rw [hx] at a1 a2 a3 a4
  have hc : (inChart (u * g) x) = fun y => inChart u x y * inChart g x y := rfl
  have v1 : inChart u x (extChartAt 𝓘(ℝ, F) x x) = u x := congrArg u hx
  have v2 : inChart g x (extChartAt 𝓘(ℝ, F) x x) = g x := congrArg g hx
  have h0 := (dens_pos hβ he x hz).ne'
  refine Eq.trans a1 ?_
  rw [a2, a3, a4, hc, lap, lap, lap, pd_pd_mul hO (contDiffOn_inChart u x) (contDiffOn_inChart g x) _ _ hz,
    pd_pd_mul hO (contDiffOn_inChart u x) (contDiffOn_inChart g x) _ _ hz, v1, v2]
  field_simp
  ring

end Time

/-! ### Hamiltonian fields -/

section Ham

/-- The derivation `u ↦ d^c u (ξ)` of a field. -/
def Xo (ξ : N → F) (u : N → ℝ) (x : N) : ℝ :=
  -((2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, F) u x (Complex.I • ξ x : F))

/-- The coordinate of a vector with respect to `e`. -/
def coord (h1F : finrank ℂ F = 1) {e : F} (he : e ≠ 0) : F →L[ℂ] ℂ :=
  (((FiniteDimensional.basisSingleton (Fin 1) h1F e he).coord 0).toContinuousLinearMap)

theorem coord_smul (h1F : finrank ℂ F = 1) {e : F} (he : e ≠ 0) (v : F) : coord h1F he v • e = v := by
  have h := (FiniteDimensional.basisSingleton (Fin 1) h1F e he).sum_repr v
  rw [Fin.sum_univ_one, FiniteDimensional.basisSingleton_apply] at h
  exact h

theorem coord_self (h1F : finrank ℂ F = 1) {e : F} (he : e ≠ 0) : coord h1F he e = 1 := by
  have h := coord_smul h1F he e
  have h2 : (coord h1F he e - 1) • e = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right he)

variable (h1F : finrank ℂ F = 1) {e : F} (he : e ≠ 0) (ξ : N → F)

/-- The real part of the coordinate of a field in a chart. -/
def fre (x₀ : N) (z : F) : ℝ := (coord h1F he (chartField ξ x₀ z)).re

/-- The imaginary part of the coordinate of a field in a chart. -/
def fim (x₀ : N) (z : F) : ℝ := (coord h1F he (chartField ξ x₀ z)).im

variable {ξ} (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N))

include hξ in
theorem chartField_smooth (x₀ : N) :
    ContDiffOn ℂ ∞ (chartField ξ x₀) (extChartAt 𝓘(ℝ, F) x₀).target := by
  intro z hz
  have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F).tangent ∞
      (fun p : ℂ × N => (⟨p.2, ξ p.2⟩ : TangentBundle 𝓘(ℂ, F) N)) (0, (extChartAt 𝓘(ℂ, F) x₀).symm z) :=
    (hξ.comp contMDiff_snd) _
  have h2 := ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm (I := 𝓘(ℂ, F)) (n := ∞)
    (X := fun _ : ℂ => ξ) (t := 0) (x := x₀) (q := z) h1 (by simp) hz
  exact (h2.comp z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

include hξ in
theorem fre_smooth (x₀ : N) : ContDiffOn ℝ ∞ (fre h1F he ξ x₀) (extChartAt 𝓘(ℝ, F) x₀).target :=
  Complex.reCLM.contDiff.comp_contDiffOn
    (((coord h1F he).contDiff.comp_contDiffOn (chartField_smooth hξ x₀)).restrict_scalars ℝ)

include hξ in
theorem fim_smooth (x₀ : N) : ContDiffOn ℝ ∞ (fim h1F he ξ x₀) (extChartAt 𝓘(ℝ, F) x₀).target :=
  Complex.imCLM.contDiff.comp_contDiffOn
    (((coord h1F he).contDiff.comp_contDiffOn (chartField_smooth hξ x₀)).restrict_scalars ℝ)

include hξ in
theorem field_cr (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    pd e (fre h1F he ξ x₀) z = pd (Complex.I • e) (fim h1F he ξ x₀) z ∧
      pd (Complex.I • e) (fre h1F he ξ x₀) z = -pd e (fim h1F he ξ x₀) z := by
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x₀
  let g : F → ℂ := fun y => coord h1F he (chartField ξ x₀ y)
  have hg : ContDiffOn ℂ ∞ g (extChartAt 𝓘(ℝ, F) x₀).target :=
    (coord h1F he).contDiff.comp_contDiffOn (chartField_smooth hξ x₀)
  have hd : DifferentiableAt ℂ g z := (hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have h1 : HasFDerivAt g ((fderiv ℂ g z).restrictScalars ℝ) z := hd.hasFDerivAt.restrictScalars ℝ
  have hre (v : F) : pd v (fre h1F he ξ x₀) z = (fderiv ℂ g z v).re :=
    congrArg (fun L : F →L[ℝ] ℝ => L v) (Complex.reCLM.hasFDerivAt.comp z h1).fderiv
  have him (v : F) : pd v (fim h1F he ξ x₀) z = (fderiv ℂ g z v).im :=
    congrArg (fun L : F →L[ℝ] ℝ => L v) (Complex.imCLM.hasFDerivAt.comp z h1).fderiv
  rw [hre, hre, him, him, map_smul]
  simp

theorem field_eq (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    ξ ((extChartAt 𝓘(ℝ, F) x₀).symm z) = fre h1F he ξ x₀ z • symmDeriv x₀ z e +
      fim h1F he ξ x₀ z • (Complex.I • symmDeriv x₀ z e) := by
  have h1 : symmDeriv x₀ z (chartField ξ x₀ z) = ξ ((extChartAt 𝓘(ℝ, F) x₀).symm z) :=
    mfderiv_chartField ξ x₀ hz
  rw [← h1]
  conv_lhs => rw [← coord_smul h1F he (chartField ξ x₀ z), map_smul,
    ← Complex.re_add_im (coord h1F he (chartField ξ x₀ z)), add_smul, mul_smul, Complex.coe_smul,
    Complex.coe_smul]
  rfl

theorem Xo_chart (u : SmoothFun F N) (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    Xo ξ u ((extChartAt 𝓘(ℝ, F) x₀).symm z) = (2 * Real.pi)⁻¹ *
      (fim h1F he ξ x₀ z * pd e (inChart u x₀) z - fre h1F he ξ x₀ z * pd (Complex.I • e) (inChart u x₀) z) := by
  have h1 : (Complex.I • ξ ((extChartAt 𝓘(ℝ, F) x₀).symm z) : F) =
      fre h1F he ξ x₀ z • symmDeriv x₀ z (Complex.I • e) + (-fim h1F he ξ x₀ z) • symmDeriv x₀ z e := by
    rw [field_eq h1F he (ξ := ξ) x₀ hz, smul_add, smul_comm Complex.I (fre h1F he ξ x₀ z),
      smul_comm Complex.I (fim h1F he ξ x₀ z), smul_smul Complex.I, Complex.I_mul_I, neg_one_smul,
      smul_neg, neg_smul, map_smul]
  let y := (extChartAt 𝓘(ℝ, F) x₀).symm z
  have h2 : mvfderiv 𝓘(ℝ, F) u y (Complex.I • ξ y : F) =
      fre h1F he ξ x₀ z * mvfderiv 𝓘(ℝ, F) u y (symmDeriv x₀ z (Complex.I • e) : F) +
        -fim h1F he ξ x₀ z * mvfderiv 𝓘(ℝ, F) u y (symmDeriv x₀ z e : F) := by
    refine (congrArg (mvfderiv 𝓘(ℝ, F) u y) h1).trans ?_
    refine (map_add (mvfderiv 𝓘(ℝ, F) u y) (fre h1F he ξ x₀ z • symmDeriv x₀ z (Complex.I • e) : F)
      ((-fim h1F he ξ x₀ z) • symmDeriv x₀ z e : F)).trans ?_
    exact congrArg₂ (· + ·) (map_smul (mvfderiv 𝓘(ℝ, F) u y) _ _) (map_smul (mvfderiv 𝓘(ℝ, F) u y) _ _)
  unfold Xo
  rw [h2, pd_apply, pd_apply, mvfderiv_chart' u x₀ hz, mvfderiv_chart' u x₀ hz]
  ring

end Ham

section Moment

variable [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} {e : F} (h1F : finrank ℂ F = 1)
  (hβ : β.IsKahlerForm F) (he : e ≠ 0) {ξ : N → F}
  (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N))
  {m : SmoothFun F N} (hm : ∀ x (w : F), mvfderiv 𝓘(ℝ, F) m x w = -β.eval₂ x (ξ x) w)

omit [T2Space N] in
include h1F hβ he hm in
/-- The derivatives of the moment map in a chart. -/
theorem moment_chart (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    pd e (inChart m x₀) z = fim h1F he ξ x₀ z * dens β e x₀ z ∧
      pd (Complex.I • e) (inChart m x₀) z = -(fre h1F he ξ x₀ z * dens β e x₀ z) := by
  let y := (extChartAt 𝓘(ℝ, F) x₀).symm z
  let S : F := symmDeriv x₀ z e
  have h0 : ∀ u : F, β.eval₂ y u u = 0 := fun u => by
    have h := SmoothBundleForm.eval₂_swap β y u u
    linarith
  have hs : β.eval₂ y (Complex.I • S : F) S = -β.eval₂ y S (Complex.I • S : F) :=
    SmoothBundleForm.eval₂_swap β y _ _
  have hW := dens_eval β e x₀ hz
  have hexp (w : F) : mvfderiv 𝓘(ℝ, F) m y w =
      -(fre h1F he ξ x₀ z * β.eval₂ y S w + fim h1F he ξ x₀ z * β.eval₂ y (Complex.I • S : F) w) := by
    rw [hm y w]
    refine congrArg Neg.neg ?_
    refine (congrArg (fun t : F => β.eval₂ y t w) (field_eq h1F he (ξ := ξ) x₀ hz)).trans ?_
    refine (SmoothBundleForm.eval₂_add_left β y (fre h1F he ξ x₀ z • S : F)
      (fim h1F he ξ x₀ z • (Complex.I • S) : F) w).trans ?_
    exact congrArg₂ (· + ·) (SmoothBundleForm.eval₂_smul_left β y _ S w)
      (SmoothBundleForm.eval₂_smul_left β y _ (Complex.I • S : F) w)
  rw [pd_apply, pd_apply, mvfderiv_chart' m x₀ hz, mvfderiv_chart' m x₀ hz, map_smul]
  refine ⟨(hexp S).trans ?_, (hexp (Complex.I • S : F)).trans ?_⟩
  · rw [h0, hs, hW]; ring
  · rw [h0, hW]; ring

include h1F hβ he hm in
/-- The derivation of a Hamiltonian field is the bracket with the moment map. -/
theorem Ga_moment (u : SmoothFun F N) (x : N) : Ga β e m u x = Xo ξ u x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have h1 := Ga_chart h1F hβ he m u x hz
  have h2 := Xo_chart h1F he (ξ := ξ) u x hz
  have h0 := (dens_pos hβ he x hz).ne'
  obtain ⟨h3, h4⟩ := moment_chart h1F hβ he hm x hz
  rw [hx] at h1 h2
  rw [h1, h2, h3, h4]
  field_simp
  ring

include h1F hβ he hξ hm

omit [T2Space N] in
/-- The field preserves the density. -/
theorem field_inv (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    fre h1F he ξ x₀ z * pd e (dens β e x₀) z + fim h1F he ξ x₀ z * pd (Complex.I • e) (dens β e x₀) z +
      2 * pd e (fre h1F he ξ x₀) z * dens β e x₀ z = 0 := by
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x₀
  have hW := dens_smooth β e x₀
  have h1 := fre_smooth h1F he hξ x₀
  have h2 := fim_smooth h1F he hξ x₀
  have hc := pd_comm hO (contDiffOn_inChart m x₀) hz (Complex.I • e) e
  rw [pd_congr hO (g := fun y => fim h1F he ξ x₀ y * dens β e x₀ y)
      (fun y hy => (moment_chart h1F hβ he hm x₀ hy).1) _ hz,
    pd_congr hO (g := fun y => (-1 : ℝ) * (fre h1F he ξ x₀ y * dens β e x₀ y))
      (fun y hy => ((moment_chart h1F hβ he hm x₀ hy).2).trans (by ring)) _ hz,
    pd_const_mul hO (h1.mul hW) _ _ hz, pd_mul hO h2 hW _ hz, pd_mul hO h1 hW _ hz,
    ← (field_cr h1F he hξ x₀ hz).1] at hc
  linear_combination hc

/-- The Laplacian of the moment map in a chart. -/
theorem Lo_moment (x₀ : N) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    lap e (inChart m x₀) z = fim h1F he ξ x₀ z * pd e (dens β e x₀) z -
      fre h1F he ξ x₀ z * pd (Complex.I • e) (dens β e x₀) z +
        dens β e x₀ z * (pd e (fim h1F he ξ x₀) z - pd (Complex.I • e) (fre h1F he ξ x₀) z) := by
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x₀
  have hW := dens_smooth β e x₀
  have h1 := fre_smooth h1F he hξ x₀
  have h2 := fim_smooth h1F he hξ x₀
  rw [lap, pd_congr hO (g := fun y => fim h1F he ξ x₀ y * dens β e x₀ y)
      (fun y hy => (moment_chart h1F hβ he hm x₀ hy).1) _ hz,
    pd_congr hO (g := fun y => (-1 : ℝ) * (fre h1F he ξ x₀ y * dens β e x₀ y))
      (fun y hy => ((moment_chart h1F hβ he hm x₀ hy).2).trans (by ring)) _ hz,
    pd_const_mul hO (h1.mul hW) _ _ hz, pd_mul hO h2 hW _ hz, pd_mul hO h1 hW _ hz]
  ring

/-- The commutator of the Laplacian with the derivation of a Hamiltonian field. -/
theorem Lo_Xo (u Xu Lu : SmoothFun F N) (hX : ∀ x, Xu x = Xo ξ u x) (hL : ∀ x, Lu x = Lo β u x) (x : N) :
    Lo β Xu x = Lo β m x * Lo β u x + Xo ξ Lu x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have hu := contDiffOn_inChart u x
  have hW := dens_smooth β e x
  have h1 := fre_smooth h1F he hξ x
  have h2 := fim_smooth h1F he hξ x
  have hu1 := smooth_pd hO hu e
  have hu2 := smooth_pd hO hu (Complex.I • e)
  have hW0 : ∀ y ∈ (extChartAt 𝓘(ℝ, F) x).target, dens β e x y ≠ 0 := fun y hy => (dens_pos hβ he x hy).ne'
  have a1 := Lo_chart h1F hβ he Xu x hz
  have a2 := Lo_chart h1F hβ he m x hz
  have a3 := Lo_chart h1F hβ he u x hz
  have a4 := Xo_chart h1F he (ξ := ξ) Lu x hz
  rw [hx] at a1 a2 a3 a4
  have b1 : Set.EqOn (inChart Xu x) (fun y => (2 * Real.pi)⁻¹ * (fim h1F he ξ x y * pd e (inChart u x) y -
      fre h1F he ξ x y * pd (Complex.I • e) (inChart u x) y)) (extChartAt 𝓘(ℝ, F) x).target := fun y hy =>
    (hX _).trans (Xo_chart h1F he u x hy)
  have b2 : Set.EqOn (inChart Lu x) (fun y => (2 * Real.pi)⁻¹ * ((pd e (pd e (inChart u x)) y +
      pd (Complex.I • e) (pd (Complex.I • e) (inChart u x)) y) / dens β e x y))
        (extChartAt 𝓘(ℝ, F) x).target := fun y hy => (hL _).trans (Lo_chart h1F hβ he u x hy)
  have hG := (h2.mul hu1).sub (h1.mul hu2)
  have hq : ContDiffOn ℝ ∞ (fun y => (pd e (pd e (inChart u x)) y +
      pd (Complex.I • e) (pd (Complex.I • e) (inChart u x)) y) / dens β e x y)
        (extChartAt 𝓘(ℝ, F) x).target :=
    ((smooth_pd hO hu1 e).add (smooth_pd hO hu2 (Complex.I • e))).div hW hW0
  have c1 (v : F) : pd v (pd v (inChart Xu x)) (extChartAt 𝓘(ℝ, F) x x) = (2 * Real.pi)⁻¹ *
      pd v (pd v fun y => fim h1F he ξ x y * pd e (inChart u x) y -
        fre h1F he ξ x y * pd (Complex.I • e) (inChart u x) y) (extChartAt 𝓘(ℝ, F) x x) := by
    rw [pd_congr hO (g := fun y => (2 * Real.pi)⁻¹ * pd v (fun y => fim h1F he ξ x y * pd e (inChart u x) y -
        fre h1F he ξ x y * pd (Complex.I • e) (inChart u x) y) y)
        (fun y hy => (pd_congr hO b1 v hy).trans (pd_const_mul hO hG _ v hy)) v hz,
      pd_const_mul hO (smooth_pd hO hG v) _ v hz]
  have key := flat_commutator hO h1 h2 hW hu hW0 e (Complex.I • e)
    (fun y hy => (field_cr h1F he hξ x hy).1) (fun y hy => (field_cr h1F he hξ x hy).2) hz
  rw [a1, a2, a3, a4, Lo_moment h1F hβ he hξ hm x hz, lap, c1, c1, pd_congr hO b2 _ hz, pd_congr hO b2 _ hz,
    pd_const_mul hO hq _ _ hz, pd_const_mul hO hq _ _ hz, ← mul_add, mul_div_assoc, key]
  unfold lap
  ring

/-- The Laplacian of the moment map is a moment map of the Ricci form. -/
theorem Ga_Lo_moment (Lm u : SmoothFun F N) (hL : ∀ x, Lm x = Lo β m x) (x : N) :
    Ga β e Lm u x = -((2 * Real.pi)⁻¹ * scal β x * Xo ξ u x) := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have hW := dens_smooth β e x
  have h1 := fre_smooth h1F he hξ x
  have h2 := fim_smooth h1F he hξ x
  have hW0 : ∀ y ∈ (extChartAt 𝓘(ℝ, F) x).target, dens β e x y ≠ 0 := fun y hy => (dens_pos hβ he x hy).ne'
  have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (dens β e x y)) (extChartAt 𝓘(ℝ, F) x).target := hW.log hW0
  have a1 := Ga_chart h1F hβ he Lm u x hz
  have a2 := scal_chart h1F hβ he x hz
  have a3 := Xo_chart h1F he (ξ := ξ) u x hz
  rw [hx] at a1 a2 a3
  have b1 : Set.EqOn (inChart Lm x) (fun y => (2 * Real.pi)⁻¹ * (fim h1F he ξ x y *
      pd e (fun y => Real.log (dens β e x y)) y - fre h1F he ξ x y *
        pd (Complex.I • e) (fun y => Real.log (dens β e x y)) y + 2 * pd e (fim h1F he ξ x) y))
          (extChartAt 𝓘(ℝ, F) x).target := fun y hy => by
    refine (hL _).trans ((Lo_chart h1F hβ he m x hy).trans ?_)
    dsimp only
    rw [Lo_moment h1F hβ he hξ hm x hy, pd_log hO hW hW0 _ hy, pd_log hO hW hW0 _ hy,
      (field_cr h1F he hξ x hy).2]
    have := hW0 y hy
    field_simp
    ring
  have hinv : ∀ y ∈ (extChartAt 𝓘(ℝ, F) x).target, fre h1F he ξ x y *
      pd e (fun y => Real.log (dens β e x y)) y + fim h1F he ξ x y *
        pd (Complex.I • e) (fun y => Real.log (dens β e x y)) y + 2 * pd e (fre h1F he ξ x) y = 0 :=
    fun y hy => by
      have h := field_inv h1F hβ he hξ hm x hy
      rw [pd_log hO hW hW0 _ hy, pd_log hO hW hW0 _ hy]
      have := hW0 y hy
      field_simp
      linear_combination h
  obtain ⟨k1, k2⟩ := flat_ricci_moment hO h1 h2 hlog e (Complex.I • e)
    (fun y hy => (field_cr h1F he hξ x hy).1) (fun y hy => (field_cr h1F he hξ x hy).2) hinv hz
  have hS := ((h2.mul (smooth_pd hO hlog e)).sub (h1.mul (smooth_pd hO hlog (Complex.I • e)))).add
    (contDiffOn_const (c := (2 : ℝ)).mul (smooth_pd hO h2 e))
  have a4 := eq_div_of_mul_eq (hW0 _ hz) a2
  rw [a1, a3, a4, pd_congr hO b1 _ hz, pd_congr hO b1 _ hz, pd_const_mul hO hS _ _ hz,
    pd_const_mul hO hS _ _ hz, k1, k2, lap]
  ring

end Moment

end WeightedYTD.Push
