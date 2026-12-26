/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushRot
public import WeightedYTD.Derived.PushPlane

/-!
# Tools for the weighted energy on curves: the behaviour over the point at infinity

The modified energy as a function of the coordinate `l` extends continuously to `l = 0`, and so does its
Laplacian.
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

section Zero

variable (𝒳 : Test D)

/-- The potential over the real points of the plane. -/
def pr (t : ℝ) (x : M) : ℝ := 𝒳.pot (𝒳.point x (t : ℂ))

omit [T2Space M] [CompactSpace M] in
theorem sfam_pr : SFam E (pr 𝒳) := by
  have h2 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E × ℂ) ∞ fun p : M × ℂ => 𝒳.point p.1 p.2 := by
    have h := 𝒳.point_holomorphic
    rw [← modelWithCornersSelf_prod] at h ⊢
    simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars ℝ
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun s : ℝ => (s : ℂ) := Complex.ofRealCLM.contDiff.contMDiff
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℂ) ∞ fun p : ℝ × M => 𝒳.point p.2 (p.1 : ℂ) :=
    h2.comp (contMDiff_snd.prodMk (h3.comp contMDiff_fst))
  intro p
  obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre _ (𝒳.not_central_point p.2 (p.1 : ℂ))
  exact ((G.contMDiff.comp h4) p).congr_of_eventuallyEq ((h4.continuous.tendsto p).eventually hG)

/-- The density of the form over a real point of the plane. -/
def rr (t : ℝ) (x : M) : ℝ := 1 + Lo D.ω₀ (pr 𝒳 t) x

omit [CompactSpace M] in
theorem rr_exp (s : ℝ) (x : M) : rr 𝒳 (Real.exp s) x = rhoF 𝒳 s x := rfl

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0)

include h1 he in
theorem sfam_rr : SFam E (rr 𝒳) := (SFam.cst 1).add (sfam_Lo h1 D.kahler he (sfam_pr 𝒳))

include h1 he in
theorem rr_pos (t : ℝ) (x : M) : 0 < rr 𝒳 t x := by
  have h2 := kahler_pos_push (𝒳.isKahlerForm_slice (t : ℂ)) x he
  have h3 := kahler_pos_push D.kahler x he
  have h4 := form_dens (D := D) h1 (𝒳.slice (t : ℂ)) x e
  rw [h4] at h2
  exact pos_of_mul_pos_left h2 h3.le

/-- The weighted energy over the real points of the plane is continuous. -/
theorem cont_mab (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v)
    (hq : D.IsWeight q) : Continuous fun t : ℝ => D.mabuchi v q (𝒳.slice (t : ℂ)) := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  let P : ℝ → D.Pot := fun t => 𝒳.slicePot (t : ℂ)
  let γ : D.SmoothPath (P (s₀ - 1)) (P (s₀ + 1)) :=
    { toFun := fun t => (P (s₀ - 1 + 2 * t)).1
      smooth := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
            fun p : ℝ × M => (s₀ - 1 + 2 * p.1, p.2) :=
          (contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd
        exact (ContMDiff.comp (sfam_pr 𝒳) h1).congr fun p => rfl
      mem := fun t _ => ⟨(P _).kahler, (P _).invariant⟩
      source := by simp
      target := by congr 2; ring }
  have h1 := (hV v q hv hq _ _ γ (1 / 2) ⟨by norm_num, by norm_num⟩).continuousWithinAt
  have h2 : ContinuousAt (fun t : ℝ => D.mabuchi v q (P (s₀ - 1 + 2 * t)).1) (1 / 2) :=
    h1.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have h3 : ContinuousAt (fun s : ℝ => (s - (s₀ - 1)) / 2) s₀ := by fun_prop
  have h4 : (s₀ - (s₀ - 1)) / 2 = 1 / 2 := by ring
  have h5 := ContinuousAt.comp (f := fun s : ℝ => (s - (s₀ - 1)) / 2) (x := s₀)
    (by rw [h4]; exact h2) h3
  refine h5.congr (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  have h6 : s₀ - 1 + 2 * ((s - (s₀ - 1)) / 2) = s := by ring
  rw [h6]; rfl

variable (hrot : ∀ x l, 𝒳.pot (𝒳.point x l) = 𝒳.pot (𝒳.point x (‖l‖ : ℂ)))

/-- The modified energy as a function on the plane. -/
def BL (e : E) (v q f : (Fin r → ℝ) → ℝ) (l : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * D.mabuchi v q (𝒳.slice ((‖l‖ : ℝ) : ℂ)) +
    intDiv D.ω₀ (fun x => (Real.log (DG 𝒳 e l x) + Real.log (2 * Real.pi) - Real.log (rr 𝒳 ‖l‖ x)) *
      ((f fun i => 𝒳.mom i (𝒳.point x l)) * rr 𝒳 ‖l‖ x)) -
    (Real.log 4 - 2 * Real.log (1 + ‖l‖ ^ 2) + Real.log (2 * Real.pi)) *
      intDiv D.ω₀ fun x => v fun i => D.m i x

/-- The Laplacian of the modified energy as a function on the plane. -/
def GQ (e : E) (v q : (Fin r → ℝ) → ℝ) (l : ℂ) : ℝ :=
  intDiv D.ω₀ (fun x => RY 𝒳 v q (𝒳.point x l) * DG 𝒳 e l x) +
    2 * (intDiv D.ω₀ fun x => v fun i => D.m i x) * (4 / (1 + ‖l‖ ^ 2) ^ 2)

theorem point_cont' : Continuous fun p : ℂ × M => 𝒳.point p.2 p.1 :=
  (point_cont 𝒳).comp (continuous_snd.prodMk continuous_fst)

include h1 he hrot in
theorem BL_cont (hV : FirstVariation D) {v q f : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v)
    (hq : D.IsWeight q) (hf : ContDiff ℝ ∞ f) : Continuous (BL 𝒳 e v q f) := by
  have c1 : Continuous fun p : ℂ × M => rr 𝒳 ‖p.1‖ p.2 :=
    (ContMDiff.continuous (sfam_rr 𝒳 h1 he)).comp (continuous_fst.norm.prodMk continuous_snd)
  have c2 : Continuous fun p : ℂ × M => f fun i => 𝒳.mom i (𝒳.point p.2 p.1) :=
    hf.continuous.comp (continuous_pi fun i => (𝒳.mom i).contMDiff.continuous.comp (point_cont' 𝒳))
  have c3 : Continuous fun p : ℂ × M => Real.log (DG 𝒳 e p.1 p.2) :=
    (DG_cont 𝒳 h1 he hrot).log fun p => (DG_pos 𝒳 he p.1 p.2).ne'
  have c4 : Continuous fun p : ℂ × M => Real.log (rr 𝒳 ‖p.1‖ p.2) :=
    c1.log fun p => (rr_pos 𝒳 h1 he _ _).ne'
  have c5 := cont_intDiv D.ω₀ (h := fun l x => (Real.log (DG 𝒳 e l x) + Real.log (2 * Real.pi) -
    Real.log (rr 𝒳 ‖l‖ x)) * ((f fun i => 𝒳.mom i (𝒳.point x l)) * rr 𝒳 ‖l‖ x))
    (((c3.add continuous_const).sub c4).mul (c2.mul c1))
  have c6 : Continuous fun l : ℂ => Real.log (1 + ‖l‖ ^ 2) :=
    (continuous_const.add (continuous_norm.pow 2)).log fun l =>
      (by positivity : (0 : ℝ) < 1 + ‖l‖ ^ 2).ne'
  exact ((continuous_const.mul ((cont_mab 𝒳 hV hv hq).comp continuous_norm)).add c5).sub
    (((continuous_const.sub (continuous_const.mul c6)).add continuous_const).mul continuous_const)

theorem RY_cont (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v)
    (hq : D.IsWeight q) : Continuous (RY 𝒳 v q) :=
  ((𝒳.continuous_weight hV hq).sub (𝒳.continuous_scalV hV hv)).add
    (continuous_laplacian 𝒳.kahler ((𝒳.contMDiff_weight hV hv).of_le (by simp)))

include h1 he hrot in
theorem G1_cont (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v)
    (hq : D.IsWeight q) : Continuous fun l => intDiv D.ω₀ fun x => RY 𝒳 v q (𝒳.point x l) * DG 𝒳 e l x := by
  have c1 : Continuous fun p : ℂ × M => RY 𝒳 v q (𝒳.point p.2 p.1) := (RY_cont 𝒳 hV hv hq).comp (point_cont' 𝒳)
  exact cont_intDiv D.ω₀ (h := fun l x => RY 𝒳 v q (𝒳.point x l) * DG 𝒳 e l x)
    (c1.mul (DG_cont 𝒳 h1 he hrot))

theorem round_cont : Continuous fun l : ℂ => (4 : ℝ) / (1 + ‖l‖ ^ 2) ^ 2 :=
  continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2) fun l =>
    (by positivity : (0 : ℝ) < (1 + ‖l‖ ^ 2) ^ 2).ne'

include h1 he hrot in
theorem GQ_cont (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v)
    (hq : D.IsWeight q) : Continuous (GQ 𝒳 e v q) :=
  (G1_cont 𝒳 h1 he hrot hV hv hq).add (continuous_const.mul round_cont)

theorem exp_two_log {l : ℂ} (hl : l ≠ 0) : Real.exp (2 * Real.log ‖l‖) = ‖l‖ ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 hl), pow_two]

include h1 he hrot in
theorem BL_eq (hV : FirstVariation D) {v q f : (Fin r → ℝ) → ℝ} {O : Set (Fin r → ℝ)}
    (hf : ContDiff ℝ ∞ f) (hsub : D.polytope ⊆ O) (hfv : Set.EqOn f v O) {P : ℝ → D.Pot}
    (hP : 𝒳.IsSmoothRay P) {l : ℂ} (hl : l ≠ 0) :
    BL 𝒳 e v q f l = 𝒳.modifiedMabuchi v q P (Real.log ‖l‖) := by
  have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
  have hpi := Real.pi_pos
  set s := Real.log ‖l‖ with hs
  have hes : Real.exp s = ‖l‖ := Real.exp_log hn
  rw [modified_eq 𝒳 h1 he hrot hV hf hsub hfv hP s, hP.val_eq, BL, hes]
  have hm : ∀ x, (f fun i => 𝒳.mom i (𝒳.point x l)) = wt D f 𝒳.ray s x := fun x => by
    have h2 := mom_rot 𝒳 hrot (x := x) (w := Complex.log l)
    rw [Complex.exp_log hl, Complex.log_re] at h2
    unfold wt
    congr 1; funext i; exact h2 i
  have hr : ∀ x, rr 𝒳 ‖l‖ x = rhoF 𝒳 s x := fun x => by rw [← rr_exp, hes]
  have hk := kap_pos 𝒳 h1 he hrot
  have hrp := rho_pos 𝒳 h1 he hrot
  have h3 : (fun x => (Real.log (DG 𝒳 e l x) + Real.log (2 * Real.pi) - Real.log (rr 𝒳 ‖l‖ x)) *
      ((f fun i => 𝒳.mom i (𝒳.point x l)) * rr 𝒳 ‖l‖ x)) = fun x =>
      Real.log (kapF 𝒳 e s x) * (wt D f 𝒳.ray s x * rhoF 𝒳 s x) -
        2 * s * (wt D f 𝒳.ray s x * rhoF 𝒳 s x) := funext fun x => by
    rw [hm, hr, DG_value 𝒳 h1 he hrot hl, Real.log_mul (by positivity)
      (mul_pos (by positivity) (mul_pos (hrp s x) (hk s x))).ne',
      Real.log_mul (by positivity) (mul_pos (hrp s x) (hk s x)).ne', Real.log_mul (hrp s x).ne' (hk s x).ne',
      Real.log_inv, Real.log_inv, Real.log_pow, ← hs]
    push_cast; ring
  have hw := sfam_wt D h1 he (ray_fam 𝒳) hf
  have hrs := sfam_rho 𝒳 h1 he
  have hks := (sfam_kap 𝒳 h1 he hrot).log fun s x => (hk s x).ne'
  have c1 : Continuous fun x => wt D f 𝒳.ray s x * rhoF 𝒳 s x := ((hw.mul hrs).at s).contMDiff.continuous
  have c2 : Continuous fun x => Real.log (kapF 𝒳 e s x) * (wt D f 𝒳.ray s x * rhoF 𝒳 s x) :=
    ((hks.mul (hw.mul hrs)).at s).contMDiff.continuous
  rw [h3, intDiv_sub' D.ω₀ (f := fun x => Real.log (kapF 𝒳 e s x) * (wt D f 𝒳.ray s x * rhoF 𝒳 s x))
    (g := fun x => 2 * s * (wt D f 𝒳.ray s x * rhoF 𝒳 s x)) c2 (continuous_const.mul c1), intDiv_cmul,
    mass_ray 𝒳 h1 he hV hf hsub hfv s]
  have h4 : cc s = Real.log 4 + 2 * s - 2 * Real.log (1 + ‖l‖ ^ 2) + Real.log (2 * Real.pi) := by
    rw [cc, exp_two_log hl, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, ← hs]
    push_cast; ring
  rw [h4]; ring

include h1 he hrot in
theorem GQ_eq (hV : FirstVariation D) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q)
    {P : ℝ → D.Pot} (hP : 𝒳.IsSmoothRay P) {l : ℂ} (hl : l ≠ 0) :
    GQ 𝒳 e v q l = deriv (deriv (𝒳.modifiedMabuchi v q P)) (Real.log ‖l‖) * (‖l‖ ^ 2)⁻¹ := by
  have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
  have hpi := Real.pi_pos
  have hk := kap_pos 𝒳 h1 he hrot
  have hrp := rho_pos 𝒳 h1 he hrot
  obtain ⟨f, hf, O, hO, hsub, hfv, hvO⟩ := exists_global_weight D hv.1
  obtain ⟨g, hg, O', hO', hsub', hgq, hqO⟩ := exists_global_weight D hq
  rw [(modified_second 𝒳 h1 he hrot hV hv hq hP).2, exp_two_log hl, GQ]
  set s := Real.log ‖l‖ with hs
  have h2 : (fun x => RY 𝒳 v q (𝒳.point x l) * DG 𝒳 e l x) = fun x => ((‖l‖ ^ 2)⁻¹ * (2 * Real.pi)⁻¹) *
      (rhoF 𝒳 s x * kapF 𝒳 e s x * RY 𝒳 v q (𝒳.point x (Real.exp s : ℂ))) := funext fun x => by
    have h3 := density_total 𝒳 h1 he hrot hV hf hO hsub hfv hvO hsub' hgq (Complex.log l) x
    have h4 := density_total 𝒳 h1 he hrot hV hf hO hsub hfv hvO hsub' hgq (s : ℂ) x
    rw [Complex.exp_log hl, Complex.log_re] at h3
    rw [Complex.ofReal_re, ← Complex.ofReal_exp] at h4
    rw [DG_value 𝒳 h1 he hrot hl, h4, ← h3]
    ring
  rw [h2, intDiv_cmul]
  field_simp
  ring

end Zero

end WeightedYTD.Push
