/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushInt

/-!
# Tools for the weighted energy on curves: the second variation

The second derivative of the modified energy along a smooth family of potentials, as an integral of
pointwise terms. The hypotheses are the pointwise identities of the weights.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

section Alg

variable (β : SmoothTwoForm 𝓘(ℝ, F) N) (e : F)

theorem Ga_comm (u g : N → ℝ) (x : N) : Ga β e u g x = Ga β e g u x := by
  unfold Ga; ring

theorem mvf_mul {u g : N → ℝ} {x : N} (hu : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u x)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) g x) (v : F) :
    mvfderiv 𝓘(ℝ, F) (fun y => u y * g y) x v =
      u x * mvfderiv 𝓘(ℝ, F) g x v + g x * mvfderiv 𝓘(ℝ, F) u x v := by
  have h := (hu.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv
  have h2 := congrArg (fun L : F →L[ℝ] ℝ => L v) h
  refine Eq.trans h2 ?_
  rfl

theorem mvf_add {u g : N → ℝ} {x : N} (hu : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u x)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) g x) (v : F) :
    mvfderiv 𝓘(ℝ, F) (fun y => u y + g y) x v =
      mvfderiv 𝓘(ℝ, F) u x v + mvfderiv 𝓘(ℝ, F) g x v := by
  have h := (hu.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv
  have h2 := congrArg (fun L : F →L[ℝ] ℝ => L v) h
  refine Eq.trans h2 ?_
  rfl

theorem Ga_mul_left {u g : N → ℝ} (h : N → ℝ) {x : N} (hu : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u x)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) g x) :
    Ga β e (fun y => u y * g y) h x = u x * Ga β e g h x + g x * Ga β e u h x := by
  unfold Ga
  rw [mvf_mul hu hg, mvf_mul hu hg]
  ring

theorem Ga_add_left {u g : N → ℝ} (h : N → ℝ) {x : N} (hu : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) u x)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) g x) :
    Ga β e (fun y => u y + g y) h x = Ga β e u h x + Ga β e g h x := by
  unfold Ga
  rw [mvf_add hu hg, mvf_add hu hg]
  ring

theorem SFam.mdiff {f : ℝ → N → ℝ} (hf : SFam F f) (s : ℝ) (x : N) :
    MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (f s) x := (hf.at s).contMDiff.mdifferentiable (by simp) x

theorem SFam.congr {f g : ℝ → N → ℝ} (hf : SFam F f) (h : ∀ s x, g s x = f s x) : SFam F g := by
  have : g = f := funext fun s => funext fun x => h s x
  rwa [this]

end Alg

variable [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N] {β : SmoothTwoForm 𝓘(ℝ, F) N} {e : F}
  (h1F : finrank ℂ F = 1) (hβ : β.IsKahlerForm F) (he : e ≠ 0)

include h1F hβ he

omit h1F hβ he in
omit [T2Space N] in
/-- Integrals modulo functions of integral zero. -/
theorem intDiv_mod {k : ℕ} {E A₀ : N → ℝ} (h0 : Continuous A₀) (A : Fin k → N → ℝ) (c : Fin k → ℝ)
    (hA : ∀ i, Continuous (A i)) (hz : ∀ i, intDiv β (A i) = 0)
    (h : ∀ x, E x = A₀ x + ∑ i, c i * A i x) : intDiv β E = intDiv β A₀ := by
  have h1 : E = fun x => A₀ x + ∑ i, c i * A i x := funext h
  have hc : ∀ i, Continuous fun x => c i * A i x := fun i => continuous_const.mul (hA i)
  rw [h1, intDiv_add β h0 (continuous_finsetSum _ fun i _ => hc i), intDiv_sum β _ hc]
  simp only [intDiv_cmul, hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem stokes_fam {u g : ℝ → N → ℝ} (hu : SFam F u) (hg : SFam F g) (s : ℝ) :
    intDiv β (fun x => u s x * Lo β (g s) x + Ga β e (u s) (g s) x) = 0 :=
  stokes h1F he hβ (hu.at s) (hg.at s)

/-- The second variation of the modified energy on a curve. -/
theorem second_variation {p rho kap a q b S : ℝ → N → ℝ} (R : SmoothFun F N) (hp : SFam F p)
    (hrho : SFam F rho) (hkap : SFam F kap) (ha : SFam F a) (hq : SFam F q) (hb : SFam F b) (hS : SFam F S)
    (hrho0 : ∀ s x, 0 < rho s x) (hkap0 : ∀ s x, 0 < kap s x)
    (f1 : ∀ s x, dt rho s x = Lo β (dt p s) x)
    (f2 : ∀ s x, rho s x * dt a s x = Ga β e (a s) (dt p s) x)
    (f3 : ∀ s x, rho s x * dt q s x = Ga β e (q s) (dt p s) x)
    (f4 : ∀ s x, rho s x * dt b s x = Ga β e (b s) (dt p s) x + (2 * Real.pi)⁻¹ * R x * dt a s x)
    (f5 : ∀ s x, S s x = rho s x * b s x + Ga β e (a s) (fun y => Real.log (rho s y)) x)
    (f6 : ∀ s x (g : SmoothFun F N), Ga β e (a s) (dt p s) x * Ga β e g (dt p s) x =
      Ga β e (dt p s) (dt p s) x * Ga β e (a s) g x)
    (f7 : ∀ s x, rho s x * kap s x = rho s x * dt (dt p) s x - Ga β e (dt p s) (dt p s) x) (s : ℝ) :
    let psi : ℝ → N → ℝ := fun s x => Real.log (rho s x) + Real.log (kap s x)
    (2 * Real.pi)⁻¹ * deriv (fun s => intDiv β fun x => dt p s x * (q s x * rho s x -
        (a s x * (R x - 2 * Real.pi * Lo β (fun y => Real.log (rho s y)) x) - 2 * Real.pi * Lo β (a s) x -
          2 * Real.pi * S s x))) s +
      deriv (deriv fun s => intDiv β fun x => Real.log (kap s x) * (a s x * rho s x)) s =
    (2 * Real.pi)⁻¹ * intDiv β fun x => rho s x * kap s x * q s x -
      a s x * (R x * dt (dt p) s x - 2 * Real.pi * (rho s x * dt (dt psi) s x +
        dt (dt p) s x * Lo β (psi s) x - 2 * Ga β e (dt psi s) (dt p s) x)) +
      2 * Real.pi * (rho s x * kap s x * b s x + kap s x * Ga β e (a s) (psi s) x) := by
  intro psi
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hrn : ∀ s x, rho s x ≠ 0 := fun s x => (hrho0 s x).ne'
  have hkn : ∀ s x, kap s x ≠ 0 := fun s x => (hkap0 s x).ne'
  have hp1 := sfam_dt hp
  have hp2 := sfam_dt hp1
  have hR : SFam F fun _ x => R x := SFam.const R
  have hlam := hrho.log hrn
  have hkk := hkap.log hkn
  have hpsi : SFam F psi := hlam.add hkk
  have hpsi1 := sfam_dt hpsi
  have hLlam := sfam_Lo h1F hβ he hlam
  have hLa := sfam_Lo h1F hβ he ha
  have hc (c : ℝ) : SFam (N := N) F fun _ _ => c := SFam.cst c
  -- the integrand of the first derivative
  let H : ℝ → N → ℝ := fun s x => dt p s x * (q s x * rho s x - (a s x * (R x - 2 * Real.pi *
    Lo β (fun y => Real.log (rho s y)) x) - 2 * Real.pi * Lo β (a s) x - 2 * Real.pi * S s x))
  have hH : SFam F H := hp1.mul ((hq.mul hrho).sub (((ha.mul (hR.sub ((hc _).mul hLlam))).sub
    ((hc _).mul hLa)).sub ((hc _).mul hS)))
  let C : ℝ → N → ℝ := fun s x => Real.log (kap s x) * (a s x * rho s x)
  have hC : SFam F C := hkk.mul (ha.mul hrho)
  let H2 : ℝ → N → ℝ := fun s x => (2 * Real.pi)⁻¹ * (dt p s x * (q s x * rho s x - a s x * R x +
    2 * Real.pi * (rho s x * b s x)))
  have hH2 : SFam F H2 := (hc _).mul (hp1.mul (((hq.mul hrho).sub (ha.mul hR)).add
    ((hc _).mul (hrho.mul hb))))
  let K : ℝ → N → ℝ := fun s x => dt psi s x * (a s x * rho s x) - a s x * Ga β e (psi s) (dt p s) x
  have hK : SFam F K := (hpsi1.mul (ha.mul hrho)).sub (ha.mul (sfam_Ga h1F hβ he hpsi hp1))
  have dar : ∀ s x, dt (fun s x => a s x * rho s x) s x =
      a s x * Lo β (dt p s) x + Ga β e (a s) (dt p s) x := fun s x => by
    rw [dt_mul ha hrho, f1, ← f2]; ring
  have dlam : ∀ s x, rho s x * dt (fun s x => Real.log (rho s x)) s x = Lo β (dt p s) x := fun s x => by
    rw [dt_log hrho hrn, f1]
    field_simp [hrn s x]
  -- the first derivative
  have step1 : ∀ s, (2 * Real.pi)⁻¹ * intDiv β (H s) + intDiv β (dt C s) =
      intDiv β fun x => H2 s x + K s x := fun s => by
    have hdC := sfam_dt hC
    let u1 : ℝ → N → ℝ := fun s x => dt p s x * a s x
    let u2 : ℝ → N → ℝ := fun s x => Real.log (rho s x) * a s x
    let u3 : ℝ → N → ℝ := fun s x => psi s x * a s x
    have hu1 : SFam F u1 := hp1.mul ha
    have hu2 : SFam F u2 := hlam.mul ha
    have hu3 : SFam F u3 := hpsi.mul ha
    have st (u g : ℝ → N → ℝ) (hu : SFam F u) (hg : SFam F g) :
        SFam F fun s x => u s x * Lo β (g s) x + Ga β e (u s) (g s) x :=
      (hu.mul (sfam_Lo h1F hβ he hg)).add (sfam_Ga h1F hβ he hu hg)
    have T1 := st u1 _ hu1 hlam
    have T2 := st u2 _ hu2 hp1
    have T3 := st _ _ hp1 ha
    have T4 := st _ _ ha hp1
    have T5 := st u3 _ hu3 hp1
    have e0 : ∀ x, (2 * Real.pi)⁻¹ * H s x + dt C s x = (H2 s x + K s x) +
        ((u1 s x * Lo β (fun y => Real.log (rho s y)) x + Ga β e (u1 s) (fun y => Real.log (rho s y)) x) -
          (u2 s x * Lo β (dt p s) x + Ga β e (u2 s) (dt p s) x) +
          (dt p s x * Lo β (a s) x + Ga β e (dt p s) (a s) x) -
          (a s x * Lo β (dt p s) x + Ga β e (a s) (dt p s) x) +
          (u3 s x * Lo β (dt p s) x + Ga β e (u3 s) (dt p s) x)) := by
      intro x
      have g1 : Ga β e (u1 s) (fun y => Real.log (rho s y)) x =
          dt p s x * Ga β e (a s) (fun y => Real.log (rho s y)) x +
            a s x * Ga β e (dt p s) (fun y => Real.log (rho s y)) x :=
        Ga_mul_left β e _ (hp1.mdiff s x) (ha.mdiff s x)
      have g2 : Ga β e (u2 s) (dt p s) x = Real.log (rho s x) * Ga β e (a s) (dt p s) x +
          a s x * Ga β e (fun y => Real.log (rho s y)) (dt p s) x :=
        Ga_mul_left β e _ (hlam.mdiff s x) (ha.mdiff s x)
      have g3 : Ga β e (u3 s) (dt p s) x = psi s x * Ga β e (a s) (dt p s) x +
          a s x * Ga β e (psi s) (dt p s) x := Ga_mul_left β e _ (hpsi.mdiff s x) (ha.mdiff s x)
      have d1 : dt C s x = dt (fun s x => Real.log (kap s x)) s x * (a s x * rho s x) +
          Real.log (kap s x) * (a s x * Lo β (dt p s) x + Ga β e (a s) (dt p s) x) := by
        rw [← dar]; exact dt_mul hkk (ha.mul hrho) s x
      have d2 : dt psi s x = dt (fun s x => Real.log (rho s x)) s x + dt (fun s x => Real.log (kap s x)) s x :=
        dt_add hlam hkk s x
      have c1 := Ga_comm β e (dt p s) (fun y => Real.log (rho s y)) x
      have c2 := Ga_comm β e (dt p s) (a s) x
      have hd := dlam s x
      simp only [H, H2, K]
      rw [g1, g2, g3, d1, d2, f5, c1, c2]
      simp only [u1, u2, u3, psi]
      field_simp
      linear_combination (-2 * Real.pi * a s x) * hd
    rw [← intDiv_cmul, ← intDiv_add β (f := fun x => (2 * Real.pi)⁻¹ * H s x)
      (continuous_const.mul (hH.slice_cont s)) (hdC.slice_cont s)]
    refine intDiv_mod ((hH2.add hK).slice_cont s)
      ![fun x => u1 s x * Lo β (fun y => Real.log (rho s y)) x + Ga β e (u1 s) (fun y => Real.log (rho s y)) x,
        fun x => u2 s x * Lo β (dt p s) x + Ga β e (u2 s) (dt p s) x,
        fun x => dt p s x * Lo β (a s) x + Ga β e (dt p s) (a s) x,
        fun x => a s x * Lo β (dt p s) x + Ga β e (a s) (dt p s) x,
        fun x => u3 s x * Lo β (dt p s) x + Ga β e (u3 s) (dt p s) x] ![1, -1, 1, -1, 1] ?_ ?_ ?_
    · intro i
      fin_cases i
      exacts [T1.slice_cont s, T2.slice_cont s, T3.slice_cont s, T4.slice_cont s, T5.slice_cont s]
    · intro i
      fin_cases i
      exacts [stokes_fam h1F hβ he hu1 hlam s, stokes_fam h1F hβ he hu2 hp1 s,
        stokes_fam h1F hβ he hp1 ha s, stokes_fam h1F hβ he ha hp1 s, stokes_fam h1F hβ he hu3 hp1 s]
    · intro x
      rw [e0 x]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
  have hHK := hH2.add hK
  have dC : (deriv fun s => intDiv β (C s)) = fun s => intDiv β (dt C s) :=
    funext fun s => (hasDerivAt_intDiv β hC s).deriv
  have hsum : (2 * Real.pi)⁻¹ * deriv (fun s => intDiv β (H s)) s + deriv (fun s => intDiv β (dt C s)) s =
      intDiv β (dt (fun s x => H2 s x + K s x) s) := by
    have h1 := ((hasDerivAt_intDiv β hH s).const_mul (2 * Real.pi)⁻¹).add
      (hasDerivAt_intDiv β (sfam_dt hC) s)
    have h2 := hasDerivAt_intDiv β hHK s
    have h3 : (fun s => (2 * Real.pi)⁻¹ * intDiv β (H s) + intDiv β (dt C s)) =
        fun s => intDiv β fun x => H2 s x + K s x := funext step1
    rw [(hasDerivAt_intDiv β hH s).deriv, (hasDerivAt_intDiv β (sfam_dt hC) s).deriv]
    refine h1.unique ?_
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact congrFun h3 t
  change (2 * Real.pi)⁻¹ * deriv (fun s => intDiv β (H s)) s + deriv (deriv fun s => intDiv β (C s)) s = _
  rw [dC, hsum]
  -- the second derivative
  let w1 : ℝ → N → ℝ := fun s x => dt psi s x * a s x
  let w2 : ℝ → N → ℝ := fun s x => dt (dt p) s x * a s x
  let w3 : ℝ → N → ℝ := fun s x => dt p s x * q s x
  let w4 : ℝ → N → ℝ := fun s x => dt p s x * b s x
  have hw1 : SFam F w1 := hpsi1.mul ha
  have hw2 : SFam F w2 := hp2.mul ha
  have hw3 : SFam F w3 := hp1.mul hq
  have hw4 : SFam F w4 := hp1.mul hb
  have st (u g : ℝ → N → ℝ) (hu : SFam F u) (hg : SFam F g) :
      SFam F fun s x => u s x * Lo β (g s) x + Ga β e (u s) (g s) x :=
    (hu.mul (sfam_Lo h1F hβ he hg)).add (sfam_Ga h1F hβ he hu hg)
  rw [← intDiv_cmul]
  let Rh : ℝ → N → ℝ := fun s x => (2 * Real.pi)⁻¹ * (rho s x * kap s x * q s x -
      a s x * (R x * dt (dt p) s x - 2 * Real.pi * (rho s x * dt (dt psi) s x +
        dt (dt p) s x * Lo β (psi s) x - 2 * Ga β e (dt psi s) (dt p s) x)) +
      2 * Real.pi * (rho s x * kap s x * b s x + kap s x * Ga β e (a s) (psi s) x))
  have hRh : SFam F Rh := (hc _).mul ((((hrho.mul hkap).mul hq).sub (ha.mul ((hR.mul hp2).sub
    ((hc _).mul (((hrho.mul (sfam_dt hpsi1)).add (hp2.mul (sfam_Lo h1F hβ he hpsi))).sub
      ((hc _).mul (sfam_Ga h1F hβ he hpsi1 hp1))))))).add
        ((hc _).mul (((hrho.mul hkap).mul hb).add (hkap.mul (sfam_Ga h1F hβ he ha hpsi)))))
  refine intDiv_mod (A₀ := Rh s) (hRh.slice_cont s)
    ![fun x => w1 s x * Lo β (dt p s) x + Ga β e (w1 s) (dt p s) x,
      fun x => w2 s x * Lo β (psi s) x + Ga β e (w2 s) (psi s) x,
      fun x => w3 s x * Lo β (dt p s) x + Ga β e (w3 s) (dt p s) x,
      fun x => w4 s x * Lo β (dt p s) x + Ga β e (w4 s) (dt p s) x] ![1, -1, (2 * Real.pi)⁻¹, 1] ?_ ?_ ?_
  · intro i
    fin_cases i
    exacts [(st _ _ hw1 hp1).slice_cont s, (st _ _ hw2 hpsi).slice_cont s, (st _ _ hw3 hp1).slice_cont s,
      (st _ _ hw4 hp1).slice_cont s]
  · intro i
    fin_cases i
    exacts [stokes_fam h1F hβ he hw1 hp1 s, stokes_fam h1F hβ he hw2 hpsi s,
      stokes_fam h1F hβ he hw3 hp1 s, stokes_fam h1F hβ he hw4 hp1 s]
  · intro x
    have g1 : Ga β e (w1 s) (dt p s) x = dt psi s x * Ga β e (a s) (dt p s) x +
        a s x * Ga β e (dt psi s) (dt p s) x := Ga_mul_left β e _ (hpsi1.mdiff s x) (ha.mdiff s x)
    have g2 : Ga β e (w2 s) (psi s) x = dt (dt p) s x * Ga β e (a s) (psi s) x +
        a s x * Ga β e (dt (dt p) s) (psi s) x := Ga_mul_left β e _ (hp2.mdiff s x) (ha.mdiff s x)
    have g3 : Ga β e (w3 s) (dt p s) x = dt p s x * Ga β e (q s) (dt p s) x +
        q s x * Ga β e (dt p s) (dt p s) x := Ga_mul_left β e _ (hp1.mdiff s x) (hq.mdiff s x)
    have g4 : Ga β e (w4 s) (dt p s) x = dt p s x * Ga β e (b s) (dt p s) x +
        b s x * Ga β e (dt p s) (dt p s) x := Ga_mul_left β e _ (hp1.mdiff s x) (hb.mdiff s x)
    have dqr : dt (fun s x => q s x * rho s x) s x = q s x * Lo β (dt p s) x + Ga β e (q s) (dt p s) x := by
      rw [dt_mul hq hrho, f1, ← f3]; ring
    have dbr : dt (fun s x => rho s x * b s x) s x = b s x * Lo β (dt p s) x + Ga β e (b s) (dt p s) x +
        (2 * Real.pi)⁻¹ * R x * dt a s x := by
      rw [dt_mul hrho hb, f1, f4]; ring
    have daR : dt (fun s x => a s x * R x) s x = dt a s x * R x := by
      have h := dt_mul ha hR s x
      rw [dt_const] at h
      rw [h]; ring
    have dH2 : dt H2 s x = (2 * Real.pi)⁻¹ * (dt (dt p) s x * (q s x * rho s x - a s x * R x +
        2 * Real.pi * (rho s x * b s x)) + dt p s x * (q s x * Lo β (dt p s) x + Ga β e (q s) (dt p s) x -
          dt a s x * R x + 2 * Real.pi * (b s x * Lo β (dt p s) x + Ga β e (b s) (dt p s) x +
            (2 * Real.pi)⁻¹ * R x * dt a s x))) := by
      have i1 := (hq.mul hrho).sub (ha.mul hR)
      have i2 := (hc (2 * Real.pi)).mul (hrho.mul hb)
      have h1 := dt_mul (hc (2 * Real.pi)⁻¹) (hp1.mul (i1.add i2)) s x
      have h2 := dt_mul hp1 (i1.add i2) s x
      have h3 := dt_add i1 i2 s x
      have h4 := dt_sub (hq.mul hrho) (ha.mul hR) s x
      have h5 := dt_mul (hc (2 * Real.pi)) (hrho.mul hb) s x
      rw [dqr, daR] at h4
      rw [dbr, dt_const (fun _ => 2 * Real.pi)] at h5
      rw [h4, h5] at h3
      rw [h3] at h2
      rw [h2, dt_const (fun _ => (2 * Real.pi)⁻¹)] at h1
      refine h1.trans ?_
      ring
    have dK : dt K s x = dt (dt psi) s x * (a s x * rho s x) + dt psi s x * (a s x * Lo β (dt p s) x +
        Ga β e (a s) (dt p s) x) - (dt a s x * Ga β e (psi s) (dt p s) x + a s x *
          (Ga β e (dt psi s) (dt p s) x + Ga β e (psi s) (dt (dt p) s) x)) := by
      have h1 := dt_sub (hpsi1.mul (ha.mul hrho)) (ha.mul (sfam_Ga h1F hβ he hpsi hp1)) s x
      rw [dt_mul hpsi1 (ha.mul hrho), dt_mul ha (sfam_Ga h1F hβ he hpsi hp1), dar,
        dt_Ga h1F hβ he hpsi hp1] at h1
      exact h1
    have dHK := dt_add hH2 hK s x
    have h6 := f6 s x (hpsi.at s)
    have h7 := f7 s x
    have h2 := f2 s x
    have hr := hrn s x
    have c1 := Ga_comm β e (dt (dt p) s) (psi s) x
    simp only [SFam.coe_at] at h6
    -- the parallel gradients
    have par : dt a s x * Ga β e (psi s) (dt p s) x = (dt (dt p) s x - kap s x) * Ga β e (a s) (psi s) x := by
      apply mul_left_cancel₀ hr
      linear_combination Ga β e (psi s) (dt p s) x * h2 + h6 + Ga β e (a s) (psi s) x * h7
    have kq : Ga β e (dt p s) (dt p s) x = rho s x * dt (dt p) s x - rho s x * kap s x := by linarith
    rw [dHK, dH2, dK]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Rh]
    rw [g1, g2, g3, g4, c1, kq]
    simp only [w1, w2, w3, w4]
    field_simp
    linear_combination (-2 * Real.pi) * par

end WeightedYTD.Push
