/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tools for the weighted energy on curves: directional derivatives on open sets

Real functions that are smooth on an open set of a normed space, with directional derivatives as
functions on the space.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set F} {f g : F → ℝ} {z : F}

/-- The directional derivative. -/
def pd (v : F) (f : F → ℝ) : F → ℝ := fun z => fderiv ℝ f z v

theorem pd_apply (v : F) (f : F → ℝ) (z : F) : pd v f z = fderiv ℝ f z v := rfl

theorem smooth_diff (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hz : z ∈ O) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)

theorem smooth_pd (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (v : F) : ContDiffOn ℝ ∞ (pd v f) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

theorem pd_congr (hO : IsOpen O) (h : Set.EqOn f g O) (v : F) : Set.EqOn (pd v f) (pd v g) O := by
  intro z hz
  have h1 : f =ᶠ[𝓝 z] g := by filter_upwards [hO.mem_nhds hz] with w hw using h hw
  rw [pd_apply, pd_apply, h1.fderiv_eq]

theorem pd_comm (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hz : z ∈ O) (v w : F) :
    pd v (pd w f) z = pd w (pd v f) z := by
  have h0 : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hO.mem_nhds hz)
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h0.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h2 (a b : F) : pd a (pd b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    change fderiv ℝ (fun y => fderiv ℝ f y b) z a = _
    rw [fderiv_clm_apply h1 (differentiableAt_const b)]
    simp
  rw [h2, h2]
  exact (h0.isSymmSndFDerivAt (by simp)) v w

theorem pd_pd (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hz : z ∈ O) (a b : F) :
    pd a (pd b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
  have h0 : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hO.mem_nhds hz)
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h0.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ f y b) z a = _
  rw [fderiv_clm_apply h1 (differentiableAt_const b)]
  simp

theorem pd_add (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (v : F) (hz : z ∈ O) :
    pd v (fun y => f y + g y) z = pd v f z + pd v g z := by
  simp only [pd_apply]
  rw [fderiv_fun_add (smooth_diff hO hf hz) (smooth_diff hO hg hz)]; rfl

theorem pd_sub (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (v : F) (hz : z ∈ O) :
    pd v (fun y => f y - g y) z = pd v f z - pd v g z := by
  simp only [pd_apply]
  rw [fderiv_fun_sub (smooth_diff hO hf hz) (smooth_diff hO hg hz)]; rfl

theorem pd_mul (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (v : F) (hz : z ∈ O) :
    pd v (fun y => f y * g y) z = pd v f z * g z + f z * pd v g z := by
  simp only [pd_apply]
  rw [fderiv_fun_mul (smooth_diff hO hf hz) (smooth_diff hO hg hz)]
  simp; ring

theorem pd_const_mul (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (c : ℝ) (v : F) (hz : z ∈ O) :
    pd v (fun y => c * f y) z = c * pd v f z := by
  simp only [pd_apply]
  rw [fderiv_const_mul (smooth_diff hO hf hz)]; rfl

theorem pd_const (c : ℝ) (v : F) : pd v (fun _ => c) z = 0 := by
  simp [pd_apply]

theorem pd_log (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (h0 : ∀ y ∈ O, f y ≠ 0) (v : F) (hz : z ∈ O) :
    pd v (fun y => Real.log (f y)) z = pd v f z / f z := by
  simp only [pd_apply]
  rw [fderiv.log (smooth_diff hO hf hz) (h0 z hz)]
  simp; ring

theorem pd_div (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (h0 : ∀ y ∈ O, g y ≠ 0) (v : F) (hz : z ∈ O) :
    pd v (fun y => f y / g y) z = (pd v f z * g z - f z * pd v g z) / g z ^ 2 := by
  have h1 : ContDiffOn ℝ ∞ (fun y => (g y)⁻¹) O := hg.inv h0
  have h2 : pd v (fun y => (g y)⁻¹) z = -pd v g z / g z ^ 2 := by
    have h3 := ((hasDerivAt_inv (h0 z hz)).comp_hasFDerivAt z (smooth_diff hO hg hz).hasFDerivAt).fderiv
    have h4 := congrArg (fun L : F →L[ℝ] ℝ => L v) h3
    change fderiv ℝ (fun y => (g y)⁻¹) z v = _ at h4
    rw [pd_apply, h4, pd_apply]
    simp; ring
  have h3 : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := funext fun y => div_eq_mul_inv _ _
  rw [h3, pd_mul hO hf h1 v hz, h2]
  have := h0 z hz
  field_simp
  ring

/-- Second derivatives of a product. -/
theorem pd_pd_mul (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (v w : F)
    (hz : z ∈ O) :
    pd v (pd w fun y => f y * g y) z = pd v (pd w f) z * g z + pd w f z * pd v g z +
      (pd v f z * pd w g z + f z * pd v (pd w g) z) := by
  have h1 := pd_congr hO (g := fun y => pd w f y * g y + f y * pd w g y)
    (fun y hy => pd_mul hO hf hg w hy) v hz
  rw [h1, pd_add hO ((smooth_pd hO hf w).mul hg) (hf.mul (smooth_pd hO hg w)) v hz,
    pd_mul hO (smooth_pd hO hf w) hg v hz, pd_mul hO hf (smooth_pd hO hg w) v hz]

theorem pd_pd_sub (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (v w : F)
    (hz : z ∈ O) :
    pd v (pd w fun y => f y - g y) z = pd v (pd w f) z - pd v (pd w g) z := by
  rw [pd_congr hO (g := fun y => pd w f y - pd w g y) (fun y hy => pd_sub hO hf hg w hy) v hz,
    pd_sub hO (smooth_pd hO hf w) (smooth_pd hO hg w) v hz]

theorem pd_pd_add (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (v w : F)
    (hz : z ∈ O) :
    pd v (pd w fun y => f y + g y) z = pd v (pd w f) z + pd v (pd w g) z := by
  rw [pd_congr hO (g := fun y => pd w f y + pd w g y) (fun y hy => pd_add hO hf hg w hy) v hz,
    pd_add hO (smooth_pd hO hf w) (smooth_pd hO hg w) v hz]

/-- The flat identity behind the commutator of the Laplacian with a Hamiltonian derivation. Here
`a1 + i a2` is holomorphic, `W` is the density, and `u ↦ a2 u_1 - a1 u_2` the derivation. -/
theorem flat_commutator (hO : IsOpen O) {a1 a2 W u : F → ℝ} (ha1 : ContDiffOn ℝ ∞ a1 O)
    (ha2 : ContDiffOn ℝ ∞ a2 O) (hW : ContDiffOn ℝ ∞ W O) (hu : ContDiffOn ℝ ∞ u O)
    (hW0 : ∀ y ∈ O, W y ≠ 0) (e1 e2 : F) (hc1 : ∀ y ∈ O, pd e1 a1 y = pd e2 a2 y)
    (hc2 : ∀ y ∈ O, pd e2 a1 y = -pd e1 a2 y) (hz : z ∈ O) :
    (pd e1 (pd e1 fun y => a2 y * pd e1 u y - a1 y * pd e2 u y) z +
        pd e2 (pd e2 fun y => a2 y * pd e1 u y - a1 y * pd e2 u y) z) / W z =
      ((a2 z * pd e1 W z - a1 z * pd e2 W z + W z * (pd e1 a2 z - pd e2 a1 z)) / W z) *
          ((pd e1 (pd e1 u) z + pd e2 (pd e2 u) z) / W z) +
        (a2 z * pd e1 (fun y => (pd e1 (pd e1 u) y + pd e2 (pd e2 u) y) / W y) z -
          a1 z * pd e2 (fun y => (pd e1 (pd e1 u) y + pd e2 (pd e2 u) y) / W y) z) := by
  have hu1 := smooth_pd hO hu e1
  have hu2 := smooth_pd hO hu e2
  have hu11 := smooth_pd hO hu1 e1
  have hu22 := smooth_pd hO hu2 e2
  have hnum := hu11.add hu22
  -- the coefficients are harmonic
  have hh1 : pd e1 (pd e1 a1) z + pd e2 (pd e2 a1) z = 0 := by
    rw [pd_congr hO (g := pd e2 a2) (fun y hy => hc1 y hy) e1 hz,
      pd_congr hO (g := fun y => (-1 : ℝ) * pd e1 a2 y) (fun y hy => by rw [hc2 y hy]; ring) e2 hz,
      pd_const_mul hO (smooth_pd hO ha2 e1) _ _ hz, pd_comm hO ha2 hz e1 e2]
    ring
  have hh2 : pd e1 (pd e1 a2) z + pd e2 (pd e2 a2) z = 0 := by
    rw [pd_congr hO (g := fun y => (-1 : ℝ) * pd e2 a1 y) (fun y hy => by have := hc2 y hy; dsimp only; linarith) e1 hz,
      pd_const_mul hO (smooth_pd hO ha1 e2) _ _ hz,
      pd_congr hO (g := pd e1 a1) (fun y hy => (hc1 y hy).symm) e2 hz, pd_comm hO ha1 hz e1 e2]
    ring
  -- third derivatives of `u`
  have c1 : pd e2 (pd e2 (pd e1 u)) z = pd e1 (pd e2 (pd e2 u)) z := by
    rw [pd_congr hO (g := pd e1 (pd e2 u)) (fun y hy => pd_comm hO hu hy e2 e1) e2 hz,
      pd_comm hO hu2 hz e2 e1]
  have c2 : pd e1 (pd e1 (pd e2 u)) z = pd e2 (pd e1 (pd e1 u)) z := by
    rw [pd_congr hO (g := pd e2 (pd e1 u)) (fun y hy => pd_comm hO hu hy e1 e2) e1 hz,
      pd_comm hO hu1 hz e1 e2]
  have hW1 := hW0 z hz
  rw [pd_pd_sub hO (ha2.mul hu1) (ha1.mul hu2) e1 e1 hz, pd_pd_sub hO (ha2.mul hu1) (ha1.mul hu2) e2 e2 hz,
    pd_pd_mul hO ha2 hu1 e1 e1 hz, pd_pd_mul hO ha2 hu1 e2 e2 hz, pd_pd_mul hO ha1 hu2 e1 e1 hz,
    pd_pd_mul hO ha1 hu2 e2 e2 hz, pd_div hO hnum hW hW0 e1 hz, pd_div hO hnum hW hW0 e2 hz,
    pd_add hO hu11 hu22 e1 hz, pd_add hO hu11 hu22 e2 hz, c1, c2, pd_comm hO hu hz e2 e1,
    hc1 z hz, hc2 z hz]
  field_simp
  linear_combination (pd e1 u z * W z) * hh2 - (pd e2 u z * W z) * hh1

/-- The flat identity for the moment map of the Ricci form. `L` is `log W`. -/
theorem flat_ricci_moment (hO : IsOpen O) {a1 a2 L : F → ℝ} (ha1 : ContDiffOn ℝ ∞ a1 O)
    (ha2 : ContDiffOn ℝ ∞ a2 O) (hL : ContDiffOn ℝ ∞ L O) (e1 e2 : F)
    (hc1 : ∀ y ∈ O, pd e1 a1 y = pd e2 a2 y) (hc2 : ∀ y ∈ O, pd e2 a1 y = -pd e1 a2 y)
    (hinv : ∀ y ∈ O, a1 y * pd e1 L y + a2 y * pd e2 L y + 2 * pd e1 a1 y = 0) (hz : z ∈ O) :
    pd e1 (fun y => a2 y * pd e1 L y - a1 y * pd e2 L y + 2 * pd e1 a2 y) z =
        a2 z * (pd e1 (pd e1 L) z + pd e2 (pd e2 L) z) ∧
      pd e2 (fun y => a2 y * pd e1 L y - a1 y * pd e2 L y + 2 * pd e1 a2 y) z =
        -(a1 z * (pd e1 (pd e1 L) z + pd e2 (pd e2 L) z)) := by
  have hL1 := smooth_pd hO hL e1
  have hL2 := smooth_pd hO hL e2
  have ha11 := smooth_pd hO ha1 e1
  have ha21 := smooth_pd hO ha2 e1
  have hG := (ha2.mul hL1).sub (ha1.mul hL2)
  have key (v : F) : pd v a1 z * pd e1 L z + a1 z * pd v (pd e1 L) z +
      (pd v a2 z * pd e2 L z + a2 z * pd v (pd e2 L) z) + 2 * pd v (pd e1 a1) z = 0 := by
    have h := pd_congr hO (g := fun _ => (0 : ℝ)) (fun y hy => hinv y hy) v hz
    rw [pd_const, pd_add hO ((ha1.mul hL1).add (ha2.mul hL2)) (contDiffOn_const.mul ha11) v hz,
      pd_add hO (ha1.mul hL1) (ha2.mul hL2) v hz, pd_mul hO ha1 hL1 v hz, pd_mul hO ha2 hL2 v hz,
      pd_const_mul hO ha11 _ v hz] at h
    exact h
  have hexp (v : F) : pd v (fun y => a2 y * pd e1 L y - a1 y * pd e2 L y + 2 * pd e1 a2 y) z =
      (pd v a2 z * pd e1 L z + a2 z * pd v (pd e1 L) z) -
        (pd v a1 z * pd e2 L z + a1 z * pd v (pd e2 L) z) + 2 * pd v (pd e1 a2) z := by
    rw [pd_add hO hG (contDiffOn_const.mul ha21) v hz, pd_sub hO (ha2.mul hL1) (ha1.mul hL2) v hz,
      pd_mul hO ha2 hL1 v hz, pd_mul hO ha1 hL2 v hz, pd_const_mul hO ha21 _ v hz]
  have d1 : pd e1 (pd e1 a2) z = -pd e2 (pd e1 a1) z := by
    rw [pd_congr hO (g := fun y => (-1 : ℝ) * pd e2 a1 y) (fun y hy => by have := hc2 y hy; dsimp only; linarith) e1 hz,
      pd_const_mul hO (smooth_pd hO ha1 e2) _ _ hz, pd_comm hO ha1 hz e1 e2]
    ring
  have d2 : pd e2 (pd e1 a2) z = pd e1 (pd e1 a1) z := by
    rw [pd_comm hO ha2 hz e2 e1, pd_congr hO (g := pd e1 a1) (fun y hy => (hc1 y hy).symm) e1 hz]
  refine ⟨?_, ?_⟩
  · have k := key e2
    rw [hexp, d1]
    rw [hc2 z hz, pd_comm hO hL hz e2 e1] at k
    rw [hc1 z hz]
    linear_combination -k
  · have k := key e1
    rw [hexp, d2]
    rw [hc1 z hz, pd_comm hO hL hz e1 e2] at k
    rw [hc2 z hz]
    linear_combination k

end WeightedYTD.Push
