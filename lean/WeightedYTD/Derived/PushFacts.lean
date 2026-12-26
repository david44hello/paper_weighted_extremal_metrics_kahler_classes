/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushOmega

/-!
# Tools for the weighted energy on curves: weights along families of potentials

The pointwise identities for the moment maps and the weights along a family of invariant potentials.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

/-- The derivative of `d^c u (ξ)` for a function that is constant along the field. -/
theorem flat_invariant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set F} (hO : IsOpen O)
    {a1 a2 u : F → ℝ} (ha1 : ContDiffOn ℝ ∞ a1 O) (ha2 : ContDiffOn ℝ ∞ a2 O) (hu : ContDiffOn ℝ ∞ u O)
    (e1 e2 : F) (hc1 : ∀ y ∈ O, pd e1 a1 y = pd e2 a2 y) (hc2 : ∀ y ∈ O, pd e2 a1 y = -pd e1 a2 y)
    (hinv : ∀ y ∈ O, a1 y * pd e1 u y + a2 y * pd e2 u y = 0) {z : F} (hz : z ∈ O) :
    pd e1 (fun y => a2 y * pd e1 u y - a1 y * pd e2 u y) z =
        a2 z * (pd e1 (pd e1 u) z + pd e2 (pd e2 u) z) ∧
      pd e2 (fun y => a2 y * pd e1 u y - a1 y * pd e2 u y) z =
        -(a1 z * (pd e1 (pd e1 u) z + pd e2 (pd e2 u) z)) := by
  have hu1 := smooth_pd hO hu e1
  have hu2 := smooth_pd hO hu e2
  have key (v : F) : pd v a1 z * pd e1 u z + a1 z * pd v (pd e1 u) z +
      (pd v a2 z * pd e2 u z + a2 z * pd v (pd e2 u) z) = 0 := by
    have h := pd_congr hO (g := fun _ => (0 : ℝ)) (fun y hy => hinv y hy) v hz
    rw [pd_const, pd_add hO (ha1.mul hu1) (ha2.mul hu2) v hz, pd_mul hO ha1 hu1 v hz,
      pd_mul hO ha2 hu2 v hz] at h
    exact h
  refine ⟨?_, ?_⟩
  · have k := key e2
    rw [pd_sub hO (ha2.mul hu1) (ha1.mul hu2) _ hz, pd_mul hO ha2 hu1 _ hz, pd_mul hO ha1 hu2 _ hz]
    rw [hc2 z hz, pd_comm hO hu hz e2 e1] at k
    rw [hc1 z hz]
    linear_combination -k
  · have k := key e1
    rw [pd_sub hO (ha2.mul hu1) (ha1.mul hu2) _ hz, pd_mul hO ha2 hu1 _ hz, pd_mul hO ha1 hu2 _ hz]
    rw [hc1 z hz, pd_comm hO hu hz e1 e2] at k
    rw [hc2 z hz]
    linear_combination k

section Inv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
  {β : SmoothTwoForm 𝓘(ℝ, F) N} {e : F} (h1F : finrank ℂ F = 1) (hβ : β.IsKahlerForm F) (he : e ≠ 0)
  {ξ : N → F} (hξ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F).tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, F) N))
  {m : SmoothFun F N} (hm : ∀ x (w : F), mvfderiv 𝓘(ℝ, F) m x w = -β.eval₂ x (ξ x) w)

include h1F he in
omit [T2Space N] in
theorem inv_chart {u : SmoothFun F N} (hu : ∀ x, mvfderiv 𝓘(ℝ, F) u x (ξ x) = 0) (x₀ : N) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    fre h1F he ξ x₀ z * pd e (inChart u x₀) z + fim h1F he ξ x₀ z * pd (Complex.I • e) (inChart u x₀) z = 0 := by
  let y := (extChartAt 𝓘(ℝ, F) x₀).symm z
  have h1 := hu y
  have h2 : mvfderiv 𝓘(ℝ, F) u y (ξ y) = fre h1F he ξ x₀ z * mvfderiv 𝓘(ℝ, F) u y (symmDeriv x₀ z e : F) +
      fim h1F he ξ x₀ z * mvfderiv 𝓘(ℝ, F) u y (Complex.I • symmDeriv x₀ z e : F) := by
    refine (congrArg (mvfderiv 𝓘(ℝ, F) u y) (field_eq h1F he (ξ := ξ) x₀ hz)).trans ?_
    refine (map_add (mvfderiv 𝓘(ℝ, F) u y) (fre h1F he ξ x₀ z • symmDeriv x₀ z e : F)
      (fim h1F he ξ x₀ z • (Complex.I • symmDeriv x₀ z e) : F)).trans ?_
    exact congrArg₂ (· + ·) (map_smul (mvfderiv 𝓘(ℝ, F) u y) _ _) (map_smul (mvfderiv 𝓘(ℝ, F) u y) _ _)
  rw [pd_apply, pd_apply, mvfderiv_chart' u x₀ hz, mvfderiv_chart' u x₀ hz, map_smul, ← h2]
  exact h1

include h1F hβ he hξ in
/-- `d (d^c u (ξ)) = -ι_ξ dd^c u` for a function that is constant along the field. -/
theorem Ga_Xo_inv {u : SmoothFun F N} (hu : ∀ x, mvfderiv 𝓘(ℝ, F) u x (ξ x) = 0) (Xu g : SmoothFun F N)
    (hX : ∀ x, Xu x = Xo ξ u x) (x : N) : Ga β e Xu g x = Lo β u x * Xo ξ g x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have huc := contDiffOn_inChart u x
  have h1 := fre_smooth h1F he hξ x
  have h2 := fim_smooth h1F he hξ x
  have a1 := Ga_chart h1F hβ he Xu g x hz
  have a2 := Lo_chart h1F hβ he u x hz
  have a3 := Xo_chart h1F he (ξ := ξ) g x hz
  rw [hx] at a1 a2 a3
  have b1 : Set.EqOn (inChart Xu x) (fun y => (2 * Real.pi)⁻¹ * (fim h1F he ξ x y * pd e (inChart u x) y -
      fre h1F he ξ x y * pd (Complex.I • e) (inChart u x) y)) (extChartAt 𝓘(ℝ, F) x).target := fun y hy =>
    (hX _).trans (Xo_chart h1F he u x hy)
  have hG := (h2.mul (smooth_pd hO huc e)).sub (h1.mul (smooth_pd hO huc (Complex.I • e)))
  obtain ⟨k1, k2⟩ := flat_invariant hO h1 h2 huc e (Complex.I • e) (fun y hy => (field_cr h1F he hξ x hy).1)
    (fun y hy => (field_cr h1F he hξ x hy).2) (fun y hy => inv_chart h1F he hu x hy) hz
  rw [a1, a2, a3, pd_congr hO b1 _ hz, pd_congr hO b1 _ hz, pd_const_mul hO hG _ _ hz,
    pd_const_mul hO hG _ _ hz, k1, k2, lap]
  ring

include h1F hβ he hm in
/-- The gradients of the moment map and of an invariant function are parallel. -/
theorem parallel {u : SmoothFun F N} (hu : ∀ x, mvfderiv 𝓘(ℝ, F) u x (ξ x) = 0) (g : SmoothFun F N) (x : N) :
    Ga β e m u x * Ga β e g u x = Ga β e u u x * Ga β e m g x := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have a1 := Ga_chart h1F hβ he m u x hz
  have a2 := Ga_chart h1F hβ he g u x hz
  have a3 := Ga_chart h1F hβ he u u x hz
  have a4 := Ga_chart h1F hβ he m g x hz
  have a5 := inv_chart h1F he hu x hz
  have h0 := (dens_pos hβ he x hz).ne'
  obtain ⟨h3, h4⟩ := moment_chart h1F hβ he hm x hz
  rw [hx] at a1 a2 a3 a4
  rw [a1, a2, a3, a4, h3, h4]
  field_simp
  linear_combination (pd e (inChart u x) (extChartAt 𝓘(ℝ, F) x x) *
    pd (Complex.I • e) (inChart g x) (extChartAt 𝓘(ℝ, F) x x) -
      pd (Complex.I • e) (inChart u x) (extChartAt 𝓘(ℝ, F) x x) *
        pd e (inChart g x) (extChartAt 𝓘(ℝ, F) x x)) * a5

end Inv

end WeightedYTD.Push
