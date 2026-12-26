/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushVar

/-!
# Tools for the weighted energy on curves: weights

Chain rules for `v ∘ m`, and the weighted scalar curvature in terms of the scalar curvature and of
Laplacians, in every dimension.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

variable {r : ℕ}

/-- The partial derivative of a weight. -/
def par (i : Fin r) (v : (Fin r → ℝ) → ℝ) : (Fin r → ℝ) → ℝ := pd (Pi.single i 1) v

theorem par_smooth {O : Set (Fin r → ℝ)} (hO : IsOpen O) {v : (Fin r → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v O)
    (i : Fin r) : ContDiffOn ℝ ∞ (par i v) O := smooth_pd hO hv _

theorem fderiv_eq_sum {O : Set (Fin r → ℝ)} {v : (Fin r → ℝ) → ℝ} (y w : Fin r → ℝ) :
    fderiv ℝ v y w = ∑ i, par i v y * w i := by
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Pi.single i (w i) : Fin r → ℝ) = w i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem second_par {O : Set (Fin r → ℝ)} (hO : IsOpen O) {v : (Fin r → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v O)
    {y : Fin r → ℝ} (hy : y ∈ O) (i j : Fin r) :
    iteratedFDeriv ℝ 2 v y ![Pi.single i 1, Pi.single j 1] = par i (par j v) y := by
  rw [iteratedFDeriv_two_apply]
  exact (pd_pd hO hv hy _ _).symm

section Flat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chain rule for a weight. -/
theorem pd_weight {U : Set F} (hU : IsOpen U) {O : Set (Fin r → ℝ)} (hO : IsOpen O)
    {v : (Fin r → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v O) {m : Fin r → F → ℝ} (hm : ∀ i, ContDiffOn ℝ ∞ (m i) U)
    (hmO : ∀ z ∈ U, (fun i => m i z) ∈ O) (w : F) {z : F} (hz : z ∈ U) :
    pd w (fun y => v fun i => m i y) z = ∑ i, par i v (fun i => m i z) * pd w (m i) z := by
  have h1 : HasFDerivAt (fun y i => m i y) (ContinuousLinearMap.pi fun i => fderiv ℝ (m i) z) z :=
    hasFDerivAt_pi.2 fun i => (smooth_diff hU (hm i) hz).hasFDerivAt
  have h2 := (smooth_diff hO hv (hmO z hz)).hasFDerivAt
  have h3 := congrArg (fun L : F →L[ℝ] ℝ => L w) (h2.comp z h1).fderiv
  refine Eq.trans h3 ?_
  exact fderiv_eq_sum (O := O) _ _

theorem smooth_weight {U : Set F} {O : Set (Fin r → ℝ)}
    {v : (Fin r → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v O) {m : Fin r → F → ℝ} (hm : ∀ i, ContDiffOn ℝ ∞ (m i) U)
    (hmO : ∀ z ∈ U, (fun i => m i z) ∈ O) : ContDiffOn ℝ ∞ (fun y => v fun i => m i y) U :=
  hv.comp (contDiffOn_pi.2 hm) hmO

theorem pd_pd_weight {U : Set F} (hU : IsOpen U) {O : Set (Fin r → ℝ)} (hO : IsOpen O)
    {v : (Fin r → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v O) {m : Fin r → F → ℝ} (hm : ∀ i, ContDiffOn ℝ ∞ (m i) U)
    (hmO : ∀ z ∈ U, (fun i => m i z) ∈ O) (w : F) {z : F} (hz : z ∈ U) :
    pd w (pd w fun y => v fun i => m i y) z = ∑ i, par i v (fun i => m i z) * pd w (pd w (m i)) z +
      ∑ i, ∑ j, par i (par j v) (fun i => m i z) * (pd w (m i) z * pd w (m j) z) := by
  rw [pd_congr hU (fun y hy => pd_weight hU hO hv hm hmO w hy) w hz]
  have h1 (i : Fin r) : ContDiffOn ℝ ∞ (fun y => par i v fun i => m i y) U :=
    smooth_weight (par_smooth hO hv i) hm hmO
  have h2 : pd w (fun y => ∑ i, par i v (fun i => m i y) * pd w (m i) y) z =
      ∑ i, pd w (fun y => par i v (fun i => m i y) * pd w (m i) y) z := by
    have h3 := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (smooth_diff hU ((h1 i).mul (smooth_pd hU (hm i) w)) hz).hasFDerivAt).fderiv
    refine (congrArg (fun L : F →L[ℝ] ℝ => L w) h3).trans ?_
    simp only [pd_apply]
    rw [FunLike.coe_sum, Finset.sum_apply]
  rw [h2, Finset.sum_congr rfl fun i _ => pd_mul hU (h1 i) (smooth_pd hU (hm i) w) w hz,
    Finset.sum_add_distrib, add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_weight hU hO (par_smooth hO hv j) hm hmO w hz, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end Flat

theorem sum_rearrange {n : ℕ} (p : Fin r → ℝ) (q : Fin r → Fin r → ℝ) (T : Fin n → Fin r → ℝ)
    (X : Fin n → Fin r → Fin r → ℝ) :
    -(2 * ∑ k, 2⁻¹ * (∑ i, p i * T k i + ∑ i, ∑ j, q i j * X k i j)) =
      ∑ i, p i * -(2 * ∑ k, 2⁻¹ * T k i) - ∑ i, ∑ j, q i j * ∑ k, X k i j := by
  have h1 : ∑ i, p i * -(2 * ∑ k, 2⁻¹ * T k i) = -∑ k, ∑ i, p i * T k i := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  have h2 : ∑ i, ∑ j, q i j * ∑ k, X k i j = ∑ k, ∑ i, ∑ j, q i j * X k i j := by
    rw [Finset.sum_comm (γ := Fin n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (γ := Fin n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

section Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- The value of `i∂∂bar f` on a complex line. -/
theorem ddbar_line (f : SmoothFun F N) (x : N) (w : F) :
    (realIDelDelBar F f).eval₂ x w (Complex.I • w : F) = 2⁻¹ * lap w (inChart f x) (extChartAt 𝓘(ℝ, F) x x) := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x
  have h1 := realIDelDelBar_inChartAt f x hz w (Complex.I • w)
  rw [RoughForm.inChartAt_extChartAt_self] at h1
  refine (SmoothBundleForm.eval₂_apply (realIDelDelBar F f) x w (Complex.I • w : F)).trans (Eq.trans h1 ?_)
  rw [lap, pd_pd hO (contDiffOn_inChart f x) hz, pd_pd hO (contDiffOn_inChart f x) hz, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg]
  ring

theorem mvf_self (f : SmoothFun F N) (x : N) (w : F) :
    pd w (inChart f x) (extChartAt 𝓘(ℝ, F) x x) = mvfderiv 𝓘(ℝ, F) f x w := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have h1 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x) :=
    (f.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
  have h2 := h1.2
  rw [writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at h2
  have h3 := congrArg (fun L : F →L[ℝ] ℝ => L w) h2.fderiv
  exact h3

variable [FiniteDimensional ℂ F]

/-- A vector in a unitary frame. -/
theorem frame_expand {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) (x : N) {n : ℕ}
    (e : Basis (Fin n) ℂ F) (h1 : ∀ i j, β.eval₂ x (e i) (e j) = 0)
    (h2 : ∀ i j, β.eval₂ x (e i) (Complex.I • e j : F) = if i = j then 1 else 0) (u w : F) :
    β.eval₂ x u (Complex.I • w : F) = ∑ k, (β.eval₂ x u (e k) * β.eval₂ x w (e k) +
      β.eval₂ x u (Complex.I • e k : F) * β.eval₂ x w (Complex.I • e k : F)) := by
  let B : F → F → ℝ := fun a b => β.eval₂ x a b
  have hadd (a b c : F) : B a (b + c) = B a b + B a c := SmoothBundleForm.eval₂_add_right β x a b c
  have hsm (t : ℝ) (a b : F) : B a (t • b) = t * B a b := SmoothBundleForm.eval₂_smul_right β x t a b
  have hsw (a b : F) : B a b = -B b a := SmoothBundleForm.eval₂_swap β x a b
  have hI (a b : F) : B (Complex.I • a) (Complex.I • b) = B a b := kahler_I_I hβ x a b
  have hsum (a : F) (g : Fin n → F) : B a (∑ k, g k) = ∑ k, B a (g k) := by
    let L : F →+ ℝ := { toFun := B a, map_zero' := by simpa using hsm 0 a 0, map_add' := hadd a }
    exact map_sum L g Finset.univ
  have hexp : w = ∑ k, ((e.repr w k).re • e k + (e.repr w k).im • (Complex.I • e k)) := by
    conv_lhs => rw [← e.sum_repr w]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← Complex.re_add_im (e.repr w k), add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hre (k : Fin n) : B w (Complex.I • e k) = (e.repr w k).re := by
    rw [hsw, hexp, hsum]
    simp only [hadd, hsm]
    have h3 (j : Fin n) : B (Complex.I • e k) (e j) = -(if j = k then 1 else 0) := by
      rw [hsw]; exact congrArg Neg.neg (h2 j k)
    have h4 (j : Fin n) : B (Complex.I • e k) (Complex.I • e j) = 0 := (hI _ _).trans (h1 k j)
    simp [h3, h4]
  have him (k : Fin n) : B w (e k) = -(e.repr w k).im := by
    rw [hsw, hexp, hsum]
    simp only [hadd, hsm]
    have h3 (j : Fin n) : B (e k) (e j) = 0 := h1 k j
    have h4 (j : Fin n) : B (e k) (Complex.I • e j) = if k = j then 1 else 0 := h2 k j
    simp [h3, h4]
  change B u (Complex.I • w) = ∑ k, (B u (e k) * B w (e k) + B u (Complex.I • e k) * B w (Complex.I • e k))
  have hexpI : Complex.I • w = ∑ k, ((e.repr w k).re • (Complex.I • e k) + (-(e.repr w k).im) • e k) := by
    conv_lhs => rw [hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_add, smul_comm Complex.I (e.repr w k).re, smul_comm Complex.I (e.repr w k).im,
      smul_smul Complex.I, Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul]
  rw [hexpI, hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hadd, hsm, hsm, hre, him]
  ring

/-- The weighted scalar curvature in terms of the scalar curvature and of Laplacians. -/
theorem scalV_eq [T2Space N] {β : SmoothTwoForm 𝓘(ℝ, F) N} (hβ : β.IsKahlerForm F) {ξ : Fin r → N → F}
    {m : Fin r → SmoothFun F N} (hm : ∀ i x (w : F), mvfderiv 𝓘(ℝ, F) (m i) x w = -β.eval₂ x (ξ i x) w)
    {O : Set (Fin r → ℝ)} (hO : IsOpen O) {v : (Fin r → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v O)
    (hmO : ∀ x, (fun i => m i x) ∈ O) (V : SmoothFun F N) (hV : ∀ x, V x = v fun i => m i x) (x : N) :
    scalV β ξ (fun y i => m i y) v x = v (fun i => m i x) * scal β x + laplacian β V x +
      ∑ i, par i v (fun i => m i x) * laplacian β (m i) x := by
  obtain ⟨e, h1, h2⟩ := exists_unitary hβ x
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hU := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x
  have hx : (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x x) = x := extChartAt_to_inv x
  have hVf : (fun y => v fun i => m i y) = V := funext fun y => (hV y).symm
  have hVc : inChart V x = fun z => v fun i => inChart (m i) x z := funext fun z => hV _
  have hmc := fun i => contDiffOn_inChart (m i) x
  have hx2 : (fun i => inChart (m i) x (extChartAt 𝓘(ℝ, F) x x)) = fun i => m i x :=
    funext fun i => congrArg (m i) hx
  have hl (k : Fin (finrank ℂ F)) : lap (e k) (inChart V x) (extChartAt 𝓘(ℝ, F) x x) =
      ∑ i, par i v (fun i => m i x) * lap (e k) (inChart (m i) x) (extChartAt 𝓘(ℝ, F) x x) +
        ∑ i, ∑ j, par i (par j v) (fun i => m i x) * (β.eval₂ x (ξ i x) (e k) * β.eval₂ x (ξ j x) (e k) +
          β.eval₂ x (ξ i x) (Complex.I • e k : F) * β.eval₂ x (ξ j x) (Complex.I • e k : F)) := by
    rw [lap, hVc, pd_pd_weight hU hO hv hmc (fun z _ => hmO _) _ hz,
      pd_pd_weight hU hO hv hmc (fun z _ => hmO _) _ hz, hx2]
    simp only [mvf_self, hm, lap, mul_add, Finset.sum_add_distrib, neg_mul_neg]
    ring
  have hlap : laplacian β V x = ∑ i, par i v (fun i => m i x) * laplacian β (m i) x -
      ∑ i, ∑ j, par i (par j v) (fun i => m i x) * β.eval₂ x (ξ i x) (Complex.I • ξ j x : F) := by
    rw [laplacian_frame hβ V x e h1 h2]
    simp only [laplacian_frame hβ _ x e h1 h2, ddbar_line, hl, frame_expand hβ x e h1 h2 (ξ _ x) (ξ _ x)]
    exact sum_rearrange _ _ _ _
  have hs : ∑ i, ∑ j, iteratedFDeriv ℝ 2 v (fun i => m i x) ![Pi.single i 1, Pi.single j 1] *
      β.eval₂ x (ξ i x) (Complex.I • ξ j x : F) =
        ∑ i, ∑ j, par i (par j v) (fun i => m i x) * β.eval₂ x (ξ i x) (Complex.I • ξ j x : F) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [second_par hO hv (hmO x)]
  rw [scalV, hs, hVf, two_mul]
  linear_combination hlap

end Manifold

end WeightedYTD.Push
