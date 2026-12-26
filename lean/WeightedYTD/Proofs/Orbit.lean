/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.Corollary
public import WeightedYTD.Proofs.OrbitPotential
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Constancy
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The orbit of the reference metric under the complex torus

The energy along the orbit, and the proof that a uniform inequality on
test configurations forces the vanishing of the Futaki character.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

namespace KahlerTorus

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-! ### The energy along the orbit -/

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem intDiv_congr (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ} (h : ∀ x, f x = g x) :
    intDiv β f = intDiv β g :=
  congrArg _ (funext h)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem intDiv_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intDiv β (fun x => c * f x) = c * intDiv β f := by
  have h : intPow β (fun x => c * f x) = c * intPow β f := integralTopForm_mul_smul _ c f _
  unfold intDiv
  rw [h]
  ring

omit [T2Space M] [ConnectedSpace M] in
private theorem intDiv_add (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) : intDiv β (fun x => f x + g x) = intDiv β f + intDiv β g := by
  have h : intPow β (fun x => f x + g x) = intPow β f + intPow β g :=
    integralTopForm_add_smul_of_compactSpace _ (β.wedgePow _).isSmoothForm hf hg
  unfold intDiv
  rw [h, mul_add]

omit [CompactSpace M] [ConnectedSpace M] in
private theorem continuous_scal_ref : Continuous (scal D.ω₀) := by
  have h : scal D.ω₀ = D.kahler.toContMDiffRiemannianMetric.scalarCurvature := funext fun x => by
    rw [scal, dite_eq_left D.kahler]
  rw [h]
  exact Bundle.ContMDiffRiemannianMetric.continuous_scalarCurvature _

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem form_zero_eq : D.form 0 = D.ω₀ := by
  simp [form, addDdc, ddc]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem mom_zero_apply (x : M) (i : Fin r) : D.mom 0 x i = D.m i x := by
  have h : mvfderiv 𝓘(ℝ, E) (0 : SmoothFun E M) x = 0 := by
    have h0 : ((0 : SmoothFun E M) : M → ℝ) = fun _ => 0 := rfl
    rw [h0]; simp [mvfderiv, mfderiv_const]
  rw [mom, dcAt, h]
  exact (congrArg (D.m i x + ·) (mul_zero _)).trans (add_zero _)

variable (D) in
/-- The potential zero. -/
private def zeroPot : D.Pot where
  val := 0
  kahler := by
    change (D.form 0).IsKahlerForm E
    rw [form_zero_eq]
    exact D.kahler
  invariant _ _ := rfl

omit [ConnectedSpace M] in
private theorem scalPot_one_zero [ConnectedSpace M] (x : M) :
    D.scalPot (fun _ => 1) 0 x = scal D.ω₀ x := by
  have h := scalPot_one (zeroPot D) x
  rwa [show (zeroPot D).1 = 0 from rfl, form_zero_eq] at h

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem isWeight_const' (c : ℝ) : D.IsWeight fun _ => c :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩

omit [CompactSpace M] [ConnectedSpace M] in
private theorem mabuchi_zero' (v q : (Fin r → ℝ) → ℝ) : D.mabuchi v q 0 = 0 := by
  have h : ∀ t : ℝ, intDiv (D.form (t • (0 : SmoothFun E M))) (fun x =>
      (0 : SmoothFun E M) x * (q (D.mom (t • (0 : SmoothFun E M)) x) -
        D.scalPot v (t • (0 : SmoothFun E M)) x)) = 0 := fun t => by
    have h1 := intDiv_const_mul (D.form (t • (0 : SmoothFun E M))) 0 fun _ => 0
    simp only [zero_mul] at h1
    refine (intDiv_congr _ fun x => ?_).trans h1
    have h2 : (0 : SmoothFun E M) x = 0 := rfl
    rw [h2]
    ring
  unfold mabuchi
  simp only [h, intervalIntegral.integral_zero]

/-- The energy `M_{1, R}` is linear along the orbit of `0` in a fixed direction. -/
private theorem mabuchi_orbit (hV : FirstVariation D) (hF : FutakiIdentity D) (a : Fin r → ℝ)
    {u : ℝ → SmoothFun E M}
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2)) (h0 : u 0 = 0)
    (hK : ∀ σ, (D.form (u σ)).IsKahlerForm E) (hinv : ∀ σ b x, u σ (D.T.real b x) = u σ x)
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ)
    (hmom : ∀ σ x i, D.mom (u σ) x i = D.m i (D.T.imag (σ • a) x)) (S : ℝ) :
    D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (u S) =
      S * (2 * Real.pi * intDiv D.ω₀ fun x =>
        (scal D.ω₀ x - D.scalAverage) * ∑ i, a i * D.m i x) := by
  let P : ℝ → D.Pot := fun σ => ⟨u σ, hK σ, hinv σ⟩
  let γ : D.SmoothPath (P 0) (P S) :=
    { toFun := fun t => u (S * t)
      smooth := hsm.comp (f := fun p : ℝ × M => ((S * p.1, p.2) : ℝ × M))
        ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
      mem := fun t _ => ⟨hK _, hinv _⟩
      source := by simp only [mul_zero]; rfl
      target := by simp only [mul_one]; rfl }
  set C : ℝ := 2 * Real.pi * intDiv D.ω₀ fun x =>
    (scal D.ω₀ x - D.scalAverage) * ∑ i, a i * D.m i x with hC
  have hval : ∀ t : ℝ, (intDiv (D.form (γ.toFun t)) fun x => deriv (fun s => γ.toFun s x) t *
      (D.scalAverage - D.scalPot (fun _ => 1) (γ.toFun t) x)) = S * C := fun t => by
    have h1 := hF (fun _ => 1) (fun _ => D.scalAverage) (isPosWeight_one D) (isWeight_const' _) 0 a
      (P (S * t))
    have h2 : (intDiv D.ω₀ fun x => (D.scalPot (fun _ => 1) 0 x - D.scalAverage) *
        (0 + ∑ i, a i * D.mom 0 x i)) = intDiv D.ω₀ fun x =>
          (scal D.ω₀ x - D.scalAverage) * ∑ i, a i * D.m i x := by
      congr 1
      funext x
      simp only [scalPot_one_zero, mom_zero_apply, zero_add]
    rw [h2] at h1
    rw [hC, ← h1, ← mul_assoc, ← intDiv_const_mul]
    congr 1
    funext x
    have h3 : deriv (fun s => γ.toFun s x) t =
        S * (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag ((S * t) • a) x)) := by
      have h4 : HasDerivAt (fun s : ℝ => S * s) S t := by
        simpa using (hasDerivAt_id t).const_mul S
      have h5 := (hder (S * t) x).comp t h4
      rw [mul_comm] at h5
      exact h5.deriv
    rw [h3]
    simp only [P, hmom]
    change _ * (_ - D.scalPot (fun _ => 1) (u (S * t)) x) = _
    ring
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s =>
      D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (γ.toFun s) - s * (S * C)) 0
        (Set.Icc 0 1) t := fun t ht => by
    have h1 := hV (fun _ => 1) (fun _ => D.scalAverage) (isPosWeight_one D) (isWeight_const' _)
      _ _ γ t ht
    rw [hval] at h1
    have h2 := ((hasDerivAt_id t).mul_const (S * C)).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    exact (h1.fun_sub h2).congr_deriv (by simp)
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun t _ => by simp) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  replace h1 := norm_le_zero_iff.1 (h1.trans_eq (zero_mul _))
  have h2 : γ.toFun 1 = u S := by change u (S * 1) = _; rw [mul_one]
  have h3 : γ.toFun 0 = 0 := by change u (S * 0) = _; rw [mul_zero, h0]
  simp only [h2, h3, mabuchi_zero'] at h1
  linarith

/-- The energy `M_{1, R}` is linear along the orbit of `0` in a fixed direction. Its slope is a
nonzero multiple of the affine moment of `Scal - R` in this direction. -/
theorem exists_ordinary_orbit (hn : 0 < finrank ℂ E) (hG : DarvasBermanLu D)
    (hT : TorusIsometries D) (hM : ApostolovJubertLahdili D) (hV : FirstVariation D)
    (hF : FutakiIdentity D) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ a : Fin r → ℝ, ∃ U : ℝ → D.FinPot, D.IsWeakRay U ∧
      radial D.ordinary U = ((κ * intDiv D.ω₀ fun x =>
        (scal D.ω₀ x - D.scalAverage) * ∑ i, a i * D.m i x : ℝ) : EReal) := by
  refine ⟨2 * Real.pi, by positivity, fun a => ?_⟩
  obtain ⟨u, hsm, h0, hform, hinv, hder, hmom⟩ := exists_orbitPotential D a
  have hK : ∀ σ, (D.form (u σ)).IsKahlerForm E := fun σ => isKahlerForm_of_act _ (hform σ)
  have hfc : ∀ (w : SmoothFun E M) (c : ℝ), D.form (w + ContMDiffMap.const c) = D.form w := by
    intro w c
    simp only [form, addDdc, ddc, map_add, realIDelDelBar_const, add_zero]
  let P : ℝ → D.Pot := fun σ => ⟨u σ, hK σ, hinv σ⟩
  let L : ℝ → D.Pot := fun σ => ⟨u σ + ContMDiffMap.const (-D.energy (u σ)), by
    change (D.form _).IsKahlerForm E
    rw [hfc]
    exact hK σ, fun b x => congrArg (· + -D.energy (u σ)) (hinv σ b x)⟩
  have hL : ∀ σ x, (L σ).1 x = (P σ).1 x + -D.energy (u σ) := fun σ x => rfl
  have hLE : ∀ σ, D.energy (L σ).1 = 0 := fun σ => by
    rw [energy_add_const hn (P σ) (L σ) _ (hL σ)]
    exact add_neg_cancel _
  have hE0 : D.energyFin (D.toFin (zeroPot D)) = 0 := by
    rw [energyFin_toFin hG]
    have h1 := hLE 0
    have h2 := energy_add_const hn (P 0) (zeroPot D) 0 fun x => by
      change (0 : ℝ) = u 0 x + 0
      rw [h0]; exact (add_zero _).symm
    have h3 : ∀ t : ℝ, D.vol⁻¹ * intPow (D.form (t • (zeroPot D).1)) (zeroPot D).1 = 0 :=
        fun t => by
      have h4 : intPow (D.form (t • (zeroPot D).1)) (fun _ => (0 : ℝ) * 0) = 0 * _ :=
        integralTopForm_mul_smul _ 0 (fun _ => 0) _
      rw [zero_mul, zero_mul] at h4
      exact mul_eq_zero_of_right _ h4
    unfold energy
    simp only [h3, intervalIntegral.integral_zero]
  obtain ⟨A, hA, hA'⟩ := hT.2 ⟨D.toFin (zeroPot D), hE0⟩ ⟨zeroPot D, rfl, rfl⟩
  have htr : ∀ σ : ℝ, D.IsTranslate (σ • a) (zeroPot D) (L σ) := fun σ => by
    refine ⟨hLE σ, fun x y z => ?_⟩
    rw [show (zeroPot D).1 = 0 from rfl, form_zero_eq, ← hform σ x y z]
    exact congrArg (fun β : SmoothTwoForm 𝓘(ℝ, E) M => β.eval₂ x y z) (hfc _ _)
  have hray := hA.isRayFrom (sliceSegmentAxioms hG) a
  refine ⟨_, isWeakRay_of_isRayFrom ⟨zeroPot D, rfl, rfl⟩ hray, ?_⟩
  have hpos := isPosWeight_one D
  have hw := isWeight_const' (D := D) D.scalAverage
  unfold radial
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [hA' (s • a) (zeroPot D) (L s) hE0 (htr s), ordinary, hM.extends_smooth _ _ hpos hw,
    hM.add_const _ _ hpos hw (balanced_one hn) (P s) (L s) _ (hL s),
    mabuchi_orbit hV hF a hsm h0 hK hinv hder hmom s, ← EReal.coe_div,
    mul_div_cancel_left₀ _ hs.ne']

private theorem normT_nonneg (U : ℝ → D.FinPot) : 0 ≤ D.normT U := by
  unfold normT
  rw [Filter.limsup_eq]
  refine Real.sInf_nonneg fun b hb => ?_
  obtain ⟨s, hs, hs0⟩ := (hb.and (eventually_gt_atTop (0 : ℝ))).exists
  refine le_trans (div_nonneg ?_ hs0.le) hs
  exact Real.sInf_nonneg (by rintro _ ⟨a, o, u, -, -, rfl⟩; exact dist_nonneg)

/-- A uniform inequality on test configurations for the constant `R` forces all affine moment
equations: the energy has opposite slopes along opposite orbit rays, and none is negative. -/
theorem affineBalanced_of_uniform (hn : 0 < finrank ℂ E) (hG : DarvasBermanLu D)
    (hT : TorusIsometries D) (hM : ApostolovJubertLahdili D) (hV : FirstVariation D)
    (hF : FutakiIdentity D) (hO : D.OrdinarySlopes) (hW : D.WeightedSlopeSmooth) (hR : D.Reduction)
    (hAp : D.Approximation)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
      δ * D.normT U ≤ 𝒳.futaki (fun _ => 1) fun _ => D.scalAverage) :
    D.AffineBalanced (fun _ => 1) fun _ => D.scalAverage := by
  obtain ⟨κ, hκ, horb⟩ := exists_ordinary_orbit hn hG hT hM hV hF
  obtain ⟨δ, hδ, h⟩ := h
  have hpos := isPosWeight_one D
  have hw := isWeight_const' (D := D) D.scalAverage
  have hb := balanced_one (D := D) hn
  let J : (Fin r → ℝ) → ℝ := fun a =>
    intDiv D.ω₀ fun x => (scal D.ω₀ x - D.scalAverage) * ∑ i, a i * D.m i x
  have hge : ∀ a, 0 ≤ κ * J a := fun a => by
    obtain ⟨U, hU, hrad⟩ := horb a
    have hfin : radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U ≠ ⊤ :=
      hrad.trans_ne (EReal.coe_ne_top _)
    obtain ⟨c, 𝒳, W, hW1, -, hlim⟩ := transfer hn hG hM hO hW hR hAp hpos hw hb hU hfin
    have h1 := hlim _ _ hpos hw hb
    rw [show radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U = ((κ * J a : ℝ) : EReal)
      from hrad] at h1
    exact ge_of_tendsto' (EReal.tendsto_coe.1 h1) fun j => mul_nonneg (hW1 j).1.le
      ((mul_nonneg hδ.le (normT_nonneg _)).trans (h _ _ (hW1 j).2.1 (hW1 j).2.2))
  have hneg : ∀ a, J (-a) = -J a := fun a => by
    have h1 := intDiv_const_mul D.ω₀ (-1) fun x =>
      (scal D.ω₀ x - D.scalAverage) * ∑ i, a i * D.m i x
    rw [neg_one_mul] at h1
    refine (intDiv_congr _ fun x => ?_).trans h1
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  have hzero : ∀ a, J a = 0 := fun a => by
    have h1 := hge a
    have h2 := hge (-a)
    rw [hneg, mul_neg] at h2
    exact (mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left hκ
  intro c₀ c
  have hcS : Continuous fun x => scal D.ω₀ x - D.scalAverage :=
    continuous_scal_ref.sub continuous_const
  have hcm : Continuous fun x => ∑ i, c i * D.m i x :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (D.m i).contMDiff.continuous
  have h1 : (intDiv D.ω₀ fun x => scal D.ω₀ x - D.scalAverage) = 0 := by
    refine (intDiv_congr _ fun x => ?_).trans hb
    rw [scalPot_one_zero]
  have h2 := intDiv_add D.ω₀ (f := fun x => c₀ * (scal D.ω₀ x - D.scalAverage))
    (g := fun x => (scal D.ω₀ x - D.scalAverage) * ∑ i, c i * D.m i x)
    (continuous_const.mul hcS) (hcS.mul hcm)
  rw [intDiv_const_mul, h1, mul_zero, zero_add, show (intDiv D.ω₀ fun x =>
    (scal D.ω₀ x - D.scalAverage) * ∑ i, c i * D.m i x) = 0 from hzero c] at h2
  refine (intDiv_congr _ fun x => ?_).trans h2
  simp only [scalPot_one_zero, mom_zero_apply]
  ring

end KahlerTorus

end WeightedYTD
