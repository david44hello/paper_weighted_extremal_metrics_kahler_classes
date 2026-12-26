/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Symmetry
public import WeightedYTD.Proofs.OrbitPotential
public import WeightedYTD.Proofs.Constants
import WeightedYTD.Derived.InvConst
import WeightedYTD.Derived.InvOrbit

/-!
# The weighted Mabuchi energy is invariant

The derivative of the energy along an orbit of the complex torus is an affine moment of `Scal_v - q`. It
vanishes when all affine moment equations hold.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

omit [T2Space M] [CompactSpace M] in
private theorem intDiv_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intDiv β (fun x => c * f x) = c * intDiv β f := by
  have h : intPow β (fun x => c * f x) = c * intPow β f := integralTopForm_mul_smul _ c f _
  unfold intDiv
  rw [h]
  ring

omit [T2Space M] [CompactSpace M] in
private theorem form_add_const (u : SmoothFun E M) (c : ℝ) :
    D.form (u + ContMDiffMap.const c) = D.form u := by
  simp only [form, addDdc, ddc, map_add, realIDelDelBar_const, add_zero]

omit [CompactSpace M] in
/-- If all affine moment equations hold, the energy is constant along a path of potentials whose
velocity is at every time an affine function of the moment map. -/
private theorem mabuchi_eq_of_affine_velocity (hV : FirstVariation D) (hF : FutakiIdentity D)
    {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q) (hb : D.AffineBalanced v q)
    {u w : D.Pot} (γ : D.SmoothPath u w)
    (h : ∀ t : ℝ, ∃ (c₀ : ℝ) (c : Fin r → ℝ), ∀ x,
      deriv (fun s => γ.toFun s x) t = c₀ + ∑ i, c i * D.mom (γ.toFun t) x i) :
    D.mabuchi v q w.1 = D.mabuchi v q u.1 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => D.mabuchi v q (γ.toFun s)) 0
      (Set.Icc 0 1) t := fun t ht => by
    obtain ⟨c₀, c, hc⟩ := h t
    have h1 := (hF v q hv hq c₀ c ⟨γ.toFun t, (γ.mem t ht).1, (γ.mem t ht).2⟩).trans (hb c₀ c)
    refine (hV v q hv hq u w γ t ht).congr_deriv ?_
    refine Eq.trans ?_ ((intDiv_const_mul _ (-1) _).trans
      ((congrArg ((-1 : ℝ) * ·) h1).trans (mul_zero _)))
    refine congrArg (intDiv (D.form (γ.toFun t))) (funext fun x => ?_)
    rw [hc x]
    ring
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun t _ => by simp) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  replace h1 := norm_le_zero_iff.1 (h1.trans_eq (zero_mul _))
  rw [γ.source, γ.target] at h1
  exact sub_eq_zero.1 h1

/-- If all affine moment equations hold, the weighted Mabuchi energy is invariant under the complex torus. -/
theorem mabuchiInvariant (hV : FirstVariation D) (hF : FutakiIdentity D) : MabuchiInvariant D := by
  intro v q hv hq hb a w u hu
  have := D.connected
  obtain ⟨W, hsm, h0, hform, hK, hinv, -, hder⟩ := exists_translatePath D a w
  -- along the orbit
  let P : D.Pot := ⟨W 1, hK 1, hinv 1⟩
  let γ : D.SmoothPath w P :=
    { toFun := W, smooth := hsm, mem := fun t _ => ⟨hK t, hinv t⟩, source := h0, target := rfl }
  have h1 : D.mabuchi v q P.1 = D.mabuchi v q w.1 :=
    mabuchi_eq_of_affine_velocity hV hF hv hq hb γ fun t =>
      ⟨0, fun i => -(2 * Real.pi) * a i, fun x => by
        refine (hder t x).deriv.trans ?_
        rw [zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm⟩
  -- the potential `u` differs from the end of the orbit by a constant
  have h2 : D.form u.1 = D.form P.1 := SmoothBundleForm.ext_eval₂ fun x y z => by
    have h3 := hform 1 x y z
    rw [one_smul] at h3
    exact (hu.2 x y z).trans h3.symm
  obtain ⟨c, hc⟩ := eq_add_const_of_form_eq h2
  let σ : D.SmoothPath P u :=
    { toFun := fun t => P.1 + ContMDiffMap.const (t * c)
      smooth := by
        have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => P.1 p.2 :=
          P.1.contMDiff.comp contMDiff_snd
        exact h3.add (contMDiff_fst.mul contMDiff_const)
      mem := fun t _ => ⟨by rw [form_add_const]; exact P.kahler, fun b x =>
        congrArg (· + t * c) (P.invariant b x)⟩
      source := ContMDiffMap.ext fun x => show P.1 x + 0 * c = P.1 x by ring
      target := ContMDiffMap.ext fun x => show P.1 x + 1 * c = u.1 x by rw [hc x, one_mul] }
  have h3 : D.mabuchi v q u.1 = D.mabuchi v q P.1 :=
    mabuchi_eq_of_affine_velocity hV hF hv hq hb σ fun t => ⟨c, 0, fun x => by
      have h4 : HasDerivAt (fun s : ℝ => P.1 x + s * c) c t := by
        simpa using ((hasDerivAt_id t).mul_const c).const_add (P.1 x)
      refine h4.deriv.trans ?_
      simp⟩
  exact h3.trans h1

end WeightedYTD
