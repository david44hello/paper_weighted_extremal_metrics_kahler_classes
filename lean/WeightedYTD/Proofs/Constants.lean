/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Constants: potentials that differ by a constant, and constant weights
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

namespace KahlerTorus

/-! ### Forms and integrals -/

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private theorem ddc_const (c : ℝ) : ddc (ContMDiffMap.const c : SmoothFun E M) = 0 := by
  rw [ddc, realIDelDelBar_const, smul_zero]

omit [T2Space M] [CompactSpace M] in
private theorem form_add_const (u : SmoothFun E M) (c : ℝ) :
    D.form (u + ContMDiffMap.const c) = D.form u := by
  have h : ddc (u + ContMDiffMap.const c) = ddc u + ddc (ContMDiffMap.const c) := by
    simp only [ddc, map_add, smul_add]
  rw [form, form, addDdc, addDdc, h, ddc_const, add_zero]

omit [T2Space M] [CompactSpace M] in
private theorem form_zero : D.form 0 = D.ω₀ := by
  simp [form, addDdc, ddc]

omit [T2Space M] [CompactSpace M] in
private theorem form_eq_perturbedForm (u : SmoothFun E M) :
    D.form u = D.ω₀.perturbedForm ((Real.pi)⁻¹ • u) := by
  rw [form, addDdc, ddc, SmoothTwoForm.perturbedForm_def, map_smul]

omit [T2Space M] [CompactSpace M] in
private theorem intPow_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

omit [T2Space M] in
private theorem intPow_add (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) : intPow β (fun x => f x + g x) = intPow β f + intPow β g :=
  integralTopForm_add_smul_of_compactSpace _ (β.wedgePow _).isSmoothForm hf hg

omit [T2Space M] in
private theorem intPow_add_const (β : SmoothTwoForm 𝓘(ℝ, E) M) {f : M → ℝ} (hf : Continuous f)
    (c : ℝ) : intPow β (fun x => f x + c) = intPow β f + c * intPow β fun _ => 1 := by
  rw [intPow_add β hf continuous_const, ← intPow_const_mul]
  simp only [mul_one]

omit [T2Space M] in
private theorem vol_pos [ConnectedSpace M] (hn : 0 < finrank ℂ E) : 0 < D.vol := by
  have h := D.kahler.mongeAmpereVolume_pos (n := finrank ℂ E) rfl hn
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at h
  simpa only [vol, intPow, one_smul] using h

private theorem intPow_form_one (hn : 0 < finrank ℂ E) (u : SmoothFun E M) :
    (intPow (D.form u) fun _ => 1) = D.vol := by
  have h := integralTopForm_perturbedForm_wedgePow_eq (n := finrank ℂ E) rfl hn D.kahler
    ((Real.pi)⁻¹ • u)
  rw [finCongr_refl, Manifold.Orientation.reindex_refl, ← form_eq_perturbedForm] at h
  simpa only [vol, intPow, one_smul] using h

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
/-- A linear functional of the powers of an affine path of forms is a polynomial in the time, so it
is continuous. -/
private theorem continuous_wedgePow (σ τ : SmoothTwoForm 𝓘(ℝ, E) M) (n : ℕ) :
    ∀ L : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) →ₗ[ℝ] ℝ,
      Continuous fun t : ℝ => L ((σ + t • τ).wedgePow n) := by
  induction n with
  | zero =>
    intro L
    have h : ∀ t : ℝ, (σ + t • τ).wedgePow 0 = σ.wedgePow 0 := fun t =>
      SmoothForm.wedgePow_zero_eq _ _
    simp only [h]
    exact continuous_const
  | succ n ih =>
    intro L
    let A : SmoothTwoForm 𝓘(ℝ, E) M → SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) →ₗ[ℝ] ℝ := fun ρ =>
      LinearMap.comp L (SmoothForm.wedge.flip ρ)
    have h : ∀ t : ℝ, L ((σ + t • τ).wedgePow (n + 1)) =
        A σ ((σ + t • τ).wedgePow n) + t * A τ ((σ + t • τ).wedgePow n) := fun t => by
      rw [SmoothForm.wedgePow_succ, map_add, map_smul]
      exact (map_add L _ _).trans (congrArg _ (map_smul L t _))
    simp only [h]
    exact (ih (A σ)).add (continuous_id.mul (ih (A τ)))

omit [T2Space M] in
private theorem continuous_intPow_form (u : SmoothFun E M) :
    Continuous fun t : ℝ => intPow (D.form (t • u)) u := by
  have h := continuous_wedgePow D.ω₀ (ddc u) (finrank ℂ E)
    ((SmoothForm.integralTopFormₗ (complexManifoldOrientation E M)).comp (SmoothForm.funSMulₗ u))
  refine h.congr fun t => ?_
  have hf : D.form (t • u) = D.ω₀ + t • ddc u := by
    rw [form, addDdc, ddc, ddc, map_smul, smul_comm]
  rw [hf, LinearMap.comp_apply, SmoothForm.integralTopFormₗ_apply, SmoothForm.coe_funSMulₗ]
  rfl

/-- Adding a constant to a potential adds it to the energy. -/
theorem energy_add_const [ConnectedSpace M] (hn : 0 < finrank ℂ E) (u u' : D.Pot) (c : ℝ)
    (h : ∀ x, u'.1 x = u.1 x + c) : D.energy u'.1 = D.energy u.1 + c := by
  have hu : u'.1 = u.1 + ContMDiffMap.const c := ContMDiffMap.ext h
  have hV : D.vol ≠ 0 := (vol_pos hn).ne'
  have hform : ∀ t : ℝ, D.form (t • u'.1) = D.form (t • u.1) := fun t => by
    have ht : t • u'.1 = t • u.1 + ContMDiffMap.const (t * c) := by
      rw [hu, smul_add]; rfl
    rw [ht, form_add_const]
  have hint : ∀ t : ℝ, D.vol⁻¹ * intPow (D.form (t • u'.1)) u'.1 =
      D.vol⁻¹ * intPow (D.form (t • u.1)) u.1 + c := fun t => by
    have hfun : (u'.1 : M → ℝ) = fun x => u.1 x + c := funext h
    rw [hform, hfun, intPow_add_const _ u.1.contMDiff.continuous, intPow_form_one hn, mul_add]
    field_simp
  have hcont : Continuous fun t : ℝ => D.vol⁻¹ * intPow (D.form (t • u.1)) u.1 :=
    continuous_const.mul (continuous_intPow_form u.1)
  unfold energy
  simp only [hint]
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 1) intervalIntegrable_const]
  simp

/-- Two potentials that differ by a constant have distance at most its absolute value. -/
theorem d1_add_const_le [ConnectedSpace M] (hn : 0 < finrank ℂ E) (u u' : D.Pot) (c : ℝ)
    (h : ∀ x, u'.1 x = u.1 x + c) : D.d1 u u' ≤ |c| := by
  let γ : D.SmoothPath u u' :=
    { toFun := fun t => u.1 + ContMDiffMap.const (t * c)
      smooth := by
        have hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u.1 p.2 :=
          u.1.contMDiff.comp contMDiff_snd
        exact hu.add (contMDiff_fst.mul contMDiff_const)
      mem := fun t _ => ⟨by rw [form_add_const]; exact u.kahler, fun a x =>
        congrArg (· + t * c) (u.invariant a x)⟩
      source := ContMDiffMap.ext fun x => show u.1 x + 0 * c = u.1 x by ring
      target := ContMDiffMap.ext fun x => show u.1 x + 1 * c = u'.1 x by rw [h x, one_mul] }
  have hV : D.vol ≠ 0 := (vol_pos hn).ne'
  have hlen : γ.length = |c| := by
    have hd : ∀ (t : ℝ) (x : M), deriv (fun s => γ.toFun s x) t = c := fun t x => by
      have h1 : HasDerivAt (fun s : ℝ => u.1 x + s * c) c t := by
        simpa using ((hasDerivAt_id t).mul_const c).const_add (u.1 x)
      exact h1.deriv
    have hint : ∀ t : ℝ, D.vol⁻¹ * intPow (D.form (γ.toFun t))
        (fun x => |deriv (fun s => γ.toFun s x) t|) = |c| := fun t => by
      have h1 : (fun x => |deriv (fun s => γ.toFun s x) t|) = fun _ : M => |c| * 1 :=
        funext fun x => by rw [hd, mul_one]
      rw [h1, intPow_const_mul, intPow_form_one hn]
      field_simp
    unfold SmoothPath.length
    simp only [hint]
    simp
  have hmem : D.IsPathLength u u' |c| := by
    simpa only [hlen, add_zero] using IsPathLength.step γ (.refl u')
  exact csInf_le (D.bddBelow_isPathLength u u') hmem

/-! ### Weighted scalar curvature -/

omit [CompactSpace M] in
private theorem continuous_scal {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) :
    Continuous (scal β) := by
  have h : scal β = hβ.toContMDiffRiemannianMetric.scalarCurvature := funext fun x => by
    rw [scal, dite_eq_left hβ]
  rw [h]
  exact Bundle.ContMDiffRiemannianMetric.continuous_scalarCurvature _

omit [T2Space M] [CompactSpace M] in
private theorem laplacian_const (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (x : M) :
    laplacian β (fun _ => c) x = 0 := by
  unfold laplacian
  split_ifs with h
  · simp
  · rfl

open Bundle in
omit [T2Space M] [CompactSpace M] in
private theorem laplacian_const_sub (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f) (x : M) :
    laplacian β (fun y => c - f y) x = -laplacian β f x := by
  unfold laplacian
  split_ifs with h
  · let _ : Bundle.RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      ⟨h.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle h.toContMDiffRiemannianMetric
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have h1 := TauCeti.Manifold.laplaceBeltrami_sub 𝓘(ℝ, E) (f := fun _ : M => c) (g := f)
      contMDiff_const hf x
    rw [TauCeti.Manifold.laplaceBeltrami_const, zero_sub] at h1
    have h2 : (fun y => c - f y) = (fun _ : M => c) - f := rfl
    rw [h2, h1]
    ring
  · simp

omit [T2Space M] [CompactSpace M] in
private theorem mom_zero (x : M) : D.mom 0 x = fun i => D.m i x := by
  funext i
  have h : mvfderiv 𝓘(ℝ, E) (0 : SmoothFun E M) x = 0 := by
    have h0 : ((0 : SmoothFun E M) : M → ℝ) = fun _ => 0 := rfl
    rw [h0]; simp [mvfderiv, mfderiv_const]
  rw [mom, dcAt, h]
  exact (congrArg (D.m i x + ·) (mul_zero _)).trans (add_zero _)

private theorem intPow_scal_sub [ConnectedSpace M] (hn : 0 < finrank ℂ E) :
    intPow D.ω₀ (fun x => scal D.ω₀ x - D.scalAverage) = 0 := by
  have hV : D.vol ≠ 0 := (vol_pos hn).ne'
  have h := intPow_add_const D.ω₀ (continuous_scal D.kahler) (-D.scalAverage)
  simp only [← sub_eq_add_neg] at h
  rw [h, scalAverage]
  change _ + -(D.vol⁻¹ * intPow D.ω₀ (scal D.ω₀)) * D.vol = 0
  field_simp
  ring

omit [CompactSpace M] in
private theorem scalPot_one (x : M) : D.scalPot (fun _ => 1) 0 x = scal D.ω₀ x := by
  have h : iteratedFDeriv ℝ 2 (fun _ : Fin r → ℝ => (1 : ℝ)) = 0 :=
    iteratedFDeriv_const_of_ne two_ne_zero 1
  simp [scalPot, scalV, form_zero, laplacian_const, h]

/-- The pair of constant weights `(1, R)` is balanced. -/
theorem balanced_one [ConnectedSpace M] (hn : 0 < finrank ℂ E) :
    D.Balanced (fun _ => 1) fun _ => D.scalAverage := by
  unfold Balanced intDiv
  simp only [scalPot_one]
  rw [intPow_scal_sub hn, mul_zero]

omit [CompactSpace M] in
private theorem scalPot_const_sub {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) (b : ℝ) (x : M) :
    D.scalPot (fun y => b - v y) 0 x = b * scal D.ω₀ x - D.scalPot v 0 x := by
  obtain ⟨O, hO, hPO, hvO⟩ := hv
  have hat : ∀ y, ContDiffAt ℝ ∞ v (D.mom 0 y) := fun y =>
    hvO.contDiffAt (hO.mem_nhds (hPO ⟨y, (mom_zero y).symm⟩))
  have hmom : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℝ) ∞ (D.mom 0) := by
    have h : D.mom 0 = fun x i => D.m i x := funext mom_zero
    rw [h]
    exact contMDiff_pi_module_iff.mpr fun i => (D.m i).contMDiff
  have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 fun y => v (D.mom 0 y) := fun y =>
    (((hat y).contMDiffAt).comp y (hmom y)).of_le (by norm_num)
  have hder : iteratedFDeriv ℝ 2 (fun y => b - v y) (D.mom 0 x) =
      -iteratedFDeriv ℝ 2 v (D.mom 0 x) := by
    have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2) (f := fun _ : Fin r → ℝ => b)
      (g := v) (x := D.mom 0 x) contDiffAt_const ((hat x).of_le (by norm_num))
    have h2 : (fun y => b - v y) = (fun _ : Fin r → ℝ => b) - v := rfl
    rw [h2, h, iteratedFDeriv_const_of_ne two_ne_zero]
    simp
  simp only [scalPot, scalV, form_zero, laplacian_const_sub _ b hcomp, hder,
    neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

omit [T2Space M] in
/-- If `f` is continuous with integral zero and `g` has integral zero, then `f - g` has integral
zero. The function `g` need not be integrable, since the integral of a function that is not
integrable is zero by convention. -/
private theorem intPow_sub_eq_zero (β : SmoothTwoForm 𝓘(ℝ, E) M) {f g : M → ℝ}
    (hf : Continuous f) (hf0 : intPow β f = 0) (hg0 : intPow β g = 0) :
    intPow β (fun x => f x - g x) = 0 := by
  let φ : RoughForm 𝓘(ℝ, E) M ℝ (2 * finrank ℂ E) := (β.wedgePow (finrank ℂ E)).val
  have hb : Module.Basis (Fin (2 * finrank ℂ E)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (finrank_real_of_complex E)
  have hfi : IntegrableTopForm (I := 𝓘(ℝ, E)) fun x => f x • φ x :=
    ((β.wedgePow _).isSmoothForm.fun_smul_of_continuous hf).integrableTopForm
      (isClosed_tsupport _).isCompact hb
  have hsub : (fun x => (f x - g x) • φ x) = (fun x => f x • φ x) - fun x => g x • φ x :=
    funext fun x => sub_smul _ _ _
  change integralTopForm _ (fun x => (f x - g x) • φ x) = 0
  by_cases hgi : IntegrableTopForm (I := 𝓘(ℝ, E)) fun x => g x • φ x
  · rw [hsub, integralTopForm_sub_of_integrable _ hfi hgi]
    exact (congrArg₂ _ hf0 hg0).trans (sub_zero 0)
  · refine integralTopForm_eq_zero_of_not_integrable _ _ fun h => hgi ?_
    have h2 := hfi.add h.neg
    convert h2 using 1
    rw [hsub]
    abel

/-- A balanced pair stays balanced after the passage to the complementary pair. -/
theorem balanced_complement [ConnectedSpace M] (hn : 0 < finrank ℂ E) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) (h : D.Balanced v q) (b : ℝ) :
    D.Balanced (fun y => b - v y) fun y => b * D.scalAverage - q y := by
  have hfac : ((finrank ℂ E).factorial : ℝ)⁻¹ ≠ 0 := by positivity
  have h0 : intPow D.ω₀ (fun x => D.scalPot v 0 x - q (D.mom 0 x)) = 0 :=
    (mul_eq_zero.mp h).resolve_left hfac
  have h1 : intPow D.ω₀ (fun x => b * (scal D.ω₀ x - D.scalAverage)) = 0 := by
    rw [intPow_const_mul, intPow_scal_sub hn, mul_zero]
  have hc : Continuous fun x => b * (scal D.ω₀ x - D.scalAverage) :=
    continuous_const.mul ((continuous_scal D.kahler).sub continuous_const)
  have h2 := intPow_sub_eq_zero D.ω₀ hc h1 h0
  unfold Balanced intDiv
  rw [mul_eq_zero]
  refine Or.inr (Eq.trans (congrArg _ (funext fun x => ?_)) h2)
  rw [scalPot_const_sub hv.1]
  ring

end KahlerTorus

end WeightedYTD
