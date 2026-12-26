/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# The Monge–Ampère energy: cocycle, change of variables, bound

The energy is the primitive of a closed `1`-form, so `E(w + h) - E(w)` is the integral of
`V⁻¹ ∫ h ω_{w + s h}^n` over `0 ≤ s ≤ 1`.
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

namespace GeoEnergy

/-! ### Powers of an affine family of forms -/

omit [FiniteDimensional ℂ E] in
private theorem wedge_right_comm {d : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ d)
    (σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M) :
    SmoothForm.wedge (SmoothForm.wedge α σ₁) σ₂ =
      SmoothForm.wedge (SmoothForm.wedge α σ₂) σ₁ := by
  ext x v
  rw [SmoothForm.wedge_assoc_apply, SmoothForm.wedge_assoc_apply]
  have hcomm : SmoothForm.wedge σ₁ σ₂ = SmoothForm.wedge σ₂ σ₁ := by
    ext y u
    have hc := SmoothForm.wedge_comm σ₁ σ₂ y u
    have hcast : u ∘ Fin.cast (Nat.add_comm 2 2) = u := funext fun _ ↦ rfl
    rw [hcast] at hc
    simpa only [Nat.reduceMul, Even.neg_one_pow (by decide : Even 4), one_smul] using hc
  rw [hcomm]

omit [FiniteDimensional ℂ E] in
/-- A linear functional of the powers of a smooth family of forms in a fixed plane is smooth. -/
private theorem contDiff_wedgePow (σ τ ρ : SmoothTwoForm 𝓘(ℝ, E) M) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (n : ℕ) :
    ∀ L : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) →ₗ[ℝ] ℝ,
      ContDiff ℝ ∞ fun p : ℝ × ℝ => L ((σ + a p • τ + b p • ρ).wedgePow n) := by
  induction n with
  | zero =>
    intro L
    have h : ∀ p : ℝ × ℝ, (σ + a p • τ + b p • ρ).wedgePow 0 = σ.wedgePow 0 := fun p =>
      SmoothForm.wedgePow_zero_eq _ _
    simp only [h]
    exact contDiff_const
  | succ n ih =>
    intro L
    let A : SmoothTwoForm 𝓘(ℝ, E) M → SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) →ₗ[ℝ] ℝ := fun ρ =>
      LinearMap.comp L (SmoothForm.wedge.flip ρ)
    have hs : ∀ (s t : ℝ) (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)),
        L (SmoothForm.wedge α (σ + s • τ + t • ρ)) = A σ α + s * A τ α + t * A ρ α := fun s t α => by
      have h1 : SmoothForm.wedge α (σ + s • τ + t • ρ) =
          SmoothForm.wedge α σ + s • SmoothForm.wedge α τ + t • SmoothForm.wedge α ρ := by
        rw [map_add, map_add, map_smul, map_smul]
      rw [h1]
      refine (map_add L _ _).trans (congrArg₂ (· + ·) ((map_add L _ _).trans ?_) (map_smul L _ _))
      exact congrArg _ (map_smul L _ _)
    have h : ∀ p : ℝ × ℝ, L ((σ + a p • τ + b p • ρ).wedgePow (n + 1)) =
        A σ ((σ + a p • τ + b p • ρ).wedgePow n) + a p * A τ ((σ + a p • τ + b p • ρ).wedgePow n) +
          b p * A ρ ((σ + a p • τ + b p • ρ).wedgePow n) := fun p => by
      rw [SmoothForm.wedgePow_succ]
      exact hs _ _ _
    simp only [h]
    exact ((ih (A σ)).add (ha.mul (ih (A τ)))).add (hb.mul (ih (A ρ)))

omit [FiniteDimensional ℂ E] in
/-- The derivative of a power along a line of forms. -/
private theorem hasDerivAt_wedgePow (σ τ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (m : ℕ) :
    ∀ L : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) →ₗ[ℝ] ℝ,
      HasDerivAt (fun t : ℝ => L ((σ + t • τ).wedgePow (m + 1)))
        ((m + 1 : ℝ) * L (SmoothForm.wedge ((σ + t • τ).wedgePow m) τ)) t := by
  induction m with
  | zero =>
    intro L
    have h0 : ∀ s : ℝ, (σ + s • τ).wedgePow 0 = σ.wedgePow 0 := fun s =>
      SmoothForm.wedgePow_zero_eq _ _
    have h : ∀ s : ℝ, L ((σ + s • τ).wedgePow (0 + 1)) =
        L (SmoothForm.wedge (σ.wedgePow 0) σ) + s * L (SmoothForm.wedge (σ.wedgePow 0) τ) :=
      fun s => by
        rw [SmoothForm.wedgePow_succ, h0, map_add, map_smul]
        exact (map_add L _ _).trans (congrArg _ (map_smul L _ _))
    simp only [h, h0]
    have h1 := ((hasDerivAt_id t).mul_const (L (SmoothForm.wedge (σ.wedgePow 0) τ))).const_add
      (L (SmoothForm.wedge (σ.wedgePow 0) σ))
    refine h1.congr_deriv ?_
    push_cast
    ring
  | succ m ih =>
    intro L
    let A : SmoothTwoForm 𝓘(ℝ, E) M → SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) →ₗ[ℝ] ℝ := fun ρ =>
      LinearMap.comp L (SmoothForm.wedge.flip ρ)
    have hA : ∀ ρ α, A ρ α = L (SmoothForm.wedge α ρ) := fun ρ α => rfl
    have hsplit : ∀ (s : ℝ) (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1))),
        L (SmoothForm.wedge α (σ + s • τ)) = A σ α + s * A τ α := fun s α => by
      rw [map_add, map_smul]
      exact (map_add L _ _).trans (congrArg _ (map_smul L _ _))
    have h : ∀ s : ℝ, L ((σ + s • τ).wedgePow (m + 1 + 1)) =
        A σ ((σ + s • τ).wedgePow (m + 1)) + s * A τ ((σ + s • τ).wedgePow (m + 1)) := fun s => by
      rw [SmoothForm.wedgePow_succ]
      exact hsplit s _
    simp only [h]
    refine ((ih (A σ)).add ((hasDerivAt_id t).mul (ih (A τ)))).congr_deriv ?_
    have h1 : A σ (SmoothForm.wedge ((σ + t • τ).wedgePow m) τ) +
        t * A τ (SmoothForm.wedge ((σ + t • τ).wedgePow m) τ) =
          L (SmoothForm.wedge ((σ + t • τ).wedgePow (m + 1)) τ) := by
      rw [← hsplit, SmoothForm.wedgePow_succ]
      exact congrArg L (wedge_right_comm _ _ _)
    rw [← h1, hA τ, ← h1]
    simp only [id]
    push_cast
    ring

/-! ### An identity for iterated integrals -/

/-- If `∂_s A = C = ∂_t B`, the difference of the integrals of `A` over two opposite sides of the unit
square is the difference of the integrals of `B` over the other two sides. -/
private theorem integral_sides {A B : ℝ → ℝ → ℝ} {C : ℝ × ℝ → ℝ}
    (hA : ∀ s t, HasDerivAt (fun s => A s t) (C (s, t)) s)
    (hB : ∀ s t, HasDerivAt (fun t => B s t) (C (s, t)) t) (hC : Continuous C)
    (hAc : ∀ s, Continuous (A s)) :
    (∫ t in (0 : ℝ)..1, A 1 t) - ∫ t in (0 : ℝ)..1, A 0 t =
      ∫ s in (0 : ℝ)..1, (B s 1 - B s 0) := by
  have h1 : ∀ t, A 1 t - A 0 t = ∫ s in (0 : ℝ)..1, C (s, t) := fun t => by
    have hc : Continuous fun s : ℝ => C (s, t) := hC.comp (by fun_prop)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hA s t)
      (hc.intervalIntegrable 0 1)).symm
  have h2 : ∀ s, B s 1 - B s 0 = ∫ t in (0 : ℝ)..1, C (s, t) := fun s => by
    have hc : Continuous fun t : ℝ => C (s, t) := hC.comp (by fun_prop)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hB s t)
      (hc.intervalIntegrable 0 1)).symm
  rw [← intervalIntegral.integral_sub ((hAc 1).intervalIntegrable 0 1)
    ((hAc 0).intervalIntegrable 0 1)]
  simp only [h1, h2]
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun t s => C (s, t)) ?_
  have hc : Continuous (Function.uncurry fun t s : ℝ => C (s, t)) := hC.comp (by fun_prop)
  refine (hc.continuousOn.integrableOn_compact
    ((isCompact_uIcc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_uIcc (a := (0 : ℝ)) (b := 1)))).mono_set ?_
  exact Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc

/-! ### The pairing of functions and top forms -/

omit [FiniteDimensional ℂ E] in
private theorem funSMulₗ_add_left {k : ℕ} (f g : SmoothFun E M) (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (f + g) α = SmoothForm.funSMulₗ f α + SmoothForm.funSMulₗ g α := by
  ext x v; simp [add_mul]

omit [FiniteDimensional ℂ E] in
private theorem funSMulₗ_cast {a b : ℕ} (h : a = b) (f : SmoothFun E M)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ a) :
    SmoothForm.funSMulₗ f (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h α) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h (SmoothForm.funSMulₗ f α) := by
  subst h; rfl

omit [FiniteDimensional ℂ E] in
private theorem funSMulₗ_wedge_left {k l : ℕ} (f : SmoothFun E M)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l) :
    SmoothForm.funSMulₗ f (SmoothForm.wedge α β) =
      SmoothForm.wedge (SmoothForm.funSMulₗ f α) β := by
  ext x v
  rw [SmoothForm.coe_funSMulₗ, _root_.smul_apply, SmoothForm.coe_wedge, SmoothForm.coe_wedge,
    RoughForm.wedge_apply, RoughForm.wedge_apply, SmoothForm.coe_funSMulₗ]
  simp only [_root_.smul_apply, smul_mul_assoc, smul_comm (Equiv.Perm.sign _) (f x)]
  rw [← Finset.smul_sum, smul_comm (f x)]

omit [FiniteDimensional ℂ E] in
private theorem wedge_eq_cast {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k))
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) : (SmoothForm.wedge α σ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (k + 1))) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 2 + 2 * k = 2 * (k + 1))
        (SmoothForm.wedge σ α) := by
  ext x v
  rw [SmoothForm.cast_apply]
  have hc := SmoothForm.wedge_comm α σ x (v ∘ Fin.cast (by omega))
  have hpow : (-1 : ℝ) ^ (2 * k * 2) = 1 := by
    rw [show 2 * k * 2 = 2 * (2 * k) by ring, pow_mul]; norm_num
  rw [hpow, one_smul] at hc
  exact hc.trans (congrArg ((SmoothForm.wedge σ α).val x)
    (funext fun _ ↦ by simp [Function.comp_apply]))

variable [CompactSpace M]

/-- The linear functional `η ↦ ∫ f η` on top forms. -/
private def pair {n : ℕ} (hn : finrank ℂ E = n) (f : SmoothFun E M) :
    SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) →ₗ[ℝ] ℝ :=
  (SmoothForm.integralTopFormₗ
    ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))).comp
      (SmoothForm.funSMulₗ f)

private theorem pair_add {n : ℕ} (hn : finrank ℂ E = n) (f g : SmoothFun E M)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) : pair hn (f + g) η = pair hn f η + pair hn g η := by
  simp only [pair, LinearMap.comp_apply, funSMulₗ_add_left, map_add]

private theorem intPow_eq_pair {n : ℕ} (hn : finrank ℂ E = n) (β : SmoothTwoForm 𝓘(ℝ, E) M)
    (f : SmoothFun E M) : intPow β f = pair hn f (β.wedgePow n) := by
  subst hn
  rw [pair, finCongr_refl, Manifold.Orientation.reindex_refl, LinearMap.comp_apply,
    SmoothForm.integralTopFormₗ_apply, SmoothForm.coe_funSMulₗ]
  rfl

variable [T2Space M]

/-- The integral `∫ f dd^c g ∧ β^m` is symmetric in `f` and `g`. -/
private theorem pair_symm {m : ℕ} (hm : finrank ℂ E = m + 1) {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hβ : β.IsClosed) (hβ' : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (f g : SmoothFun E M) :
    pair hm f (SmoothForm.wedge (β.wedgePow m) (ddc g)) =
      pair hm g (SmoothForm.wedge (β.wedgePow m) (ddc f)) := by
  have hc : (β.wedgePow m).IsClosed := by
    rw [← SmoothTwoForm.wedgeProd_const]
    exact SmoothTwoForm.wedgeProd_isClosed fun _ => hβ
  have ht := SmoothTwoForm.wedgeProd_isOfType (k := m) (τ := fun _ => β) fun _ => hβ'
  rw [SmoothTwoForm.wedgeProd_const] at ht
  have h1 : ∀ f g : SmoothFun E M, pair hm f (SmoothForm.wedge (β.wedgePow m) (ddc g)) =
      Real.pi⁻¹ * integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge (SmoothForm.funSMulₗ f (realIDelDelBar E g)) (β.wedgePow m))).val := by
    intro f g
    have h2 : SmoothForm.wedge (β.wedgePow m) (ddc g) =
        Real.pi⁻¹ • SmoothForm.wedge (β.wedgePow m) (realIDelDelBar E g) := by
      rw [ddc, map_smul]
    rw [h2]
    refine (map_smul (pair hm f) _ _).trans (congrArg (Real.pi⁻¹ * ·) ?_)
    rw [pair, LinearMap.comp_apply]
    refine (congrArg _ (congrArg (SmoothForm.funSMulₗ f) (wedge_eq_cast _ _))).trans ?_
    rw [funSMulₗ_cast, funSMulₗ_wedge_left, SmoothForm.integralTopFormₗ_apply]
  rw [h1, h1, integralTopForm_funSMul_realIDelDelBar_wedge_eq_succ hm f g hc ht]

/-! ### The cocycle property of the energy -/

/-- The family `σ + t dd^c w + t s dd^c h`. -/
private def fam (σ : SmoothTwoForm 𝓘(ℝ, E) M) (w h : SmoothFun E M) (s t : ℝ) :
    SmoothTwoForm 𝓘(ℝ, E) M := σ + t • ddc w + (t * s) • ddc h

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private theorem fam_isClosed {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsClosed) (w h : SmoothFun E M)
    (s t : ℝ) : (fam σ w h s t).IsClosed :=
  (hσ.add (((isClosed_realIDelDelBar w).smul _).smul _)).add
    (((isClosed_realIDelDelBar h).smul _).smul _)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private theorem fam_invariant {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (w h : SmoothFun E M)
    (s t : ℝ) : (fam σ w h s t).Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
  rw [SmoothTwoForm.invariant_iff]
  intro x v v'
  have h1 := SmoothTwoForm.invariant_iff.1 hσ x v v'
  have h2 := SmoothTwoForm.invariant_iff.1 (invariant_realIDelDelBar w) x v v'
  have h3 := SmoothTwoForm.invariant_iff.1 (invariant_realIDelDelBar h) x v v'
  simp only [fam, ddc, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, h1, h2, h3]

omit [T2Space M] in
private theorem hasDerivAt_fam_left {m : ℕ} (hm : finrank ℂ E = m + 1)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (w h f : SmoothFun E M) (s t : ℝ) :
    HasDerivAt (fun s => pair hm f ((fam σ w h s t).wedgePow (m + 1)))
      ((m + 1 : ℝ) * (t * pair hm f (SmoothForm.wedge ((fam σ w h s t).wedgePow m) (ddc h)))) s := by
  have h1 := hasDerivAt_wedgePow (σ + t • ddc w) (t • ddc h) s m (pair hm f)
  have h2 : ∀ s : ℝ, σ + t • ddc w + s • t • ddc h = fam σ w h s t := fun s => by
    rw [fam, smul_smul, mul_comm s t]
  simp only [h2] at h1
  refine h1.congr_deriv (congrArg _ ?_)
  rw [map_smul]
  exact map_smul (pair hm f) _ _

omit [T2Space M] in
private theorem hasDerivAt_fam_right {m : ℕ} (hm : finrank ℂ E = m + 1)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (w h f : SmoothFun E M) (s t : ℝ) :
    HasDerivAt (fun t => pair hm f ((fam σ w h s t).wedgePow (m + 1)))
      ((m + 1 : ℝ) * (pair hm f (SmoothForm.wedge ((fam σ w h s t).wedgePow m) (ddc w)) +
        s * pair hm f (SmoothForm.wedge ((fam σ w h s t).wedgePow m) (ddc h)))) t := by
  have h1 := hasDerivAt_wedgePow σ (ddc w + s • ddc h) t m (pair hm f)
  have h2 : ∀ t : ℝ, σ + t • (ddc w + s • ddc h) = fam σ w h s t := fun t => by
    rw [fam, smul_add, smul_smul, add_assoc]
  simp only [h2] at h1
  refine h1.congr_deriv (congrArg _ ?_)
  rw [map_add, map_smul]
  exact (map_add (pair hm f) _ _).trans (congrArg _ (map_smul (pair hm f) _ _))

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private theorem continuous_fam (σ : SmoothTwoForm 𝓘(ℝ, E) M) (w h : SmoothFun E M) (n : ℕ)
    (L : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) →ₗ[ℝ] ℝ) :
    Continuous fun p : ℝ × ℝ => L ((fam σ w h p.1 p.2).wedgePow n) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 := contDiff_snd
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 * p.1 := contDiff_snd.mul contDiff_fst
  exact (contDiff_wedgePow σ (ddc w) (ddc h) ha hb n L).continuous

private theorem cocycle_aux {m : ℕ} (hm : finrank ℂ E = m + 1) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsClosed) (hσ' : σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (w h : SmoothFun E M) :
    (∫ t in (0 : ℝ)..1, pair hm (w + h) ((σ + t • ddc (w + h)).wedgePow (m + 1))) -
        ∫ t in (0 : ℝ)..1, pair hm w ((σ + t • ddc w).wedgePow (m + 1)) =
      ∫ s in (0 : ℝ)..1, pair hm h ((σ + ddc w + s • ddc h).wedgePow (m + 1)) := by
  obtain ⟨P, hP⟩ : ∃ P : SmoothFun E M → SmoothFun E M → ℝ → ℝ → ℝ, ∀ f g s t, P f g s t =
    pair hm f (SmoothForm.wedge ((fam σ w h s t).wedgePow m) (ddc g)) := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : SmoothFun E M → ℝ → ℝ → ℝ, ∀ f s t, Q f s t =
    pair hm f ((fam σ w h s t).wedgePow (m + 1)) := ⟨_, fun _ _ _ => rfl⟩
  have hQs : ∀ f s t, HasDerivAt (fun s => Q f s t) ((m + 1 : ℝ) * (t * P f h s t)) s :=
    fun f s t => by simpa only [hQ, hP] using hasDerivAt_fam_left hm σ w h f s t
  have hQt : ∀ f s t, HasDerivAt (fun t => Q f s t)
      ((m + 1 : ℝ) * (P f w s t + s * P f h s t)) t :=
    fun f s t => by simpa only [hQ, hP] using hasDerivAt_fam_right hm σ w h f s t
  have hsymm : ∀ s t, P w h s t = P h w s t := fun s t => by
    rw [hP, hP]
    exact pair_symm hm (fam_isClosed hσ w h s t) (fam_invariant hσ' w h s t) w h
  have hQc : ∀ f, Continuous fun p : ℝ × ℝ => Q f p.1 p.2 := fun f => by
    simp only [hQ]
    exact continuous_fam σ w h (m + 1) (pair hm f)
  have hPc : ∀ f g, Continuous fun p : ℝ × ℝ => P f g p.1 p.2 := fun f g => by
    simp only [hP]
    exact continuous_fam σ w h m (LinearMap.comp (pair hm f) (SmoothForm.wedge.flip (ddc g)))
  have hline : ∀ (F : ℝ → ℝ → ℝ), (Continuous fun p : ℝ × ℝ => F p.1 p.2) → ∀ s,
      Continuous (F s) := fun F hF s =>
    hF.comp (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => (s, t))
  have key := integral_sides (A := fun s t => Q w s t + s * Q h s t) (B := fun s t => t * Q h s t)
    (C := fun p => Q h p.1 p.2 + p.2 * ((m + 1 : ℝ) * (P h w p.1 p.2 + p.1 * P h h p.1 p.2)))
    (fun s t => by
      refine ((hQs w s t).fun_add ((hasDerivAt_id s).fun_mul (hQs h s t))).congr_deriv ?_
      simp only [id, hsymm]
      ring)
    (fun s t => by
      refine ((hasDerivAt_id t).fun_mul (hQt h s t)).congr_deriv ?_
      simp only [id]
      ring)
    ((hQc h).add (continuous_snd.mul (continuous_const.mul
      ((hPc h w).add (continuous_fst.mul (hPc h h))))))
    (fun s => (hline _ (hQc w) s).add (continuous_const.mul (hline _ (hQc h) s)))
  have hddc : ddc (w + h) = ddc w + ddc h := by simp only [ddc, map_add, smul_add]
  have e1 : ∀ t : ℝ, Q w 1 t + 1 * Q h 1 t =
      pair hm (w + h) ((σ + t • ddc (w + h)).wedgePow (m + 1)) := fun t => by
    have h1 : fam σ w h 1 t = σ + t • ddc (w + h) := by
      rw [fam, hddc, mul_one, smul_add, add_assoc]
    rw [one_mul, pair_add, hQ, hQ, h1]
  have e2 : ∀ t : ℝ, Q w 0 t + 0 * Q h 0 t = pair hm w ((σ + t • ddc w).wedgePow (m + 1)) :=
      fun t => by
    have h1 : fam σ w h 0 t = σ + t • ddc w := by
      rw [fam, mul_zero, zero_smul, add_zero]
    rw [zero_mul, add_zero, hQ, h1]
  have e3 : ∀ s : ℝ, 1 * Q h s 1 - 0 * Q h s 0 =
      pair hm h ((σ + ddc w + s • ddc h).wedgePow (m + 1)) := fun s => by
    have h1 : fam σ w h s 1 = σ + ddc w + s • ddc h := by
      rw [fam, one_mul, one_smul]
    rw [zero_mul, sub_zero, one_mul, hQ, h1]
  simp only [e1, e2, e3] at key
  exact key

omit [CompactSpace M] [T2Space M] in
private theorem form_eq (u : SmoothFun E M) : D.form u = D.ω₀ + ddc u := rfl

omit [CompactSpace M] [T2Space M] in
private theorem form_smul (u : SmoothFun E M) (t : ℝ) : D.form (t • u) = D.ω₀ + t • ddc u := by
  rw [form_eq, ddc, ddc, map_smul, smul_comm]

/-- The energy is the primitive of a closed `1`-form. -/
theorem energy_add (w h : SmoothFun E M) : D.energy (w + h) = D.energy w +
    ∫ s in (0 : ℝ)..1, D.vol⁻¹ * intPow (D.form w + s • ddc h) h := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℂ E = m + 1 := ⟨finrank ℂ E - 1, by have := D.dim_pos; omega⟩
  have h1 := cocycle_aux hm D.kahler.isClosed D.kahler.invariant w h
  have h2 : ∀ u : SmoothFun E M, D.energy u =
      D.vol⁻¹ * ∫ t in (0 : ℝ)..1, pair hm u ((D.ω₀ + t • ddc u).wedgePow (m + 1)) := fun u => by
    rw [KahlerTorus.energy, ← intervalIntegral.integral_const_mul]
    simp only [form_smul, intPow_eq_pair hm]
  rw [h2, h2, intervalIntegral.integral_const_mul]
  simp only [intPow_eq_pair hm]
  rw [form_eq, ← h1]
  ring

end GeoEnergy

end WeightedYTD
