/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.IsoForms
public import WeightedYTD.Inputs.Published
public import WeightedYTD.Proofs.OrbitPotential
public import WeightedYTD.Proofs.Constants
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The map `w ↦ w ∘ exp(i a) + o_a` on Kähler potentials

It preserves the energy, by the energy difference formula and the change of variables, and the lengths of paths.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-! ### The map `exp(i a)` -/

namespace TorusAction

variable (T : TorusAction E M r)

omit [FiniteDimensional ℂ E] in
theorem contMDiff_imag_iso (a : Fin r → ℝ) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (T.imag a) :=
  T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℂ E] in
theorem contMDiff_imag_real_iso (a : Fin r → ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (T.imag a) := by
  simpa only [modelWithCornersSelf_restrictScalars] using (T.contMDiff_imag_iso a).restrictScalars ℝ

omit [FiniteDimensional ℂ E] in
theorem imag_add_iso (a b : Fin r → ℝ) (x : M) : T.imag (a + b) x = T.imag a (T.imag b x) := by
  unfold imag
  rw [← T.act_add]
  congr 1
  funext i
  simp [mul_add]

omit [FiniteDimensional ℂ E] in
theorem imag_zero_iso (x : M) : T.imag 0 x = x := by
  unfold imag
  refine Eq.trans ?_ (T.act_zero x)
  congr 1
  funext i
  simp

omit [FiniteDimensional ℂ E] in
theorem imag_real_iso (a b : Fin r → ℝ) (x : M) : T.imag a (T.real b x) = T.real b (T.imag a x) := by
  unfold imag real
  rw [← T.act_add, ← T.act_add, add_comm]

/-- `exp(i a)` as a biholomorphic map. -/
def imagDiffeo_iso (a : Fin r → ℝ) : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M where
  toFun := T.imag a
  invFun := T.imag (-a)
  left_inv x := by rw [← T.imag_add_iso, neg_add_cancel, T.imag_zero_iso]
  right_inv x := by rw [← T.imag_add_iso, add_neg_cancel, T.imag_zero_iso]
  contMDiff_toFun := T.contMDiff_imag_iso a
  contMDiff_invFun := T.contMDiff_imag_iso (-a)

/-- A smooth function after `exp(i a)`. -/
def pull_iso (a : Fin r → ℝ) (u : SmoothFun E M) : SmoothFun E M :=
  u.comp ⟨T.imag a, T.contMDiff_imag_real_iso a⟩

omit [FiniteDimensional ℂ E] in
theorem pull_apply_iso (a : Fin r → ℝ) (u : SmoothFun E M) (x : M) : T.pull_iso a u x = u (T.imag a x) := rfl

/-- The pullback of a form by `exp(i a)`. -/
def pullForm_iso (a : Fin r → ℝ) (β : SmoothTwoForm 𝓘(ℝ, E) M) : SmoothTwoForm 𝓘(ℝ, E) M :=
  SmoothForm.mpullback (T.imag a) (T.contMDiff_imag_real_iso a) β

omit [FiniteDimensional ℂ E] in
theorem eval₂_pullForm_iso (a : Fin r → ℝ) (β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (y z : E) :
    (T.pullForm_iso a β).eval₂ x y z = β.eval₂ (T.imag a x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.imag a) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.imag a) x z) :=
  SmoothForm.eval₂_mpullback _ _ _ _ _ _

omit [FiniteDimensional ℂ E] in
theorem pullForm_pullForm_iso (a b : Fin r → ℝ) (β : SmoothTwoForm 𝓘(ℝ, E) M) :
    T.pullForm_iso a (T.pullForm_iso b β) = T.pullForm_iso (b + a) β := by
  have h2 : T.imag b ∘ T.imag a = T.imag (b + a) := funext fun x => (T.imag_add_iso b a x).symm
  exact (SmoothForm.mpullback_mpullback _ _ _ _ β).trans
    (SmoothForm.mpullback_congr _ (T.contMDiff_imag_real_iso (b + a)) h2 β)

omit [FiniteDimensional ℂ E] in
theorem pullForm_zero_iso (β : SmoothTwoForm 𝓘(ℝ, E) M) : T.pullForm_iso 0 β = β := by
  have h2 : T.imag 0 = id := funext T.imag_zero_iso
  exact (SmoothForm.mpullback_congr _ contMDiff_id h2 β).trans
    (LinearMap.congr_fun SmoothForm.mpullback_id β)

theorem isKahlerForm_pullForm_iso (a : Fin r → ℝ) {β : SmoothTwoForm 𝓘(ℝ, E) M} (h : β.IsKahlerForm E) :
    (T.pullForm_iso a β).IsKahlerForm E :=
  h.mpullback_diffeomorph (T.imagDiffeo_iso a)

theorem pullForm_ddc_iso(a : Fin r → ℝ) (u : SmoothFun E M) :
    T.pullForm_iso a (ddc u) = ddc (T.pull_iso a u) :=
  mpullback_ddc_iso (T.contMDiff_imag_iso a) (T.contMDiff_imag_real_iso a) u

/-- Change of variables: `∫ (f ∘ g) (g^*β)^n = ∫ f β^n` for `g = exp(i a)`. -/
theorem intPow_pullForm_iso (a : Fin r → ℝ) (β : SmoothTwoForm 𝓘(ℝ, E) M) (f : M → ℝ) :
    intPow (T.pullForm_iso a β) (fun x => f (T.imag a x)) = intPow β f := by
  have hE : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have h := (T.imagDiffeo_iso a).toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (o := complexManifoldOrientation E M)
    (o' := complexManifoldOrientation E M)
    (φ := fun x => f x • (β.wedgePow (finrank ℂ E)).val x)
    (fun x => (T.imagDiffeo_iso a).isOrientationPreservingAt_complexManifoldOrientation ∞ x)
    (by
      have h1 : Set.range (T.imagDiffeo_iso a).toHomeomorph = Set.univ :=
        (T.imagDiffeo_iso a).toHomeomorph.surjective.range_eq
      rw [h1]
      exact Set.subset_univ _)
  refine Eq.trans ?_ h
  have h2 : (T.pullForm_iso a β).wedgePow (finrank ℂ E) =
      SmoothForm.mpullback (T.imag a) (T.contMDiff_imag_real_iso a) (β.wedgePow (finrank ℂ E)) :=
    (SmoothForm.mpullback_wedgePow _ _ _ _).symm
  have h3 := TauCeti.mpullback_fun_smul (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (T.imag a) f
    (β.wedgePow (finrank ℂ E)).val
  unfold intPow
  rw [h2, SmoothForm.coe_mpullback]
  exact congrArg (integralTopForm (complexManifoldOrientation E M)) h3.symm

end TorusAction

namespace KahlerTorus

/-! ### Forms of potentials -/

theorem form_add_iso (u o : SmoothFun E M) : D.form (u + o) = D.form u + ddc o := by
  simp only [form, addDdc, ddc, map_add, smul_add, add_assoc]

theorem form_zero_iso : D.form 0 = D.ω₀ := by
  simp [form, addDdc, ddc]

theorem ddc_const_iso (c : ℝ) : ddc (ContMDiffMap.const c : SmoothFun E M) = 0 := by
  rw [ddc, realIDelDelBar_const, smul_zero]

theorem form_add_const_iso (u : SmoothFun E M) (c : ℝ) : D.form (u + ContMDiffMap.const c) = D.form u := by
  rw [form_add_iso, ddc_const_iso, add_zero]

/-- The form of `u ∘ exp(i a) + o` is the pullback of the form of `u`. -/
theorem form_pull_iso {a : Fin r → ℝ} {o : SmoothFun E M} (ho : D.form o = D.T.pullForm_iso a D.ω₀)
    (u : SmoothFun E M) : D.form (D.T.pull_iso a u + o) = D.T.pullForm_iso a (D.form u) := by
  have h1 : D.T.pullForm_iso a (D.form u) = D.T.pullForm_iso a D.ω₀ + D.T.pullForm_iso a (ddc u) :=
    map_add (SmoothForm.mpullback (D.T.imag a) (D.T.contMDiff_imag_real_iso a)) D.ω₀ (ddc u)
  rw [h1, ← ho, D.T.pullForm_ddc_iso, ← form_add_iso, add_comm]

theorem isTranslate_iff_iso {a : Fin r → ℝ} {w u : D.Pot} :
    D.IsTranslate a w u ↔ D.energy u.1 = 0 ∧ D.form u.1 = D.T.pullForm_iso a (D.form w.1) := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h x y z => ?_⟩
  · exact SmoothBundleForm.ext_eval₂ fun x y z =>
      (h x y z).trans (D.T.eval₂_pullForm_iso a (D.form w.1) x y z).symm
  · rw [h]
    exact D.T.eval₂_pullForm_iso a (D.form w.1) x y z

/-! ### Energy -/

private theorem intPow_const_mul (β : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) (f : M → ℝ) :
    intPow β (fun x => c * f x) = c * intPow β f :=
  integralTopForm_mul_smul _ c f _

private theorem intPow_zero_fun (β : SmoothTwoForm 𝓘(ℝ, E) M) : intPow β (fun _ => 0) = 0 := by
  have h := intPow_const_mul β 0 fun _ => 0
  simpa using h

theorem energy_zero_iso : D.energy 0 = 0 := by
  have h0 : ((0 : SmoothFun E M) : M → ℝ) = fun _ => 0 := rfl
  unfold energy
  simp only [h0, intPow_zero_fun, mul_zero, intervalIntegral.integral_zero]

omit [FiniteDimensional ℂ E] in
/-- A linear functional of the powers of an affine path of forms is a polynomial in the time, copied from
`Proofs/Constants.lean`. -/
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

variable [T2Space M] [CompactSpace M]

omit [T2Space M] in
private theorem continuous_intPow (σ τ : SmoothTwoForm 𝓘(ℝ, E) M) (u : SmoothFun E M) :
    Continuous fun t : ℝ => intPow (σ + t • τ) u := by
  have h := continuous_wedgePow σ τ (finrank ℂ E)
    ((SmoothForm.integralTopFormₗ (complexManifoldOrientation E M)).comp (SmoothForm.funSMulₗ u))
  refine h.congr fun t => ?_
  rw [LinearMap.comp_apply, SmoothForm.integralTopFormₗ_apply, SmoothForm.coe_funSMulₗ]
  rfl

omit [T2Space M] in
private theorem intPow_add_const (β : SmoothTwoForm 𝓘(ℝ, E) M) {f : M → ℝ} (hf : Continuous f)
    (c : ℝ) : intPow β (fun x => f x + c) = intPow β f + c * intPow β fun _ => 1 := by
  have h : intPow β (fun x => f x + c) = intPow β f + intPow β fun _ => c :=
    integralTopForm_add_smul_of_compactSpace _ (β.wedgePow _).isSmoothForm hf continuous_const
  rw [h, ← intPow_const_mul]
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
  have h1 : D.form u = D.ω₀.perturbedForm ((Real.pi)⁻¹ • u) := by
    rw [form, addDdc, ddc, SmoothTwoForm.perturbedForm_def, map_smul]
  rw [finCongr_refl, Manifold.Orientation.reindex_refl, ← h1] at h
  simpa only [vol, intPow, one_smul] using h

omit [T2Space M] [CompactSpace M] in
private theorem form_convex (u w : SmoothFun E M) (t : ℝ) :
    D.form ((1 - t) • u + t • w) = (1 - t) • D.form u + t • D.form w := by
  simp only [form, addDdc, ddc, map_add, map_smul]
  module

omit [T2Space M] [CompactSpace M] in
/-- The straight path. -/
private def straight (u w : D.Pot) : D.SmoothPath u w where
  toFun t := (1 - t) • u.1 + t • w.1
  smooth := by
    have hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u.1 p.2 :=
      u.1.contMDiff.comp contMDiff_snd
    have hw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => w.1 p.2 :=
      w.1.contMDiff.comp contMDiff_snd
    exact ((contMDiff_const.sub contMDiff_fst).mul hu).add (contMDiff_fst.mul hw)
  mem t ht := by
    refine ⟨?_, fun a x => ?_⟩
    · rw [form_convex]
      exact SmoothTwoForm.IsKahler.convex_combination (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t) u.kahler w.kahler
    · simp [u.invariant a x, w.invariant a x]
  source := by simp
  target := by simp

/-- `V⁻¹ ∫₀¹ ∫ (u - w) ω_{(1-t) w + t u}^n dt`, the difference of the energies of `u` and `w`. -/
private def energyDiff (w u : D.Pot) : ℝ :=
  ∫ t in (0 : ℝ)..1, D.vol⁻¹ * intPow (D.form ((1 - t) • w.1 + t • u.1)) (u.1 - w.1 : SmoothFun E M)

/-- A potential plus a constant. -/
private def addConst (u : D.Pot) (c : ℝ) : D.Pot :=
  ⟨u.1 + ContMDiffMap.const c, by
    change (D.form _).IsKahlerForm E
    rw [form_add_const_iso]
    exact u.kahler, fun a x => congrArg (· + c) (u.invariant a x)⟩

private theorem energy_sub_le (hG : DarvasBermanLu D) (w u : D.Pot) :
    D.energy u.1 - D.energy w.1 ≤ energyDiff w u := by
  haveI := D.connected
  have hn := D.dim_pos
  have hV : D.vol ≠ 0 := (vol_pos hn).ne'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, 0 ≤ u.1 x - w.1 x + c := by
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set M)) Set.univ_nonempty
      (u.1.contMDiff.continuous.sub w.1.contMDiff.continuous).continuousOn
    refine ⟨-(u.1 m - w.1 m), fun x => ?_⟩
    have h : u.1 m - w.1 m ≤ u.1 x - w.1 x := hm (Set.mem_univ x)
    linarith
  let u' := addConst u c
  have hu' : ∀ x, u'.1 x = u.1 x + c := fun _ => rfl
  have h1 := energy_add_const hn u u' c hu'
  have h2 : D.d1 w u' ≤ (straight w u').length := by
    have h := IsPathLength.step (straight w u') (.refl u')
    rw [add_zero] at h
    exact csInf_le (D.bddBelow_isPathLength w u') h
  have h3 := (abs_le.1 (hG.energy_lipschitz w u')).1
  have h4 : (straight w u').length = energyDiff w u + c := by
    have hcont : Continuous fun t : ℝ => D.vol⁻¹ *
        intPow (D.form ((1 - t) • w.1 + t • u.1)) (u.1 - w.1 : SmoothFun E M) := by
      refine continuous_const.mul ((continuous_intPow (D.form w.1) (ddc (u.1 - w.1))
        (u.1 - w.1)).congr fun t => ?_)
      have h5 : (1 - t) • w.1 + t • u.1 = w.1 + t • (u.1 - w.1) := by module
      have h6 : ddc (t • (u.1 - w.1)) = t • ddc (u.1 - w.1) := by
        simp only [ddc, map_smul]
        rw [smul_comm]
      rw [h5, form_add_iso, h6]
    have hint : ∀ t : ℝ, D.vol⁻¹ * intPow (D.form ((straight w u').toFun t))
        (fun x => |deriv (fun s => (straight w u').toFun s x) t|) =
          D.vol⁻¹ * intPow (D.form ((1 - t) • w.1 + t • u.1)) (u.1 - w.1 : SmoothFun E M) + c := fun t => by
      have hd : ∀ x, deriv (fun s => (straight w u').toFun s x) t = u.1 x - w.1 x + c := fun x => by
        have h6 : HasDerivAt (fun s : ℝ => (1 - s) * w.1 x + s * (u.1 x + c))
            (-1 * w.1 x + 1 * (u.1 x + c)) t :=
          (((hasDerivAt_id t).const_sub 1).mul_const (w.1 x)).add ((hasDerivAt_id t).mul_const _)
        refine (h6.deriv : deriv (fun s => (straight w u').toFun s x) t = _).trans ?_
        ring
      have hf : D.form ((straight w u').toFun t) = D.form ((1 - t) • w.1 + t • u.1) := by
        have h7 : (straight w u').toFun t = (1 - t) • w.1 + t • u.1 + ContMDiffMap.const (t * c) :=
          ContMDiffMap.ext fun x => by
            change (1 - t) * w.1 x + t * (u.1 x + c) = (1 - t) * w.1 x + t * u.1 x + t * c
            ring
        rw [h7, form_add_const_iso]
      have hfun : (fun x => |deriv (fun s => (straight w u').toFun s x) t|) =
          fun x => (u.1 - w.1 : SmoothFun E M) x + c := funext fun x => by
        rw [hd, abs_of_nonneg (hc x)]
        rfl
      rw [hf, hfun, intPow_add_const _ (u.1 - w.1 : SmoothFun E M).contMDiff.continuous,
        intPow_form_one hn, mul_add]
      field_simp
    unfold SmoothPath.length energyDiff
    simp only [hint]
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 1) intervalIntegrable_const]
    simp
  linarith

private theorem energyDiff_symm (w u : D.Pot) : energyDiff u w = -energyDiff w u := by
  let F : ℝ → ℝ := fun t =>
    D.vol⁻¹ * intPow (D.form ((1 - t) • w.1 + t • u.1)) (u.1 - w.1 : SmoothFun E M)
  have h1 : energyDiff u w = ∫ t in (0 : ℝ)..1, -F (1 - t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h2 : (1 - (1 - t)) • w.1 + (1 - t) • u.1 = (1 - t) • u.1 + t • w.1 := by module
    have h3 : ((w.1 - u.1 : SmoothFun E M) : M → ℝ) = fun x => -1 * (u.1 - w.1 : SmoothFun E M) x :=
      funext fun x => by
        change w.1 x - u.1 x = -1 * (u.1 x - w.1 x)
        ring
    simp only [F, h2, h3, intPow_const_mul]
    ring
  rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left F 1, sub_self, sub_zero]
  rfl

/-- The energy difference formula. It follows from the Lipschitz bound of the energy, applied to the straight
path to a potential above. -/
private theorem energy_sub_eq (hG : DarvasBermanLu D) (w u : D.Pot) :
    D.energy u.1 - D.energy w.1 = energyDiff w u := by
  refine le_antisymm (energy_sub_le hG w u) ?_
  have h := energy_sub_le hG u w
  rw [energyDiff_symm] at h
  linarith

/-- Two potentials with the same form and the same energy agree. -/
theorem pot_eq_of_form_eq_iso {u w : D.Pot} (h : D.form u.1 = D.form w.1)
    (hE : D.energy u.1 = D.energy w.1) : u = w := by
  haveI := D.connected
  have h1 : ddc (u.1 - w.1) = 0 := by
    have h2 : ddc u.1 = ddc w.1 := add_left_cancel h
    simp only [ddc, map_sub, smul_sub] at h2 ⊢
    exact sub_eq_zero.2 h2
  obtain ⟨c, hc⟩ := eq_const_of_ddc_eq_zero_iso h1
  have h3 : ∀ x, u.1 x = w.1 x + c := fun x => by
    have h4 : u.1 x - w.1 x = c := hc x
    linarith
  have h5 := energy_add_const D.dim_pos w u c h3
  have h6 : c = 0 := by linarith
  refine Pot.ext (ContMDiffMap.ext fun x => ?_)
  rw [h3, h6, add_zero]

/-! ### The map on potentials -/

variable (D) in
/-- The potential of energy zero of `exp(i a)^* ω`. -/
theorem exists_orbPot (a : Fin r → ℝ) :
    ∃ o : D.Pot, D.energy o.1 = 0 ∧ D.form o.1 = D.T.pullForm_iso a D.ω₀ := by
  haveI := D.connected
  obtain ⟨u, -, -, hf, hi, -⟩ := D.exists_orbitPotential a
  have h1 : D.form (u 1) = D.T.pullForm_iso a D.ω₀ := SmoothBundleForm.ext_eval₂ fun x y z => by
    have h2 := hf 1 x y z
    rw [one_smul] at h2
    exact h2.trans (D.T.eval₂_pullForm_iso a D.ω₀ x y z).symm
  have hk : (D.form (u 1)).IsKahlerForm E := h1 ▸ D.T.isKahlerForm_pullForm_iso a D.kahler
  let w : D.Pot := ⟨u 1, hk, hi 1⟩
  refine ⟨addConst w (-D.energy w.1), ?_, (form_add_const_iso _ _).trans h1⟩
  exact (energy_add_const D.dim_pos w (addConst w (-D.energy w.1)) _ fun _ => rfl).trans (add_neg_cancel _)

variable (D) in
/-- The potential `o_a` of energy zero of `exp(i a)^* ω`. -/
def orbPot (a : Fin r → ℝ) : D.Pot := (D.exists_orbPot a).choose

theorem energy_orbPot (a : Fin r → ℝ) : D.energy (D.orbPot a).1 = 0 :=
  (D.exists_orbPot a).choose_spec.1

theorem form_orbPot (a : Fin r → ℝ) : D.form (D.orbPot a).1 = D.T.pullForm_iso a D.ω₀ :=
  (D.exists_orbPot a).choose_spec.2

variable (D) in
/-- The map `w ↦ w ∘ exp(i a) + o_a` on functions. -/
def shift (a : Fin r → ℝ) (w : SmoothFun E M) : SmoothFun E M := D.T.pull_iso a w + (D.orbPot a).1

theorem shift_apply_iso (a : Fin r → ℝ) (w : SmoothFun E M) (x : M) :
    D.shift a w x = w (D.T.imag a x) + (D.orbPot a).1 x := rfl

theorem form_shift (a : Fin r → ℝ) (w : SmoothFun E M) :
    D.form (D.shift a w) = D.T.pullForm_iso a (D.form w) := form_pull_iso (form_orbPot a) w

theorem shift_invariant_iso (a : Fin r → ℝ) {w : SmoothFun E M} (hw : ∀ b x, w (D.T.real b x) = w x)
    (b : Fin r → ℝ) (x : M) : D.shift a w (D.T.real b x) = D.shift a w x := by
  rw [shift_apply_iso, shift_apply_iso, D.T.imag_real_iso, hw, (D.orbPot a).invariant]

variable (D) in
/-- The map `S_a w = w ∘ exp(i a) + o_a` on potentials. -/
def shiftPot (a : Fin r → ℝ) (w : D.Pot) : D.Pot :=
  ⟨D.shift a w.1, by
    change (D.form _).IsKahlerForm E
    rw [form_shift]
    exact D.T.isKahlerForm_pullForm_iso a w.kahler, shift_invariant_iso a w.invariant⟩

theorem form_shiftPot (a : Fin r → ℝ) (w : D.Pot) :
    D.form (D.shiftPot a w).1 = D.T.pullForm_iso a (D.form w.1) := form_shift a w.1

theorem shift_convex_iso (a : Fin r → ℝ) (u w : SmoothFun E M) (t : ℝ) :
    (1 - t) • D.shift a u + t • D.shift a w = D.shift a ((1 - t) • u + t • w) :=
  ContMDiffMap.ext fun x => by
    change (1 - t) * (u _ + (D.orbPot a).1 x) + t * (w _ + (D.orbPot a).1 x) =
      (1 - t) * u _ + t * w _ + (D.orbPot a).1 x
    ring

private theorem energyDiff_shiftPot (a : Fin r → ℝ) (w u : D.Pot) :
    energyDiff (D.shiftPot a w) (D.shiftPot a u) = energyDiff w u := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : (((D.shiftPot a u).1 - (D.shiftPot a w).1 : SmoothFun E M) : M → ℝ) =
      fun x => (u.1 - w.1 : SmoothFun E M) (D.T.imag a x) := funext fun x => by
    exact add_sub_add_right_eq_sub (u.1 (D.T.imag a x)) (w.1 (D.T.imag a x)) ((D.orbPot a).1 x)
  have h2 : (1 - t) • (D.shiftPot a w).1 + t • (D.shiftPot a u).1 =
      D.shift a ((1 - t) • w.1 + t • u.1) := shift_convex_iso a w.1 u.1 t
  simp only [h1, h2, form_shift, D.T.intPow_pullForm_iso]

/-- `S_a` preserves the energy. -/
theorem energy_shiftPot (hG : DarvasBermanLu D) (a : Fin r → ℝ) (w : D.Pot) :
    D.energy (D.shiftPot a w).1 = D.energy w.1 := by
  let z : D.Pot := ⟨0, by
    change (D.form 0).IsKahlerForm E
    rw [form_zero_iso]
    exact D.kahler, fun _ _ => rfl⟩
  have h1 : D.energy (D.shiftPot a z).1 = 0 := by
    have h2 : (D.shiftPot a z).1 = (D.orbPot a).1 := ContMDiffMap.ext fun x => by
      change 0 + (D.orbPot a).1 x = _
      rw [zero_add]
    rw [h2, energy_orbPot]
  have h3 : D.energy z.1 = 0 := energy_zero_iso
  have h4 := energy_sub_eq hG (D.shiftPot a z) (D.shiftPot a w)
  rw [energyDiff_shiftPot, ← energy_sub_eq hG z w, h1, h3, sub_zero, sub_zero] at h4
  exact h4

theorem shiftPot_zero (hG : DarvasBermanLu D) (w : D.Pot) : D.shiftPot 0 w = w :=
  pot_eq_of_form_eq_iso (by rw [form_shiftPot, D.T.pullForm_zero_iso]) (energy_shiftPot hG 0 w)

theorem shiftPot_add (hG : DarvasBermanLu D) (a b : Fin r → ℝ) (w : D.Pot) :
    D.shiftPot (a + b) w = D.shiftPot a (D.shiftPot b w) :=
  pot_eq_of_form_eq_iso (by rw [form_shiftPot, form_shiftPot, form_shiftPot, D.T.pullForm_pullForm_iso, add_comm])
    (by rw [energy_shiftPot hG, energy_shiftPot hG, energy_shiftPot hG])

/-- If `u` is the potential of energy zero of `exp(i a)^* ω_w` and `w` has energy zero, then `u = S_a w`. -/
theorem eq_shiftPot_of_isTranslate (hG : DarvasBermanLu D) {a : Fin r → ℝ} {w u : D.Pot}
    (hw : D.energy w.1 = 0) (h : D.IsTranslate a w u) : u = D.shiftPot a w := by
  obtain ⟨h1, h2⟩ := isTranslate_iff_iso.1 h
  exact pot_eq_of_form_eq_iso (by rw [h2, form_shiftPot]) (by rw [h1, energy_shiftPot hG, hw])

theorem isTranslate_shiftPot (hG : DarvasBermanLu D) (a : Fin r → ℝ) {w : D.Pot}
    (hw : D.energy w.1 = 0) : D.IsTranslate a w (D.shiftPot a w) :=
  isTranslate_iff_iso.2 ⟨by rw [energy_shiftPot hG, hw], form_shiftPot a w⟩

/-- The first clause of `TorusIsometries`. -/
theorem exists_isTranslate_iso (a : Fin r → ℝ) (w : D.Pot) : ∃ u, D.IsTranslate a w u := by
  haveI := D.connected
  refine ⟨addConst (D.shiftPot a w) (-D.energy (D.shiftPot a w).1), isTranslate_iff_iso.2 ⟨?_, ?_⟩⟩
  · exact (energy_add_const D.dim_pos (D.shiftPot a w) (addConst (D.shiftPot a w) _) _
      fun _ => rfl).trans (add_neg_cancel _)
  · exact (form_add_const_iso _ _).trans (form_shiftPot a w)

/-! ### Paths -/

/-- The image of a smooth path. -/
private def SmoothPath.shift (a : Fin r → ℝ) {u w : D.Pot} (γ : D.SmoothPath u w) :
    D.SmoothPath (D.shiftPot a u) (D.shiftPot a w) where
  toFun t := D.shift a (γ.toFun t)
  smooth := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        fun p : ℝ × M => ((p.1, D.T.imag a p.2) : ℝ × M) :=
      contMDiff_fst.prodMk ((D.T.contMDiff_imag_real_iso a).comp contMDiff_snd)
    exact (γ.smooth.comp h1).add ((D.orbPot a).1.contMDiff.comp contMDiff_snd)
  mem t ht := ⟨by
    rw [form_shift]
    exact D.T.isKahlerForm_pullForm_iso a (γ.mem t ht).1, shift_invariant_iso a (γ.mem t ht).2⟩
  source := by rw [γ.source]; rfl
  target := by rw [γ.target]; rfl

private theorem SmoothPath.length_shift (a : Fin r → ℝ) {u w : D.Pot} (γ : D.SmoothPath u w) :
    (SmoothPath.shift a γ).length = γ.length := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : (fun x => |deriv (fun s => (SmoothPath.shift a γ).toFun s x) t|) =
      fun x => (fun y => |deriv (fun s => γ.toFun s y) t|) (D.T.imag a x) := funext fun x => by
    have h2 : (fun s => (SmoothPath.shift a γ).toFun s x) =
        fun s => γ.toFun s (D.T.imag a x) + (D.orbPot a).1 x := rfl
    rw [h2, deriv_add_const]
  have h3 : D.form ((SmoothPath.shift a γ).toFun t) = D.T.pullForm_iso a (D.form (γ.toFun t)) :=
    form_shift a _
  have h4 := D.T.intPow_pullForm_iso a (D.form (γ.toFun t)) fun y => |deriv (fun s => γ.toFun s y) t|
  exact congrArg (D.vol⁻¹ * ·) ((congrArg₂ intPow h3 h1).trans h4)

private theorem isPathLength_shift (a : Fin r → ℝ) {u w : D.Pot} {L : ℝ} (h : D.IsPathLength u w L) :
    D.IsPathLength (D.shiftPot a u) (D.shiftPot a w) L := by
  induction h with
  | refl => exact .refl _
  | step γ _ ih =>
    rw [← SmoothPath.length_shift a γ]
    exact .step _ ih

/-- `S_a` is an isometry for `d_1`. -/
theorem isometry_shiftPot (hG : DarvasBermanLu D) (a : Fin r → ℝ) : Isometry (D.shiftPot a) := by
  have key : ∀ (a : Fin r → ℝ) (u w : D.Pot), D.d1 (D.shiftPot a u) (D.shiftPot a w) ≤ D.d1 u w :=
    fun a u w => csInf_le_csInf (D.bddBelow_isPathLength _ _) (D.exists_isPathLength u w)
      fun _ h => isPathLength_shift a h
  refine Isometry.of_dist_eq fun u w => le_antisymm (key a u w) ?_
  have h := key (-a) (D.shiftPot a u) (D.shiftPot a w)
  rwa [← shiftPot_add hG, ← shiftPot_add hG, neg_add_cancel, shiftPot_zero hG, shiftPot_zero hG] at h

end KahlerTorus

end WeightedYTD
