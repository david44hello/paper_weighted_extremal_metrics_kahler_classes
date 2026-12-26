/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.LocusDivisorPull
import all WeightedYTD.Proofs.Reduction

/-!
# Kähler classes with rational divisors, and the non-Kähler locus of a class

A Kähler class stays Kähler when the coefficients of the divisor change a little, so real coefficients can be
replaced by rational ones. The non-Kähler locus depends only on the class.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Functions that are plurisubharmonic relative to a form -/

section Psh

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W]

/-- A change of the form by `dd^c f` changes the functions by `f`. -/
theorem IsThetaPsh.of_add_ddc {θ : SmoothTwoForm 𝓘(ℝ, F) W} {f : SmoothFun F W} {u : W → EReal}
    (hu : IsThetaPsh (θ + ddc f) u) : IsThetaPsh θ fun p => (f p : EReal) + u p := by
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  have hfc : Continuous fun p => (f p : EReal) :=
    continuous_coe_real_ereal.comp f.contMDiff.continuous
  refine ⟨fun p => EReal.add_ne_top (EReal.coe_ne_top _) (hu1 _), ?_, ?_, fun p => ?_⟩
  · exact hfc.upperSemicontinuous.add' hu2 fun p =>
      EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  · refine hu3.mono fun p hp h => ?_
    rcases EReal.add_eq_bot_iff.1 h with h1 | h1
    · exact EReal.coe_ne_bot _ h1
    · exact hp h1
  · obtain ⟨G, ρ, hρ, hG, hsub⟩ := hu4 p
    have hval : ∀ q, (((G - f : SmoothFun F W) q : ℝ) : EReal) + ((f q : EReal) + u q) =
        (G q : EReal) + u q := fun q => by
      change ((G q - f q : ℝ) : EReal) + _ = _
      rw [← add_assoc, ← EReal.coe_add, sub_add_cancel]
    refine ⟨G - f, ρ, hρ, ?_, fun w hw c hc φ hφ hle => ?_⟩
    · filter_upwards [hG] with q hq a b
      have h1 := hq a b
      rw [ev_add] at h1
      rw [ddc_sub, ev_sub]
      linarith
    · simp only [hval] at hle ⊢
      exact hsub w hw c hc φ hφ hle

private theorem nonKahlerLocus_subset {θ : SmoothTwoForm 𝓘(ℝ, F) W} (f : SmoothFun F W) :
    nonKahlerLocus θ ⊆ nonKahlerLocus (θ + ddc f) := by
  rintro p hp ⟨κ, u, B, hκ, hu, hB⟩
  refine hp ⟨κ, fun q => (f q : EReal) + u q, (f p - 1) + B, hκ, IsThetaPsh.of_add_ddc ?_, ?_⟩
  · have h1 : θ - κ + ddc f = θ + ddc f - κ := by abel
    rwa [h1]
  · have h1 : ∀ᶠ q in 𝓝 p, f p - 1 < f q :=
      f.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1, hB] with q h2 h3
    rw [EReal.coe_add]
    exact add_le_add (EReal.coe_le_coe_iff.2 h2.le) h3

/-- The non-Kähler locus depends only on the class. -/
theorem nonKahlerLocus_add_ddc (θ : SmoothTwoForm 𝓘(ℝ, F) W) (f : SmoothFun F W) :
    nonKahlerLocus (θ + ddc f) = nonKahlerLocus θ := by
  refine Set.Subset.antisymm ?_ (nonKahlerLocus_subset f)
  have h1 := nonKahlerLocus_subset (θ := θ + ddc f) (-f)
  have h2 : θ + ddc f + ddc (-f) = θ := by
    have h3 : ddc (-f) = -ddc f := by simp only [ddc, map_neg, smul_neg]
    rw [h3, add_neg_cancel_right]
  rwa [h2] at h1

/-- A Kähler form is positive on complex lines. -/
theorem kahler_pos {β : SmoothTwoForm 𝓘(ℝ, F) W} (hβ : β.IsKahlerForm F) (y : W) {w : F} (hw : w ≠ 0) :
    0 < β.eval₂ y w (Complex.I • w : F) := by
  have h1 := SmoothTwoForm.tames_iff.1 (SmoothTwoForm.isKahlerForm_iff.1 hβ).2.tames y w hw
  have h2 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) (M := W) y w
  exact h1.trans_eq (congrArg (fun a : F => β.eval₂ y w a) h2)

end Psh

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SncModel

variable {𝒴 : SncModel E M}

/-! ### Forms with a potential -/

/-- Forms that agree off the central fibre near a point agree near the point. -/
theorem form_eq_of_off {φ ψ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {y : 𝒴.Y}
    (h : ∀ᶠ q in 𝓝 y, ¬𝒴.Central q → ∀ a b : E × ℂ, φ.eval₂ q a b = ψ.eval₂ q a b) :
    ∀ᶠ q in 𝓝 y, ∀ a b : E × ℂ, φ.eval₂ q a b = ψ.eval₂ q a b := by
  filter_upwards [h.eventually_nhds] with q hq a b
  obtain ⟨T, -, hT⟩ := exists_local_frame₂ (F := E × ℂ) q
  let a' : E × ℂ := (T q).symm a
  let b' : E × ℂ := (T q).symm b
  have hc : ContinuousAt (fun p : 𝒴.Y => (φ - ψ).eval₂ p (T p a') (T p b')) q := by
    have h3 : ContinuousAt (fun p : 𝒴.Y => (p, (a', b'))) q := continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (g := fun a : 𝒴.Y × ((E × ℂ) × (E × ℂ)) =>
      (φ - ψ).eval₂ a.1 (T a.1 a.2.1) (T a.1 a.2.2)) (f := fun p : 𝒴.Y => (p, (a', b')))
        (hT (φ - ψ) (a', b')) h3
  have : (𝓝[{p | ¬𝒴.Central p}] q).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (𝒴.not_central_dense q)
  have h0 : ∀ᶠ p in 𝓝[{p | ¬𝒴.Central p}] q, (0 : ℝ) = (φ - ψ).eval₂ p (T p a') (T p b') := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hq] with p h1 h2
    rw [ev_sub, h2 h1, sub_self]
  have h1 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' h0)
  have h2 : T q a' = a := (T q).apply_symm_apply a
  have h3 : T q b' = b := (T q).apply_symm_apply b
  rw [h2, h3, ev_sub] at h1
  exact sub_eq_zero.1 h1

/-- A form with a potential relative to a closed form is closed. -/
theorem IsPotential.isClosed {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω : ω₀.IsClosed)
    {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Θ g d) :
    Θ.IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  refine SmoothBundleForm.eq_of_forall_mem_dense 𝒴.not_central_dense fun y hy => ?_
  obtain ⟨G, hG, -⟩ := h.off_centre y hy
  let Ψ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y := SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + ddc G
  have hΨ : Ψ.IsClosed := (hω.mpullback _ _).add (isClosed_ddc G)
  have h1 : ∀ᶠ p in 𝓝 y, Θ.val p = Ψ.val p := by
    filter_upwards [hG.eventuallyEq_nhds, 𝒴.isOpen_not_central'.mem_nhds hy] with p h2 h3
    obtain ⟨G', hG', h4⟩ := h.off_centre p h3
    have h5 : ∀ v w : E × ℂ, Θ.eval₂ p v w = Ψ.eval₂ p v w := fun v w =>
      (h4 v w).trans ((ev_add _ _ p v w).trans ((congrArg _
        (ddc_congr (hG'.symm.trans h2) v w)).trans (ev_add _ _ p v w).symm))
    exact SmoothBundleForm.apply_eq_of_eval₂_eq h5
  have h2 := mextDeriv_congr_of_eventuallyEq h1
  rw [mextDerivₗ_apply, h2, (SmoothForm.isClosed_def _).1 hΨ]
  rfl

theorem IsDivisorForm.closed_invariant {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {d : 𝒴.ι → ℝ}
    (h : 𝒴.IsDivisorForm θ d) :
    θ.IsClosed ∧ θ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (E × ℂ) 𝒴.Y) := by
  obtain ⟨g, hg, hθ⟩ := exists_isDdc h
  exact IsDdc.closed_invariant hg hθ

/-- The local potentials of a divisor form. -/
theorem exists_local_potential {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {d : 𝒴.ι → ℝ} {g : 𝒴.Y → ℝ}
    (h1 : ∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G ∧
      ∀ a b : E × ℂ, θ.eval₂ y a b = (ddc G).eval₂ y a b)
    (h2 : ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p) (z : 𝒴.Y) :
    ∃ Γ : SmoothFun (E × ℂ) 𝒴.Y, (∀ᶠ q in 𝓝 z, ¬𝒴.Central q → g q = Γ q - 𝒴.logDiv d z q) ∧
      ∀ᶠ q in 𝓝 z, ∀ a b : E × ℂ, θ.eval₂ q a b = (ddc Γ).eval₂ q a b := by
  by_cases hz : 𝒴.Central z
  · obtain ⟨Γ, hΓ⟩ := h2 z hz
    refine ⟨Γ, hΓ, form_eq_of_off ?_⟩
    filter_upwards [hΓ.eventually_nhds, (𝒴.chart z).open_source.mem_nhds (𝒴.chart_mem z).2]
      with q h3 h4 h5 a b
    obtain ⟨G, hG, h6⟩ := h1 q h5
    obtain ⟨L, hL, hL0⟩ := 𝒴.exists_logDiv_smooth d hz h5 h4
    have h7 : (Γ : 𝒴.Y → ℝ) =ᶠ[𝓝 q] (G + L : SmoothFun (E × ℂ) 𝒴.Y) := by
      filter_upwards [h3, hG, hL, 𝒴.isOpen_not_central'.mem_nhds h5] with p h8 h9 h10 h11
      have h12 := h8 h11
      rw [h9, h10] at h12
      change Γ p = G p + L p
      linarith
    rw [h6 a b, ddc_congr h7, ddc_add, ev_add, hL0, add_zero]
  · obtain ⟨Γ, hΓ, -⟩ := h1 z hz
    refine ⟨Γ, ?_, ?_⟩
    · filter_upwards [hΓ] with q hq _
      have h3 : 𝒴.logDiv d z q = 0 := Finset.sum_eq_zero fun i _ =>
        if_neg fun h => hz (𝒴.comp_subset i z h)
      rw [hq, h3, sub_zero]
    · filter_upwards [hΓ.eventuallyEq_nhds, 𝒴.isOpen_not_central'.mem_nhds hz] with q h3 h4 a b
      obtain ⟨G, hG, h5⟩ := h1 q h4
      rw [h5 a b]
      exact ddc_congr (hG.symm.trans h3) a b

/-- The sum of a form with a potential and a multiple of a divisor form. -/
theorem IsPotential.add_smul {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Θ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d δ : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Θ g d) (hθ : 𝒴.IsDivisorForm θ δ) (c : ℝ) :
    ∃ g', 𝒴.IsPotential ω₀ (Θ + c • θ) g' fun i => d i + c * δ i := by
  obtain ⟨k, hk1, hk2⟩ := hθ
  refine ⟨fun p => g p + c * k p, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨G, hG, h1⟩ := h.off_centre y hy
    obtain ⟨K, hK, h2⟩ := hk1 y hy
    refine ⟨G + c • K, ?_, fun a b => ?_⟩
    · filter_upwards [hG, hK] with p h3 h4
      rw [h3, h4]; rfl
    · refine (ev_add _ _ y a b).trans ?_
      rw [ev_smul, h1, h2, ddc_add, ddc_smul]
      refine Eq.trans ?_ (ev_add _ _ y a b).symm
      refine Eq.trans ?_ (congrArg _ (ev_add _ _ y a b).symm)
      rw [ev_smul]
      refine (congrArg (· + _) (ev_add _ _ y a b)).trans ?_
      ring
  · obtain ⟨G, hG⟩ := h.near_centre y hy
    obtain ⟨K, hK⟩ := hk2 y hy
    refine ⟨G + c • K, ?_⟩
    filter_upwards [hG, hK] with p h3 h4 h5
    rw [h3 h5, h4 h5, logDiv_add, logDiv_smul]
    change _ = G p + c * K p - _
    ring

theorem IsPotential.add_ddc {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Θ g d) (f : SmoothFun (E × ℂ) 𝒴.Y) :
    𝒴.IsPotential ω₀ (Θ + ddc f) (fun p => g p + f p) d := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨G, hG, h1⟩ := h.off_centre y hy
    refine ⟨G + f, ?_, fun a b => ?_⟩
    · filter_upwards [hG] with p h3
      rw [h3]; rfl
    · rw [ddc_add, ← add_assoc]
      exact (ev_add _ _ y a b).trans ((congrArg (· + _) (h1 a b)).trans (ev_add _ _ y a b).symm)
  · obtain ⟨G, hG⟩ := h.near_centre y hy
    refine ⟨G + f, ?_⟩
    filter_upwards [hG] with p h3 h5
    rw [h3 h5]
    change _ = G p + f p - _
    ring

/-- Two forms with potentials relative to the same divisor differ by `dd^c` of a smooth function. -/
theorem IsPotential.exists_ddc {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {Θ₁ Θ₂ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y}
    {g₁ g₂ : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ} (h₁ : 𝒴.IsPotential ω₀ Θ₁ g₁ d) (h₂ : 𝒴.IsPotential ω₀ Θ₂ g₂ d) :
    ∃ f : SmoothFun (E × ℂ) 𝒴.Y, Θ₁ = Θ₂ + ddc f := by
  obtain ⟨f, hf, hf'⟩ := exists_contMDiff_extension 𝓘(ℝ, E × ℂ) 𝒴.not_central_dense
    (f := fun p => g₁ p - g₂ p) fun y => by
      by_cases hy : 𝒴.Central y
      · obtain ⟨G₁, hG₁⟩ := h₁.near_centre y hy
        obtain ⟨G₂, hG₂⟩ := h₂.near_centre y hy
        refine ⟨(G₁ - G₂ : SmoothFun (E × ℂ) 𝒴.Y),
          Eventually.of_forall fun p => (ContMDiffMap.contMDiff _).contMDiffAt, ?_⟩
        filter_upwards [hG₁, hG₂] with p h1 h2 h3
        rw [h1 h3, h2 h3]
        change _ = G₁ p - G₂ p
        ring
      · obtain ⟨G₁, hG₁, -⟩ := h₁.off_centre y hy
        obtain ⟨G₂, hG₂, -⟩ := h₂.off_centre y hy
        refine ⟨(G₁ - G₂ : SmoothFun (E × ℂ) 𝒴.Y),
          Eventually.of_forall fun p => (ContMDiffMap.contMDiff _).contMDiffAt, ?_⟩
        filter_upwards [hG₁, hG₂] with p h1 h2 _
        rw [h1, h2]; rfl
  let f' : SmoothFun (E × ℂ) 𝒴.Y := ⟨f, hf⟩
  refine ⟨f', form_ext_dense 𝒴.not_central_dense fun y hy a b => ?_⟩
  obtain ⟨G₁, hG₁, h1⟩ := h₁.off_centre y hy
  obtain ⟨G₂, hG₂, h2⟩ := h₂.off_centre y hy
  have h3 : (G₁ : 𝒴.Y → ℝ) =ᶠ[𝓝 y] (G₂ + f' : SmoothFun (E × ℂ) 𝒴.Y) := by
    filter_upwards [hG₁, hG₂, 𝒴.isOpen_not_central'.mem_nhds hy] with p h4 h5 h6
    change G₁ p = G₂ p + f p
    rw [hf' p h6, h4, h5]; ring
  refine (h1 a b).trans (Eq.trans ?_ (ev_add _ _ y a b).symm)
  refine (ev_add _ _ y a b).trans ?_
  rw [ddc_congr h3, ddc_add, ev_add, ← add_assoc]
  exact congrArg (· + _) ((ev_add _ _ y a b).symm.trans (h2 a b).symm)

/-! ### Small changes of the coefficients -/

variable [T2Space M] [CompactSpace M]

/-- A Kähler class stays Kähler when one coefficient increases a little. -/
theorem IsKahlerClass.exists_add {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {d : 𝒴.ι → ℝ}
    (h : 𝒴.IsKahlerClass ω₀ d) (i : 𝒴.ι) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      𝒴.IsKahlerClass ω₀ fun k => d k + ε * (Pi.single i 1 : 𝒴.ι → ℝ) k := by
  obtain ⟨Ω, g, hΩ, hg⟩ := h
  obtain ⟨θ, hθ⟩ := 𝒴.exists_divisorForm (Pi.single i 1)
  obtain ⟨hθc, hθi⟩ := hθ.closed_invariant
  obtain ⟨ε₀, h1, h2⟩ := exists_pos_perturbation Ω θ (fun y w => by
      by_cases hw : w = 0
      · subst hw
        rw [smul_zero]
        exact (SmoothBundleForm.eval₂_self Ω y (0 : E × ℂ)).ge
      · exact (kahler_pos hΩ y hw).le)
    fun y w hw h0 => absurd h0 (kahler_pos hΩ y hw).ne'
  refine ⟨ε₀, h1, fun ε h3 h4 => ?_⟩
  obtain ⟨g', hg'⟩ := hg.add_smul hθ ε
  refine ⟨Ω + ε • θ, g', ?_, hg'⟩
  have hinv := (SmoothTwoForm.isKahlerForm_iff.1 hΩ).2.invariant
  refine SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨(SmoothTwoForm.isKahlerForm_iff.1 hΩ).1.add (hθc.smul _), ?_, ?_⟩
  · refine invariant_of_dense dense_univ _ fun y _ v w => ?_
    rw [ev_add, ev_add, ev_smul, ev_smul]
    exact congrArg₂ (fun s t => s + ε * t) ((isInvForm_eval₂ hinv y).inv v w)
      ((isInvForm_eval₂ hθi y).inv v w)
  · refine SmoothTwoForm.tames_iff.2 fun y (w : E × ℂ) hw => ?_
    have h5 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E × ℂ) (M := 𝒴.Y) y w
    have h6 := h2 ε h3 h4 y w hw
    rw [← ev_smul, ← ev_add] at h6
    exact h6.trans_eq (congrArg (fun a : E × ℂ => (Ω + ε • θ).eval₂ y w a) h5).symm

/-- The effective real divisor in a decomposition of a class can be replaced by a rational one with the same
support. -/
theorem exists_rational {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {a e' : 𝒴.ι → ℝ} (he : ∀ i, 0 ≤ e' i)
    (h : 𝒴.IsKahlerClass ω₀ fun i => a i - e' i) :
    ∃ e : 𝒴.ι → ℚ, (∀ i, 0 ≤ e i) ∧ (∀ i, 0 < e i → 0 < e' i) ∧
      𝒴.IsKahlerClass ω₀ fun i => a i - e i := by
  classical
  have key : ∀ s : Finset 𝒴.ι, ∃ e : 𝒴.ι → ℚ, (∀ i, 0 ≤ e i) ∧ (∀ i, 0 < e i → 0 < e' i) ∧
      𝒴.IsKahlerClass ω₀ fun i => a i - if i ∈ s then (e i : ℝ) else e' i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ => le_rfl, fun i hi => absurd hi (lt_irrefl _), by simpa using h⟩
    | insert i s his ih =>
      obtain ⟨e, h1, h2, h3⟩ := ih
      rcases (he i).eq_or_lt with h0 | h0
      · refine ⟨Function.update e i 0, fun k => ?_, fun k hk => ?_, ?_⟩
        · by_cases hki : k = i
          · subst hki; simp
          · simpa [hki] using h1 k
        · by_cases hki : k = i
          · subst hki; simp at hk
          · exact h2 k (by simpa [hki] using hk)
        · convert h3 using 2 with k
          by_cases hki : k = i
          · subst hki; simp [his, ← h0]
          · simp [hki]
      · obtain ⟨ε₀, hε₀, h4⟩ := h3.exists_add i
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt h0 (sub_lt_self (e' i) hε₀))
        have hq0 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq1
        have hq3 : e' i - ε₀ < q := (le_max_right _ _).trans_lt hq1
        refine ⟨Function.update e i q, fun k => ?_, fun k hk => ?_, ?_⟩
        · by_cases hki : k = i
          · subst hki; simpa using (by exact_mod_cast hq0.le : (0 : ℚ) ≤ q)
          · simpa [hki] using h1 k
        · by_cases hki : k = i
          · subst hki; exact h0
          · exact h2 k (by simpa [hki] using hk)
        · convert h4 (e' i - q) (by linarith) (by linarith) using 2 with k
          by_cases hki : k = i
          · subst hki; simp [his]
          · simp [hki]
  obtain ⟨e, h1, h2, h3⟩ := key Finset.univ
  exact ⟨e, h1, h2, by simpa using h3⟩

end SncModel

end WeightedYTD
