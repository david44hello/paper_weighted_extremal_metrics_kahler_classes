/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Toroidal
public import WeightedYTD.Derived.SemistableDdc
public import WeightedYTD.Derived.SemistableGlue
import all WeightedYTD.Proofs.WeightedSlope

/-!
# The relatively positive form of a relatively ample divisor

The logarithms of the norms of the local relative embeddings are glued with a partition of unity from below.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.SemistableForm

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The logarithm of a local relative embedding is the logarithm of the divisor and a smooth function whose
`dd^c` is positive on the kernel of the differential. -/
theorem exists_local (Z : SncModel E M) (N : ℕ) (e : Z.ι → ℕ) (z : Z.Y) {m : ℕ} (s u : Fin m → Z.Y → ℂ)
    (j₀ : Fin m) (hu : ∀ j, IsHolomorphicNear (F := E × ℂ) (u j) z) (h0 : u j₀ z ≠ 0)
    (hs : ∀ j, ∀ᶠ p in 𝓝 z, s j p = u j p * Z.monomial (fun k => N * e k) z p) :
    ∃ H : SmoothFun (E × ℂ) Z.Y,
      (∀ᶠ p in 𝓝 z, ¬Z.Central p → 2⁻¹ * Real.log (∑ j, ‖s j p‖ ^ 2) =
        H p + N * Z.logDiv (fun k => (e k : ℝ)) z p) ∧
      ∀ w : E × ℂ, (∃ j, (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun p => u j p / u j₀ p) z w : ℂ) ≠ 0) →
        0 < (ddc H).eval₂ z w (Complex.I • w : E × ℂ) := by
  obtain ⟨H, hH⟩ := SemistableDdc.exists_log_sum u z hu j₀ h0
  refine ⟨H, ?_, fun w hw => SemistableDdc.ddc_log_pos u z hu j₀ h0 H hH w hw⟩
  filter_upwards [hH, eventually_all.2 hs, SemistableGlue.eventually_log_monomial Z N e z,
    (hu j₀).self_of_nhds.continuousAt.eventually_ne h0] with p h1 h2 h3 h4 h5
  obtain ⟨h6, h7⟩ := h3 h5
  have h8 : ∑ j, ‖s j p‖ ^ 2 =
      (∑ j, ‖u j p‖ ^ 2) * ‖Z.monomial (fun k => N * e k) z p‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h2 j, norm_mul, mul_pow]
  have h9 : 0 < ∑ j, ‖u j p‖ ^ 2 := by
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨j₀, Finset.mem_univ _, ?_⟩
    have := norm_pos_iff.2 h4
    positivity
  have h10 := norm_pos_iff.2 h6
  rw [h8, Real.log_mul h9.ne' (by positivity), Real.log_pow, h7, ← h1]
  push_cast
  ring

/-- **The relatively positive form of a relatively ample divisor.** -/
theorem exists_form {Z 𝒴 : SncModel E M} {f : Z.Y → 𝒴.Y} {e : Z.ι → ℕ}
    (hf : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ f) (h : IsRelativelyAmple Z 𝒴 f e) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) Z.Y, Z.IsDivisorForm θ (fun k => (e k : ℝ)) ∧
      ∀ (z : Z.Y) (w : E × ℂ), w ≠ 0 → (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) f z w : E × ℂ) = 0 →
        θ.eval₂ z w (Complex.I • w : E × ℂ) < 0 := by
  classical
  have : FiniteDimensional ℝ (E × ℂ) := .trans ℝ ℂ (E × ℂ)
  have hfR : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ f := contMDiff_real_of_complex hf
  obtain ⟨N, hN, h⟩ := h
  choose U hU m s hs using h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- the partition of unity below
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => interior (U y))
    fun y _ => interior_mem_nhds.2 (hU y)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E × ℂ) isClosed_univ
    (fun a : t => interior (U a)) (fun a => isOpen_interior) fun y hy => by
      obtain ⟨a, hat, hya⟩ := Set.mem_iUnion₂.1 (ht hy)
      exact Set.mem_iUnion.2 ⟨⟨a, hat⟩, hya⟩
  have hsum : ∀ y, ∑ a : t, χ a y = 1 := fun y => by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (Set.mem_univ y)
  let φ : t → Z.Y → ℝ := fun a p => 2⁻¹ * Real.log (∑ j, ‖s a j p‖ ^ 2)
  -- the local potentials
  have hloc : ∀ (z : Z.Y) (a : t), ∃ H : SmoothFun (E × ℂ) Z.Y,
      (∀ᶠ p in 𝓝 z, ¬Z.Central p → χ a (f p) * φ a p =
        χ a (f p) * (H p + N * Z.logDiv (fun k => (e k : ℝ)) z p)) ∧
      ∀ w : E × ℂ, w ≠ 0 → (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) f z w : E × ℂ) = 0 → χ a (f z) ≠ 0 →
        0 < (ddc H).eval₂ z w (Complex.I • w : E × ℂ) := fun z a => by
    by_cases hz : f z ∈ interior (U a)
    · obtain ⟨j₀, u, hu, h0, hsu, hw⟩ := hs a z (interior_subset hz)
      obtain ⟨H, h1, h2⟩ := exists_local Z N e z (s a) u j₀ hu h0 hsu
      refine ⟨H, ?_, fun w hw0 hfw _ => h2 w (hw w hw0 hfw)⟩
      filter_upwards [h1] with p h3 h4
      rw [← h3 h4]
    · have h1 : f z ∉ tsupport (χ a) := fun h => hz (hχ a h)
      refine ⟨0, ?_, fun w _ _ h2 => absurd (image_eq_zero_of_notMem_tsupport h1) h2⟩
      filter_upwards [hf.continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h1)]
        with p h2 _
      have h3 : χ a (f p) = 0 := h2
      rw [h3, zero_mul, zero_mul]
  choose H hH hpos using hloc
  let g : Z.Y → ℝ := fun p => -(N : ℝ)⁻¹ * ∑ a : t, χ a (f p) * φ a p
  let G : Z.Y → SmoothFun (E × ℂ) Z.Y := fun z =>
    (-(N : ℝ)⁻¹) • ∑ a : t, ((χ a : SmoothFun (E × ℂ) 𝒴.Y).comp ⟨f, hfR⟩ * H z a : SmoothFun (E × ℂ) Z.Y)
  have hG : ∀ z p, G z p = -(N : ℝ)⁻¹ * ∑ a : t, χ a (f p) * H z a p := fun z p => by
    simp only [G, ContMDiffMap.coe_smul, ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Pi.smul_apply,
      Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
    rfl
  have hgG : ∀ z, ∀ᶠ p in 𝓝 z, ¬Z.Central p → g p = G z p - Z.logDiv (fun k => (e k : ℝ)) z p :=
    fun z => by
      filter_upwards [eventually_all.2 (hH z)] with p h1 h2
      have h3 : ∑ a : t, χ a (f p) * φ a p = ∑ a : t, χ a (f p) * H z a p +
          (∑ a : t, χ a (f p)) * (N * Z.logDiv (fun k => (e k : ℝ)) z p) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by rw [h1 a h2, mul_add]
      change -(N : ℝ)⁻¹ * ∑ a : t, χ a (f p) * φ a p = _
      rw [h3, hG, hsum]
      field_simp
      ring
  obtain ⟨θ, hθ, heval⟩ := SemistableGlue.exists_form_of_potential Z (fun k => (e k : ℝ)) g G
    (fun z hz => by
      filter_upwards [hgG z, Z.isClosed_central.isOpen_compl.mem_nhds hz] with p h1 h2
      rw [h1 h2, SemistableGlue.logDiv_noncentral Z _ hz, sub_zero]) fun z _ => hgG z
  refine ⟨θ, hθ, fun z w hw0 hfw => ?_⟩
  have h1 : (ddc (G z)).eval₂ z w (Complex.I • w : E × ℂ) =
      -(N : ℝ)⁻¹ * ∑ a : t, χ a (f z) * (ddc (H z a)).eval₂ z w (Complex.I • w : E × ℂ) := by
    refine (ddc_smul_eval _ _ z w (Complex.I • w : E × ℂ)).trans (congrArg (-(N : ℝ)⁻¹ * ·) ?_)
    refine (SemistableDdc.ddc_sum_eval _ _ z w (Complex.I • w : E × ℂ)).trans ?_
    exact Finset.sum_congr rfl fun a _ => SemistableDdc.ddc_comp_mul hf hfR (χ a) (H z a) z w hfw
  have h2 : 0 < ∑ a : t, χ a (f z) * (ddc (H z a)).eval₂ z w (Complex.I • w : E × ℂ) := by
    refine Finset.sum_pos' (fun a _ => ?_) ?_
    · by_cases ha : χ a (f z) = 0
      · rw [ha, zero_mul]
      · exact mul_nonneg (χ.nonneg a _) (hpos z a w hw0 hfw ha).le
    · by_contra hno
      push Not at hno
      have h3 : ∀ a : t, χ a (f z) = 0 := fun a => by
        by_contra ha
        exact absurd (hno a (Finset.mem_univ a)) (not_le.2 (mul_pos
          (lt_of_le_of_ne (χ.nonneg a _) (Ne.symm ha)) (hpos z a w hw0 hfw ha)))
      have h4 := hsum (f z)
      rw [Finset.sum_eq_zero fun a _ => h3 a] at h4
      exact zero_ne_one h4
  rw [heval, h1]
  have h5 := inv_pos.2 hN0
  nlinarith [mul_pos h5 h2]

end WeightedYTD.SemistableForm
