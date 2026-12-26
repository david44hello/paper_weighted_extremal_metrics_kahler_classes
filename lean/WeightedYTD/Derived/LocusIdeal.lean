/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.NonKahler
import WeightedYTD.Derived.LocusIdealModel
import WeightedYTD.Derived.LocusIdealPsh
import WeightedYTD.Derived.LocusIdealSing
import all WeightedYTD.Proofs.FujitaIdeal
import all WeightedYTD.Proofs.Reduction

/-!
# The ideal of the non-Kähler locus

For a class `α + D` with `D ≥ 𝒴_0` on a model that is obtained by blowups, a multiplier ideal of a form slightly
below the class is trivial exactly off the non-Kähler locus.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Kähler forms, bounds and integrals -/

namespace LocusIdeal

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {W : Type*}
  [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W]

private theorem eval_sub (φ ψ : SmoothTwoForm 𝓘(ℝ, F) W) (x : W) (v w : F) :
    (φ - ψ).eval₂ x v w = φ.eval₂ x v w - ψ.eval₂ x v w := SmoothBundleForm.eval₂_sub φ ψ x v w

private theorem eval_smul (c : ℝ) (ψ : SmoothTwoForm 𝓘(ℝ, F) W) (x : W) (v w : F) :
    (c • ψ).eval₂ x v w = c * ψ.eval₂ x v w := SmoothForm.eval₂_smul c ψ x v w

private theorem kahler_iff {β : SmoothTwoForm 𝓘(ℝ, F) W} : β.IsKahlerForm F ↔ β.IsClosed ∧
    (∀ x (v w : F), β.eval₂ x (Complex.I • v : F) (Complex.I • w : F) = β.eval₂ x v w) ∧
      ∀ x (v : F), v ≠ 0 → 0 < β.eval₂ x v (Complex.I • v : F) := by
  have hJ : ∀ (x : W) (v : F), (SmoothAlmostComplexStructure.ofComplexManifold F W x v : F) =
      Complex.I • v := fun x v => SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) x v
  constructor
  · refine fun h => ⟨h.isClosed, fun x v w => ?_, fun x v hv => ?_⟩
    · exact (congrArg₂ (fun s t : F => β.eval₂ x s t) (hJ x v) (hJ x w)).symm.trans
        (SmoothTwoForm.invariant_iff.1 h.invariant x v w)
    · exact (SmoothTwoForm.tames_iff.1 h.tames x v hv).trans_eq
        (congrArg (fun t : F => β.eval₂ x v t) (hJ x v))
  · rintro ⟨h1, h2, h3⟩
    refine SmoothTwoForm.isKahlerForm_iff.mpr ⟨h1, ⟨?_, ?_⟩⟩
    · rw [SmoothTwoForm.invariant_iff]
      intro x v w
      exact (congrArg₂ (fun s t : F => β.eval₂ x s t) (hJ x v) (hJ x w)).trans (h2 x v w)
    · rw [SmoothTwoForm.tames_iff]
      intro x v hv
      exact (h3 x v hv).trans_eq (congrArg (fun t : F => β.eval₂ x v t) (hJ x v)).symm

private theorem kahler_smul {β : SmoothTwoForm 𝓘(ℝ, F) W} (h : β.IsKahlerForm F) {c : ℝ} (hc : 0 < c) :
    (c • β).IsKahlerForm F := by
  obtain ⟨h1, h2, h3⟩ := kahler_iff.1 h
  refine kahler_iff.2 ⟨h1.smul c, fun x v w => ?_, fun x v hv => ?_⟩
  · rw [eval_smul, eval_smul, h2]
  · rw [eval_smul]
    exact mul_pos hc (h3 x v hv)

/-- A Kähler form dominates a small multiple of another one. -/
private theorem exists_dominated [CompactSpace W] {κ η : SmoothTwoForm 𝓘(ℝ, F) W}
    (hκ : κ.IsKahlerForm F) (hη : η.IsKahlerForm F) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (κ - ε • η).IsKahlerForm F := by
  obtain ⟨h1, h2, h3⟩ := kahler_iff.1 hκ
  obtain ⟨h1', h2', h3'⟩ := kahler_iff.1 hη
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_perturbation κ ((-1 : ℝ) • η) (fun y w => by
    by_cases hw : w = 0
    · subst hw
      rw [smul_zero]
      exact (SmoothBundleForm.eval₂_self κ y (0 : F)).ge
    · exact (h3 y w hw).le) (fun y w hw h0 => absurd h0 (h3 y w hw).ne')
  refine ⟨min ε₀ 1 / 2, by positivity, ?_, kahler_iff.2 ⟨h1.sub (h1'.smul _), fun x v w => ?_,
    fun x v hv => ?_⟩⟩
  · have := min_le_right ε₀ 1
    linarith
  · rw [eval_sub, eval_sub, eval_smul, eval_smul, h2, h2']
  · have h4 : min ε₀ 1 / 2 < ε₀ := by
      have h5 := min_le_left ε₀ 1
      have h6 : 0 < min ε₀ 1 := lt_min hε₀ one_pos
      linarith
    have h5 := h (min ε₀ 1 / 2) (by positivity) h4 x v hv
    rw [eval_smul] at h5
    rw [eval_sub, eval_smul]
    linarith

/-- An upper semicontinuous function with values in `[-∞, ∞)` on a compact space is bounded above. -/
private theorem exists_upper_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] {u : X → EReal}
    (h1 : ∀ p, u p ≠ ⊤) (h2 : UpperSemicontinuous u) : ∃ C : ℝ, ∀ p, u p ≤ C := by
  have h3 : ∀ p, ∃ c : ℝ, u p < c := fun p => by
    obtain ⟨c, hc, -⟩ := EReal.lt_iff_exists_real_btwn.1 (h1 p).lt_top
    exact ⟨c, hc⟩
  choose c hc using h3
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {p | u p < c y})
    fun y _ => h2 y (c y) (hc y)
  refine ⟨∑ y ∈ t, |c y|, fun p => ?_⟩
  obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
  have h4 : u p < c y := hp
  exact h4.le.trans (EReal.coe_le_coe_iff.2 ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun y => |c y|) (fun _ _ => abs_nonneg _) hy)))

/-- The minimal potential is locally bounded below where some plurisubharmonic function is. -/
private theorem minimalPotential_ge [CompactSpace W] {θ : SmoothTwoForm 𝓘(ℝ, F) W} {u : W → EReal}
    (hu : IsThetaPsh θ u) {q : W} {B : ℝ} (hB : ∀ᶠ p in 𝓝 q, (B : EReal) ≤ u p) :
    ∃ B' : ℝ, ∀ᶠ p in 𝓝 q, (B' : EReal) ≤ minimalPotential θ p := by
  obtain ⟨C, hC⟩ := exists_upper_bound hu.1 hu.2.1
  refine ⟨-C + B, hB.mono fun p hp => ?_⟩
  have h1 : ((-C : ℝ) : EReal) + u p ≤ minimalPotential θ p := by
    refine le_sSup ⟨_, LocusPsh.isThetaPsh_const_add hu (-C), fun q => ?_, rfl⟩
    refine (add_le_add_right (hC q) _).trans (le_of_eq ?_)
    rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
  refine le_trans ?_ h1
  rw [EReal.coe_add]
  exact add_le_add_right hp _

/-- The weight `e^{-2 k V}` is integrable near a point where `V` is bounded below. -/
private theorem weightIntegral_lt_top {V : W → EReal} (k : ℕ) {p : W} {B : ℝ}
    (hB : ∀ᶠ q in 𝓝 p, (B : EReal) ≤ V q) :
    ∃ N ∈ 𝓝 (chartAt F p p), weightIntegral V k p 1 N < ⊤ := by
  letI : MeasurableSpace F := borel _
  haveI : BorelSpace F := ⟨rfl⟩
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  haveI : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  have h2 : Tendsto (chartAt F p).symm (𝓝 (chartAt F p p)) (𝓝 p) := by
    have h3 := ((chartAt F p).continuousAt_symm (mem_chart_target F p)).tendsto
    rwa [(chartAt F p).left_inv (mem_chart_source F p)] at h3
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually hB)
  refine ⟨Metric.ball (chartAt F p p) r, Metric.ball_mem_nhds _ hr, ?_⟩
  let μ : Measure F := (Module.finBasis ℝ F).addHaar
  let K : ENNReal := ENNReal.ofReal (Real.exp (2 * k * 0)) * EReal.exp (-((2 * k : ℝ) : EReal) * (B : EReal))
  have hK : K < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe]
    exact ENNReal.ofReal_lt_top
  have hpt : ∀ w ∈ Metric.ball (chartAt F p p) r,
      ENNReal.ofReal (‖(1 : W → ℂ) ((chartAt F p).symm w)‖ ^ 2) *
        EReal.exp (-((2 * k : ℝ) : EReal) * V ((chartAt F p).symm w)) ≤ K := fun w hw => by
    have h4 := exp_weight_le k (B := 0) (a := (B : EReal)) (b := V ((chartAt F p).symm w)) (by
      rw [EReal.coe_zero, add_zero]
      exact hball w hw)
    simpa [K] using h4
  calc weightIntegral V k p 1 (Metric.ball (chartAt F p p) r)
      ≤ ∫⁻ _ in Metric.ball (chartAt F p p) r, K ∂μ :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
    _ = K * μ (Metric.ball (chartAt F p p) r) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top hK measure_ball_lt_top

/-- A function with analytic singularities is locally bounded below where the ideal is trivial. -/
private theorem bounded_of_unit {w : W → EReal} {I : HolIdeal F W} {c : ℝ} (hc : 0 < c)
    (hw : HasAnalyticSing w I c) {q : W} (h1 : I.Mem q 1) : ∃ B : ℝ, ∀ᶠ p in 𝓝 q, (B : EReal) ≤ w p := by
  obtain ⟨k, g, B, -, hgen, hb⟩ := hw q
  obtain ⟨a, ha, hsum⟩ := hgen 1 h1
  let K : ℝ := ∑ j, ‖a j q‖ ^ 2 + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => by positivity) one_pos
  have hac : ContinuousAt (fun p => ∑ j, ‖a j p‖ ^ 2) q :=
    tendsto_finsetSum _ fun j _ => ((ha j).self_of_nhds.continuousAt.norm.pow 2)
  have hlt : ∀ᶠ p in 𝓝 q, ∑ j, ‖a j p‖ ^ 2 < K := hac.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨c / 2 * Real.log K⁻¹ - B, ?_⟩
  filter_upwards [hsum, hb, hlt] with p h2 h3 h4
  -- the generators do not vanish at the same time
  have h5 : K⁻¹ ≤ ∑ j, ‖g j p‖ ^ 2 := by
    have h6 : (1 : ℂ) = ∑ j, a j p * g j p := by
      have h7 : (1 : W → ℂ) p = (∑ j, a j * g j) p := h2
      simpa [Finset.sum_apply] using h7
    have h7 : (1 : ℝ) ≤ ∑ j, ‖a j p‖ * ‖g j p‖ := by
      have h8 := norm_sum_le Finset.univ fun j => a j p * g j p
      rw [← h6, norm_one] at h8
      simpa only [norm_mul] using h8
    have h8 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j p‖) fun j => ‖g j p‖
    have h9 : 0 ≤ ∑ j, ‖g j p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    rw [inv_le_iff_one_le_mul₀ hK]
    nlinarith [mul_le_mul_of_nonneg_right h4.le h9]
  have hpos : 0 < ∑ j, ‖g j p‖ ^ 2 := (inv_pos.2 hK).trans_le h5
  rcases h3 with ⟨h0, -⟩ | ⟨-, x, hx, hxB⟩
  · exact absurd h0 hpos.ne'
  · rw [hx, EReal.coe_le_coe_iff]
    have h6 := mul_le_mul_of_nonneg_left (Real.log_le_log (inv_pos.2 hK) h5) (half_pos hc).le
    linarith [(abs_le.1 hxB).1]

/-- Analytic singularities of a positive multiple. -/
private theorem hasAnalyticSing_mul {w : W → EReal} {I : HolIdeal F W} {c b : ℝ} (hb : 0 < b)
    (hw : HasAnalyticSing w I c) : HasAnalyticSing (fun q => (b : EReal) * w q) I (b * c) := by
  intro p
  obtain ⟨k, g, B, h1, h2, h3⟩ := hw p
  refine ⟨k, g, b * B, h1, h2, h3.mono fun q hq => ?_⟩
  rcases hq with ⟨h4, h5⟩ | ⟨h4, x, h5, h6⟩
  · refine .inl ⟨h4, ?_⟩
    beta_reduce
    rw [h5, EReal.coe_mul_bot_of_pos hb]
  · refine .inr ⟨h4, b * x, ?_, ?_⟩
    · beta_reduce
      rw [h5, EReal.coe_mul]
    · have h7 : b * x - b * c / 2 * Real.log (∑ j, ‖g j q‖ ^ 2) =
          b * (x - c / 2 * Real.log (∑ j, ‖g j q‖ ^ 2)) := by ring
      rw [h7, abs_mul, abs_of_pos hb]
      exact mul_le_mul_of_nonneg_left h6 hb.le

/-- The zero function is plurisubharmonic for the zero form. -/
private theorem isThetaPsh_zero : IsThetaPsh (0 : SmoothTwoForm 𝓘(ℝ, F) W) fun _ => 0 := by
  refine ⟨fun _ => EReal.zero_ne_top, continuous_const.upperSemicontinuous, ?_, fun p =>
    ⟨0, 1, one_pos, Eventually.of_forall fun q a b => ?_, fun w _ c _ φ hφ hle => ?_⟩⟩
  · simp
  · have h : ddc (0 : SmoothFun F W) = 0 := by simp only [ddc, map_zero, smul_zero]
    rw [h]
  · have h0 : ∀ t, 0 ≤ φ t := fun t => by
      have h1 := hle t
      change ((0 : ℝ) : EReal) + 0 ≤ φ t at h1
      rwa [add_zero, EReal.coe_le_coe_iff] at h1
    change ((0 : ℝ) : EReal) + 0 ≤ _
    rw [add_zero, EReal.coe_le_coe_iff]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun t _ => h0 t)

end General

end LocusIdeal

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

variable [T2Space M] [CompactSpace M] {D : KahlerTorus E M r}

open KahlerTorus Published

open LocusIdeal

/-- The regularization theorem for the zero class gives local potentials of a Kähler form. -/
private theorem exists_kahler_local (hR : Regularization E M) (𝒴 : SncModel E M)
    {ρ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} (hρ : ρ.IsKahlerForm (E × ℂ)) (p : 𝒴.Y) :
    ∃ G : SmoothFun (E × ℂ) 𝒴.Y, ∀ᶠ q in 𝓝 p, ∀ a b : E × ℂ, ρ.eval₂ q a b = (ddc G).eval₂ q a b := by
  obtain ⟨A, hA, h⟩ := hR 𝒴 0 ρ SmoothForm.isClosed_zero hρ ⟨_, isThetaPsh_zero⟩
  obtain ⟨-, w, -, hw, -⟩ := h 0
  obtain ⟨G, -, -, hG, -⟩ := hw.2.2.2 p
  refine ⟨A⁻¹ • G, hG.mono fun q hq a b => ?_⟩
  have h1 := hq a b
  rw [smul_zero, zero_add, eval_smul] at h1
  have h2 : ddc (A⁻¹ • G) = A⁻¹ • ddc G := by
    simp only [ddc, map_smul]; rw [smul_comm]
  rw [h2, eval_smul, ← h1, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

/-- Every class `α + ∑ d_i E_i` contains a closed form with a potential. -/
theorem SncModel.exists_isPotential (D : KahlerTorus E M r) (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) :
    ∃ Θ g, 𝒴.IsPotential D.ω₀ Θ g d :=
  LocusModel.exists_isPotential 𝒴 D.ω₀ d

/-- The ideal of the non-Kähler locus. The function `w` is the potential of a Kähler current in the class with
analytic singularities of type `(I, 1 / l)`. -/
theorem exists_locusIdeal (hR : Regularization E M) (hC : BigCurrent E M) (hE : ExceptionalDivisor E M)
    {𝒴 : SncModel E M} {d : 𝒴.ι → ℝ} (h𝒴 : D.IsBlowupModel 𝒴) (hd : ∀ i, (𝒴.mult i : ℝ) ≤ d i)
    {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ} (hΘ : 𝒴.IsPotential D.ω₀ Θ g d) :
    ∃ (a : ℝ) (Θ' : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g' : 𝒴.Y → ℝ) (d' : 𝒴.ι → ℝ) (l : ℕ)
      (I : HolIdeal (E × ℂ) 𝒴.Y) (κ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (w : 𝒴.Y → EReal),
      0 < a ∧ 1 ≤ l ∧ 𝒴.IsPotential (a • D.ω₀) Θ' g' d' ∧ IsMinimalIdeal Θ' l I ∧
      (∀ y, ¬𝒴.Central y → I.Mem y 1) ∧ κ.IsKahlerForm (E × ℂ) ∧ IsThetaPsh (Θ - κ) w ∧
      HasAnalyticSing w I (1 / l) ∧ ∀ q, I.Mem q 1 ↔ q ∉ nonKahlerLocus Θ := by
  have hconn := D.connected
  -- a Kähler form in a smaller class
  obtain ⟨η, gη, δ, hη, hδ, hηp⟩ := LocusModel.exists_kahler_potential hE h𝒴
  obtain ⟨u₀, hu₀, hb₀⟩ := LocusSing.exists_isThetaPsh (LocusModel.isDivisorForm_sub hΘ hηp) fun i => by
    have h1 := hd i
    have h2 := hδ i
    linarith
  -- the locus lies in the central fibre
  have hoff : ∀ q, ¬𝒴.Central q → q ∉ nonKahlerLocus Θ := fun q hq h => by
    obtain ⟨B, hB⟩ := hb₀ q hq
    exact h ⟨η, u₀, B, hη, hu₀, hB⟩
  have hne : nonKahlerLocus Θ ≠ Set.univ := fun h => by
    obtain ⟨x⟩ := hconn.toNonempty
    refine hoff (𝒴.point x 0) (fun h1 => ?_) (h ▸ Set.mem_univ _)
    rw [SncModel.Central, 𝒴.base_point, if_pos rfl] at h1
    exact absurd h1 (OnePoint.infty_ne_coe _)
  -- the current that is singular on the locus
  obtain ⟨κ₁, u₁, hκ₁, hu₁, hb₁⟩ := hC 𝒴 Θ
    (LocusModel.isClosed_of_isPotential D.kahler.isClosed hΘ) hne
  obtain ⟨ε, hε, hε1, hdom⟩ := exists_dominated hκ₁ hη
  have hΘ' := LocusModel.isPotential_sub_smul hΘ hηp ε
  have hu₁' : IsThetaPsh (Θ - ε • η) u₁ := by
    have h1 := LocusPsh.isThetaPsh_add_form hu₁ (exists_kahler_local hR 𝒴 hdom) fun q v => by
      by_cases hv : v = 0
      · subst hv
        rw [smul_zero]
        exact (SmoothBundleForm.eval₂_self (κ₁ - ε • η) q (0 : E × ℂ)).ge
      · exact ((kahler_iff.1 hdom).2.2 q v hv).le
    rwa [show Θ - κ₁ + (κ₁ - ε • η) = Θ - ε • η by abel] at h1
  -- regularization
  obtain ⟨A, hA, hreg⟩ := hR 𝒴 (Θ - ε • η) η (LocusModel.isClosed_of_isPotential
    (D.kahler.isClosed.smul _) hΘ') hη ⟨u₁, hu₁'⟩
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (A / ε)
  have hl₀' : 0 < (l₀ : ℝ) := (div_pos hA hε).trans hl₀
  have hAl : A / l₀ < ε := by
    rw [div_lt_iff₀ hε] at hl₀
    rw [div_lt_iff₀ hl₀']
    linarith
  obtain ⟨I, w₀, hI, hw₀, hsing⟩ := hreg l₀
  have hκ : ((ε - A / l₀) • η).IsKahlerForm (E × ℂ) := kahler_smul hη (sub_pos.2 hAl)
  have hw : IsThetaPsh (Θ - (ε - A / l₀) • η) fun q => ((1 / l₀ : ℝ) : EReal) * w₀ q := by
    have h1 := LocusPsh.isThetaPsh_smul hw₀ (c := 1 / l₀) (by positivity)
    have h2 : (1 / l₀ : ℝ) • ((l₀ : ℝ) • (Θ - ε • η) + A • η) = Θ - (ε - A / l₀) • η := by
      rw [smul_add, smul_smul, smul_smul, one_div_mul_cancel hl₀'.ne', one_smul, sub_smul,
        one_div_mul_eq_div]
      abel
    rwa [h2] at h1
  have hsing' : HasAnalyticSing (fun q => ((1 / l₀ : ℝ) : EReal) * w₀ q) I (1 / l₀) := by
    have h1 := hasAnalyticSing_mul (b := 1 / l₀) (by positivity) hsing
    rwa [mul_one] at h1
  have hmem : ∀ q, q ∉ nonKahlerLocus Θ → I.Mem q 1 := fun q hq => by
    obtain ⟨B, hB⟩ := hb₁ q hq
    obtain ⟨B', hB'⟩ := minimalPotential_ge hu₁' hB
    exact (hI q 1).2 ⟨Eventually.of_forall fun p => contMDiffAt_const, weightIntegral_lt_top l₀ hB'⟩
  refine ⟨1 - ε, Θ - ε • η, _, _, l₀, I, (ε - A / l₀) • η, _, sub_pos.2 hε1,
    Nat.cast_pos.1 hl₀', hΘ', hI, fun y hy => hmem y (hoff y hy), hκ, hw, hsing',
    fun q => ⟨fun h1 h2 => ?_, hmem q⟩⟩
  obtain ⟨B, hB⟩ := bounded_of_unit (by positivity) hsing' h1
  exact h2 ⟨_, _, B, hκ, hw, hB⟩

end WeightedYTD
