/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.LocusDivisorKahler
public import WeightedYTD.Derived.LocusDivisorPsh
import all WeightedYTD.Proofs.FujitaIdeal

/-!
# A bounded potential on a principalization

Let `w` have analytic singularities of type `(I, 1 / l)`, and let the ideal `I` pull back to the ideal of the
divisor `∑ G_i E_i`. The pullback of `w` plus a potential of the divisor `∑ (G_i / l) E_i` is bounded off the
central fibre, and it extends to a plurisubharmonic function relative to the difference of the forms.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology Metric
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### The submean inequality after a holomorphic map -/

section Pull

variable {F F' W W' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [TopologicalSpace W'] [ChartedSpace F' W'] [IsManifold 𝓘(ℂ, F') ∞ W']

private theorem locSub_comp {T : W → W'} (hT : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ T) {u : W' → EReal}
    (hu1 : ∀ p, u p ≠ ⊤) (hu2 : UpperSemicontinuous u) {z : W} {H : SmoothFun F' W'} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ w ∈ ball (chartAt F' (T z) (T z)) ρ, ∀ c : F', ‖c‖ < ρ → ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ t : ℝ, (H ((chartAt F' (T z)).symm (w + Complex.exp (Complex.I * t) • c)) : EReal) +
        u ((chartAt F' (T z)).symm (w + Complex.exp (Complex.I * t) • c)) ≤ φ t) →
      (H ((chartAt F' (T z)).symm w) : EReal) + u ((chartAt F' (T z)).symm w) ≤
        (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal)) :
    ∀ᶠ x in 𝓝 (chartAt F z z), LocSub (fun x => (H (T ((chartAt F z).symm x)) : EReal) +
      u (T ((chartAt F z).symm x))) x := by
  set e := chartAt F z with he
  set e' := chartAt F' (T z) with he'
  let S : F → F' := fun x => e' (T (e.symm x))
  let V : F' → EReal := fun y => (H (e'.symm y) : EReal) + u (e'.symm y)
  have hz : e.symm (e z) = z := e.left_inv (mem_chart_source F z)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, closedBall (e' (T z)) δ ⊆ e'.target :=
    nhds_basis_closedBall.mem_iff.1 (e'.open_target.mem_nhds (mem_chart_target F' (T z)))
  let δ₁ : ℝ := min δ ρ
  have hδ₁ : 0 < δ₁ := lt_min hδ hρ
  have hsymm : ContinuousOn e'.symm (closedBall (e' (T z)) δ₁) :=
    e'.continuousOn_symm.mono ((closedBall_subset_closedBall (min_le_left _ _)).trans hδ')
  have hVusc : UpperSemicontinuousOn V (closedBall (e' (T z)) δ₁) := by
    have h1 : ContinuousOn (fun y => (H (e'.symm y) : EReal)) (closedBall (e' (T z)) δ₁) :=
      (continuous_coe_real_ereal.comp H.contMDiff.continuous).comp_continuousOn hsymm
    exact h1.upperSemicontinuousOn.add' ((hu2.upperSemicontinuousOn Set.univ).comp hsymm fun _ _ =>
      Set.mem_univ _) fun _ _ =>
        EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  have h2 : ContinuousAt (fun x => T (e.symm x)) (e z) :=
    ContinuousAt.comp hT.continuous.continuousAt (e.continuousAt_symm (mem_chart_target F z))
  have h3 : T (e.symm (e z)) ∈ e'.source := by rw [hz]; exact mem_chart_source F' _
  have hS : ∀ᶠ x in 𝓝 (e z), T (e.symm x) ∈ e'.source ∧ ContDiffAt ℂ ∞ S x := by
    filter_upwards [e.open_target.mem_nhds (mem_chart_target F z),
      h2.eventually_mem (e'.open_source.mem_nhds h3)] with x h4 h5
    refine ⟨h5, ?_⟩
    have h6 := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas z) h4
    have h7 := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ, F')) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (T z)) h5
    exact (ContMDiffAt.comp x h7 (ContMDiffAt.comp x hT.contMDiffAt h6)).contDiffAt
  have hSball : ∀ᶠ x in 𝓝 (e z), S x ∈ ball (e' (T z)) δ₁ := by
    refine hS.self_of_nhds.2.continuousAt.eventually_mem ?_
    have h4 : S (e z) = e' (T z) := by simp only [S]; rw [hz]
    rw [h4]
    exact ball_mem_nhds _ hδ₁
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hS.and hSball)
  have hval : ∀ x ∈ ball (e z) ρ₁, (H (T (e.symm x)) : EReal) + u (T (e.symm x)) = V (S x) :=
    fun x hx => by simp only [V, S]; rw [e'.left_inv (hball x hx).1.1]
  filter_upwards [ball_mem_nhds (e z) hρ₁] with x hx
  refine ⟨ρ₁ - ‖x - e z‖, sub_pos.2 (mem_ball_iff_norm.1 hx), fun c hc φ hφ hle => ?_⟩
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, x + ζ • c ∈ ball (e z) ρ₁ := fun ζ hζ => by
    rw [mem_ball_iff_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [mem_closedBall_zero_iff] at hζ
    have h1 : ‖ζ • c‖ ≤ ‖c‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hζ
    linarith
  have hmain := submean_disc (v := V) (w₁ := e' (T z)) (δ := δ₁)
    (fun y => EReal.add_ne_top (EReal.coe_ne_top _) (hu1 _)) hVusc
    (fun y hy c hc χ hχ hχ' => hsub y (ball_subset_ball (min_le_right _ _) hy) c
      (hc.trans_le (min_le_right _ _)) χ hχ hχ')
    (γ := fun ζ => S (x + ζ • c)) (fun ζ hζ => ?_) (fun ζ hζ => (hball _ (hmem ζ hζ)).2) hφ fun t => ?_
  · simp only [zero_smul, add_zero] at hmain
    exact (hval x hx).le.trans hmain
  · exact DifferentiableAt.comp (g := S) ζ
      ((hball _ (hmem ζ hζ)).1.2.differentiableAt (by simp)) (by fun_prop)
  · rw [← hval _ (hmem _ (by simp [Complex.norm_exp]))]
    exact hle t

end Pull

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SncModel

variable (𝒵 : SncModel E M)

private theorem eventually_monomial_ne_zero (G : 𝒵.ι → ℕ) (z : 𝒵.Y) :
    ∀ᶠ q in 𝓝 z, ¬𝒵.Central q → 𝒵.monomial G z q ≠ 0 := by
  by_cases hz : 𝒵.Central z
  · filter_upwards [(𝒵.chart z).open_source.mem_nhds (𝒵.chart_mem z).2] with q h1 h2
    exact 𝒵.monomial_ne_zero G hz h1 h2
  · exact Eventually.of_forall fun q _ => by rw [𝒵.monomial_of_not_central G hz]; exact one_ne_zero

private theorem eventually_logDiv (G : 𝒵.ι → ℕ) (c : ℝ) (z : 𝒵.Y) :
    ∀ᶠ q in 𝓝 z, ¬𝒵.Central q →
      𝒵.logDiv (fun i => c * (G i : ℝ)) z q = c * Real.log ‖𝒵.monomial G z q‖ := by
  by_cases hz : 𝒵.Central z
  · filter_upwards [(𝒵.chart z).open_source.mem_nhds (𝒵.chart_mem z).2] with q h1 h2
    rw [𝒵.log_monomial G hz h1 h2, logDiv_smul]
  · refine Eventually.of_forall fun q _ => ?_
    have h3 : 𝒵.logDiv (fun i => c * (G i : ℝ)) z q = 0 := Finset.sum_eq_zero fun i _ =>
      if_neg fun h => hz (𝒵.comp_subset i z h)
    rw [h3, 𝒵.monomial_of_not_central G hz]
    simp

/-- A holomorphic function near `z` whose zeros are the points of the central fibre. -/
private theorem exists_base_function (z : 𝒵.Y) : ∃ τ : 𝒵.Y → ℂ, ∀ᶠ q in 𝓝 z,
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ τ q ∧ ‖τ q‖ ≤ 1 ∧ (τ q = 0 ↔ 𝒵.Central q) := by
  by_cases hz : 𝒵.Central z
  · have hfin : 𝒵.base z ≠ OnePoint.infty := by rw [show 𝒵.base z = _ from hz]; simp
    have hopen : IsOpen {y | 𝒵.base y ≠ OnePoint.infty} :=
      isOpen_ne_fun 𝒵.base_continuous continuous_const
    have hc : ∀ q, 𝒵.base q ≠ OnePoint.infty →
        ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun y => coordZero (𝒵.base y)) q := fun q hq =>
      𝒵.base_holomorphic.contMDiffAt (hopen.mem_nhds hq)
    have h0 : coordZero (𝒵.base z) = 0 := by rw [show 𝒵.base z = _ from hz]; rfl
    have h1 : ∀ᶠ q in 𝓝 z, ‖coordZero (𝒵.base q)‖ < 1 :=
      (hc z hfin).continuousAt.norm.eventually (gt_mem_nhds (by
        change ‖coordZero (𝒵.base z)‖ < 1; rw [h0]; simp))
    refine ⟨fun y => coordZero (𝒵.base y), ?_⟩
    filter_upwards [hopen.mem_nhds hfin, h1] with q h2 h3
    refine ⟨hc q h2, h3.le, ?_⟩
    have h4 : 𝒵.base q ≠ OnePoint.infty := h2
    unfold SncModel.Central
    generalize 𝒵.base q = b at h4
    induction b using OnePoint.rec with
    | infty => exact absurd rfl h4
    | coe t => simp [coordZero]
  · refine ⟨fun _ => 1, ?_⟩
    filter_upwards [𝒵.isOpen_not_central'.mem_nhds hz] with q hq
    exact ⟨contMDiffAt_const, by simp, fun h => absurd h one_ne_zero, fun h => absurd h hq⟩

end SncModel

namespace Refinement

variable {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴)

/-- On a principalization the function `w` is a multiple of the logarithm of the monomial, up to a bounded
function. -/
private theorem exists_sing_bound {w : 𝒴.Y → EReal} {I : HolIdeal (E × ℂ) 𝒴.Y} {l : ℕ}
    (hsing : HasAnalyticSing w I (1 / l)) {G : 𝒵.ι → ℕ} (hG : p.IsPrincipal I G) (z : 𝒵.Y) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝 z, ¬𝒵.Central q → ∃ x : ℝ, w (p.map q) = x ∧
      |x - 1 / l * Real.log ‖𝒵.monomial G z q‖| ≤ C := by
  obtain ⟨k, s, B, hs, hgen, hest⟩ := hsing (p.map z)
  obtain ⟨hdiv, f, a, hf, ha, ha0, hfa⟩ := hG z
  choose b hb hsb using fun j => hdiv (s j) (hs j)
  obtain ⟨c, hc, hfc⟩ := hgen f hf
  have hpc := p.holomorphic.continuous.tendsto z
  have hbc : ∀ j, ContinuousAt (b j) z := fun j => (hb j).self_of_nhds.continuousAt
  let A : 𝒵.Y → ℝ := fun q => ∑ j, ‖b j q‖ ^ 2
  have hAc : ContinuousAt A z := tendsto_finsetSum _ fun j _ => (hbc j).norm.pow 2
  have hne := 𝒵.eventually_monomial_ne_zero G z
  have hA0 : 0 < A z := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => by positivity) fun h0 => ha0 ?_
    have hbz : ∀ j, b j z = 0 := fun j => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h0.symm j
        (Finset.mem_univ j)
      simpa using h1
    have : (𝓝[{q | ¬𝒵.Central q}] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (𝒵.not_central_dense z)
    have hR : ContinuousAt (fun q => ∑ j, c j (p.map q) * b j q) z :=
      tendsto_finsetSum _ fun j _ => ((hc j).self_of_nhds.continuousAt.comp
        p.holomorphic.continuous.continuousAt).mul (hbc j)
    have h1 : a z = ∑ j, c j (p.map z) * b j z := by
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{q | ¬𝒵.Central q}] z)
        (ha.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hR.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne, nhdsWithin_le_nhds hfa,
        nhdsWithin_le_nhds (hpc.eventually hfc), nhdsWithin_le_nhds (eventually_all.2 hsb)]
        with q h2 h3 h4 h5 h6
      refine mul_right_cancel₀ (h3 h2) ?_
      rw [← h4, h5, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.mul_apply, h6 j, mul_assoc]
    rw [h1]
    exact Finset.sum_eq_zero fun j _ => by rw [hbz j, mul_zero]
  have hlog : ∀ᶠ q in 𝓝 z, |Real.log (A q)| < |Real.log (A z)| + 1 :=
    (hAc.log hA0.ne').abs.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨B + 1 / l / 2 * (|Real.log (A z)| + 1), ?_⟩
  filter_upwards [hne, hpc.eventually hest, eventually_all.2 hsb, hlog, hAc.eventually (lt_mem_nhds hA0)]
    with q h1 h2 h3 h4 h5 h6
  have h7 : ∑ j, ‖s j (p.map q)‖ ^ 2 = A q * ‖𝒵.monomial G z q‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h3 j, norm_mul, mul_pow]
  have h8 : 0 < ‖𝒵.monomial G z q‖ := norm_pos_iff.2 (h1 h6)
  rcases h2 with ⟨h9, -⟩ | ⟨-, x, hx, hxB⟩
  · rw [h7] at h9
    exact absurd h9 (by positivity)
  · refine ⟨x, hx, ?_⟩
    rw [h7, Real.log_mul h5.ne' (by positivity), Real.log_pow] at hxB
    have h10 : x - 1 / l * Real.log ‖𝒵.monomial G z q‖ =
        (x - 1 / l / 2 * (Real.log (A q) + (2 : ℕ) * Real.log ‖𝒵.monomial G z q‖)) +
          1 / l / 2 * Real.log (A q) := by push_cast; ring
    rw [h10]
    refine (abs_add_le _ _).trans (add_le_add hxB ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / l / 2)]
    exact mul_le_mul_of_nonneg_left h4.le (by positivity)

variable [T2Space M] [CompactSpace M]

/-- **The bounded potential.** The class of the pullback minus the divisor `∑ (G_i / l) E_i` contains a
positive current with a bounded potential. -/
theorem exists_bounded_psh {Θ₀ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {w : 𝒴.Y → EReal}
    (hw : IsThetaPsh Θ₀ w) {I : HolIdeal (E × ℂ) 𝒴.Y} {l : ℕ} (hsing : HasAnalyticSing w I (1 / l))
    {G : 𝒵.ι → ℕ} (hG : p.IsPrincipal I G) {θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y}
    (hθ : 𝒵.IsDivisorForm θ fun i => 1 / (l : ℝ) * (G i : ℝ)) :
    ∃ (v : 𝒵.Y → EReal) (B : ℝ),
      IsThetaPsh (SmoothForm.mpullback p.map p.contMDiff_real Θ₀ - θ) v ∧ ∀ q, (B : EReal) ≤ v q := by
  obtain ⟨hw1, hw2, -, hw4⟩ := hw
  obtain ⟨g, hg1, hg2⟩ := hθ
  have hloc : ∀ z, ∃ Γ : SmoothFun (E × ℂ) 𝒵.Y, (∀ᶠ q in 𝓝 z, ¬𝒵.Central q →
      g q = Γ q - 1 / l * Real.log ‖𝒵.monomial G z q‖) ∧
        ∀ᶠ q in 𝓝 z, ∀ a b : E × ℂ, θ.eval₂ q a b = (ddc Γ).eval₂ q a b := fun z => by
    obtain ⟨Γ, h1, h2⟩ := SncModel.exists_local_potential hg1 hg2 z
    refine ⟨Γ, ?_, h2⟩
    filter_upwards [h1, 𝒵.eventually_logDiv G (1 / l) z] with q h3 h4 h5
    rw [h3 h5, h4 h5]
  let N : Set 𝒵.Y := {q | ¬𝒵.Central q}
  have hNo : IsOpen N := 𝒵.isOpen_not_central'
  have hNe : ∀ q, (𝓝[N] q).NeBot := fun q => mem_closure_iff_nhdsWithin_neBot.1 (𝒵.not_central_dense q)
  let v₀ : 𝒵.Y → EReal := fun q => (g q : EReal) + w (p.map q)
  -- the function is bounded off the central fibre
  have hb0 : ∀ z, ∃ C : ℝ, ∀ᶠ q in 𝓝 z, q ∈ N → ((-C : ℝ) : EReal) ≤ v₀ q ∧ v₀ q ≤ (C : EReal) := by
    intro z
    obtain ⟨Γ, hΓ, -⟩ := hloc z
    obtain ⟨C, hC⟩ := p.exists_sing_bound hsing hG z
    have hΓc : ∀ᶠ q in 𝓝 z, |Γ q| < |Γ z| + 1 :=
      Γ.contMDiff.continuous.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨C + (|Γ z| + 1), ?_⟩
    filter_upwards [hΓ, hC, hΓc] with q h1 h2 h3 h4
    obtain ⟨x, hx, hxC⟩ := h2 h4
    have h5 : v₀ q = ((g q + x : ℝ) : EReal) := by simp only [v₀]; rw [hx, EReal.coe_add]
    have h6 : |g q + x| ≤ C + (|Γ z| + 1) := by
      have h7 : g q + x = (x - 1 / l * Real.log ‖𝒵.monomial G z q‖) + Γ q := by rw [h1 h4]; ring
      rw [h7]
      exact (abs_add_le _ _).trans (add_le_add hxC h3.le)
    rw [h5, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact abs_le.1 h6
  -- the extension
  let v : 𝒵.Y → EReal := fun q => limsup v₀ (𝓝[N] q)
  have hb1 : ∀ z, ∃ C : ℝ, ∀ᶠ q in 𝓝 z, ((-C : ℝ) : EReal) ≤ v q ∧ v q ≤ (C : EReal) := by
    intro z
    obtain ⟨C, hC⟩ := hb0 z
    refine ⟨C, ?_⟩
    filter_upwards [hC.eventually_nhds] with q hq
    have h1 : ∀ᶠ q' in 𝓝[N] q, ((-C : ℝ) : EReal) ≤ v₀ q' ∧ v₀ q' ≤ (C : EReal) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hq] with q' h2 h3 using h3 h2
    have := hNe q
    exact ⟨le_limsup_of_frequently_le (h1.mono fun _ h => h.1).frequently,
      limsup_le_of_le (h := h1.mono fun _ h => h.2)⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ q, ((-C₀ : ℝ) : EReal) ≤ v q ∧ v q ≤ (C₀ : EReal) := by
    choose C hC using hb1
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun z _ => hC z
    refine ⟨∑ z ∈ t, |C z|, fun q => ?_⟩
    obtain ⟨z, hz, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ q))
    have h1 : C z ≤ ∑ z ∈ t, |C z| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun z => |C z|) (fun _ _ => abs_nonneg _) hz)
    exact ⟨(EReal.coe_le_coe_iff.2 (neg_le_neg h1)).trans hq.1, hq.2.trans (EReal.coe_le_coe_iff.2 h1)⟩
  have hvusc : UpperSemicontinuous v := by
    intro q y hy
    obtain ⟨y', hy1, hy2⟩ := exists_between hy
    have h1 : ∀ᶠ q' in 𝓝[N] q, v₀ q' < y' := eventually_lt_of_limsup_lt hy1
    filter_upwards [eventually_nhds_nhdsWithin.2 h1] with q' h2
    exact (limsup_le_of_le (h := h2.mono fun _ h => h.le)).trans_lt hy2
  have hv₀ : ∀ q ∈ N, v q = v₀ q := by
    intro q hq
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) ?_
    · obtain ⟨Γ, hΓ, -⟩ := hg1 q hq
      have h1 : UpperSemicontinuousAt (fun q => (Γ q : EReal) + w (p.map q)) q :=
        (continuous_coe_real_ereal.comp Γ.contMDiff.continuous).continuousAt.upperSemicontinuousAt.add'
          ((hw2.comp p.holomorphic.continuous) q)
          (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)))
      have h2 : (Γ q : EReal) + w (p.map q) < y := by rw [← hΓ.self_of_nhds]; exact hy
      refine limsup_le_of_le (h := nhdsWithin_le_nhds ?_)
      filter_upwards [h1 y h2, hΓ] with q' h3 h4
      simp only [v₀]
      rw [h4]
      exact h3.le
    · refine le_limsup_of_frequently_le fun h => ?_
      exact h.self_of_nhdsWithin hq le_rfl
  have hfreq : ∀ q, ∀ y : EReal, y < v q → ∃ᶠ q' in 𝓝 q, q' ∈ N ∧ y < v q' := by
    intro q y hy
    have h1 : ∃ᶠ q' in 𝓝[N] q, y < v₀ q' := frequently_lt_of_lt_limsup (by isBoundedDefault) hy
    rw [frequently_nhdsWithin_iff] at h1
    exact h1.mono fun q' h => ⟨h.2, by rw [hv₀ q' h.2]; exact h.1⟩
  refine ⟨v, -C₀, ⟨fun q => ((hC₀ q).2.trans_lt (EReal.coe_lt_top _)).ne, hvusc, ?_, fun z => ?_⟩,
    fun q => (hC₀ q).1⟩
  · refine dense_univ.mono fun q _ => ?_
    exact ((EReal.bot_lt_coe _).trans_le (hC₀ q).1).ne'
  -- the submean inequality near `z`
  obtain ⟨H, ρ₀, hρ₀, hH, hsub⟩ := hw4 (p.map z)
  obtain ⟨Γ, hΓ, hΓθ⟩ := hloc z
  let K : SmoothFun (E × ℂ) 𝒵.Y := pull p.holomorphic H - Γ
  have hK : ∀ q, K q = H (p.map q) - Γ q := fun q => rfl
  obtain ⟨τ, hτ⟩ := 𝒵.exists_base_function z
  let e := chartAt (E × ℂ) z
  have hz : e.symm (e z) = z := e.left_inv (mem_chart_source _ z)
  have hls := locSub_comp p.holomorphic hw1 hw2 hρ₀ hsub
  have hec : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    have h1 := (e.continuousAt_symm (mem_chart_target _ z)).tendsto
    rwa [hz] at h1
  have hgood := hτ.and (hΓ.eventually_nhds.and ((𝒵.monomial_holomorphic G z).eventually_nhds.and
    (𝒵.eventually_monomial_ne_zero G z)))
  have htarget : ∀ᶠ x in 𝓝 (e z), x ∈ e.target := e.open_target.mem_nhds (mem_chart_target _ z)
  obtain ⟨δ, hδ, hδ'⟩ := nhds_basis_closedBall.eventually_iff.1
    ((htarget.and hls).and (hec.eventually hgood))
  obtain ⟨BK, hBK⟩ := isCompact_univ.exists_bound_of_continuousOn K.contMDiff.continuous.continuousOn
  have hsymm : ∀ x ∈ e.target, ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ e.symm x := fun x hx =>
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) hx
  refine ⟨K, δ / 2, half_pos hδ, ?_, fun x hx c hc φ hφ hle => ?_⟩
  · filter_upwards [(p.holomorphic.continuous.tendsto z).eventually hH, hΓθ] with q h1 h2 a b
    refine (SmoothBundleForm.eval₂_sub _ _ q a b).trans ?_
    rw [ddc_sub]
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_sub _ _ q a b).symm
    rw [h2 a b, ← ddc_pull p.holomorphic]
    congr 1
    exact (SmoothForm.eval₂_mpullback p.map p.contMDiff_real Θ₀ q a b).trans ((h1 _ _).trans
      (SmoothForm.eval₂_mpullback p.map p.contMDiff_real (ddc H) q a b).symm)
  refine submean_removable (v := fun x => (K (e.symm x) : EReal) + v (e.symm x))
    (τ := fun x => τ (e.symm x)) (w₁ := e z) (δ := δ) (B := BK + C₀) (fun x => ?_) ?_
    (fun x hx => ?_) (fun x hx => (hδ' hx).2.1.2.1) (fun x hx h0 => ?_) (fun x hx h0 y hy => ?_)
    hx hc hφ hle
  · rw [EReal.coe_add]
    exact add_le_add (EReal.coe_le_coe_iff.2 ((le_abs_self _).trans (hBK _ (Set.mem_univ _))))
      (hC₀ _).2
  · have h1 : ContinuousOn e.symm (closedBall (e z) δ) :=
      e.continuousOn_symm.mono fun x hx => (hδ' hx).1.1
    exact ((continuous_coe_real_ereal.comp K.contMDiff.continuous).comp_continuousOn
      h1).upperSemicontinuousOn.add' ((hvusc.upperSemicontinuousOn Set.univ).comp h1 fun _ _ =>
        Set.mem_univ _) fun _ _ =>
          EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  · exact (ContMDiffAt.comp x (hδ' hx).2.1.1 (hsymm x (hδ' hx).1.1)).contDiffAt.differentiableAt
      (by simp)
  · obtain ⟨⟨hxt, hxl⟩, ⟨-, -, hx0⟩, hxΓ, hxm, hxm0⟩ := hδ' (ball_subset_closedBall hx)
    have hxN : e.symm x ∈ N := fun h => h0 (hx0.2 h)
    have hxc : Tendsto e.symm (𝓝 x) (𝓝 (e.symm x)) := (e.continuousAt_symm hxt).tendsto
    refine (hxl.add_log (m := fun x => 𝒵.monomial G z (e.symm x)) ?_ (hxm0 hxN) (-(1 / l))).congr ?_
    · filter_upwards [hxc.eventually hxm, e.open_target.mem_nhds hxt] with x' h1 h2
      exact (ContMDiffAt.comp x' h1 (hsymm x' h2)).contDiffAt.differentiableAt (by simp)
    · filter_upwards [hxc.eventually hxΓ, hxc.eventually (hNo.mem_nhds hxN)] with x' h1 h2
      rw [hv₀ _ h2, hK]
      simp only [v₀]
      rw [h1 h2, ← add_assoc, ← add_assoc, ← EReal.coe_add, ← EReal.coe_add]
      congr 2
      ring
  · obtain ⟨⟨hxt, -⟩, ⟨-, -, hx0⟩, -⟩ := hδ' (ball_subset_closedBall hx)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, v (e.symm x) = r := ⟨_, (EReal.coe_toReal
      ((hC₀ _).2.trans_lt (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe _).trans_le (hC₀ _).1).ne').symm⟩
    have hy' : y < ((K (e.symm x) + r : ℝ) : EReal) := by
      rw [EReal.coe_add, ← hr]; exact hy
    obtain ⟨a, ha1, ha2⟩ := EReal.lt_iff_exists_real_btwn.1 hy'
    rw [EReal.coe_lt_coe_iff] at ha2
    let η : ℝ := (K (e.symm x) + r - a) / 2
    have hη : 0 < η := half_pos (sub_pos.2 ha2)
    have h1 := hfreq (e.symm x) ((r - η : ℝ) : EReal) (by
      rw [hr, EReal.coe_lt_coe_iff]; linarith)
    have h2 : ∀ᶠ q in 𝓝 (e.symm x), K (e.symm x) - η < K q :=
      K.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds (by linarith))
    have h20 : ∀ᶠ q in 𝓝 (e.symm x), τ q = 0 → 𝒵.Central q := by
      have h21 : ∀ᶠ x' in 𝓝 x, τ (e.symm x') = 0 → 𝒵.Central (e.symm x') := by
        filter_upwards [isOpen_ball.mem_nhds hx] with x' h22
        exact (hδ' (ball_subset_closedBall h22)).2.1.2.2.1
      have h23 := (e.symm.map_nhds_eq hxt)
      rw [← h23]
      exact h21
    have h3 := h1.and_eventually (h2.and h20)
    rw [← e.symm.map_nhds_eq hxt, frequently_map] at h3
    refine h3.mono fun x' h4 => ⟨fun h => h4.1.1 (h4.2.2 h), ha1.trans ?_⟩
    have h5 : ((K (e.symm x) - η : ℝ) : EReal) + ((r - η : ℝ) : EReal) <
        (K (e.symm x') : EReal) + v (e.symm x') :=
      EReal.add_lt_add (EReal.coe_lt_coe_iff.2 h4.2.1) h4.1.2
    rw [← EReal.coe_add] at h5
    have h6 : K (e.symm x) - η + (r - η) = a := by simp only [η]; ring
    rwa [h6] at h5

end Refinement

end WeightedYTD
