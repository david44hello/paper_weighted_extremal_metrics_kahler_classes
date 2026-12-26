/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.WeakRayJ
public import WeightedYTD.Proofs.TwistedSlope
public import WeightedYTD.Proofs.Compatible
public import WeightedYTD.Derived.Compat
import all WeightedYTD.Derived.Compat
import all WeightedYTD.Proofs.Assembly
import all WeightedYTD.Proofs.Constants
import WeightedYTD.Derived.IsoEnvelope
import WeightedYTD.Derived.TestRay
import WeightedYTD.Proofs.Reduction
import WeightedYTD.Proofs.TwistedSlopeEnergy
import WeightedYTD.Proofs.WeakRayLimitPositive

/-!
# The slope of `J` along the weak ray is a limit

`J` extends continuously to the potentials of finite energy. The weak geodesic ray of a test configuration stays at
bounded distance from the smooth ray in the supremum norm, also after the same twist. So the slope of `J` along every
twist of the weak ray is a limit, and it is the slope along the same twist of the smooth ray.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ}

open KahlerTorus Published

namespace Published

/-- **The continuous extension of `J`.** Apostolov–Jubert–Lahdili, *Weighted K-stability and coercivity*, Lemma 6.10
with weight one: the functional `J` extends continuously from the smooth potentials to `𝓔^{1,T}`. This is the field
`functionalJ` of `EnergyContinuity`. -/
def ContinuousJ (D : KahlerTorus E M r) : Prop :=
  ∀ x : D.FinPot, ∃ l : ℝ, Tendsto (fun u : D.Pot => D.aubinJ u.1) (comap D.toFin (𝓝 x)) (𝓝 l)

end Published

variable {D : KahlerTorus E M r}

/-! ### The extension of `J` -/

private theorem aubinJFin_eq_of_tendsto {x : D.FinPot} {l : ℝ}
    (h : Tendsto (fun u : D.Pot => D.aubinJ u.1) (comap D.toFin (𝓝 x)) (𝓝 l)) : D.aubinJFin x = (l : EReal) := by
  have := neBot_comap_toFin x
  exact (EReal.tendsto_coe.2 h).liminf_eq

/-- The extension of `J` has the given values on smooth potentials. -/
theorem aubinJFin_toFin (hJ : ContinuousJ D) (u : D.Pot) : D.aubinJFin (D.toFin u) = (D.aubinJ u.1 : ℝ) := by
  obtain ⟨l, hl⟩ := hJ (D.toFin u)
  have h1 : pure u ≤ comap D.toFin (𝓝 (D.toFin u)) := by
    rw [← map_le_iff_le_comap, map_pure]
    exact pure_le_nhds _
  have h2 : D.aubinJ u.1 = l :=
    tendsto_nhds_unique (tendsto_pure_nhds (fun u : D.Pot => D.aubinJ u.1) u) (hl.mono_left h1)
  rw [aubinJFin_eq_of_tendsto hl, h2]

/-- The extension of `J` is continuous. -/
theorem continuous_aubinJFin (hJ : ContinuousJ D) : Continuous D.aubinJFin := by
  have hd : IsDenseInducing D.toFin := UniformSpace.Completion.isDenseInducing_coe
  have h1 : D.aubinJFin = fun x => ((hd.extend (fun u : D.Pot => D.aubinJ u.1) x : ℝ) : EReal) := funext fun x => by
    obtain ⟨l, hl⟩ := hJ x
    rw [aubinJFin_eq_of_tendsto hl, hd.extend_eq_of_tendsto hl]
  rw [h1]
  exact continuous_coe_real_ereal.comp (hd.continuous_extend hJ)

/-! ### `J` and the supremum norm -/

private theorem mean_le_add {u w : D.Pot} {K : ℝ} (h : ∀ x, u.1 x - w.1 x ≤ K) :
    D.vol⁻¹ * intPow D.ω₀ u.1 ≤ D.vol⁻¹ * intPow D.ω₀ w.1 + K := by
  have hu := u.1.contMDiff.continuous
  have hw := w.1.contMDiff.continuous
  have hd : Continuous fun x => u.1 x - w.1 x := hu.sub hw
  have h1 := mean_le (D := D) hd h
  have h2 : intPow D.ω₀ u.1 = intPow D.ω₀ w.1 + intPow D.ω₀ fun x => u.1 x - w.1 x := by
    rw [← intPow_add D.ω₀ hw hd]
    exact congrArg (intPow D.ω₀) (funext fun x => (add_sub_cancel _ _).symm)
  rw [h2, mul_add]
  exact add_le_add_right h1 _

/-- `J` changes by at most twice the supremum of the difference of the potentials. -/
private theorem abs_aubinJ_sub_le (hG : DarvasBermanLu D) {u w : D.Pot} {K : ℝ}
    (h : ∀ x, |u.1 x - w.1 x| ≤ K) : |D.aubinJ u.1 - D.aubinJ w.1| ≤ 2 * K := by
  have h1 := mean_le_add fun x => (abs_le.1 (h x)).2
  have h2 := mean_le_add (u := w) (w := u) (K := K) fun x => by linarith [(abs_le.1 (h x)).1]
  have h3 := abs_le.1 ((hG.energy_lipschitz u w).trans (d1_le_of_abs_le u w K h))
  unfold aubinJ
  exact abs_le.2 ⟨by linarith [h3.2], by linarith [h3.1]⟩

/-- Dini: smooth potentials that decrease to a function close to `p` are uniformly close to `p`. -/
private theorem eventually_abs_sub_le {u : ℕ → D.Pot} {f : M → ℝ} (hanti : ∀ y, Antitone fun j => (u j).1 y)
    (hlim : ∀ y, Tendsto (fun j => (u j).1 y) atTop (𝓝 (f y))) (p : D.Pot) {K : ℝ}
    (hK : ∀ y, |f y - p.1 y| ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y, |(u j).1 y - p.1 y| ≤ K + ε := by
  obtain ⟨j₀, hj₀⟩ := (isCompact_univ (X := M)).elim_directed_cover
    (fun j => {y | (u j).1 y - p.1 y < K + ε})
    (fun j => isOpen_lt ((u j).1.contMDiff.continuous.sub p.1.contMDiff.continuous) continuous_const)
    (fun y _ => by
      have h1 : f y - p.1 y < K + ε := (abs_le.1 (hK y)).2.trans_lt (lt_add_of_pos_right K hε)
      obtain ⟨j, hj⟩ := (((hlim y).sub_const (p.1 y)).eventually (gt_mem_nhds h1)).exists
      exact Set.mem_iUnion.2 ⟨j, hj⟩)
    (directed_of_isDirected_le fun i j hij y hy =>
      (sub_le_sub_right (hanti y hij) _).trans_lt hy)
  filter_upwards [eventually_ge_atTop j₀] with j hj y
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 := (hanti y).le_of_tendsto (hlim y) j
    have h2 := (abs_le.1 (hK y)).1
    linarith
  · have h1 : (u j₀).1 y - p.1 y < K + ε := hj₀ (Set.mem_univ y)
    have h2 := hanti y hj
    simp only at h2
    linarith

/-! ### The pullback of a point of energy zero -/

/-- The pullback of a potential of energy zero is its image under the extension of `S_a`. -/
private theorem isTranslateFin_iff_shiftFin (hG : DarvasBermanLu D) (a : Fin r → ℝ) {x : D.FinPot}
    (hx : D.energyFin x = 0) (y : D.FinPot) : D.IsTranslateFin a x y ↔ y = D.shiftFin a x := by
  have := D.connected
  obtain ⟨N, hN1, -, hN3, hN4⟩ := exists_normalized_near D.dim_pos hG
  have key : ∀ w u : ℕ → D.Pot, (∀ j, D.IsTranslate a (w j) (u j)) →
      Tendsto (fun j => D.toFin (w j)) atTop (𝓝 x) →
        Tendsto (fun j => D.toFin (u j)) atTop (𝓝 (D.shiftFin a x)) := fun w u hu hw => by
    have h1 : Tendsto w atTop (comap D.toFin (𝓝 x)) := tendsto_comap_iff.2 hw
    have h2 := ((continuous_shiftFin a).tendsto x).comp ((hN4 ⟨x, hx⟩).comp h1)
    refine h2.congr fun j => ?_
    have h3 := eq_shiftPot_of_isTranslate hG (energy_eq_zero_of_energyFin hG (hN3 (w j)))
      ((isTranslate_congr (hN1 (w j))).2 (hu j))
    rw [h3]
    exact shiftFin_toFin hG a (N (w j))
  constructor
  · rintro ⟨w, u, hu, hw, hy⟩
    exact tendsto_nhds_unique hy (key w u hu hw)
  · rintro rfl
    have h1 : x ∈ closure (Set.range D.toFin) := UniformSpace.Completion.denseRange_coe x
    obtain ⟨p, hp, hpx⟩ := mem_closure_iff_seq_limit.1 h1
    choose w hw using hp
    choose u hu using fun j => exists_isTranslate_iso a (w j)
    have h2 : Tendsto (fun j => D.toFin (w j)) atTop (𝓝 x) := by simpa only [hw] using hpx
    exact ⟨w, u, hu, h2, key w u hu h2⟩

/-- If smooth potentials that converge to `x` stay close to `p`, then `J` of the pullback of `x` is close to `J` of the
pullback of `p`, with a bound that does not depend on the element of the torus. -/
private theorem exists_aubinJFin_shiftFin_near (hJ : ContinuousJ D) (hG : DarvasBermanLu D) (a : Fin r → ℝ)
    {x : D.FinPot} {u : ℕ → D.Pot} (hu : Tendsto (fun j => D.toFin (u j)) atTop (𝓝 x)) {p : D.Pot} {K : ℝ}
    (h : ∀ᶠ j in atTop, ∀ y, |(u j).1 y - p.1 y| ≤ K) :
    ∃ l : ℝ, D.aubinJFin (D.shiftFin a x) = l ∧ |l - D.aubinJ (D.shiftPot a p).1| ≤ 2 * K := by
  obtain ⟨l, hl⟩ := hJ (D.shiftFin a x)
  have h1 : Tendsto (fun j => D.shiftPot a (u j)) atTop (comap D.toFin (𝓝 (D.shiftFin a x))) :=
    tendsto_comap_iff.2 ((((continuous_shiftFin a).tendsto x).comp hu).congr fun j => shiftFin_toFin hG a (u j))
  refine ⟨l, aubinJFin_eq_of_tendsto hl, le_of_tendsto ((hl.comp h1).sub_const _).abs
    (h.mono fun j hj => abs_aubinJ_sub_le hG fun y => ?_)⟩
  change |(u j).1 (D.T.imag a y) + (D.orbPot a).1 y - (p.1 (D.T.imag a y) + (D.orbPot a).1 y)| ≤ K
  rw [add_sub_add_right_eq_sub]
  exact hj _

/-! ### The weak ray stays close to the smooth ray in the supremum norm -/

/-- Addition of a constant to a potential. -/
private def raisePot (c : ℝ) (u : D.Pot) : D.Pot :=
  ⟨u.1 + ContMDiffMap.const c, by
    change (D.form _).IsKahlerForm E
    rw [form_add_const_iso]
    exact u.kahler, fun a x => congrArg (· + c) (u.invariant a x)⟩

private theorem raisePot_apply (c : ℝ) (u : D.Pot) (x : M) : (raisePot c u).1 x = u.1 x + c := rfl

/-- The energy is `1`-Lipschitz on `𝓔^{1,T}`. -/
private theorem abs_energyFin_sub_le' (hG : DarvasBermanLu D) (x y : D.FinPot) :
    |D.energyFin x - D.energyFin y| ≤ dist x y := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (((continuous_energyFin.comp continuous_fst).sub
      (continuous_energyFin.comp continuous_snd)).abs) (continuous_fst.dist continuous_snd)
  | ih u w =>
    change |D.energyFin (D.toFin u) - D.energyFin (D.toFin w)| ≤ dist (D.toFin u) (D.toFin w)
    rw [energyFin_toFin hG, energyFin_toFin hG]
    exact (hG.energy_lipschitz u w).trans_eq (UniformSpace.Completion.dist_eq u w).symm

/-- Every point of the weak ray is a limit of smooth potentials at bounded distance from the normalized smooth ray in
the supremum norm. -/
private theorem exists_approximants_near (hG : DarvasBermanLu D) (hB : BoundedRay D) (𝒳 : Test D)
    {U : ℝ → D.FinPot} (hU : 𝒳.IsRay U) {P : ℝ → D.Pot} (hP : 𝒳.IsNormalizedRay P) :
    ∃ K : ℝ, ∀ s, 0 ≤ s → ∃ u : ℕ → D.Pot, Tendsto (fun j => D.toFin (u j)) atTop (𝓝 (U s)) ∧
      ∀ᶠ j in atTop, ∀ y, |(u j).1 y - (P s).1 y| ≤ K := by
  have := D.connected
  obtain ⟨S, hS⟩ := 𝒳.exists_isSmoothRay
  obtain ⟨W, w, K, hW, hw, hE⟩ := hB 𝒳 S hS
  have hWe := energyFin_eq_mul_of_slope hG hW hE
  set e : ℝ := ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω fun _ => 1
  obtain ⟨V, hV, hVe, hVd, -⟩ := exists_shift hG hW e
  have key : ∀ s, 0 ≤ s → ∃ u : ℕ → D.Pot, Tendsto (fun j => D.toFin (u j)) atTop (𝓝 (V s)) ∧
      ∀ᶠ j in atTop, ∀ y, |(u j).1 y - (P s).1 y| ≤ K + 1 + K := fun s hs => by
    obtain ⟨hPE, c, hc⟩ := hP s hs
    have hPS : ∀ x, (P s).1 x = (S s).1 x + -c := fun x => by rw [hc x, hS s x, sub_eq_add_neg]
    have hcE : c = D.energy (S s).1 := by
      have h1 := energy_add_const D.dim_pos (S s) (P s) (-c) hPS
      linarith
    have hec : |s * e - c| ≤ K := by
      rw [hcE, ← hWe s hs, ← energyFin_toFin hG]
      exact (abs_energyFin_sub_le' hG _ _).trans (dist_le_of_represents (hw s hs).1 (S s) (hw s hs).2)
    obtain ⟨v, hanti, hlim, hv⟩ := (hw s hs).1
    refine ⟨fun j => raisePot (-(s * e)) (v j), ?_, ?_⟩
    · rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
      refine hv.congr fun j => ?_
      rw [dist_comm, dist_comm _ (V s)]
      exact (hVd s hs (v j) _ fun x => by rw [raisePot_apply, sub_eq_add_neg]).symm
    · filter_upwards [eventually_abs_sub_le hanti hlim (S s) (hw s hs).2 one_pos] with j hj y
      have h1 : (raisePot (-(s * e)) (v j)).1 y - (P s).1 y = ((v j).1 y - (S s).1 y) - (s * e - c) := by
        rw [raisePot_apply, hPS]
        ring
      rw [h1]
      exact (abs_sub _ _).trans (add_le_add (hj y) hec)
  have hVr : 𝒳.IsRay V := by
    refine ⟨⟨hV.1, fun s hs => by rw [hVe s hs, hWe s hs, sub_self], hV.2⟩, P, K + 1 + K, hP, fun s hs => ?_⟩
    obtain ⟨u, hu, hj⟩ := key s hs
    refine le_of_tendsto (hu.dist tendsto_const_nhds) (hj.mono fun j hj => ?_)
    exact (UniformSpace.Completion.dist_eq (u j) (P s)).trans_le (d1_le_of_abs_le _ _ _ hj)
  refine ⟨K + 1 + K, fun s hs => ?_⟩
  rw [hU.unique hG hVr s hs]
  exact key s hs

/-- On the smooth ray the pullback is `S_a`. -/
private theorem sInf_translates (hG : DarvasBermanLu D) (a : Fin r → ℝ) {w : D.Pot} (hw : D.energy w.1 = 0) :
    sInf {c | ∃ u : D.Pot, D.IsTranslate a w u ∧ c = D.aubinJ u.1} = D.aubinJ (D.shiftPot a w).1 := by
  have h1 : {c | ∃ u : D.Pot, D.IsTranslate a w u ∧ c = D.aubinJ u.1} = {D.aubinJ (D.shiftPot a w).1} := by
    ext c
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [eq_shiftPot_of_isTranslate hG hw hu]
      rfl
    · rintro rfl
      exact ⟨_, isTranslate_shiftPot hG a hw, rfl⟩
  rw [h1, csInf_singleton]

/-- The slope of `J` along the twist of the weak ray `U` by `exp(i s a)` is a limit, and it is the slope of `J` along
the same twist of the smooth ray `P`. -/
theorem tendsto_twistedJFin (hJ : ContinuousJ D) (hG : DarvasBermanLu D) (hT : TorusIsometries D)
    (hC : CompatibleRay D) (hB : BoundedRay D) (𝒳 : Test D) {U : ℝ → D.FinPot} (hU : 𝒳.IsRay U) {P : ℝ → D.Pot}
    (hP : 𝒳.IsNormalizedRay P) (a : Fin r → ℝ) :
    Tendsto (fun s : ℝ =>
        (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) / (s : EReal)) atTop
      (𝓝 ((limsup (fun s : ℝ =>
        sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop : ℝ) : EReal)) := by
  obtain ⟨K, hK⟩ := exists_approximants_near hG hB 𝒳 hU hP
  have hl : ∀ s : ℝ, ∃ l : ℝ, 0 < s →
      (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) = (l : EReal) ∧
        |l - sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1}| ≤ 2 * K := fun s => by
    by_cases hs : 0 < s
    · obtain ⟨u, hu, hj⟩ := hK s hs.le
      obtain ⟨l, hl, hl'⟩ := exists_aubinJFin_shiftFin_near hJ hG (s • a) hu hj
      refine ⟨l, fun _ => ⟨?_, ?_⟩⟩
      · simp only [isTranslateFin_iff_shiftFin hG (s • a) (hU.1.2.1 s hs.le), iInf_iInf_eq_left, hl]
      · rwa [sInf_translates hG (s • a) (hP s hs.le).1]
    · exact ⟨0, fun h => absurd h hs⟩
  choose l hl using hl
  have h1 := tendsto_twistedJ hG hC 𝒳 hP a
  have h2 : Tendsto (fun s : ℝ => l s / s -
      sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 2 * K)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hl s hs).2 hs.le
  have h3 := h2.add h1
  simp only [sub_add_cancel, zero_add] at h3
  refine (EReal.tendsto_coe.2 h3).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [(hl s hs).1, EReal.coe_div]

/-- The slope of `J` along every twist of the smooth ray is nonnegative. -/
private theorem limsup_twistedJ_nonneg (hG : DarvasBermanLu D) (hC : CompatibleRay D) (𝒳 : Test D) {P : ℝ → D.Pot}
    (hP : 𝒳.IsNormalizedRay P) (a : Fin r → ℝ) : 0 ≤ limsup (fun s : ℝ =>
      sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop := by
  refine ge_of_tendsto (tendsto_twistedJ hG hC 𝒳 hP a) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  refine div_nonneg (Real.sInf_nonneg ?_) hs.le
  rintro c ⟨u, -, rfl⟩
  exact aubinJ_nonneg u

/-- The reduced slopes of `J` along the weak ray and along the smooth ray are the same number. -/
theorem reducedJFin_eq_reducedJ (hJ : ContinuousJ D) (hG : DarvasBermanLu D) (hT : TorusIsometries D)
    (hC : CompatibleRay D) (hB : BoundedRay D) (𝒳 : Test D) {U : ℝ → D.FinPot} (hU : 𝒳.IsRay U) {P : ℝ → D.Pot}
    (hP : 𝒳.IsNormalizedRay P) : D.reducedJFin U = (D.reducedJ P : EReal) := by
  have h1 : BddBelow (Set.range fun a : Fin r → ℝ => limsup (fun s : ℝ =>
      sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact limsup_twistedJ_nonneg hG hC 𝒳 hP a
  unfold reducedJFin reducedJ
  rw [Monotone.map_ciInf_of_continuousAt continuous_coe_real_ereal.continuousAt
    EReal.coe_strictMono.monotone h1]
  exact iInf_congr fun a => (tendsto_twistedJFin hJ hG hT hC hB 𝒳 hU hP a).limsup_eq

end WeightedYTD
