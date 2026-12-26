/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.RayJ
public import WeightedYTD.Proofs.Assembly
import all WeightedYTD.Proofs.Assembly
import all WeightedYTD.Proofs.Constants

/-!
# The orbit norm and the slope of `J` along a weak geodesic ray

Last part of Lemma 1.3 for the weak geodesic ray itself: the orbit norm of a ray is comparable with the
reduced slope of `J` along this ray.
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

open KahlerTorus Published

namespace KahlerTorus

variable [ConnectedSpace M] (hn : 0 < finrank ℂ E) (hG : DarvasBermanLu D) (hT : TorusIsometries D)

include hn in
/-- `J` does not change when a constant is added. -/
private theorem aubinJ_add_const (u u' : D.Pot) (c : ℝ) (h : ∀ x, u'.1 x = u.1 x + c) :
    D.aubinJ u'.1 = D.aubinJ u.1 := by
  have h1 := intPow_add_const D.ω₀ u.1.contMDiff.continuous c
  have h2 : (⇑u'.1 : M → ℝ) = fun x => u.1 x + c := funext h
  have h3 : (intPow D.ω₀ fun _ => 1) = D.vol := rfl
  have h4 : D.vol ≠ 0 := (vol_pos hn).ne'
  unfold aubinJ
  rw [energy_add_const hn u u' c h, h2, h1, h3]
  field_simp
  ring

include hn hG in
/-- The comparison of `J` with the distance passes to the potentials of finite energy. -/
private theorem aubinJFin_bounds {c C : ℝ}
    (hJ : ∀ z u : D.Pot, z.1 = 0 → D.energy u.1 = 0 →
      c * D.d1 z u - C ≤ D.aubinJ u.1 ∧ D.aubinJ u.1 ≤ C * D.d1 z u + C)
    {o : D.Slice} (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) (x : D.Slice) :
    ((c * dist o x - C : ℝ) : EReal) ≤ D.aubinJFin x.1 ∧
      D.aubinJFin x.1 ≤ ((C * dist o x + C : ℝ) : EReal) := by
  obtain ⟨z, hz, hoz⟩ := ho
  obtain ⟨N, -, hN2, hN3, hN4⟩ := exists_normalized_near hn hG
  have hne : NeBot (comap D.toFin (𝓝 x.1)) := neBot_comap_toFin x.1
  have hb : ∀ u : D.Pot, c * dist o.1 (D.toFin (N u)) - C ≤ D.aubinJ u.1 ∧
      D.aubinJ u.1 ≤ C * dist o.1 (D.toFin (N u)) + C := fun u => by
    obtain ⟨e, he⟩ := hN2 u
    have h1 := hJ z (N u) hz (by rw [← energyFin_toFin hG]; exact hN3 u)
    rwa [← dist_toFin, ← hoz, aubinJ_add_const hn u (N u) e he] at h1
  have ht : Tendsto (fun u => dist o.1 (D.toFin (N u))) (comap D.toFin (𝓝 x.1)) (𝓝 (dist o x)) :=
    tendsto_const_nhds.dist (hN4 x)
  constructor
  · rw [← (EReal.tendsto_coe.2 ((ht.const_mul c).sub_const C)).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun u => EReal.coe_le_coe_iff.2 (hb u).1)
  · rw [← (EReal.tendsto_coe.2 ((ht.const_mul C).add_const C)).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun u => EReal.coe_le_coe_iff.2 (hb u).2)

include hn hG hT in
/-- The pullback of a potential of finite energy is the image under the action on the slice. -/
private theorem isTranslateFin_iff {o : D.Slice} {A : (Fin r → ℝ) → D.Slice → D.Slice}
    (hA : OrbitAxioms D.SliceSeg o A)
    (hA' : ∀ (a : Fin r → ℝ) (w u : D.Pot) (h : D.energyFin (D.toFin w) = 0), D.IsTranslate a w u →
      (A a ⟨D.toFin w, h⟩).1 = D.toFin u) (a : Fin r → ℝ) (x : D.Slice) (y : D.FinPot) :
    D.IsTranslateFin a x.1 y ↔ y = (A a x).1 := by
  obtain ⟨N, hN1, -, hN3, hN4⟩ := exists_normalized_near hn hG
  have key : ∀ w u : ℕ → D.Pot, (∀ j, D.IsTranslate a (w j) (u j)) →
      Tendsto (fun j => D.toFin (w j)) atTop (𝓝 x.1) →
        Tendsto (fun j => D.toFin (u j)) atTop (𝓝 (A a x).1) := fun w u hu hw => by
    have h1 : Tendsto w atTop (comap D.toFin (𝓝 x.1)) := tendsto_comap_iff.2 hw
    have h2 : Tendsto (fun j => (⟨D.toFin (N (w j)), hN3 (w j)⟩ : D.Slice)) atTop (𝓝 x) :=
      tendsto_subtype_rng.2 ((hN4 x).comp h1)
    have h3 := (continuous_subtype_val.tendsto _).comp (((hA.isometry a).continuous.tendsto x).comp h2)
    refine h3.congr fun j => ?_
    exact hA' a (N (w j)) (u j) (hN3 (w j)) ((isTranslate_congr (hN1 (w j))).2 (hu j))
  constructor
  · rintro ⟨w, u, hu, hw, hy⟩
    exact tendsto_nhds_unique hy (key w u hu hw)
  · rintro rfl
    have h1 : x.1 ∈ closure (Set.range D.toFin) := UniformSpace.Completion.denseRange_coe x.1
    obtain ⟨p, hp, hpx⟩ := mem_closure_iff_seq_limit.1 h1
    choose w hw using hp
    choose u hu using fun j => hT.1 a (w j)
    have h2 : Tendsto (fun j => D.toFin (w j)) atTop (𝓝 x.1) := by simpa only [hw] using hpx
    exact ⟨w, u, hu, h2, key w u hu h2⟩

include hn hG hT in
/-- The orbit norm of a weak geodesic ray is comparable with the reduced slope of `J` along the ray, last part of
Lemma 1.3. -/
theorem exists_reducedJFin_comparable (hJ : DarvasRubinstein D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ U : ℝ → D.FinPot, D.IsWeakRay U →
      ((c * D.normT U : ℝ) : EReal) ≤ D.reducedJFin U ∧
        D.reducedJFin U ≤ ((C * D.normT U : ℝ) : EReal) := by
  obtain ⟨o, A, ho, hA, hA'⟩ := exists_orbit hG hT
  obtain ⟨c, C, hc, hC, hJ⟩ := hJ
  have hS := sliceSegmentAxioms hG
  refine ⟨c, C, hc, hC, fun U hU => ?_⟩
  have hU' := isRayFrom_sliceRay hG hU ho
  have hval : ∀ (a : Fin r → ℝ) (s : ℝ), 0 ≤ s →
      (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) =
        D.aubinJFin (A (s • a) (sliceRay U hU.2.1 s)).1 := fun a s hs => by
    have h := isTranslateFin_iff hn hG hT hA hA' (s • a) (sliceRay U hU.2.1 s)
    rw [sliceRay_of_nonneg _ hs] at h
    simp only [h, iInf_iInf_eq_left]
  have key : ∀ a : Fin r → ℝ,
      ((c * chordal (sliceRay U hU.2.1) (fun s => A (s • -a) o) : ℝ) : EReal) ≤ limsup (fun s : ℝ =>
        (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) / (s : EReal)) atTop ∧
      limsup (fun s : ℝ =>
        (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) / (s : EReal)) atTop ≤
          ((C * chordal (sliceRay U hU.2.1) (fun s => A (s • -a) o) : ℝ) : EReal) := by
    intro a
    have tχ := tendsto_chordal hS hU' (hA.isRayFrom hS (-a))
    have tC : Tendsto (fun s : ℝ => C / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have tlo := (tχ.const_mul c).sub tC
    have thi := (tχ.const_mul C).add tC
    rw [sub_zero] at tlo
    rw [add_zero] at thi
    have hev : ∀ᶠ s : ℝ in atTop,
        ((c * (dist (sliceRay U hU.2.1 s) (A (s • -a) o) / s) - C / s : ℝ) : EReal) ≤
          (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) / (s : EReal) ∧
        (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) / (s : EReal) ≤
          ((C * (dist (sliceRay U hU.2.1 s) (A (s • -a) o) / s) + C / s : ℝ) : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [hval a s hs.le]
      have h1 := aubinJFin_bounds hn hG hJ ho (A (s • a) (sliceRay U hU.2.1 s))
      rw [dist_smul_eq hA, ← smul_neg, dist_comm] at h1
      have hs' : (0 : EReal) ≤ (s : EReal) := EReal.coe_nonneg.2 hs.le
      constructor
      · have h2 := EReal.div_le_div_right_of_nonneg hs' h1.1
        rw [← EReal.coe_div] at h2
        refine le_trans (le_of_eq (congrArg _ ?_)) h2
        ring
      · have h2 := EReal.div_le_div_right_of_nonneg hs' h1.2
        rw [← EReal.coe_div] at h2
        refine h2.trans (le_of_eq (congrArg _ ?_))
        ring
    constructor
    · rw [← (EReal.tendsto_coe.2 tlo).limsup_eq]
      exact limsup_le_limsup (hev.mono fun s hs => hs.1)
    · rw [← (EReal.tendsto_coe.2 thi).limsup_eq]
      exact limsup_le_limsup (hev.mono fun s hs => hs.2)
  obtain ⟨⟨a₀, ha₀⟩, hleast⟩ := isLeast_orbitNorm hS hA hU'
  rw [← orbitNorm_sliceRay hT ho hA' hU.2.1]
  unfold reducedJFin
  constructor
  · refine le_iInf fun a => le_trans (EReal.coe_le_coe_iff.2 ?_) (key a).1
    exact mul_le_mul_of_nonneg_left (hleast ⟨-a, rfl⟩) hc.le
  · refine iInf_le_of_le (-a₀) ((key (-a₀)).2.trans (le_of_eq (congrArg _ ?_)))
    simp only [neg_neg]
    rw [← ha₀]

end KahlerTorus

end WeightedYTD
