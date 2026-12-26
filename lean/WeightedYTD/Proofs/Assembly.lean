/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.SliceGeometry
public import WeightedYTD.Proofs.Constants
public import WeightedYTD.Proofs.OrbitPotential

/-!
# From the approximation theorem to the main theorem

Proposition 5.2, the threshold formula and the existence criterion.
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

/-! ### Preliminaries -/

private theorem dist_toFin (u w : D.Pot) : dist (D.toFin u) (D.toFin w) = D.d1 u w :=
  UniformSpace.Completion.dist_eq u w

omit [T2Space M] [CompactSpace M] in
private theorem intPow_zero' (β : SmoothTwoForm 𝓘(ℝ, E) M) {f : M → ℝ} (hf : ∀ x, f x = 0) :
    intPow β f = 0 := by
  have h : (fun x => f x • (β.wedgePow (finrank ℂ E)).val x) =
      (0 : ℝ) • fun x => (β.wedgePow (finrank ℂ E)).val x := by
    funext x
    simp only [hf, Pi.smul_apply]
  unfold intPow
  rw [h, integralTopForm_smul, zero_mul]

omit [T2Space M] [CompactSpace M] in
private theorem coe_eq_zero' {u : SmoothFun E M} (hu : u = 0) (x : M) : u x = 0 := by
  subst hu; rfl

omit [T2Space M] [CompactSpace M] in
private theorem energy_zero {z : D.Pot} (hz : z.1 = 0) : D.energy z.1 = 0 := by
  have h : ∀ t : ℝ, D.vol⁻¹ * intPow (D.form (t • z.1)) z.1 = 0 := fun t => by
    rw [intPow_zero' _ (coe_eq_zero' hz), mul_zero]
  unfold energy
  simp only [h, intervalIntegral.integral_zero]

omit [CompactSpace M] in
private theorem mabuchi_zero (v q : (Fin r → ℝ) → ℝ) {z : D.Pot} (hz : z.1 = 0) :
    D.mabuchi v q z.1 = 0 := by
  have h : ∀ t : ℝ, intDiv (D.form (t • z.1)) (fun x =>
      z.1 x * (q (D.mom (t • z.1) x) - D.scalPot v (t • z.1) x)) = 0 := fun t => by
    unfold intDiv
    rw [intPow_zero' _ fun x => by rw [coe_eq_zero' hz x, zero_mul], mul_zero]
  unfold mabuchi
  simp only [h, intervalIntegral.integral_zero]

omit [T2Space M] [CompactSpace M] in
private theorem ddc_const (c : ℝ) : ddc (ContMDiffMap.const c : SmoothFun E M) = 0 := by
  unfold ddc
  rw [realIDelDelBar_const, smul_zero]

omit [T2Space M] [CompactSpace M] in
private theorem form_add_const (u : SmoothFun E M) (c : ℝ) :
    D.form (u + ContMDiffMap.const c) = D.form u := by
  have h : ddc (u + ContMDiffMap.const c) = ddc u + ddc (ContMDiffMap.const c : SmoothFun E M) := by
    unfold ddc
    rw [map_add, smul_add]
  unfold form addDdc
  rw [h, ddc_const, add_zero]

omit [T2Space M] [CompactSpace M] in
variable (D) in
private theorem exists_zero : ∃ z : D.Pot, z.1 = 0 := by
  have h : (0 : SmoothFun E M) = ContMDiffMap.const 0 := rfl
  refine ⟨⟨0, ?_, fun _ _ => rfl⟩, rfl⟩
  unfold addDdc
  rw [h, ddc_const, add_zero]
  exact D.kahler

/-- The normalization of a potential to energy zero. -/
private theorem exists_normalized [ConnectedSpace M] (hn : 0 < finrank ℂ E) (u : D.Pot) :
    ∃ w : D.Pot, D.form w.1 = D.form u.1 ∧ (∀ x, w.1 x = u.1 x + -D.energy u.1) ∧
      D.energy w.1 = 0 ∧ D.d1 u w ≤ |D.energy u.1| := by
  have hf := form_add_const (D := D) u.1 (-D.energy u.1)
  have hk : (addDdc D.ω₀ (u.1 + ContMDiffMap.const (-D.energy u.1))).IsKahlerForm E := by
    change (D.form _).IsKahlerForm E
    rw [hf]
    exact u.kahler
  let w : D.Pot := ⟨u.1 + ContMDiffMap.const (-D.energy u.1), hk, fun a x => by
    change u.1 _ + -D.energy u.1 = u.1 _ + -D.energy u.1
    rw [u.invariant]⟩
  have hw : ∀ x, w.1 x = u.1 x + -D.energy u.1 := fun x => rfl
  refine ⟨w, hf, hw, ?_, ?_⟩
  · rw [energy_add_const hn u w _ hw, add_neg_cancel]
  · exact (d1_add_const_le hn u w _ hw).trans_eq (abs_neg _)

omit [T2Space M] [CompactSpace M] in
private theorem isTranslate_congr {a : Fin r → ℝ} {w w' u : D.Pot} (h : D.form w'.1 = D.form w.1) :
    D.IsTranslate a w' u ↔ D.IsTranslate a w u := by
  unfold IsTranslate
  rw [h]

omit [T2Space M] [CompactSpace M] in
private theorem isPosWeight_const {c : ℝ} (hc : 0 < c) : D.IsPosWeight fun _ => c :=
  ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩, fun _ _ => hc⟩

omit [T2Space M] [CompactSpace M] in
private theorem isWeight_const (c : ℝ) : D.IsWeight fun _ => c :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩

omit [T2Space M] [CompactSpace M] in
private theorem IsWeight.const_sub {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) (c : ℝ) :
    D.IsWeight fun y => c - v y := by
  obtain ⟨O, hO, hP, hs⟩ := hv
  exact ⟨O, hO, hP, contDiffOn_const.sub hs⟩

omit [T2Space M] [CompactSpace M] in
private theorem IsWeight.sub_const {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) (c : ℝ) :
    D.IsWeight fun y => v y - c := by
  obtain ⟨O, hO, hP, hs⟩ := hv
  exact ⟨O, hO, hP, hs.sub contDiffOn_const⟩

omit [T2Space M] in
variable (D) in
private theorem isCompact_polytope : IsCompact D.polytope :=
  isCompact_range (continuous_pi fun i => (D.m i).contMDiff.continuous)

omit [T2Space M] in
private theorem IsWeight.continuousOn {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    ContinuousOn v D.polytope := by
  obtain ⟨O, _, hP, hs⟩ := hv
  exact hs.continuousOn.mono hP

omit [T2Space M] in
private theorem IsWeight.exists_gt {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v) :
    ∃ b : ℝ, 0 < b ∧ ∀ y ∈ D.polytope, v y < b := by
  obtain ⟨B, hB⟩ := (isCompact_polytope D).bddAbove_image hv.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun y hy => ?_⟩
  have h := hB (Set.mem_image_of_mem v hy)
  have h2 := le_max_left B 0
  linarith

omit [T2Space M] in
private theorem IsPosWeight.exists_lt [Nonempty M] {v : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ D.polytope, a < v y := by
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_polytope D).exists_isMinOn (Set.range_nonempty _)
    hv.1.continuousOn
  refine ⟨v y₀ / 2, half_pos (hv.2 y₀ hy₀), fun y hy => ?_⟩
  have h1 : v y₀ ≤ v y := hmin hy
  have h2 := hv.2 y₀ hy₀
  linarith

omit [T2Space M] [CompactSpace M] in
private theorem Balanced.of_affine [T2Space M] {v q : (Fin r → ℝ) → ℝ} (hb : D.AffineBalanced v q) :
    D.Balanced v q := by
  have h := hb 1 0
  simpa [Balanced] using h

/-- The axioms of the abstract part do not need the balancing condition. -/
private theorem energyAxioms_aux (hM : ApostolovJubertLahdili D) {o : D.Slice}
    (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z)
    {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q) :
    EnergyAxioms D.SliceSeg o fun x => D.mabuchiFin v q x.1 where
  ne_bot x := hM.ne_bot v q hv hq x.1
  zero := by
    obtain ⟨z, hz, hoz⟩ := ho
    rw [hoz, hM.extends_smooth v q hv hq, mabuchi_zero v q hz, EReal.coe_zero]
  lsc := (lowerSemicontinuous_lscExt _).comp continuous_subtypeVal
  convex γ hγ t ht := hM.convex v q hv hq _ hγ t ht

private theorem neBot_comap_toFin (x : D.FinPot) : NeBot (comap D.toFin (𝓝 x)) :=
  UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot x

/-- Smooth potentials of energy zero near a point of the slice. -/
private theorem exists_normalized_near [ConnectedSpace M] (hn : 0 < finrank ℂ E)
    (hG : DarvasBermanLu D) :
    ∃ N : D.Pot → D.Pot, (∀ u, D.form (N u).1 = D.form u.1) ∧
      (∀ u, ∃ c : ℝ, ∀ x, (N u).1 x = u.1 x + c) ∧ (∀ u, D.energyFin (D.toFin (N u)) = 0) ∧
      ∀ x : D.Slice, Tendsto (fun u => D.toFin (N u)) (comap D.toFin (𝓝 x.1)) (𝓝 x.1) := by
  choose N hN using fun u : D.Pot => exists_normalized hn u
  refine ⟨N, fun u => (hN u).1, fun u => ⟨_, (hN u).2.1⟩, fun u => ?_, fun x => ?_⟩
  · rw [energyFin_toFin hG, (hN u).2.2.1]
  · have h1 : Tendsto D.toFin (comap D.toFin (𝓝 x.1)) (𝓝 x.1) := tendsto_comap
    have h2 : Tendsto (fun u : D.Pot => |D.energyFin (D.toFin u)|) (comap D.toFin (𝓝 x.1))
        (𝓝 0) := by
      have h := ((continuous_energyFin (D := D)).tendsto x.1).comp h1
      rw [x.2] at h
      simpa using h.abs
    rw [tendsto_iff_dist_tendsto_zero] at h1 ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) (by simpa using h2.add h1)
    have h3 := (hN u).2.2.2
    rw [← dist_toFin, ← energyFin_toFin hG, dist_comm] at h3
    exact (dist_triangle _ (D.toFin u) _).trans (add_le_add h3 le_rfl)

/-- The complementary pair: `b M_{1,R} = M_{v,q} + M_{b-v, bR-q}`. -/
private theorem ordinary_complement (hM : ApostolovJubertLahdili D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {b : ℝ} (hb : 0 < b)
    (hv' : D.IsPosWeight fun y => b - v y) (x : D.FinPot) :
    (b : EReal) * D.mabuchiFin (fun _ => 1) (fun _ => D.scalAverage) x =
      D.mabuchiFin v q x + D.mabuchiFin (fun y => b - v y) (fun y => b * D.scalAverage - q y) x := by
  have h1 := hM.smul b (fun _ => 1) (fun _ => D.scalAverage) hb (isPosWeight_const one_pos)
    (isWeight_const _) x
  have h2 := hM.add v q _ _ hv hq hv' (IsWeight.const_sub hq (b * D.scalAverage)) x
  simp only [mul_one] at h1
  simp only [add_sub_cancel] at h2
  rw [← h1, ← h2]

/-- Slopes on smooth potentials, read on the finite-energy space. -/
private theorem tendsto_slope_sliceRay (hM : ApostolovJubertLahdili D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) {P : ℝ → D.Pot}
    (hP : ∀ s, 0 ≤ s → D.energyFin (D.toFin (P s)) = 0) {d : ℝ}
    (h : Tendsto (fun s : ℝ => D.mabuchi v q (P s).1 / s) atTop (𝓝 d)) :
    Tendsto (fun s : ℝ => D.mabuchiFin v q (sliceRay (fun s => D.toFin (P s)) hP s).1 / (s : EReal))
      atTop (𝓝 (d : EReal)) := by
  refine (EReal.tendsto_coe.2 h).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [sliceRay_of_nonneg _ hs, hM.extends_smooth v q hv hq, EReal.coe_div]

section Abstract

variable {X : Type*} [MetricSpace X] {Seg : (ℝ → X) → Prop} {o : X}

private theorem chordal_nonneg (hS : SegmentAxioms Seg) {U W : ℝ → X} (hU : IsRayFrom Seg o U)
    (hW : IsRayFrom Seg o W) : 0 ≤ chordal U W := by
  refine ge_of_tendsto (tendsto_chordal hS hU hW) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact div_nonneg dist_nonneg hs.le

private theorem chordal_triangle (hS : SegmentAxioms Seg) {U V W : ℝ → X} (hU : IsRayFrom Seg o U)
    (hV : IsRayFrom Seg o V) (hW : IsRayFrom Seg o W) :
    chordal U W ≤ chordal U V + chordal V W := by
  refine le_of_tendsto_of_tendsto (tendsto_chordal hS hU hW)
    ((tendsto_chordal hS hU hV).add (tendsto_chordal hS hV hW)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hs.le

/-- If `F₁ = a F₀ + F₂` has finite slope, then so has `F₀`. -/
private theorem radial_ne_top_of_add {F₀ F₁ F₂ : X → EReal} {a : ℝ} (ha : 0 < a)
    (h₀ : EnergyAxioms Seg o F₀) (h₁ : EnergyAxioms Seg o F₁) (h₂ : EnergyAxioms Seg o F₂)
    (hadd : ∀ x, F₁ x = (a : EReal) * F₀ x + F₂ x) {U : ℝ → X} (hU : IsRayFrom Seg o U)
    (h : radial F₁ U ≠ ⊤) : radial F₀ U ≠ ⊤ := by
  intro htop
  apply h
  have t0 : Tendsto (fun s : ℝ => (a : EReal) * (F₀ (U s) / (s : EReal))) atTop (𝓝 ⊤) := by
    have h3 := EReal.Tendsto.const_mul (a := (a : EReal)) (h₀.tendsto_radial hU)
      (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a))
    rwa [htop, EReal.coe_mul_top_of_pos ha] at h3
  have t12 : Tendsto (fun s : ℝ => (a : EReal) * (F₀ (U s) / (s : EReal)) + F₂ (U s) / (s : EReal))
      atTop (𝓝 (⊤ + radial F₂ U)) :=
    (EReal.continuousAt_add (p := (⊤, radial F₂ U)) (Or.inr (h₂.radial_ne_bot hU))
      (Or.inl top_ne_bot)).tendsto.comp (t0.prodMk_nhds (h₂.tendsto_radial hU))
  rw [EReal.top_add_of_ne_bot (h₂.radial_ne_bot hU)] at t12
  refine tendsto_nhds_unique (h₁.tendsto_radial hU) (t12.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs' : (0 : EReal) ≤ (s : EReal) := by exact_mod_cast hs.le
  rw [EReal.mul_div, hadd, EReal.div_eq_inv_mul, EReal.div_eq_inv_mul, EReal.div_eq_inv_mul,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.inv_nonneg_of_nonneg hs')
      (EReal.inv_lt_top _).ne]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : V → X → X}

private theorem dist_smul_eq (hA : OrbitAxioms Seg o A) (a : V) (x : X) :
    dist o (A a x) = dist (A (-a) o) x := by
  rw [← (hA.isometry a).dist_eq (A (-a) o) x, ← hA.add, add_neg_cancel, hA.zero]

private theorem orbitDist_le' (A : V → X → X) (x : X) (a : V) : orbitDist o A x ≤ dist (A a o) x :=
  ciInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact dist_nonneg⟩ a

private theorem continuous_orbitDist [FiniteDimensional ℝ V] (A : V → X → X) :
    Continuous (orbitDist o A) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_orbitDist_sub_le A x y

end Abstract

private theorem chordal_sliceRay_comp {U W : ℝ → D.FinPot} (hU : ∀ s, 0 ≤ s → D.energyFin (U s) = 0)
    (hW : ∀ s, 0 ≤ s → D.energyFin (W s) = 0) {c : ℝ} (hc : 0 < c) :
    chordal (fun s => sliceRay W hW (c * s)) (sliceRay U hU) = chordal (fun s => W (c * s)) U := by
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Subtype.dist_eq, sliceRay_of_nonneg _ hs, sliceRay_of_nonneg _ (mul_nonneg hc.le hs)]

/-- The ordinary slope of the ray of a test configuration is a real number. -/
private theorem exists_ordinary_slope (hO : D.OrdinarySlopes) {𝒳 : Test D} {U : ℝ → D.FinPot}
    (hU : 𝒳.IsRay U) : ∃ c : ℝ, radial D.ordinary U = c := by
  obtain ⟨-, P, K, hP, -⟩ := id hU
  obtain ⟨c, hc, -⟩ := hO 𝒳 U P hU hP
  exact ⟨c, hc.limsup_eq⟩

/-- The start of a weak ray as a point of the slice. -/
private theorem exists_start {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) :
    ∃ o : D.Slice, ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z := by
  obtain ⟨z, hz, hz'⟩ := hU.1
  exact ⟨⟨U 0, hU.2.1 0 le_rfl⟩, z, hz, hz'⟩

/-- A ray of finite weighted slope has finite ordinary slope. -/
private theorem ordinary_ne_top [Nonempty M] (hG : DarvasBermanLu D) (hM : ApostolovJubertLahdili D)
    {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q) {U : ℝ → D.FinPot}
    (hU : D.IsWeakRay U) (hfin : radial (D.mabuchiFin v q) U ≠ ⊤) : radial D.ordinary U ≠ ⊤ := by
  obtain ⟨o, ho⟩ := exists_start hU
  obtain ⟨a, ha, hav⟩ := IsPosWeight.exists_lt hv
  have hv' : D.IsPosWeight fun y => v y - a :=
    ⟨IsWeight.sub_const hv.1 a, fun y hy => sub_pos.2 (hav y hy)⟩
  have hq' : D.IsWeight fun y => q y - a * D.scalAverage := IsWeight.sub_const hq _
  have hadd : ∀ x, D.mabuchiFin v q x =
      (a : EReal) * D.mabuchiFin (fun _ => 1) (fun _ => D.scalAverage) x +
        D.mabuchiFin (fun y => v y - a) (fun y => q y - a * D.scalAverage) x := by
    intro x
    have h1 := hM.smul a (fun _ => 1) (fun _ => D.scalAverage) ha (isPosWeight_const one_pos)
      (isWeight_const _) x
    have h2 := hM.add (fun _ => a) (fun _ => a * D.scalAverage) _ _ (isPosWeight_const ha)
      (isWeight_const _) hv' hq' x
    simp only [mul_one] at h1
    simp only [add_sub_cancel] at h2
    rw [← h1, ← h2]
  rw [← radial_sliceRay _ hU.2.1] at hfin ⊢
  exact radial_ne_top_of_add ha
    (energyAxioms_aux hM ho (isPosWeight_const one_pos) (isWeight_const D.scalAverage))
    (energyAxioms_aux hM ho hv hq) (energyAxioms_aux hM ho hv' hq') (fun x => hadd x.1)
    (isRayFrom_sliceRay hG hU ho) hfin

/-- The point `0` of the slice with the action of the complex torus. The torus acts effectively, so only
the direction zero fixes `0`. -/
private theorem exists_orbit (hG : DarvasBermanLu D) (hT : TorusIsometries D) :
    ∃ (o : D.Slice) (A : (Fin r → ℝ) → D.Slice → D.Slice), (∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) ∧
      OrbitAxioms D.SliceSeg o A ∧
      ∀ (a : Fin r → ℝ) (w u : D.Pot) (h : D.energyFin (D.toFin w) = 0), D.IsTranslate a w u →
        (A a ⟨D.toFin w, h⟩).1 = D.toFin u := by
  obtain ⟨z, hz⟩ := exists_zero D
  have hEz : D.energyFin (D.toFin z) = 0 := by rw [energyFin_toFin hG, energy_zero hz]
  obtain ⟨A, hA, hA'⟩ := hT.2 ⟨D.toFin z, hEz⟩ ⟨z, hz, rfl⟩
  refine ⟨⟨D.toFin z, hEz⟩, A, ⟨z, hz, rfl⟩, { hA with free := fun a ha => ?_ }, hA'⟩
  haveI := D.connected
  obtain ⟨u, hu⟩ := hT.1 a z
  have h1 : D.toFin u = D.toFin z := by rw [← hA' a z u hEz hu, ha]
  have h2 : u = z := hG.separates u z (by rw [← dist_toFin, h1, dist_self])
  exact D.eq_zero_of_isTranslate hz (h2 ▸ hu)

private theorem completeSpace_slice : CompleteSpace D.Slice :=
  (isClosed_eq (continuous_energyFin (D := D)) continuous_const).completeSpace_coe

private theorem orbitNorm_sliceRay (hT : TorusIsometries D) {o : D.Slice}
    (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) {A : (Fin r → ℝ) → D.Slice → D.Slice}
    (hA : ∀ (a : Fin r → ℝ) (w u : D.Pot) (h : D.energyFin (D.toFin w) = 0), D.IsTranslate a w u →
      (A a ⟨D.toFin w, h⟩).1 = D.toFin u) {U : ℝ → D.FinPot}
    (hU : ∀ s, 0 ≤ s → D.energyFin (U s) = 0) : orbitNorm o A (sliceRay U hU) = D.normT U := by
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [← orbitDistFin_eq hT ho hA, sliceRay_of_nonneg _ hs]

/-- `J` of a translate is comparable with the distance in the slice. -/
private theorem aubinJ_translate_bounds {c C : ℝ}
    (hJ : ∀ z u : D.Pot, z.1 = 0 → D.energy u.1 = 0 →
      c * D.d1 z u - C ≤ D.aubinJ u.1 ∧ D.aubinJ u.1 ≤ C * D.d1 z u + C)
    {o : D.Slice} (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z)
    {A : (Fin r → ℝ) → D.Slice → D.Slice} (hA : OrbitAxioms D.SliceSeg o A)
    (hA' : ∀ (a : Fin r → ℝ) (w u : D.Pot) (h : D.energyFin (D.toFin w) = 0), D.IsTranslate a w u →
      (A a ⟨D.toFin w, h⟩).1 = D.toFin u) {a : Fin r → ℝ} {w u : D.Pot}
    (h : D.energyFin (D.toFin w) = 0) (hu : D.IsTranslate a w u) :
    c * dist (A (-a) o) ⟨D.toFin w, h⟩ - C ≤ D.aubinJ u.1 ∧
      D.aubinJ u.1 ≤ C * dist (A (-a) o) ⟨D.toFin w, h⟩ + C := by
  obtain ⟨z, hz, hoz⟩ := ho
  have h1 := hJ z u hz hu.1
  rwa [← dist_toFin, ← hA' a w u h hu, ← hoz, ← Subtype.dist_eq, dist_smul_eq hA] at h1

section Slice

variable [ConnectedSpace M] (hn : 0 < finrank ℂ E) (hG : DarvasBermanLu D)
  (hT : TorusIsometries D) (hM : ApostolovJubertLahdili D) (hI : MabuchiInvariant D)

include hn hG hM in
/-- The weighted energies satisfy the axioms of the abstract part. -/
theorem energyAxioms {o : D.Slice} (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z)
    {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q) (hb : D.Balanced v q) :
    EnergyAxioms D.SliceSeg o fun x => D.mabuchiFin v q x.1 := by
  exact energyAxioms_aux hM ho hv hq

include hn hG hT hM hI in
/-- The weighted energy does not change under the complex torus. -/
theorem mabuchiFin_smul {o : D.Slice} {A : (Fin r → ℝ) → D.Slice → D.Slice}
    (hA : OrbitAxioms D.SliceSeg o A)
    (hA' : ∀ (a : Fin r → ℝ) (w u : D.Pot) (h : D.energyFin (D.toFin w) = 0), D.IsTranslate a w u →
      (A a ⟨D.toFin w, h⟩).1 = D.toFin u)
    {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q) (hb : D.AffineBalanced v q)
    (a : Fin r → ℝ) (x : D.Slice) : D.mabuchiFin v q (A a x).1 = D.mabuchiFin v q x.1 := by
  have key : ∀ (a : Fin r → ℝ) (x : D.Slice), D.mabuchiFin v q (A a x).1 ≤ D.mabuchiFin v q x.1 := by
    intro a x
    refine le_of_forall_lt fun y hy => ?_
    obtain ⟨y', hyy, hy'⟩ := exists_between hy
    refine hyy.trans_le ?_
    obtain ⟨N, hN1, hN2, hN3, hN4⟩ := exists_normalized_near hn hG
    have h1 : Tendsto (fun u => (⟨D.toFin (N u), hN3 u⟩ : D.Slice)) (comap D.toFin (𝓝 x.1))
        (𝓝 x) := tendsto_subtype_rng.2 (hN4 x)
    have h2 := ((continuous_subtypeVal.comp (hA.isometry a).continuous).tendsto x).comp h1
    have h3 := h2.eventually (lowerSemicontinuous_lscExt (fun u => D.mabuchi v q u.1) _ y' hy')
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h3] with u hu
    obtain ⟨u', hu'⟩ := hT.1 a (N u)
    obtain ⟨c, hc⟩ := hN2 u
    have h4 : (A a ⟨D.toFin (N u), hN3 u⟩).1 = D.toFin u' := hA' a (N u) u' (hN3 u) hu'
    have h5 : y' < D.mabuchiFin v q (A a ⟨D.toFin (N u), hN3 u⟩).1 := hu
    rw [h4, hM.extends_smooth v q hv hq, hI v q hv hq hb a (N u) u' hu',
      hM.add_const v q hv hq (Balanced.of_affine hb) u (N u) c hc] at h5
    exact h5.le
  refine le_antisymm (key a x) ?_
  have h := key (-a) (A a x)
  rwa [← hA.add, neg_add_cancel, hA.zero] at h

include hn hG hM in
/-- Bounded sublevels of the weighted energy are compact. -/
theorem isCompact_sublevel {o : D.Slice} (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z)
    {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q) (R C : ℝ) :
    IsCompact {x : D.Slice | dist o x ≤ R ∧ D.mabuchiFin v q x.1 ≤ (C : EReal)} := by
  refine IsSeqCompact.isCompact fun x hx => ?_
  obtain ⟨z, hz, hoz⟩ := ho
  have hcl : IsClosed {x : D.Slice | dist o x ≤ R ∧ D.mabuchiFin v q x.1 ≤ (C : EReal)} :=
    (isClosed_le (continuous_const.dist continuous_id) continuous_const).inter
      (((lowerSemicontinuous_lscExt _).comp continuous_subtypeVal).isClosed_preimage (C : EReal))
  obtain ⟨y, φ, hφ, hlim⟩ := hM.compact v q hv hq (fun j => (x j).1) (max R C)
    (fun w hw j => by
      have hwz : w = z := Pot.ext (hw.trans hz.symm)
      rw [hwz, ← hoz]
      exact (hx j).1.trans (le_max_left _ _))
    (fun j => (hx j).2.trans (EReal.coe_le_coe_iff.2 (le_max_right _ _)))
  have hy : D.energyFin y = 0 := by
    refine tendsto_nhds_unique (((continuous_energyFin (D := D)).tendsto y).comp hlim) ?_
    refine tendsto_const_nhds.congr fun j => ?_
    exact ((x (φ j)).2).symm
  have hlim' : Tendsto (x ∘ φ) atTop (𝓝 (⟨y, hy⟩ : D.Slice)) := tendsto_subtype_rng.2 hlim
  exact ⟨⟨y, hy⟩, hcl.mem_of_tendsto hlim' (Eventually.of_forall fun j => hx (φ j)), φ, hφ, hlim'⟩

include hn hG hM in
/-- **Proposition 2.2 for the weak ray.** -/
theorem radial_eq_futaki (hO : D.OrdinarySlopes) (hW : D.WeightedSlopeSmooth) (𝒳 : Test D)
    (h𝒳 : 𝒳.IsReduced) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q)
    (hb : D.Balanced v q) {U : ℝ → D.FinPot} (hU : 𝒳.IsRay U) :
    radial (D.mabuchiFin v q) U = (𝒳.futaki v q : ℝ) := by
  obtain ⟨hWR, P, K, hP, hclose⟩ := id hU
  obtain ⟨b, hb0, hbv⟩ := IsWeight.exists_gt hv.1
  obtain ⟨c, hc1, hc2⟩ := hO 𝒳 U P hU hP
  obtain ⟨o, ho⟩ := exists_start hWR
  have hE := hWR.2.1
  have hv' : D.IsPosWeight fun y => b - v y :=
    ⟨IsWeight.const_sub hv.1 b, fun y hy => sub_pos.2 (hbv y hy)⟩
  have hq' : D.IsWeight fun y => b * D.scalAverage - q y := IsWeight.const_sub hq _
  have hb' := balanced_complement hn hv hq hb b
  have hadd := ordinary_complement hM hv hq hb0 hv'
  have hPE : ∀ s, 0 ≤ s → D.energyFin (D.toFin (P s)) = 0 := fun s hs => by
    rw [energyFin_toFin hG, (hP s hs).1]
  have h1 := hW 𝒳 h𝒳 v q hv hq hb P hP
  have h2 := hW 𝒳 h𝒳 _ _ hv' hq' hb' P hP
  rw [← radial_sliceRay _ hE]
  refine radial_eq_of_compatible (sliceSegmentAxioms hG) hb0
    (energyAxioms_aux hM ho (isPosWeight_const one_pos) (isWeight_const D.scalAverage))
    (energyAxioms_aux hM ho hv hq) (energyAxioms_aux hM ho hv' hq') (fun x => hadd x.1)
    (isRayFrom_sliceRay hG hWR ho) (P := sliceRay (fun s => D.toFin (P s)) hPE) (K := K) (d₀ := c)
    (fun s hs => ?_) ?_ (tendsto_slope_sliceRay hM hv hq hPE h1)
    (tendsto_slope_sliceRay hM hv' hq' hPE h2) ?_
  · rw [Subtype.dist_eq, sliceRay_of_nonneg _ hs, sliceRay_of_nonneg _ hs]
    exact hclose s hs
  · rw [radial_sliceRay]
    exact hc1.limsup_eq
  · refine tendsto_nhds_unique (hc2.const_mul b) ((h1.add h2).congr fun s => ?_)
    have h3 := hadd (D.toFin (P s))
    rw [hM.extends_smooth _ _ (isPosWeight_const one_pos) (isWeight_const _),
      hM.extends_smooth _ _ hv hq, hM.extends_smooth _ _ hv' hq'] at h3
    have h4 : b * D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (P s).1 = D.mabuchi v q (P s).1 +
        D.mabuchi (fun y => b - v y) (fun y => b * D.scalAverage - q y) (P s).1 := by
      exact_mod_cast h3
    rw [← add_div, ← h4, mul_div_assoc]

include hn hG hM in
/-- **Proposition 5.2.** One sequence of rescaled test configurations works for every
balanced pair with positive first weight. -/
theorem transfer (hO : D.OrdinarySlopes) (hW : D.WeightedSlopeSmooth) (hR : D.Reduction)
    (hAp : D.Approximation) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q)
    (hb : D.Balanced v q) {U : ℝ → D.FinPot} (hU : D.IsWeakRay U)
    (hfin : radial (D.mabuchiFin v q) U ≠ ⊤) :
    ∃ (c : ℕ → ℝ) (𝒳 : ℕ → Test D) (W : ℕ → ℝ → D.FinPot),
      (∀ j, 0 < c j ∧ (𝒳 j).IsReduced ∧ (𝒳 j).IsRay (W j)) ∧
      Tendsto (fun j => chordal (fun s => W j (c j * s)) U) atTop (𝓝 0) ∧
      ∀ v' q', D.IsPosWeight v' → D.IsWeight q' → D.Balanced v' q' →
        Tendsto (fun j => ((c j * (𝒳 j).futaki v' q' : ℝ) : EReal)) atTop
          (𝓝 (radial (D.mabuchiFin v' q') U)) := by
  have hne : Nonempty M := inferInstance
  obtain ⟨o, ho⟩ := exists_start hU
  have hE := hU.2.1
  have hS := sliceSegmentAxioms hG
  have hU' := isRayFrom_sliceRay hG hU ho
  have h₀ := energyAxioms_aux hM ho (isPosWeight_const one_pos) (isWeight_const D.scalAverage)
  have hfin₀ : radial D.ordinary U ≠ ⊤ := ordinary_ne_top hG hM hv hq hU hfin
  have hbot₀ : radial D.ordinary U ≠ ⊥ := by
    have h := h₀.radial_ne_bot hU'
    rwa [radial_sliceRay] at h
  obtain ⟨cU, hcU⟩ : ∃ cU : ℝ, radial D.ordinary U = cU :=
    ⟨_, (EReal.coe_toReal hfin₀ hbot₀).symm⟩
  obtain ⟨𝒳, W, hW1, hW2, hW3⟩ := hAp U hU hfin₀
  choose d 𝒵 V hd hV hV2 hV3 using fun j => hR (𝒳 j) (W j) (hW1 j)
  choose cW hcW using fun j => exists_ordinary_slope hO (hW1 j)
  choose cV hcV using fun j k => exists_ordinary_slope hO (hV j k).2
  have hd' : ∀ j, (0 : ℝ) < (d j : ℝ)⁻¹ := fun j => inv_pos.2 (by exact_mod_cast hd j)
  have hW3' : Tendsto cW atTop (𝓝 cU) := by
    simp only [hcW, hcU] at hW3
    exact EReal.tendsto_coe.1 hW3
  have hV3' : ∀ j, Tendsto (fun k => (d j : ℝ)⁻¹ * cV j k) atTop (𝓝 (cW j)) := by
    intro j
    have h := hV3 j
    simp only [hcV, hcW] at h
    refine EReal.tendsto_coe.1 (h.congr fun k => ?_)
    simp only [EReal.coe_mul, EReal.coe_inv]
  have hk : ∀ j : ℕ, ∃ k, chordal (fun s => V j k (s / d j)) (W j) < 1 / ((j : ℝ) + 1) ∧
      |(d j : ℝ)⁻¹ * cV j k - cW j| < 1 / ((j : ℝ) + 1) := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h1 := (hV2 j).eventually (gt_mem_nhds hj)
    have h2 := (Metric.tendsto_nhds.1 (hV3' j)) _ hj
    simp only [Real.dist_eq] at h2
    exact (h1.and h2).exists
  choose k hk1 hk2 using hk
  have hVW : ∀ j, D.IsWeakRay (V j (k j)) := fun j => (hV j (k j)).2.1
  have hVr : ∀ j, IsRayFrom D.SliceSeg o (sliceRay (V j (k j)) (hVW j).2.1) := fun j =>
    isRayFrom_sliceRay hG (hVW j) ho
  have hWr : ∀ j, IsRayFrom D.SliceSeg o (sliceRay (W j) (hW1 j).1.2.1) := fun j =>
    isRayFrom_sliceRay hG (hW1 j).1 ho
  have hVc : ∀ j, IsRayFrom D.SliceSeg o
      fun s => sliceRay (V j (k j)) (hVW j).2.1 ((d j : ℝ)⁻¹ * s) := fun j =>
    (hVr j).comp_mul hS (hd' j)
  have hlim : Tendsto (fun j => chordal (fun s => sliceRay (V j (k j)) (hVW j).2.1 ((d j : ℝ)⁻¹ * s))
      (sliceRay U hE)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun j : ℕ => 1 / ((j : ℝ) + 1) + chordal (W j) U)
      (fun j => chordal_nonneg hS (hVc j) hU') (fun j => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hW2)
    refine (chordal_triangle hS (hVc j) (hWr j) hU').trans (add_le_add ?_ (chordal_sliceRay _ _).le)
    rw [chordal_sliceRay_comp _ _ (hd' j)]
    refine le_trans (le_of_eq ?_) (hk1 j).le
    simp only [div_eq_inv_mul]
  have hslope : Tendsto (fun j => (d j : ℝ)⁻¹ * cV j (k j)) atTop (𝓝 cU) := by
    have h : Tendsto (fun j => (d j : ℝ)⁻¹ * cV j (k j) - cW j) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (hk2 j).le) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h.add hW3'
  refine ⟨fun j => (d j : ℝ)⁻¹, fun j => 𝒵 j (k j), fun j => V j (k j),
    fun j => ⟨hd' j, (hV j (k j)).1, (hV j (k j)).2⟩, ?_, fun v' q' hv' hq' hb' => ?_⟩
  · refine hlim.congr fun j => ?_
    exact chordal_sliceRay_comp _ _ (hd' j)
  · obtain ⟨b, hb0, hbv⟩ := IsWeight.exists_gt hv'.1
    have hv'' : D.IsPosWeight fun y => b - v' y :=
      ⟨IsWeight.const_sub hv'.1 b, fun y hy => sub_pos.2 (hbv y hy)⟩
    have hq'' : D.IsWeight fun y => b * D.scalAverage - q' y := IsWeight.const_sub hq' _
    have h₁ := energyAxioms_aux hM ho hv' hq'
    have hadd := ordinary_complement hM hv' hq' hb0 hv''
    have hmain := tendsto_radial_of_add hS hb0 h₀ h₁ (energyAxioms_aux hM ho hv'' hq'')
      (fun x => hadd x.1) hU' hVc hlim (by rw [radial_sliceRay]; exact hfin₀) (by
        rw [radial_sliceRay]
        change Tendsto _ _ (𝓝 (radial D.ordinary U))
        rw [hcU]
        refine (EReal.tendsto_coe.2 hslope).congr fun j => ?_
        rw [h₀.radial_comp_mul (hVr j) (hd' j), radial_sliceRay, EReal.coe_mul]
        congr 1
        exact (hcV j (k j)).symm)
    rw [radial_sliceRay] at hmain
    refine hmain.congr fun j => ?_
    rw [h₁.radial_comp_mul (hVr j) (hd' j), radial_sliceRay,
      radial_eq_futaki hn hG hM hO hW _ (hV j (k j)).1 hv' hq' hb' (hV j (k j)).2, EReal.coe_mul]

/-- The rays of test configurations with reduced central fibre, read in the slice. -/
private def testRays (D : KahlerTorus E M r) : Set (ℝ → D.Slice) :=
  {W | ∃ (𝒳 : Test D) (V : ℝ → D.FinPot) (h : 𝒳.IsRay V), 𝒳.IsReduced ∧ W = sliceRay V h.1.2.1}

omit [ConnectedSpace M] in
private theorem isRayFrom_testRays (hG : DarvasBermanLu D) {o : D.Slice}
    (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) : ∀ W ∈ testRays D, IsRayFrom D.SliceSeg o W := by
  rintro _ ⟨𝒳, V, h, -, rfl⟩
  exact isRayFrom_sliceRay hG h.1 ho

/-- Proposition 5.2 in the form that the abstract part uses. -/
private theorem approx_testRays (hn : 0 < finrank ℂ E) (hG : DarvasBermanLu D)
    (hM : ApostolovJubertLahdili D) (hO : D.OrdinarySlopes) (hW : D.WeightedSlopeSmooth)
    (hR : D.Reduction) (hAp : D.Approximation) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v)
    (hq : D.IsWeight q) (hb : D.Balanced v q) {o : D.Slice}
    (ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z) (U : ℝ → D.Slice) (hU : IsRayFrom D.SliceSeg o U)
    (hfin : radial (fun x : D.Slice => D.mabuchiFin v q x.1) U ≠ ⊤) :
    ∃ (c : ℕ → ℝ) (W : ℕ → ℝ → D.Slice), (∀ j, 0 < c j) ∧ (∀ j, W j ∈ testRays D) ∧
      Tendsto (fun j => chordal (fun s => W j (c j * s)) U) atTop (𝓝 0) ∧
      Tendsto (fun j => (c j : EReal) * radial (fun x : D.Slice => D.mabuchiFin v q x.1) (W j)) atTop
        (𝓝 (radial (fun x : D.Slice => D.mabuchiFin v q x.1) U)) := by
  obtain ⟨c, 𝒳, V, h1, h2, h3⟩ := transfer hn hG hM hO hW hR hAp hv hq hb
    (isWeakRay_of_isRayFrom ho hU) hfin
  refine ⟨c, fun j => sliceRay (V j) (h1 j).2.2.1.2.1, fun j => (h1 j).1,
    fun j => ⟨𝒳 j, V j, (h1 j).2.2, (h1 j).2.1, rfl⟩, h2.congr fun j => ?_,
    (h3 v q hv hq hb).congr fun j => ?_⟩
  · refine limsup_congr ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [Subtype.dist_eq, sliceRay_of_nonneg _ (mul_nonneg (h1 j).1.le hs)]
  · rw [radial_sliceRay, radial_eq_futaki hn hG hM hO hW _ (h1 j).2.1 hv hq hb (h1 j).2.2,
      EReal.coe_mul]

include hn hG hT hM hI in
/-- **The threshold formula (1.4).** The coercivity threshold is the infimum of the slope
quotients over the test configurations with reduced central fibre and positive norm. The infimum of
the empty set is `+∞`. -/
theorem threshold_formula (hO : D.OrdinarySlopes) (hW : D.WeightedSlopeSmooth) (hR : D.Reduction)
    (hAp : D.Approximation) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q)
    (hb : D.AffineBalanced v q) :
    D.sigma (D.mabuchiFin v q) =
      ⨅ p ∈ {p : Test D × (ℝ → D.FinPot) | p.1.IsReduced ∧ p.1.IsRay p.2 ∧ 0 < D.normT p.2},
        ((p.1.futaki v q / D.normT p.2 : ℝ) : EReal) := by
  obtain ⟨o, A, ho, hA, hA'⟩ := exists_orbit hG hT
  have hcs : CompleteSpace D.Slice := completeSpace_slice
  have hb' := Balanced.of_affine hb
  have hF := energyAxioms_aux hM ho hv hq
  have hsig : D.sigma (D.mabuchiFin v q) =
      threshold o A fun x : D.Slice => D.mabuchiFin v q x.1 := by
    unfold sigma threshold
    congr 1
    ext l
    constructor
    · rintro ⟨lam, C, rfl, h⟩
      exact ⟨lam, C, rfl, fun x => by rw [← orbitDistFin_eq hT ho hA']; exact h x.1 x.2⟩
    · rintro ⟨lam, C, rfl, h⟩
      exact ⟨lam, C, rfl, fun x hx => by
        have h1 := h ⟨x, hx⟩
        rwa [← orbitDistFin_eq hT ho hA'] at h1⟩
  rw [hsig, threshold_eq_iInf (sliceSegmentAxioms hG) hA hF
    (mabuchiFin_smul hn hG hT hM hI hA hA' hv hq hb) (isCompact_sublevel hn hG hM ho hv hq)
    (isRayFrom_testRays hG ho) (approx_testRays hn hG hM hO hW hR hAp hv hq hb' ho)]
  refine le_antisymm (le_iInf₂ ?_) (le_iInf₂ ?_)
  · rintro ⟨𝒳, U⟩ ⟨h1, h2, h3⟩
    refine (iInf₂_le (sliceRay U h2.1.2.1) ⟨⟨𝒳, U, h2, h1, rfl⟩, ?_⟩).trans (le_of_eq ?_)
    · rw [orbitNorm_sliceRay hT ho hA', radial_sliceRay,
        radial_eq_futaki hn hG hM hO hW 𝒳 h1 hv hq hb' h2, EReal.coe_div]
    · rw [orbitNorm_sliceRay hT ho hA']
      exact h3
  · rintro _ ⟨⟨𝒳, U, h2, h1, rfl⟩, h3⟩
    rw [orbitNorm_sliceRay hT ho hA'] at h3
    refine (iInf₂_le (⟨𝒳, U⟩ : Test D × (ℝ → D.FinPot)) ⟨h1, h2, h3⟩).trans (le_of_eq ?_)
    rw [orbitNorm_sliceRay hT ho hA', radial_sliceRay,
      radial_eq_futaki hn hG hM hO hW 𝒳 h1 hv hq hb' h2, EReal.coe_div]

include hn hG hT hM hI in
/-- Coercivity on the slice is a uniform inequality for test configurations. -/
theorem coercive_iff_test (hO : D.OrdinarySlopes) (hW : D.WeightedSlopeSmooth) (hR : D.Reduction)
    (hAp : D.Approximation) {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q)
    (hb : D.AffineBalanced v q) :
    (∃ lam C : ℝ, 0 < lam ∧ ∀ x, D.energyFin x = 0 →
        ((lam * D.orbitDistFin x - C : ℝ) : EReal) ≤ D.mabuchiFin v q x) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        δ * D.normT U ≤ 𝒳.futaki v q := by
  obtain ⟨o, A, ho, hA, hA'⟩ := exists_orbit hG hT
  have hcs : CompleteSpace D.Slice := completeSpace_slice
  have hb' := Balanced.of_affine hb
  have hF := energyAxioms_aux hM ho hv hq
  have h := coercive_iff_uniform (sliceSegmentAxioms hG) hA hF
    (mabuchiFin_smul hn hG hT hM hI hA hA' hv hq hb) (isCompact_sublevel hn hG hM ho hv hq)
    (isRayFrom_testRays hG ho) (approx_testRays hn hG hM hO hW hR hAp hv hq hb' ho)
  refine Iff.trans ?_ (h.trans ?_)
  · constructor
    · rintro ⟨lam, C, hlam, h⟩
      exact ⟨lam, C, hlam, fun x => by rw [← orbitDistFin_eq hT ho hA']; exact h x.1 x.2⟩
    · rintro ⟨lam, C, hlam, h⟩
      exact ⟨lam, C, hlam, fun x hx => by
        have h1 := h ⟨x, hx⟩
        rwa [← orbitDistFin_eq hT ho hA'] at h1⟩
  · constructor
    · rintro ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun 𝒳 U h1 h2 => ?_⟩
      have h3 := h _ ⟨𝒳, U, h2, h1, rfl⟩
      rw [orbitNorm_sliceRay hT ho hA', radial_sliceRay,
        radial_eq_futaki hn hG hM hO hW 𝒳 h1 hv hq hb' h2] at h3
      exact EReal.coe_le_coe_iff.1 h3
    · rintro ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, ?_⟩
      rintro _ ⟨𝒳, U, h2, h1, rfl⟩
      rw [orbitNorm_sliceRay hT ho hA', radial_sliceRay,
        radial_eq_futaki hn hG hM hO hW 𝒳 h1 hv hq hb' h2]
      exact EReal.coe_le_coe_iff.2 (h 𝒳 U h1 h2)

include hn hG hT hM hI in
/-- Coercivity on the slice in terms of the distance is coercivity on smooth potentials in terms of
the infimum of `J` over the orbit. -/
theorem coercive_iff_aubinJ (hJ : DarvasRubinstein D) {v q : (Fin r → ℝ) → ℝ}
    (hv : D.IsPosWeight v) (hq : D.IsWeight q) (hb : D.AffineBalanced v q) :
    (∃ lam C : ℝ, 0 < lam ∧ ∀ x, D.energyFin x = 0 →
        ((lam * D.orbitDistFin x - C : ℝ) : EReal) ≤ D.mabuchiFin v q x) ↔
      ∃ lam C : ℝ, 0 < lam ∧ ∀ u : D.Pot,
        lam * sInf {j | ∃ (a : Fin r → ℝ) (u' : D.Pot), D.IsTranslate a u u' ∧ j = D.aubinJ u'.1} - C ≤
          D.mabuchi v q u.1 := by
  obtain ⟨o, A, ho, hA, hA'⟩ := exists_orbit hG hT
  obtain ⟨c, C₀, hc, hC₀, hJ⟩ := hJ
  have hS := sliceSegmentAxioms hG
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := exists_normalized_near hn hG
  have hb' := Balanced.of_affine hb
  have hMN : ∀ u : D.Pot, D.mabuchi v q (N u).1 = D.mabuchi v q u.1 := fun u => by
    obtain ⟨e, he⟩ := hN2 u
    exact hM.add_const v q hv hq hb' u (N u) e he
  have hbd : ∀ (u u' : D.Pot) (a : Fin r → ℝ), D.IsTranslate a u u' →
      c * dist (A (-a) o) ⟨D.toFin (N u), hN3 u⟩ - C₀ ≤ D.aubinJ u'.1 ∧
        D.aubinJ u'.1 ≤ C₀ * dist (A (-a) o) ⟨D.toFin (N u), hN3 u⟩ + C₀ := fun u u' a h =>
    aubinJ_translate_bounds hJ ho hA hA' (hN3 u) ((isTranslate_congr (hN1 u)).2 h)
  have hlow : ∀ (u : D.Pot), ∀ j ∈ {j | ∃ (a : Fin r → ℝ) (u' : D.Pot), D.IsTranslate a u u' ∧
      j = D.aubinJ u'.1}, c * orbitDist o A ⟨D.toFin (N u), hN3 u⟩ - C₀ ≤ j := by
    rintro u _ ⟨a, u', hu', rfl⟩
    refine le_trans ?_ (hbd u u' a hu').1
    have h1 := orbitDist_le' (o := o) A ⟨D.toFin (N u), hN3 u⟩ (-a)
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  constructor
  · rintro ⟨lam, C, hlam, h⟩
    refine ⟨lam / C₀, lam + C, div_pos hlam hC₀, fun u => ?_⟩
    obtain ⟨ξ, hξ⟩ := exists_orbitDist_eq hS hA ⟨D.toFin (N u), hN3 u⟩
    obtain ⟨u', hu'⟩ := hT.1 (-ξ) u
    have h1 := (hbd u u' (-ξ) hu').2
    rw [neg_neg, ← hξ] at h1
    have h2 : sInf {j | ∃ (a : Fin r → ℝ) (u' : D.Pot), D.IsTranslate a u u' ∧ j = D.aubinJ u'.1} ≤
        D.aubinJ u'.1 := csInf_le ⟨_, hlow u⟩ ⟨-ξ, u', hu', rfl⟩
    have h3 := h _ (hN3 u)
    rw [hM.extends_smooth v q hv hq, hMN, EReal.coe_le_coe_iff,
      orbitDistFin_eq hT ho hA' ⟨D.toFin (N u), hN3 u⟩] at h3
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h1) (div_pos hlam hC₀).le
    have h5 : lam / C₀ * (C₀ * orbitDist o A ⟨D.toFin (N u), hN3 u⟩ + C₀) =
        lam * orbitDist o A ⟨D.toFin (N u), hN3 u⟩ + lam := by
      field_simp
    rw [h5] at h4
    linarith
  · rintro ⟨lam, C, hlam, h⟩
    refine ⟨lam * c, lam * C₀ + C, mul_pos hlam hc, fun x hx => ?_⟩
    rw [orbitDistFin_eq hT ho hA' ⟨x, hx⟩]
    have hne : NeBot (comap D.toFin (𝓝 x)) := neBot_comap_toFin x
    have h1 : Tendsto (fun u => (⟨D.toFin (N u), hN3 u⟩ : D.Slice)) (comap D.toFin (𝓝 x))
        (𝓝 ⟨x, hx⟩) := tendsto_subtype_rng.2 (hN4 ⟨x, hx⟩)
    have h2 := EReal.tendsto_coe.2
      (((((continuous_orbitDist (o := o) A).tendsto _).comp h1).const_mul (lam * c)).sub_const
        (lam * C₀ + C))
    rw [← h2.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun u => EReal.coe_le_coe_iff.2 ?_)
    refine le_trans ?_ (h u)
    obtain ⟨u', hu'⟩ := hT.1 0 u
    have hnon : {j | ∃ (a : Fin r → ℝ) (u' : D.Pot), D.IsTranslate a u u' ∧
        j = D.aubinJ u'.1}.Nonempty := ⟨_, 0, u', hu', rfl⟩
    have h3 := le_csInf hnon (hlow u)
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    simp only [Function.comp_apply]
    linarith

include hn hG hT in
/-- The orbit norm of the ray of a test configuration is comparable with the reduced slope of `J`,
uniformly over all test configurations, last part of Lemma 1.3. -/
theorem exists_reducedJ_comparable (hJ : DarvasRubinstein D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot) (P : ℝ → D.Pot),
      D.IsWeakRay U → 𝒳.IsNormalizedRay P → (∃ K, ∀ s, 0 ≤ s → dist (U s) (D.toFin (P s)) ≤ K) →
        c * D.normT U ≤ D.reducedJ P ∧ D.reducedJ P ≤ C * D.normT U := by
  obtain ⟨o, A, ho, hA, hA'⟩ := exists_orbit hG hT
  obtain ⟨c, C, hc, hC, hJ⟩ := hJ
  have hS := sliceSegmentAxioms hG
  refine ⟨c, C, hc, hC, fun 𝒳 U P hU hP hK => ?_⟩
  obtain ⟨K, hK⟩ := hK
  have hU' := isRayFrom_sliceRay hG hU ho
  have hPE : ∀ s, 0 ≤ s → D.energyFin (D.toFin (P s)) = 0 := fun s hs => by
    rw [energyFin_toFin hG, (hP s hs).1]
  have key : ∀ a : Fin r → ℝ,
      c * chordal (sliceRay U hU.2.1) (fun s => A (s • -a) o) ≤ limsup (fun s : ℝ => sInf {c | ∃ u : D.Pot,
        D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop ∧
      limsup (fun s : ℝ => sInf {c | ∃ u : D.Pot,
        D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop ≤
          C * chordal (sliceRay U hU.2.1) (fun s => A (s • -a) o) := by
    intro a
    have tχ := tendsto_chordal hS hU' (hA.isRayFrom hS (-a))
    have tK : Tendsto (fun s : ℝ => K / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have tC : Tendsto (fun s : ℝ => C / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have tlo := ((tχ.sub tK).const_mul c).sub tC
    have thi := ((tχ.add tK).const_mul C).add tC
    simp only [sub_zero] at tlo
    simp only [add_zero] at thi
    have hev : ∀ᶠ s : ℝ in atTop,
        c * (dist (sliceRay U hU.2.1 s) (A (s • -a) o) / s - K / s) - C / s ≤
          sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s ∧
        sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s ≤
          C * (dist (sliceRay U hU.2.1 s) (A (s • -a) o) / s + K / s) + C / s := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hd : |dist (sliceRay U hU.2.1 s) (A (s • -a) o) -
          dist (A (-(s • a)) o) ⟨D.toFin (P s), hPE s hs.le⟩| ≤ K := by
        have h1 : dist (sliceRay U hU.2.1 s) ⟨D.toFin (P s), hPE s hs.le⟩ ≤ K := by
          rw [Subtype.dist_eq, sliceRay_of_nonneg _ hs.le]
          exact hK s hs.le
        rw [smul_neg, dist_comm (A (-(s • a)) o)]
        exact (abs_dist_sub_le _ _ _).trans h1
      obtain ⟨hd1, hd2⟩ := abs_sub_le_iff.1 hd
      have hb : ∀ u, D.IsTranslate (s • a) (P s) u → _ := fun u hu =>
        aubinJ_translate_bounds hJ ho hA hA' (hPE s hs.le) hu
      obtain ⟨u₀, hu₀⟩ := hT.1 (s • a) (P s)
      have hlo : ∀ j ∈ {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1},
          c * (dist (sliceRay U hU.2.1 s) (A (s • -a) o) - K) - C ≤ j := by
        rintro _ ⟨u, hu, rfl⟩
        refine le_trans ?_ (hb u hu).1
        have := mul_le_mul_of_nonneg_left (sub_le_comm.1 hd1) hc.le
        linarith
      have hhi : sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} ≤
          C * (dist (sliceRay U hU.2.1 s) (A (s • -a) o) + K) + C := by
        refine (csInf_le ⟨_, hlo⟩ ⟨u₀, hu₀, rfl⟩).trans ((hb u₀ hu₀).2.trans ?_)
        have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 hd2) hC.le
        linarith
      have hnon : {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1}.Nonempty :=
        ⟨_, u₀, hu₀, rfl⟩
      have hlo' := le_csInf hnon hlo
      constructor
      · rw [← sub_div, ← mul_div_assoc, ← sub_div]
        exact div_le_div_of_nonneg_right hlo' hs.le
      · rw [← add_div, ← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right hhi hs.le
    have h1 := hev.mono fun s hs => hs.1
    have h2 := hev.mono fun s hs => hs.2
    constructor
    · rw [← tlo.limsup_eq]
      exact limsup_le_limsup h1 tlo.isCoboundedUnder_le (thi.isBoundedUnder_le.mono_le h2)
    · rw [← thi.limsup_eq]
      exact limsup_le_limsup h2 (tlo.isBoundedUnder_ge.mono_ge h1).isCoboundedUnder_le
        thi.isBoundedUnder_le
  obtain ⟨⟨a₀, ha₀⟩, hleast⟩ := isLeast_orbitNorm hS hA hU'
  rw [← orbitNorm_sliceRay hT ho hA' hU.2.1]
  have hlow : ∀ a : Fin r → ℝ, c * orbitNorm o A (sliceRay U hU.2.1) ≤
      limsup (fun s : ℝ => sInf {c | ∃ u : D.Pot,
        D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop := fun a =>
    (mul_le_mul_of_nonneg_left (hleast ⟨-a, rfl⟩) hc.le).trans (key a).1
  unfold reducedJ
  refine ⟨le_ciInf hlow, ?_⟩
  refine (ciInf_le ⟨_, by rintro _ ⟨a, rfl⟩; exact hlow a⟩ (-a₀)).trans ?_
  have h := (key (-a₀)).2
  simp only [neg_neg] at h
  rw [← ha₀]
  exact h

end Slice

end KahlerTorus

end WeightedYTD
