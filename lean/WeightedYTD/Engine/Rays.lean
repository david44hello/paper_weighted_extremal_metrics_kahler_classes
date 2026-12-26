/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Engine.Defs

/-!
# The orbit norm at infinity and radial slopes

Lemma 1.3 and the lower semicontinuity of radial slopes, for abstract segments.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace WeightedYTD

variable {X : Type*} [MetricSpace X] {Seg : (ℝ → X) → Prop} {o : X}

private lemma tendsto_limsup_of_mono {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {f : ℝ → α}
    (hf : ∀ s t, 0 < s → s ≤ t → f s ≤ f t) (hB : ∃ B, ∀ s, 0 < s → f s ≤ B) :
    Tendsto f atTop (𝓝 (limsup f atTop)) := by
  obtain ⟨B, hB⟩ := hB
  have hpos : ∀ s : ℝ, 0 < max s 1 := fun s => lt_max_of_lt_right one_pos
  have hmono : Monotone fun s : ℝ => f (max s 1) := fun s t hst =>
    hf _ _ (hpos s) (max_le_max_right 1 hst)
  have hbdd : BddAbove (range fun s : ℝ => f (max s 1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hB _ (hpos s)
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hlim' : Tendsto f atTop (𝓝 (⨆ s : ℝ, f (max s 1))) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [max_eq_left hs]
  rwa [hlim'.limsup_eq]

private lemma le_limsup_of_mono {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {f : ℝ → α}
    (hf : ∀ s t, 0 < s → s ≤ t → f s ≤ f t) (hB : ∃ B, ∀ s, 0 < s → f s ≤ B) {s : ℝ}
    (hs : 0 < s) : f s ≤ limsup f atTop := by
  refine ge_of_tendsto (tendsto_limsup_of_mono hf hB) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact hf s t hs ht

/-- Two rays from the same point: the quotient `d(U_s, W_s) / s` is monotone in `s > 0`. -/
theorem dist_div_mono (hS : SegmentAxioms Seg) {U W : ℝ → X} (hU : IsRayFrom Seg o U)
    (hW : IsRayFrom Seg o W) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    dist (U s) (W s) / s ≤ dist (U t) (W t) / t := by
  have ht : 0 < t := hs.trans_le hst
  have h01 : s / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ht).2 hst⟩
  have hc := (hS.convex _ _ (hU.2 t ht) (hW.2 t ht)).2 (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 h01.2) h01.1 (sub_add_cancel 1 (s / t))
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_mul, one_mul, hU.1, hW.1,
    dist_self] at hc
  rw [div_mul_cancel₀ s ht.ne'] at hc
  rw [div_le_iff₀ hs]
  calc dist (U s) (W s) ≤ s / t * dist (U t) (W t) := hc
    _ = dist (U t) (W t) / t * s := by ring

/-- A ray has constant speed `d(o, U_1)`. -/
theorem IsRayFrom.dist_eq (hS : SegmentAxioms Seg) {U : ℝ → X} (hU : IsRayFrom Seg o U)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : dist (U s) (U t) = |s - t| * dist o (U 1) := by
  have key : ∀ S : ℝ, 0 < S → ∀ s ∈ Icc (0 : ℝ) S, ∀ t ∈ Icc (0 : ℝ) S,
      dist (U s) (U t) = |s - t| / S * dist o (U S) := by
    intro S hS0 s hs t ht
    have h := hS.speed _ (hU.2 S hS0) (s / S) ⟨div_nonneg hs.1 hS0.le, (div_le_one hS0).2 hs.2⟩
      (t / S) ⟨div_nonneg ht.1 hS0.le, (div_le_one hS0).2 ht.2⟩
    simp only [div_mul_cancel₀ _ hS0.ne', zero_mul, one_mul, hU.1] at h
    rw [h, ← sub_div, abs_div, abs_of_pos hS0]
  have hS1 : (1 : ℝ) ≤ max (max s t) 1 := le_max_right _ _
  have hSpos : 0 < max (max s t) 1 := one_pos.trans_le hS1
  have h1 := key _ hSpos 0 ⟨le_rfl, hSpos.le⟩ 1 ⟨zero_le_one, hS1⟩
  rw [hU.1, zero_sub, abs_neg, abs_one] at h1
  rw [key _ hSpos s ⟨hs, (le_max_left _ _).trans (le_max_left _ _)⟩ t
    ⟨ht, (le_max_right _ _).trans (le_max_left _ _)⟩, h1]
  ring

private lemma dist_div_bdd (hS : SegmentAxioms Seg) {U W : ℝ → X} (hU : IsRayFrom Seg o U)
    (hW : IsRayFrom Seg o W) :
    ∃ B, ∀ s : ℝ, 0 < s → dist (U s) (W s) / s ≤ B := by
  refine ⟨dist o (U 1) + dist o (W 1), fun s hs => ?_⟩
  have h1 := hU.dist_eq hS hs.le le_rfl
  have h2 := hW.dist_eq hS le_rfl hs.le
  rw [hU.1, sub_zero, abs_of_pos hs] at h1
  rw [hW.1, zero_sub, abs_neg, abs_of_pos hs] at h2
  rw [div_le_iff₀ hs]
  have := dist_triangle (U s) o (W s)
  rw [h1, h2] at this
  linarith

/-- The chordal distance is a limit. -/
theorem tendsto_chordal (hS : SegmentAxioms Seg) {U W : ℝ → X} (hU : IsRayFrom Seg o U)
    (hW : IsRayFrom Seg o W) :
    Tendsto (fun s : ℝ => dist (U s) (W s) / s) atTop (𝓝 (chordal U W)) := by
  exact tendsto_limsup_of_mono (fun s t hs hst => dist_div_mono hS hU hW hs hst)
    (dist_div_bdd hS hU hW)

/-- The chordal distance controls the distance at every time. -/
theorem dist_le_mul_chordal (hS : SegmentAxioms Seg) {U W : ℝ → X} (hU : IsRayFrom Seg o U)
    (hW : IsRayFrom Seg o W) {s : ℝ} (hs : 0 ≤ s) : dist (U s) (W s) ≤ s * chordal U W := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [hU.1, hW.1]
  · have h : dist (U s) (W s) / s ≤ chordal U W :=
      le_limsup_of_mono (f := fun s : ℝ => dist (U s) (W s) / s)
        (fun s t hs hst => dist_div_mono hS hU hW hs hst) (dist_div_bdd hS hU hW) hs
    rwa [div_le_iff₀ hs, mul_comm] at h

/-- A linear change of time multiplies the chordal distance by the same factor. -/
theorem chordal_comp_mul (hS : SegmentAxioms Seg) {U W : ℝ → X} (hU : IsRayFrom Seg o U)
    (hW : IsRayFrom Seg o W) {c : ℝ} (hc : 0 < c) :
    chordal (fun s => U (c * s)) (fun s => W (c * s)) = c * chordal U W := by
  have h1 : Tendsto (fun s : ℝ => c * s) atTop atTop := tendsto_id.const_mul_atTop hc
  have h2 := ((tendsto_chordal hS hU hW).comp h1).const_mul c
  refine Tendsto.limsup_eq (h2.congr fun s => ?_)
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hc.ne']

/-- A ray with a linear change of time is a ray. -/
theorem IsRayFrom.comp_mul (hS : SegmentAxioms Seg) {U : ℝ → X} (hU : IsRayFrom Seg o U)
    {c : ℝ} (hc : 0 < c) : IsRayFrom Seg o fun s => U (c * s) := by
  refine ⟨by simp [hU.1], fun S hS0 => ?_⟩
  have h := hU.2 (c * S) (mul_pos hc hS0)
  have he : (fun t : ℝ => U (c * (t * S))) = fun t => U (t * (c * S)) := by
    funext t
    congr 1
    ring
  rw [he]
  exact h

/-- A pointwise limit of segments on `[0, 1]` is a segment. -/
theorem SegmentAxioms.of_tendsto (hS : SegmentAxioms Seg) {γ : ℕ → ℝ → X} {σ : ℝ → X}
    (hγ : ∀ j, Seg (γ j)) (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun j => γ j t) atTop (𝓝 (σ t))) :
    Seg σ := by
  obtain ⟨τ, hτ, h0, h1⟩ := hS.exists_seg (σ 0) (σ 1)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine hS.congr τ σ hτ fun t ht => ?_
  have hle : ∀ j, dist (γ j t) (τ t) ≤
      (1 - t) * dist (γ j 0) (σ 0) + t * dist (γ j 1) (σ 1) := by
    intro j
    have hc := (hS.convex _ _ (hγ j) hτ).2 m0 m1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] using hc
  have l1 : Tendsto (fun j => dist (γ j t) (τ t)) atTop (𝓝 (dist (σ t) (τ t))) :=
    (hlim t ht).dist tendsto_const_nhds
  have l2 : Tendsto (fun j => (1 - t) * dist (γ j 0) (σ 0) + t * dist (γ j 1) (σ 1)) atTop
      (𝓝 ((1 - t) * dist (σ 0) (σ 0) + t * dist (σ 1) (σ 1))) :=
    (((hlim 0 m0).dist tendsto_const_nhds).const_mul _).add
      (((hlim 1 m1).dist tendsto_const_nhds).const_mul _)
  have h := le_of_tendsto_of_tendsto' l1 l2 hle
  rw [dist_self, dist_self, mul_zero, mul_zero, add_zero] at h
  exact (dist_le_zero.1 h).symm

section Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : V → X → X}

/-- The orbit direction `ξ` gives a ray. -/
theorem OrbitAction.isRayFrom (hS : SegmentAxioms Seg) (hA : OrbitAction Seg o A) (ξ : V) :
    IsRayFrom Seg o fun s => A (s • ξ) o := by
  refine ⟨by simp only [zero_smul, hA.zero], fun S _ => ?_⟩
  simpa only [mul_smul] using hA.orbit_seg (S • ξ)

omit [FiniteDimensional ℝ V] in
private lemma orbit_dist (hA : OrbitAxioms Seg o A) (ξ η : V) :
    dist (A ξ o) (A η o) = dist (A (ξ - η) o) o := by
  have h : A ξ o = A η (A (ξ - η) o) := by rw [← hA.add, add_sub_cancel]
  rw [h, (hA.isometry η).dist_eq]

omit [FiniteDimensional ℝ V] in
private lemma orbit_neg (hA : OrbitAxioms Seg o A) (ξ : V) :
    dist (A (-ξ) o) o = dist (A ξ o) o := by
  have h := orbit_dist hA 0 ξ
  rw [zero_sub, hA.zero, dist_comm] at h
  exact h.symm

private lemma orbit_smul_nonneg (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) (ξ : V)
    {s : ℝ} (hs : 0 ≤ s) : dist (A (s • ξ) o) o = s * dist (A ξ o) o := by
  have h := (hA.isRayFrom hS ξ).dist_eq hS hs le_rfl
  simp only [zero_smul, hA.zero, one_smul, sub_zero, abs_of_nonneg hs] at h
  rw [h, dist_comm o]

private lemma orbit_smul (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) (s : ℝ) (ξ : V) :
    dist (A (s • ξ) o) o = |s| * dist (A ξ o) o := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, orbit_smul_nonneg hS hA ξ hs]
  · rw [abs_of_nonpos hs, ← orbit_smul_nonneg hS hA ξ (neg_nonneg.2 hs), neg_smul,
      orbit_neg hA]

omit [FiniteDimensional ℝ V] in
private lemma orbit_add_le (hA : OrbitAxioms Seg o A) (ξ η : V) :
    dist (A (ξ + η) o) o ≤ dist (A ξ o) o + dist (A η o) o := by
  have h := orbit_dist hA (ξ + η) η
  rw [add_sub_cancel_right] at h
  rw [← h]
  exact dist_triangle _ _ _

private lemma continuous_orbit_dist (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) :
    Continuous fun ξ : V => dist (A ξ o) o := by
  let p : Seminorm ℝ V := Seminorm.of (fun ξ : V => dist (A ξ o) o) (orbit_add_le hA)
    fun s ξ => by rw [orbit_smul hS hA, Real.norm_eq_abs]
  have h := p.convexOn.continuousOn isOpen_univ
  exact continuousOn_univ.1 h

private lemma continuous_orbit (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) :
    Continuous fun ξ : V => A ξ o := by
  refine continuous_iff_continuousAt.2 fun ξ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun η : V => dist (A (η - ξ) o) o) (𝓝 ξ) (𝓝 (dist (A (ξ - ξ) o) o)) :=
    ((continuous_orbit_dist hS hA).comp (continuous_id.sub continuous_const)).tendsto ξ
  rw [sub_self, hA.zero, dist_self] at h
  exact h.congr fun η => (orbit_dist hA η ξ).symm

private lemma exists_orbit_bound (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : V, c * ‖ξ‖ ≤ dist (A ξ o) o := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨1, one_pos, fun ξ => ?_⟩
    rw [Subsingleton.elim ξ 0, norm_zero, mul_zero]
    exact dist_nonneg
  · obtain ⟨η, hη, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) (continuous_orbit_dist hS hA).continuousOn
    have hη1 : ‖η‖ = 1 := by simpa using hη
    refine ⟨dist (A η o) o, dist_pos.2 fun h => ?_, fun ξ => ?_⟩
    · rw [hA.free η h, norm_zero] at hη1
      exact zero_ne_one hη1
    · rcases eq_or_ne ξ 0 with rfl | hξ
      · rw [norm_zero, mul_zero]
        exact dist_nonneg
      · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
        have hmem : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : V) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        have h : dist (A η o) o ≤ dist (A (‖ξ‖⁻¹ • ξ) o) o := hmin hmem
        rw [orbit_smul hS hA, abs_of_pos (inv_pos.2 hn)] at h
        calc dist (A η o) o * ‖ξ‖ ≤ ‖ξ‖⁻¹ * dist (A ξ o) o * ‖ξ‖ :=
              mul_le_mul_of_nonneg_right h hn.le
          _ = dist (A ξ o) o := by field_simp

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma orbitDist_bdd (A : V → X → X) (x : X) :
    BddBelow (range fun ξ : V => dist (A ξ o) x) :=
  ⟨0, by rintro _ ⟨ξ, rfl⟩; exact dist_nonneg⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma orbitDist_le (A : V → X → X) (x : X) (ξ : V) :
    orbitDist o A x ≤ dist (A ξ o) x :=
  ciInf_le (orbitDist_bdd A x) ξ

/-- The distance to the orbit is attained. -/
theorem exists_orbitDist_eq (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) (x : X) :
    ∃ ξ : V, orbitDist o A x = dist (A ξ o) x := by
  obtain ⟨c, hc, hbound⟩ := exists_orbit_bound hS hA
  have hcont : Continuous fun ξ : V => dist (A ξ o) x :=
    (continuous_orbit hS hA).dist continuous_const
  have hlim : Tendsto (fun ξ : V => dist (A ξ o) x) (cocompact V) atTop := by
    have h1 : Tendsto (fun ξ : V => c * ‖ξ‖ + -dist x o) (cocompact V) atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_norm_cocompact_atTop).const_mul_atTop hc)
    refine tendsto_atTop_mono (fun ξ => ?_) h1
    have := dist_triangle (A ξ o) x o
    linarith [hbound ξ]
  obtain ⟨ξ, hξ⟩ := hcont.exists_forall_le hlim
  exact ⟨ξ, le_antisymm (orbitDist_le A x ξ) (le_ciInf hξ)⟩

/-- The distance to the orbit is `1`-Lipschitz. -/
theorem abs_orbitDist_sub_le (A : V → X → X) (x y : X) :
    |orbitDist o A x - orbitDist o A y| ≤ dist x y := by
  have key : ∀ x y : X, orbitDist o A x - dist x y ≤ orbitDist o A y := by
    intro x y
    refine le_ciInf fun ξ => ?_
    have h1 := orbitDist_le (o := o) A x ξ
    have h2 := dist_triangle_right (A ξ o) x y
    linarith
  rw [abs_sub_le_iff]
  have h1 := key x y
  have h2 := key y x
  rw [dist_comm y x] at h2
  constructor <;> linarith

/-- The distance to the orbit does not change under the action. -/
theorem orbitDist_smul (hA : OrbitAxioms Seg o A) (ξ : V) (x : X) :
    orbitDist o A (A ξ x) = orbitDist o A x := by
  have h : ∀ η : V, dist (A η o) (A ξ x) = dist (A (η - ξ) o) x := by
    intro η
    have h' : A η o = A ξ (A (η - ξ) o) := by rw [← hA.add, add_sub_cancel]
    rw [h', (hA.isometry ξ).dist_eq]
  unfold orbitDist
  simp only [h]
  exact (Equiv.subRight ξ).surjective.iInf_comp fun η : V => dist (A η o) x

private lemma orbitDist_div_mono (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    orbitDist o A (U s) / s ≤ orbitDist o A (U t) / t := by
  have ht : 0 < t := hs.trans_le hst
  obtain ⟨ξ, hξ⟩ := exists_orbitDist_eq hS hA (U t)
  have h := dist_div_mono hS (hA.isRayFrom hS (t⁻¹ • ξ)) hU hs hst
  simp only [smul_inv_smul₀ ht.ne'] at h
  rw [hξ]
  exact (div_le_div_of_nonneg_right (orbitDist_le A (U s) _) hs.le).trans h

omit [FiniteDimensional ℝ V] in
private lemma orbitDist_div_bdd (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) : ∃ B, ∀ s : ℝ, 0 < s → orbitDist o A (U s) / s ≤ B := by
  refine ⟨dist o (U 1), fun s hs => ?_⟩
  have h := orbitDist_le (o := o) A (U s) 0
  have h1 := hU.dist_eq hS le_rfl hs.le
  rw [hU.1, zero_sub, abs_neg, abs_of_pos hs] at h1
  rw [hA.zero, h1] at h
  rw [div_le_iff₀ hs]
  linarith

/-- **Lemma 1.3, the limit.** -/
theorem tendsto_orbitNorm (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) :
    Tendsto (fun s : ℝ => orbitDist o A (U s) / s) atTop (𝓝 (orbitNorm o A U)) := by
  exact tendsto_limsup_of_mono (fun s t hs hst => orbitDist_div_mono hS hA hU hs hst)
    (orbitDist_div_bdd hS hA hU)

/-- **Lemma 1.3, the minimum over the orbit directions.** -/
theorem isLeast_orbitNorm (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) :
    IsLeast (range fun ξ : V => chordal U fun s => A (s • ξ) o) (orbitNorm o A U) := by
  constructor
  · obtain ⟨c, hc, hbound⟩ := exists_orbit_bound hS hA
    have hex : ∀ n : ℕ, ∃ ξ : V,
        orbitDist o A (U ((n : ℝ) + 1)) = dist (A (((n : ℝ) + 1) • ξ) o) (U ((n : ℝ) + 1)) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨ξ, hξ⟩ := exists_orbitDist_eq hS hA (U ((n : ℝ) + 1))
      exact ⟨((n : ℝ) + 1)⁻¹ • ξ, by rw [smul_inv_smul₀ hn.ne', hξ]⟩
    choose ξ hξ using hex
    have hball : ∀ n, ξ n ∈ Metric.closedBall (0 : V) (2 * dist o (U 1) / c) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
      have h1 := hU.dist_eq hS le_rfl hn.le
      rw [hU.1, zero_sub, abs_neg, abs_of_pos hn] at h1
      have h2 := orbitDist_le (o := o) A (U ((n : ℝ) + 1)) 0
      rw [hA.zero, hξ n, h1] at h2
      have h3 := dist_triangle_right (A (((n : ℝ) + 1) • ξ n) o) o (U ((n : ℝ) + 1))
      rw [orbit_smul_nonneg hS hA _ hn.le, h1] at h3
      have h4 : ((n : ℝ) + 1) * dist (A (ξ n) o) o ≤ ((n : ℝ) + 1) * (2 * dist o (U 1)) := by
        linarith
      have h5 := le_of_mul_le_mul_left h4 hn
      linarith [hbound (ξ n)]
    obtain ⟨η, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : V) _).tendsto_subseq hball
    refine ⟨η, le_antisymm ?_ ?_⟩
    · refine le_of_tendsto (tendsto_chordal hS hU (hA.isRayFrom hS η)) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hcont : Continuous fun ζ : V => dist (U r) (A (r • ζ) o) / r :=
        (continuous_const.dist
          ((continuous_orbit hS hA).comp (continuous_const_smul r))).div_const r
      refine le_of_tendsto ((hcont.tendsto η).comp hlim) ?_
      have hev : ∀ᶠ k in atTop, r ≤ (φ k : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop r
      filter_upwards [hev] with k hk
      have hk1 : r ≤ (φ k : ℝ) + 1 := by linarith
      have h1 := dist_div_mono hS hU (hA.isRayFrom hS (ξ (φ k))) hr hk1
      have h2 : orbitDist o A (U ((φ k : ℝ) + 1)) / ((φ k : ℝ) + 1) ≤ orbitNorm o A U :=
        le_limsup_of_mono (f := fun s : ℝ => orbitDist o A (U s) / s)
          (fun s t hs hst => orbitDist_div_mono hS hA hU hs hst)
          (orbitDist_div_bdd hS hA hU) (hr.trans_le hk1)
      rw [hξ, dist_comm] at h2
      exact h1.trans h2
    · refine le_of_tendsto_of_tendsto (tendsto_orbitNorm hS hA hU)
        (tendsto_chordal hS hU (hA.isRayFrom hS η)) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [dist_comm (U s)]
      exact div_le_div_of_nonneg_right (orbitDist_le A (U s) _) hs.le
  · rintro _ ⟨η, rfl⟩
    refine le_of_tendsto_of_tendsto (tendsto_orbitNorm hS hA hU)
      (tendsto_chordal hS hU (hA.isRayFrom hS η)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [dist_comm (U s)]
    exact div_le_div_of_nonneg_right (orbitDist_le A (U s) _) hs.le

/-- **Lemma 1.3, the Lipschitz bound.** -/
theorem abs_orbitNorm_sub_le (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) {U W : ℝ → X}
    (hU : IsRayFrom Seg o U) (hW : IsRayFrom Seg o W) :
    |orbitNorm o A U - orbitNorm o A W| ≤ chordal U W := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_orbitNorm hS hA hU).sub (tendsto_orbitNorm hS hA hW)).abs
    (tendsto_chordal hS hU hW) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [← sub_div, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (abs_orbitDist_sub_le A (U s) (W s)) hs.le

/-- The orbit norm is homogeneous under a linear change of time. -/
theorem orbitNorm_comp_mul (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) {c : ℝ} (hc : 0 < c) :
    orbitNorm o A (fun s => U (c * s)) = c * orbitNorm o A U := by
  have h1 : Tendsto (fun s : ℝ => c * s) atTop atTop := tendsto_id.const_mul_atTop hc
  have h2 := ((tendsto_orbitNorm hS hA hU).comp h1).const_mul c
  refine Tendsto.limsup_eq (h2.congr fun s => ?_)
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hc.ne']

end Orbit

section Energy

variable {F : X → EReal}

/-- Along a ray the quotient `F(U_s) / s` is monotone in `s > 0`. -/
theorem EnergyAxioms.div_mono (hF : EnergyAxioms Seg o F) {U : ℝ → X} (hU : IsRayFrom Seg o U)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    F (U s) / (s : EReal) ≤ F (U t) / (t : EReal) := by
  have ht : 0 < t := hs.trans_le hst
  have h01 : s / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ht).2 hst⟩
  have hc := hF.convex _ (hU.2 t ht) (s / t) h01
  simp only [div_mul_cancel₀ s ht.ne', zero_mul, one_mul, hU.1, hF.zero, mul_zero,
    zero_add] at hc
  have hs' : (0 : EReal) < (s : EReal) := EReal.coe_pos.2 hs
  have ht' : (0 : EReal) < (t : EReal) := EReal.coe_pos.2 ht
  rw [EReal.div_le_iff_le_mul hs' (EReal.coe_ne_top s)]
  rw [EReal.mul_div, ← EReal.mul_div_right, ← EReal.coe_div]
  exact hc

omit [MetricSpace X] in
private lemma radial_bdd (F : X → EReal) (U : ℝ → X) :
    ∃ B : EReal, ∀ s : ℝ, 0 < s → F (U s) / (s : EReal) ≤ B :=
  ⟨⊤, fun _ _ => le_top⟩

/-- The radial slope is a limit. -/
theorem EnergyAxioms.tendsto_radial (hF : EnergyAxioms Seg o F) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) :
    Tendsto (fun s : ℝ => F (U s) / (s : EReal)) atTop (𝓝 (radial F U)) := by
  exact tendsto_limsup_of_mono (fun s t hs hst => hF.div_mono hU hs hst) (radial_bdd F U)

/-- The radial slope is the supremum of the quotients. -/
theorem EnergyAxioms.div_le_radial (hF : EnergyAxioms Seg o F) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) {s : ℝ} (hs : 0 < s) : F (U s) / (s : EReal) ≤ radial F U := by
  exact le_limsup_of_mono (f := fun s : ℝ => F (U s) / (s : EReal))
    (fun s t hs hst => hF.div_mono hU hs hst) (radial_bdd F U) hs

/-- The radial slope is never `-∞`. -/
theorem EnergyAxioms.radial_ne_bot (hF : EnergyAxioms Seg o F) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) : radial F U ≠ ⊥ := by
  intro h
  have h1 := hF.div_le_radial hU one_pos
  rw [h, le_bot_iff, EReal.div_eq_iff (EReal.coe_ne_bot 1) (EReal.coe_ne_top 1)
    (EReal.coe_pos.2 one_pos).ne', EReal.coe_one, mul_one] at h1
  exact hF.ne_bot _ h1

/-- The radial slope is homogeneous under a linear change of time. -/
theorem EnergyAxioms.radial_comp_mul (hF : EnergyAxioms Seg o F) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) {c : ℝ} (hc : 0 < c) :
    radial F (fun s => U (c * s)) = (c : EReal) * radial F U := by
  have h1 : Tendsto (fun s : ℝ => c * s) atTop atTop := tendsto_id.const_mul_atTop hc
  have hc' : (c : EReal) ≠ 0 := (EReal.coe_pos.2 hc).ne'
  have h2 := EReal.Tendsto.const_mul (a := (c : EReal)) ((hF.tendsto_radial hU).comp h1)
    (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))
  refine Tendsto.limsup_eq (h2.congr fun s => ?_)
  simp only [Function.comp_apply]
  rw [EReal.mul_div, EReal.coe_mul, mul_comm (c : EReal), mul_comm (c : EReal),
    EReal.mul_div_mul_cancel (EReal.coe_ne_bot c) (EReal.coe_ne_top c) hc']

/-- The radial slope is lower semicontinuous for the chordal distance. -/
theorem EnergyAxioms.radial_le_liminf (hS : SegmentAxioms Seg) (hF : EnergyAxioms Seg o F)
    {U : ℝ → X} {W : ℕ → ℝ → X} (hU : IsRayFrom Seg o U) (hW : ∀ j, IsRayFrom Seg o (W j))
    (hlim : Tendsto (fun j => chordal (W j) U) atTop (𝓝 0)) :
    radial F U ≤ liminf (fun j => radial F (W j)) atTop := by
  refine le_of_forall_lt fun y hy => ?_
  obtain ⟨z, hyz, hz⟩ := exists_between hy
  refine hyz.trans_le ?_
  obtain ⟨s, hs, hs0⟩ := (((hF.tendsto_radial hU).eventually (lt_mem_nhds hz)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hs' : (0 : EReal) < (s : EReal) := EReal.coe_pos.2 hs0
  rw [EReal.lt_div_iff hs' (EReal.coe_ne_top s)] at hs
  have hW' : Tendsto (fun j => W j s) atTop (𝓝 (U s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun j => dist_le_mul_chordal hS (hW j) hU hs0.le) ?_
    simpa using hlim.const_mul s
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hW'.eventually (hF.lsc (U s) _ hs)] with j hj
  exact ((EReal.lt_div_iff hs' (EReal.coe_ne_top s)).2 hj).le.trans (hF.div_le_radial (hW j) hs0)

end Energy

end WeightedYTD
