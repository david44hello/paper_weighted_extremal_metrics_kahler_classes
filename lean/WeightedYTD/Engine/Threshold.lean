/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Engine.Rays

/-!
# Complementary energies and the coercivity threshold

The abstract content of Proposition 5.2 and of the threshold formula (1.4).
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace WeightedYTD

variable {X : Type*} [MetricSpace X] {Seg : (ℝ → X) → Prop} {o : X}

/-- A lower semicontinuous function is at most the limit of upper bounds along a convergent
family. -/
private theorem le_of_lsc {ι : Type*} {l : Filter ι} [NeBot l] {F : X → EReal}
    (hF : LowerSemicontinuous F) {x : ι → X} {y : X} (hx : Tendsto x l (𝓝 y)) {v : ι → EReal}
    {c : EReal} (hv : Tendsto v l (𝓝 c)) (hle : ∀ᶠ i in l, F (x i) ≤ v i) : F y ≤ c := by
  refine le_of_forall_lt fun e he => ?_
  obtain ⟨e', he', he''⟩ := exists_between he
  refine he'.trans_le (ge_of_tendsto hv ?_)
  filter_upwards [hx.eventually (hF y e' he''), hle] with i h1 h2 using h1.le.trans h2

/-- Along a segment from `o` the energy is at most the linear interpolation. -/
private theorem energy_seg_le {F : X → EReal} (hF : EnergyAxioms Seg o F) {γ : ℝ → X}
    (hγ : Seg γ) (h0 : γ 0 = o) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    F (γ t) ≤ (t : EReal) * F (γ 1) := by
  have h := hF.convex γ hγ t ht
  rwa [h0, hF.zero, mul_zero, zero_add] at h

/-- The slopes of complementary energies are additive. -/
private theorem radial_add {F₀ F₁ F₂ : X → EReal} {b : ℝ} (hb : 0 < b)
    (h₀ : EnergyAxioms Seg o F₀) (h₁ : EnergyAxioms Seg o F₁) (h₂ : EnergyAxioms Seg o F₂)
    (hadd : ∀ x, (b : EReal) * F₀ x = F₁ x + F₂ x) {U : ℝ → X} (hU : IsRayFrom Seg o U) :
    (b : EReal) * radial F₀ U = radial F₁ U + radial F₂ U := by
  have hb' : (b : EReal) ≠ 0 := by exact_mod_cast hb.ne'
  have t0 : Tendsto (fun s : ℝ => (b : EReal) * (F₀ (U s) / (s : EReal))) atTop
      (𝓝 ((b : EReal) * radial F₀ U)) :=
    EReal.Tendsto.const_mul (h₀.tendsto_radial hU) (Or.inl (EReal.coe_ne_bot b))
      (Or.inl (EReal.coe_ne_top b))
  have t12 : Tendsto (fun s : ℝ => F₁ (U s) / (s : EReal) + F₂ (U s) / (s : EReal)) atTop
      (𝓝 (radial F₁ U + radial F₂ U)) :=
    (EReal.continuousAt_add (p := (radial F₁ U, radial F₂ U)) (Or.inr (h₂.radial_ne_bot hU))
      (Or.inl (h₁.radial_ne_bot hU))).tendsto.comp
      ((h₁.tendsto_radial hU).prodMk_nhds (h₂.tendsto_radial hU))
  refine tendsto_nhds_unique t0 (t12.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs' : (0 : EReal) ≤ (s : EReal) := by exact_mod_cast hs.le
  rw [EReal.mul_div, hadd, EReal.div_eq_inv_mul, EReal.div_eq_inv_mul, EReal.div_eq_inv_mul,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.inv_nonneg_of_nonneg hs')
      (EReal.inv_lt_top _).ne]

/-- **Two lower semicontinuous slopes with a convergent finite sum converge separately.** If
`b F₀ = F₁ + F₂` and the slopes of `F₀` converge along rays that converge to `U`, then the slopes of
`F₁` converge as well. -/
theorem tendsto_radial_of_add (hS : SegmentAxioms Seg) {F₀ F₁ F₂ : X → EReal} {b : ℝ} (hb : 0 < b)
    (h₀ : EnergyAxioms Seg o F₀) (h₁ : EnergyAxioms Seg o F₁) (h₂ : EnergyAxioms Seg o F₂)
    (hadd : ∀ x, (b : EReal) * F₀ x = F₁ x + F₂ x)
    {U : ℝ → X} {W : ℕ → ℝ → X} (hU : IsRayFrom Seg o U) (hW : ∀ j, IsRayFrom Seg o (W j))
    (hlim : Tendsto (fun j => chordal (W j) U) atTop (𝓝 0)) (hfin : radial F₀ U ≠ ⊤)
    (hslope : Tendsto (fun j => radial F₀ (W j)) atTop (𝓝 (radial F₀ U))) :
    Tendsto (fun j => radial F₁ (W j)) atTop (𝓝 (radial F₁ U)) := by
  have hbot₁ := h₁.radial_ne_bot hU
  have hbot₂ := h₂.radial_ne_bot hU
  have hsum := radial_add hb h₀ h₁ h₂ hadd hU
  have hne : radial F₁ U + radial F₂ U ≠ ⊤ := by
    rw [← hsum]
    lift radial F₀ U to ℝ using ⟨hfin, h₀.radial_ne_bot hU⟩ with r
    exact_mod_cast EReal.coe_ne_top (b * r)
  have htop₂ : radial F₂ U ≠ ⊤ := fun h => hne (by rw [h, EReal.add_top_of_ne_bot hbot₁])
  have t : Tendsto (fun j => radial F₁ (W j) + radial F₂ (W j)) atTop
      (𝓝 (radial F₁ U + radial F₂ U)) := by
    rw [← hsum]
    refine (EReal.Tendsto.const_mul hslope (Or.inl (EReal.coe_ne_bot b))
      (Or.inl (EReal.coe_ne_top b))).congr fun j => ?_
    exact radial_add hb h₀ h₁ h₂ hadd (hW j)
  have l₁ := h₁.radial_le_liminf hS hU hW hlim
  have l₂ := h₂.radial_le_liminf hS hU hW hlim
  refine tendsto_of_le_liminf_of_limsup_le l₁ ?_
  have h3 : limsup (fun j => radial F₁ (W j)) atTop + radial F₂ U ≤
      radial F₁ U + radial F₂ U := by
    refine (add_le_add le_rfl l₂).trans (EReal.le_limsup_add.trans (le_of_eq ?_))
    exact t.limsup_eq
  lift radial F₂ U to ℝ using ⟨htop₂, hbot₂⟩ with r₂
  have h4 := EReal.sub_le_sub h3 (le_refl (r₂ : EReal))
  rwa [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at h4

/-- One inequality for a curve at bounded distance from a ray. -/
private theorem radial_le_of_close (hS : SegmentAxioms Seg) {F : X → EReal}
    (hF : EnergyAxioms Seg o F) {U P : ℝ → X} (hU : IsRayFrom Seg o U) {K d : ℝ}
    (hclose : ∀ s, 0 ≤ s → dist (U s) (P s) ≤ K)
    (hP : Tendsto (fun s : ℝ => F (P s) / (s : EReal)) atTop (𝓝 (d : EReal))) :
    radial F U ≤ d := by
  refine le_of_tendsto (hF.tendsto_radial hU) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht' : (0 : EReal) < (t : EReal) := by exact_mod_cast ht
  rw [EReal.div_le_iff_le_mul ht' (EReal.coe_ne_top t)]
  choose σ hσ hσ0 hσ1 using fun s : ℝ => hS.exists_seg o (P s)
  have hmem : ∀ s, t ≤ s → t / s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg ht.le (ht.le.trans hs), div_le_one_of_le₀ hs (ht.le.trans hs)⟩
  have hx : Tendsto (fun s : ℝ => σ s (t / s)) atTop (𝓝 (U t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hz : Tendsto (fun s : ℝ => t / s * K) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun s : ℝ => t / s) atTop
        (𝓝 0)).mul_const K
    refine squeeze_zero' (Eventually.of_forall fun s => dist_nonneg) ?_ hz
    filter_upwards [eventually_ge_atTop t] with s hs
    have hs0 : 0 < s := ht.trans_le hs
    have hm := hmem s hs
    have hc := (hS.convex (σ s) _ (hσ s) (hU.2 s hs0)).2 (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hm.2) hm.1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_mul, one_mul, hσ0, hσ1, hU.1,
      dist_self, div_mul_cancel₀ t hs0.ne'] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hm.1)
    rw [dist_comm]
    exact hclose s hs0.le
  have hv : Tendsto (fun s : ℝ => (t : EReal) * (F (P s) / (s : EReal))) atTop
      (𝓝 ((t : EReal) * d)) :=
    EReal.Tendsto.const_mul hP (Or.inl (EReal.coe_ne_bot t)) (Or.inl (EReal.coe_ne_top t))
  refine le_of_lsc hF.lsc hx hv ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  have h := energy_seg_le hF (hσ s) (hσ0 s) (hmem s hs)
  rwa [hσ1, EReal.coe_div, EReal.mul_div_right, ← EReal.mul_div] at h

/-- **Slopes of a compatible ray that is not a geodesic.** Let `P` stay at bounded distance from the
ray `U`. If the slopes of `F₀` along `P` and `U` agree and the slopes of `F₁`, `F₂` along `P` are
the real numbers `d₁`, `d₂`, then `F₁` has slope `d₁` along `U`. -/
theorem radial_eq_of_compatible (hS : SegmentAxioms Seg) {F₀ F₁ F₂ : X → EReal} {b : ℝ}
    (hb : 0 < b) (h₀ : EnergyAxioms Seg o F₀) (h₁ : EnergyAxioms Seg o F₁)
    (h₂ : EnergyAxioms Seg o F₂) (hadd : ∀ x, (b : EReal) * F₀ x = F₁ x + F₂ x)
    {U P : ℝ → X} (hU : IsRayFrom Seg o U) {K d₀ d₁ d₂ : ℝ}
    (hclose : ∀ s, 0 ≤ s → dist (U s) (P s) ≤ K)
    (hU₀ : radial F₀ U = d₀)
    (hP₁ : Tendsto (fun s : ℝ => F₁ (P s) / (s : EReal)) atTop (𝓝 (d₁ : EReal)))
    (hP₂ : Tendsto (fun s : ℝ => F₂ (P s) / (s : EReal)) atTop (𝓝 (d₂ : EReal)))
    (hsum : b * d₀ = d₁ + d₂) : radial F₁ U = d₁ := by
  have hsum' := radial_add hb h₀ h₁ h₂ hadd hU
  have l₁ := radial_le_of_close hS h₁ hU hclose hP₁
  have l₂ := radial_le_of_close hS h₂ hU hclose hP₂
  rw [hU₀] at hsum'
  lift radial F₁ U to ℝ using ⟨(l₁.trans_lt (EReal.coe_lt_top d₁)).ne, h₁.radial_ne_bot hU⟩ with r₁
  lift radial F₂ U to ℝ using ⟨(l₂.trans_lt (EReal.coe_lt_top d₂)).ne, h₂.radial_ne_bot hU⟩ with r₂
  norm_cast at hsum' l₁ l₂ ⊢
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : V → X → X} {F : X → EReal}

/-- An affine lower bound passes to the slopes. -/
theorem mul_orbitNorm_le_radial (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A)
    (hF : EnergyAxioms Seg o F) {lam C : ℝ}
    (hbound : ∀ x, ((lam * orbitDist o A x - C : ℝ) : EReal) ≤ F x) {U : ℝ → X}
    (hU : IsRayFrom Seg o U) : ((lam * orbitNorm o A U : ℝ) : EReal) ≤ radial F U := by
  have t1 : Tendsto (fun s : ℝ => lam * (orbitDist o A (U s) / s) - C / s) atTop
      (𝓝 (lam * orbitNorm o A U - 0)) :=
    ((tendsto_orbitNorm hS hA hU).const_mul lam).sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at t1
  refine le_of_tendsto_of_tendsto (EReal.tendsto_coe.2 t1) (hF.tendsto_radial hU) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs' : (0 : EReal) ≤ (s : EReal) := by exact_mod_cast hs.le
  have h := EReal.div_le_div_right_of_nonneg hs' (hbound (U s))
  rw [← EReal.coe_div] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

/-- A point can be moved by the action so that `o` is the closest point of the orbit. -/
private theorem exists_minimal_position (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A)
    (x : X) : ∃ ξ : V, dist o (A ξ x) = orbitDist o A x := by
  obtain ⟨ξ, hξ⟩ := exists_orbitDist_eq hS hA x
  refine ⟨-ξ, ?_⟩
  rw [hξ, ← (hA.isometry ξ).dist_eq o (A (-ξ) x), ← hA.add, add_neg_cancel, hA.zero]

omit [FiniteDimensional ℝ V] in
/-- The distance to the orbit is at most the distance to `o`. -/
private theorem orbitDist_le_dist (hA : OrbitAxioms Seg o A) (x : X) :
    orbitDist o A x ≤ dist o x := by
  refine (ciInf_le (f := fun ξ : V => dist (A ξ o) x)
    ⟨0, by rintro _ ⟨ξ, rfl⟩; exact dist_nonneg⟩ 0).trans_eq ?_
  rw [hA.zero]

/-- Some affine lower bound always holds. -/
theorem exists_affine_lower_bound (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A)
    (hF : EnergyAxioms Seg o F) (hinv : ∀ ξ x, F (A ξ x) = F x)
    (hcpt : ∀ R C : ℝ, IsCompact {x | dist o x ≤ R ∧ F x ≤ (C : EReal)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ((-C * orbitDist o A x - C : ℝ) : EReal) ≤ F x := by
  have hne : ({x | dist o x ≤ 1 ∧ F x ≤ ((0 : ℝ) : EReal)}).Nonempty :=
    ⟨o, by simp [hF.zero]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne (hcpt 1 0)
    (hF.lsc.lowerSemicontinuousOn _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) = F x₀ :=
    ⟨(F x₀).toReal, EReal.coe_toReal (hx₀.2.trans_lt (EReal.coe_lt_top 0)).ne (hF.ne_bot x₀)⟩
  have hr0 : r ≤ 0 := by
    have := hx₀.2
    rw [← hr] at this
    exact_mod_cast this
  have hball : ∀ x, dist o x ≤ 1 → (r : EReal) ≤ F x := by
    intro x hx
    rcases le_total (F x) ((0 : ℝ) : EReal) with h | h
    · rw [hr]
      exact hmin ⟨hx, h⟩
    · exact le_trans (by exact_mod_cast hr0) h
  refine ⟨-r, by linarith, fun x => ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_minimal_position hS hA x
  rw [← hinv ξ x, ← hξ]
  set y := A ξ x
  rcases le_or_gt (dist o y) 1 with h1 | h1
  · refine le_trans ?_ (hball y h1)
    have : r * dist o y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr0 dist_nonneg
    exact_mod_cast (by linarith : - -r * dist o y - -r ≤ r)
  · have hR : 0 < dist o y := by linarith
    obtain ⟨σ, hσ, h0, h1'⟩ := hS.exists_seg o y
    have hm : (dist o y)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 hR.le, inv_le_one_of_one_le₀ h1.le⟩
    have hd : dist o (σ (dist o y)⁻¹) = 1 := by
      have := hS.speed σ hσ 0 (left_mem_Icc.2 zero_le_one) _ hm
      rw [h0, h1', zero_sub, abs_neg, abs_of_pos (inv_pos.2 hR), inv_mul_cancel₀ hR.ne'] at this
      exact this
    have h2 := (hball _ hd.le).trans (energy_seg_le hF hσ h0 hm)
    rw [h1', EReal.coe_inv, ← EReal.div_eq_inv_mul,
      EReal.le_div_iff_mul_le (by exact_mod_cast hR) (EReal.coe_ne_top _)] at h2
    refine le_trans ?_ h2
    exact_mod_cast (by linarith : - -r * dist o y - -r ≤ r * dist o y)

/-- A pointwise limit of segments along any filter is a segment. -/
private theorem seg_of_tendsto (hS : SegmentAxioms Seg) {ι : Type*} {l : Filter ι} [NeBot l]
    {γ : ι → ℝ → X} {σ : ℝ → X} (hγ : ∀ᶠ j in l, Seg (γ j))
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun j => γ j t) l (𝓝 (σ t))) : Seg σ := by
  obtain ⟨τ, hτ, h0, h1⟩ := hS.exists_seg (σ 0) (σ 1)
  refine hS.congr τ σ hτ fun t ht => ?_
  have hl := (hlim t ht).dist (tendsto_const_nhds (x := τ t))
  have hr := ((hlim 0 (left_mem_Icc.2 zero_le_one)).dist
    (tendsto_const_nhds (x := σ 0))).const_mul (1 - t) |>.add
    (((hlim 1 (right_mem_Icc.2 zero_le_one)).dist (tendsto_const_nhds (x := σ 1))).const_mul t)
  rw [dist_self, dist_self, mul_zero, mul_zero, add_zero] at hr
  have hle : dist (σ t) (τ t) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [hγ] with j hj
    have hc := (hS.convex (γ j) τ hj hτ).2 (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 ht.2) ht.1 (by ring)
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] using hc
  exact (dist_le_zero.1 hle).symm

/-- The threshold is not `-∞`. -/
private theorem threshold_ne_bot (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A)
    (hF : EnergyAxioms Seg o F) (hinv : ∀ ξ x, F (A ξ x) = F x)
    (hcpt : ∀ R C : ℝ, IsCompact {x | dist o x ≤ R ∧ F x ≤ (C : EReal)}) :
    threshold o A F ≠ ⊥ := by
  obtain ⟨C, -, hC⟩ := exists_affine_lower_bound hS hA hF hinv hcpt
  have h : ((-C : ℝ) : EReal) ≤ threshold o A F := le_sSup ⟨-C, C, rfl, hC⟩
  exact ((EReal.bot_lt_coe _).trans_le h).ne'

/-- Points in minimal position, far from `o`, whose energy almost violates the threshold. -/
private theorem exists_almost_minimizing (hS : SegmentAxioms Seg)
    (hA : OrbitAxioms Seg o A) (hF : EnergyAxioms Seg o F) (hinv : ∀ ξ x, F (A ξ x) = F x)
    (hcpt : ∀ R C : ℝ, IsCompact {x | dist o x ≤ R ∧ F x ≤ (C : EReal)}) {S : ℝ}
    (hthr : threshold o A F = S) :
    ∃ y : ℕ → X, (∀ j, orbitDist o A (y j) = dist o (y j)) ∧
      (∀ j : ℕ, F (y j) ≤ (((S + 1 / ((j : ℝ) + 1)) * dist o (y j) : ℝ) : EReal)) ∧
      Tendsto (fun j => dist o (y j)) atTop atTop := by
  have hex : ∀ j : ℕ, ∃ y, orbitDist o A y = dist o y ∧
      F y < (((S + 1 / ((j : ℝ) + 1)) * dist o y - j : ℝ) : EReal) := by
    intro j
    by_contra hcon
    push Not at hcon
    have hmem : ((S + 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ threshold o A F := by
      refine le_sSup ⟨S + 1 / ((j : ℝ) + 1), j, rfl, fun x => ?_⟩
      obtain ⟨ξ, hξ⟩ := exists_minimal_position hS hA x
      have h := hcon (A ξ x) (by rw [orbitDist_smul hA, hξ])
      rwa [hinv, hξ] at h
    rw [hthr, EReal.coe_le_coe_iff] at hmem
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  choose y hy hFy using hex
  refine ⟨y, hy, fun j => (hFy j).le.trans ?_, ?_⟩
  · have : (0 : ℝ) ≤ j := j.cast_nonneg
    exact_mod_cast (by linarith : (S + 1 / ((j : ℝ) + 1)) * dist o (y j) - j ≤
      (S + 1 / ((j : ℝ) + 1)) * dist o (y j))
  · obtain ⟨C, hC0, hC⟩ := exists_affine_lower_bound hS hA hF hinv hcpt
    have hpos : 0 < |S| + 1 + C := by positivity
    have hlow : Tendsto (fun j : ℕ => ((j : ℝ) + -C) / (|S| + 1 + C)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const hpos
    refine tendsto_atTop_mono (fun j => ?_) hlow
    rw [div_le_iff₀ hpos]
    have h := (hC (y j)).trans_lt (hFy j)
    rw [hy, EReal.coe_lt_coe_iff] at h
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have h2 : (S + 1 / ((j : ℝ) + 1)) * dist o (y j) ≤ (|S| + 1) * dist o (y j) :=
      mul_le_mul_of_nonneg_right (add_le_add (le_abs_self S) h1) dist_nonneg
    linarith

/-- On the segment from `o` to a point in minimal position, the distance to the orbit is the
distance to `o`. -/
private theorem orbitDist_seg (hS : SegmentAxioms Seg) (hA : OrbitAxioms Seg o A) {y : X}
    (hy : orbitDist o A y = dist o y) {σ : ℝ → X} (hσ : Seg σ) (h0 : σ 0 = o) (h1 : σ 1 = y)
    (hR : 0 < dist o y) {s : ℝ} (hs : 0 ≤ s) (hsR : s ≤ dist o y) :
    dist o (σ (s / dist o y)) = s ∧ orbitDist o A (σ (s / dist o y)) = s := by
  have hm : s / dist o y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs hR.le, div_le_one_of_le₀ hsR hR.le⟩
  have d0 := hS.speed σ hσ 0 (left_mem_Icc.2 zero_le_one) _ hm
  have d1 := hS.speed σ hσ 1 (right_mem_Icc.2 zero_le_one) _ hm
  rw [h0, h1, zero_sub, abs_neg, abs_of_nonneg hm.1, div_mul_cancel₀ s hR.ne'] at d0
  rw [h0, h1, abs_of_nonneg (sub_nonneg.2 hm.2), sub_mul, one_mul,
    div_mul_cancel₀ s hR.ne'] at d1
  refine ⟨d0, le_antisymm ((orbitDist_le_dist hA _).trans d0.le) ?_⟩
  have h2 := (le_abs_self _).trans (abs_orbitDist_sub_le (o := o) A y (σ (s / dist o y)))
  rw [hy, d1] at h2
  linarith

/-- **The minimizing ray.** A finite threshold is the slope of a ray that moves away from the orbit
with unit speed. -/
theorem exists_minimizing_ray [CompleteSpace X] (hS : SegmentAxioms Seg)
    (hA : OrbitAxioms Seg o A) (hF : EnergyAxioms Seg o F) (hinv : ∀ ξ x, F (A ξ x) = F x)
    (hcpt : ∀ R C : ℝ, IsCompact {x | dist o x ≤ R ∧ F x ≤ (C : EReal)})
    (hfin : threshold o A F ≠ ⊤) :
    ∃ U : ℝ → X, IsRayFrom Seg o U ∧ (∀ s, 0 ≤ s → orbitDist o A (U s) = s) ∧
      orbitNorm o A U = 1 ∧ radial F U = threshold o A F := by
  obtain ⟨S, hS'⟩ : ∃ S : ℝ, threshold o A F = S :=
    ⟨_, (EReal.coe_toReal hfin (threshold_ne_bot hS hA hF hinv hcpt)).symm⟩
  obtain ⟨y, hy, hFy, hR⟩ := exists_almost_minimizing hS hA hF hinv hcpt hS'
  choose σ hσ hσ0 hσ1 using fun j => hS.exists_seg o (y j)
  have hbig : ∀ s : ℝ, ∀ᶠ j in atTop, 0 < dist o (y j) ∧ s ≤ dist o (y j) := fun s =>
    (hR.eventually_gt_atTop 0).and (hR.eventually_ge_atTop s)
  have hen : ∀ s : ℝ, 0 ≤ s → ∀ᶠ j : ℕ in atTop, F (σ j (s / dist o (y j))) ≤
      ((s * (S + 1 / ((j : ℝ) + 1)) : ℝ) : EReal) := by
    intro s hs
    filter_upwards [hbig s] with j hj
    have hm : s / dist o (y j) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs hj.1.le, div_le_one_of_le₀ hj.2 hj.1.le⟩
    refine (energy_seg_le hF (hσ j) (hσ0 j) hm).trans ?_
    rw [hσ1]
    refine (mul_le_mul_of_nonneg_left (hFy j) (by exact_mod_cast hm.1)).trans (le_of_eq ?_)
    rw [← EReal.coe_mul]
    congr 1
    have := hj.1.ne'
    field_simp
  -- a limit along an ultrafilter
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlimex : ∀ s : ℝ, ∃ z, 0 ≤ s → Tendsto (fun j => σ j (s / dist o (y j))) u (𝓝 z) := by
    intro s
    rcases lt_or_ge s 0 with hs | hs
    · exact ⟨o, fun h => absurd h (not_le.2 hs)⟩
    · have hmem : {x | dist o x ≤ s ∧ F x ≤ ((s * (S + 1) : ℝ) : EReal)} ∈
          u.map fun j => σ j (s / dist o (y j)) := by
        refine hu ?_
        filter_upwards [hbig s, hen s hs] with j hj hj'
        refine ⟨(orbitDist_seg hS hA (hy j) (hσ j) (hσ0 j) (hσ1 j) hj.1 hs hj.2).1.le,
          hj'.trans ?_⟩
        rw [EReal.coe_le_coe_iff]
        have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
        exact mul_le_mul_of_nonneg_left (by linarith) hs
      obtain ⟨z, -, hz⟩ := (hcpt s (s * (S + 1))).ultrafilter_le_nhds' _ hmem
      exact ⟨z, fun _ => hz⟩
  choose U hU using hlimex
  have hU0 : U 0 = o := by
    refine tendsto_nhds_unique (hU 0 le_rfl) (tendsto_const_nhds.congr fun j => ?_)
    rw [zero_div, hσ0]
  have hray : IsRayFrom Seg o U := by
    refine ⟨hU0, fun T hT => seg_of_tendsto hS (l := (u : Filter ℕ))
      (γ := fun j t => σ j (0 + t * (T / dist o (y j) - 0))) ?_ fun t ht => ?_⟩
    · refine hu ?_
      filter_upwards [hbig T] with j hj
      exact hS.restrict _ (hσ j) 0 (left_mem_Icc.2 zero_le_one) _
        ⟨div_nonneg hT.le hj.1.le, div_le_one_of_le₀ hj.2 hj.1.le⟩
    · refine (hU (t * T) (mul_nonneg ht.1 hT.le)).congr fun j => ?_
      rw [zero_add, sub_zero, mul_div_assoc]
  have hcont : Continuous (orbitDist o A) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x z => ?_).continuous
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_orbitDist_sub_le A x z
  have hdist : ∀ s, 0 ≤ s → orbitDist o A (U s) = s := by
    intro s hs
    refine tendsto_nhds_unique ((hcont.tendsto _).comp (hU s hs))
      (tendsto_const_nhds.congr' (hu ?_))
    filter_upwards [hbig s] with j hj
    exact (orbitDist_seg hS hA (hy j) (hσ j) (hσ0 j) (hσ1 j) hj.1 hs hj.2).2.symm
  have hnorm : orbitNorm o A U = 1 := by
    refine tendsto_nhds_unique (tendsto_orbitNorm hS hA hray) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hdist s hs.le, div_self hs.ne']
  refine ⟨U, hray, hdist, hnorm, le_antisymm ?_ ?_⟩
  · rw [hS']
    refine le_of_tendsto (hF.tendsto_radial hray) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [EReal.div_le_iff_le_mul (by exact_mod_cast hs) (EReal.coe_ne_top s), ← EReal.coe_mul]
    have hv : Tendsto (fun j : ℕ => s * (S + 1 / ((j : ℝ) + 1))) atTop (𝓝 (s * S)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add S).const_mul s
    exact le_of_lsc hF.lsc (hU s hs.le) (EReal.tendsto_coe.2 (hv.mono_left hu)) (hu (hen s hs.le))
  · refine sSup_le ?_
    rintro _ ⟨lam, C, rfl, hC⟩
    have h := mul_orbitNorm_le_radial hS hA hF hC hray
    rwa [hnorm, mul_one] at h

/-- **The threshold formula.** `𝒲` is a family of rays from `o`. If every ray of finite slope is a
limit of rescaled members of `𝒲` with convergent slopes, then the threshold is the infimum of the
slope quotients over the members of positive orbit norm. -/
theorem threshold_eq_iInf [CompleteSpace X] (hS : SegmentAxioms Seg)
    (hA : OrbitAxioms Seg o A) (hF : EnergyAxioms Seg o F) (hinv : ∀ ξ x, F (A ξ x) = F x)
    (hcpt : ∀ R C : ℝ, IsCompact {x | dist o x ≤ R ∧ F x ≤ (C : EReal)})
    {𝒲 : Set (ℝ → X)} (hray : ∀ W ∈ 𝒲, IsRayFrom Seg o W)
    (happrox : ∀ U, IsRayFrom Seg o U → radial F U ≠ ⊤ →
      ∃ (c : ℕ → ℝ) (W : ℕ → ℝ → X), (∀ j, 0 < c j) ∧ (∀ j, W j ∈ 𝒲) ∧
        Tendsto (fun j => chordal (fun s => W j (c j * s)) U) atTop (𝓝 0) ∧
        Tendsto (fun j => (c j : EReal) * radial F (W j)) atTop (𝓝 (radial F U))) :
    threshold o A F =
      ⨅ W ∈ {W | W ∈ 𝒲 ∧ 0 < orbitNorm o A W}, radial F W / (orbitNorm o A W : EReal) := by
  refine le_antisymm (le_iInf₂ fun W hW => ?_) ?_
  · have hN : (0 : EReal) < (orbitNorm o A W : EReal) := by exact_mod_cast hW.2
    refine sSup_le ?_
    rintro _ ⟨lam, C, rfl, hC⟩
    rw [EReal.le_div_iff_mul_le hN (EReal.coe_ne_top _), ← EReal.coe_mul]
    exact mul_orbitNorm_le_radial hS hA hF hC (hray W hW.1)
  · by_cases hfin : threshold o A F = ⊤
    · rw [hfin]
      exact le_top
    obtain ⟨U, hU, -, hnorm, hslope⟩ := exists_minimizing_ray hS hA hF hinv hcpt hfin
    obtain ⟨c, W, hc, hW, hch, hrad⟩ := happrox U hU (by rwa [hslope])
    rw [hslope] at hrad
    have hN : Tendsto (fun j => c j * orbitNorm o A (W j)) atTop (𝓝 1) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hch
      rw [Real.dist_eq, ← hnorm, ← orbitNorm_comp_mul hS hA (hray _ (hW j)) (hc j)]
      exact abs_orbitNorm_sub_le hS hA ((hray _ (hW j)).comp_mul hS (hc j)) hU
    refine EReal.ge_of_forall_gt_iff_ge.1 fun q hq => ?_
    have hq' : Tendsto (fun j => ((q * (c j * orbitNorm o A (W j)) : ℝ) : EReal)) atTop
        (𝓝 (q : EReal)) := by
      refine EReal.tendsto_coe.2 ?_
      simpa using hN.const_mul q
    refine le_of_tendsto_of_tendsto hq' hrad ?_
    filter_upwards [hN.eventually (lt_mem_nhds zero_lt_one)] with j hj
    have hpos : 0 < orbitNorm o A (W j) := (pos_iff_pos_of_mul_pos hj).1 (hc j)
    have h := hq.le.trans (iInf₂_le (W j) ⟨hW j, hpos⟩)
    rw [EReal.le_div_iff_mul_le (by exact_mod_cast hpos) (EReal.coe_ne_top _)] at h
    have h' := mul_le_mul_of_nonneg_left h (by exact_mod_cast (hc j).le : (0 : EReal) ≤ (c j : EReal))
    refine le_trans (le_of_eq ?_) h'
    rw [← EReal.coe_mul, ← EReal.coe_mul]
    congr 1
    ring

/-- **Coercivity is a uniform inequality for the slopes.** -/
theorem coercive_iff_uniform [CompleteSpace X] (hS : SegmentAxioms Seg)
    (hA : OrbitAxioms Seg o A) (hF : EnergyAxioms Seg o F) (hinv : ∀ ξ x, F (A ξ x) = F x)
    (hcpt : ∀ R C : ℝ, IsCompact {x | dist o x ≤ R ∧ F x ≤ (C : EReal)})
    {𝒲 : Set (ℝ → X)} (hray : ∀ W ∈ 𝒲, IsRayFrom Seg o W)
    (happrox : ∀ U, IsRayFrom Seg o U → radial F U ≠ ⊤ →
      ∃ (c : ℕ → ℝ) (W : ℕ → ℝ → X), (∀ j, 0 < c j) ∧ (∀ j, W j ∈ 𝒲) ∧
        Tendsto (fun j => chordal (fun s => W j (c j * s)) U) atTop (𝓝 0) ∧
        Tendsto (fun j => (c j : EReal) * radial F (W j)) atTop (𝓝 (radial F U))) :
    (∃ lam C : ℝ, 0 < lam ∧ ∀ x, ((lam * orbitDist o A x - C : ℝ) : EReal) ≤ F x) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ W ∈ 𝒲, ((δ * orbitNorm o A W : ℝ) : EReal) ≤ radial F W := by
  constructor
  · rintro ⟨lam, C, hlam, hC⟩
    exact ⟨lam, hlam, fun W hW => mul_orbitNorm_le_radial hS hA hF hC (hray W hW)⟩
  · rintro ⟨δ, hδ, h⟩
    have hle : (δ : EReal) ≤ threshold o A F := by
      rw [threshold_eq_iInf hS hA hF hinv hcpt hray happrox]
      refine le_iInf₂ fun W hW => ?_
      rw [EReal.le_div_iff_mul_le (by exact_mod_cast hW.2) (EReal.coe_ne_top _), ← EReal.coe_mul]
      exact h W hW.1
    have hpos : (0 : EReal) < threshold o A F :=
      lt_of_lt_of_le (by exact_mod_cast hδ) hle
    obtain ⟨_, ⟨lam, C, rfl, hC⟩, hlam⟩ := lt_sSup_iff.1 hpos
    exact ⟨lam, C, by exact_mod_cast hlam, hC⟩

end WeightedYTD
