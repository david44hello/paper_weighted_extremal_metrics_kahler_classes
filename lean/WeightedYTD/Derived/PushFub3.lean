/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushFub2
public import Mathlib.Topology.PartitionOfUnity

/-!
# Tools for the weighted energy on curves: iterated integrals

The integral of a function on the total space with compact support away from the central fibre is an
integral over the plane of integrals over the curve.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- Integrals depend continuously on a parameter in the plane. -/
theorem cont_intDiv (β : SmoothTwoForm 𝓘(ℝ, E) M) {h : ℂ → M → ℝ}
    (hh : Continuous fun p : ℂ × M => h p.1 p.2) : Continuous fun l => intDiv β (h l) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h2 : Continuous fun l => intPow β (h l) := by
    refine continuous_iff_seqContinuous.2 fun x a hx => ?_
    obtain ⟨C, hC⟩ := (hx.isCompact_insert_range.prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn hh.continuousOn
    refine tendsto_intPow β (C := C) (fun j => hh.comp (Continuous.prodMk_right (x j)))
      (hh.comp (Continuous.prodMk_right a)) (fun j y => ?_) isNullSet_empty' fun y _ => ?_
    · exact hC (x j, y) ⟨Set.mem_insert_of_mem _ ⟨j, rfl⟩, trivial⟩
    · exact ((hh.comp (Continuous.prodMk_left y)).tendsto a).comp hx
  exact continuous_const.mul h2

variable (𝒳 : Test D)

omit [T2Space M] [CompactSpace M] in
theorem pl_point (F : ℂ → ℝ) (x : M) (l : ℂ) : pl 𝒳 F (𝒳.point x l) = F l := by
  unfold pl
  rw [ite_eq_right (𝒳.not_central_point x l), coordInfty_point]

omit [T2Space M] in
theorem point_cont : Continuous fun p : M × ℂ => 𝒳.point p.1 p.2 := 𝒳.point_holomorphic.continuous

omit [T2Space M] in
/-- The support of a test function on the total space is away from the central fibre. -/
theorem pl_support {F : ℂ → ℝ} (hc : HasCompactSupport F) {y : 𝒳.Y} (hy : y ∈ tsupport (pl 𝒳 F)) :
    ¬𝒳.Central y := by
  have hK : IsCompact ((fun p : M × ℂ => 𝒳.point p.1 p.2) '' (Set.univ ×ˢ tsupport F)) :=
    (isCompact_univ.prod hc.isCompact).image (point_cont 𝒳)
  have h2 : tsupport (pl 𝒳 F) ⊆ (fun p : M × ℂ => 𝒳.point p.1 p.2) '' (Set.univ ×ˢ tsupport F) := by
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    by_cases hc : 𝒳.Central y
    · exact absurd (by unfold pl; rw [ite_eq_left hc]) hy
    · refine ⟨(𝒳.toM y, coordInfty (𝒳.base y)), ⟨trivial, subset_tsupport F fun h => hy ?_⟩, 𝒳.point_eq y hc⟩
      unfold pl; rw [ite_eq_right hc]; exact h
  obtain ⟨p, -, rfl⟩ := h2 hy
  exact 𝒳.not_central_point _ _

variable (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0)
  (hrot : ∀ x l, 𝒳.pot (𝒳.point x l) = 𝒳.pot (𝒳.point x (‖l‖ : ℂ)))

/-- Iterated integrals for a function with compact support in a product domain. -/
theorem iterated {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {T K₁ : Set V} {K₂ : Set ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hKT : K₁ ⊆ T) {g : V × ℂ → ℝ}
    (hg : ContinuousOn g (T ×ˢ Set.univ)) (h0 : ∀ y ∈ T ×ˢ (Set.univ : Set ℂ), y ∉ K₁ ×ˢ K₂ → g y = 0) :
    ∫ y, (T ×ˢ (Set.univ : Set ℂ)).indicator g y ∂(μ.prod volume) =
      ∫ l : ℂ, ∫ z, T.indicator (fun z => g (z, l)) z ∂μ := by
  have hK : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  have hKT' : K₁ ×ˢ K₂ ⊆ T ×ˢ (Set.univ : Set ℂ) := Set.prod_mono hKT (Set.subset_univ _)
  have hind : (T ×ˢ (Set.univ : Set ℂ)).indicator g = (K₁ ×ˢ K₂).indicator g := by
    funext y
    by_cases hyK : y ∈ K₁ ×ˢ K₂
    · rw [Set.indicator_of_mem hyK, Set.indicator_of_mem (hKT' hyK)]
    · rw [Set.indicator_of_notMem hyK]
      by_cases hyT : y ∈ T ×ˢ (Set.univ : Set ℂ)
      · rw [Set.indicator_of_mem hyT, h0 y hyT hyK]
      · rw [Set.indicator_of_notMem hyT]
  have hint : Integrable ((T ×ˢ (Set.univ : Set ℂ)).indicator g) (μ.prod volume) := by
    rw [hind, integrable_indicator_iff hK.measurableSet]
    exact (hg.mono hKT').integrableOn_compact hK
  refine (integral_prod_symm _ hint).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show ((z, l) : V × ℂ) ∈ T ×ˢ (Set.univ : Set ℂ) from
      ⟨hz, trivial⟩)]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem
      (show ((z, l) : V × ℂ) ∉ T ×ˢ (Set.univ : Set ℂ) from fun h => hz h.1)]

omit [T2Space M] in
theorem part_support (x₀ : M) {χ : M → ℝ} (hχs : tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x₀).source)
    {F : ℂ → ℝ} (hc : HasCompactSupport F) (h : 𝒳.Y → ℝ) :
    tsupport (fun y => χ (𝒳.toM y) * (pl 𝒳 F y * h y)) ⊆ (eS 𝒳 x₀).target := by
  intro y hy
  have h2 := tsupport_mul_subset_left (f := fun y => χ (𝒳.toM y)) (g := fun y => pl 𝒳 F y * h y) hy
  have h3 := tsupport_mul_subset_right (f := fun y => χ (𝒳.toM y)) (g := fun y => pl 𝒳 F y * h y) hy
  have h4 := tsupport_mul_subset_left (f := pl 𝒳 F) (g := h) h3
  exact ⟨hχs (tsupport_comp_subset_preimage χ 𝒳.toM_holomorphic.continuous h2), pl_support 𝒳 hc h4⟩

/-- A slice of a continuous function of two variables. -/
theorem cont_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y → Z} (hf : Continuous fun p : X × Y => f p.1 p.2) (x : X) : Continuous (f x) :=
  hf.comp (Continuous.prodMk_right x)

include hrot h1 he in
theorem part_cont {χ : M → ℝ} (hχ : Continuous χ) {h : 𝒳.Y → ℝ} (hh : Continuous h) (l : ℂ) :
    Continuous fun x => χ x * (h (𝒳.point x l) * DG 𝒳 e l x) := by
  have c0 : Continuous fun x : M => ((x, l) : M × ℂ) := continuous_id.prodMk continuous_const
  have c1 : Continuous fun x : M => 𝒳.point x l := (point_cont 𝒳).comp c0
  have c3 : Continuous (DG 𝒳 e l) := cont_slice (f := DG 𝒳 e) (DG_cont 𝒳 h1 he hrot) l
  have c4 : Continuous fun x : M => h (𝒳.point x l) := hh.comp c1
  exact hχ.mul (c4.mul c3)

theorem part_supp (x₀ : M) {χ : M → ℝ} (hχs : tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x₀).source) (w : M → ℝ) :
    tsupport (fun x => χ x * w x) ⊆ (extChartAt 𝓘(ℝ, E) x₀).source :=
  (tsupport_mul_subset_left (f := χ) (g := w)).trans hχs

include hrot h1 he in
/-- One part of the partition of unity. -/
theorem fubini_part [MeasurableSpace E] [BorelSpace E] (x₀ : M) {χ : M → ℝ} (hχ : Continuous χ)
    (hχs : tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x₀).source) {F : ℂ → ℝ} (hF : Continuous F)
    (hc : HasCompactSupport F) {h : 𝒳.Y → ℝ} (hh : Continuous h) :
    intDiv 𝒳.Ω (fun y => χ (𝒳.toM y) * (pl 𝒳 F y * h y)) =
      ∫ l : ℂ, F l * intDiv D.ω₀ fun x => χ x * (h (𝒳.point x l) * DG 𝒳 e l x) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hcont : Continuous fun y => χ (𝒳.toM y) * (pl 𝒳 F y * h y) :=
    (hχ.comp 𝒳.toM_holomorphic.continuous).mul ((continuous_pl 𝒳 hF hc).mul hh)
  let g : E × ℂ → ℝ := fun y =>
    χ (𝒳.toM (Psi 𝒳 x₀ y)) * (pl 𝒳 F (Psi 𝒳 x₀ y) * h (Psi 𝒳 x₀ y)) * dT 𝒳 e x₀ y
  have e1 : intDiv 𝒳.Ω (fun y => χ (𝒳.toM y) * (pl 𝒳 F y * h y)) =
      ∫ y, ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ (Set.univ : Set ℂ)).indicator g y ∂((mE h1 he).prod volume) :=
    total_int 𝒳 h1 he x₀ hcont (part_support 𝒳 x₀ hχs hc h)
  have hK₁ : IsCompact (extChartAt 𝓘(ℝ, E) x₀ '' tsupport χ) :=
    (isClosed_tsupport χ).isCompact.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hχs)
  have hK₁T : extChartAt 𝓘(ℝ, E) x₀ '' tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x₀).target := by
    rintro _ ⟨x, hx, rfl⟩; exact (extChartAt 𝓘(ℝ, E) x₀).map_source (hχs hx)
  have hPc : ContinuousOn (Psi 𝒳 x₀) ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ) := fun y hy =>
    (Psi_holo 𝒳 x₀ hy.1).continuousAt.continuousWithinAt
  have hval : ∀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target ×ˢ (Set.univ : Set ℂ),
      g y = F y.2 * ((χ ((extChartAt 𝓘(ℝ, E) x₀).symm y.1) *
          (h (𝒳.point ((extChartAt 𝓘(ℝ, E) x₀).symm y.1) y.2) *
            DG 𝒳 e y.2 ((extChartAt 𝓘(ℝ, E) x₀).symm y.1))) * dens D.ω₀ e x₀ y.1) := by
    rintro ⟨z, l⟩ hy
    have h2 : 𝒳.toM (Psi 𝒳 x₀ (z, l)) = (extChartAt 𝓘(ℝ, E) x₀).symm z := 𝒳.toM_point _ _
    have h3 : pl 𝒳 F (Psi 𝒳 x₀ (z, l)) = F l := pl_point 𝒳 F _ _
    have h4 : h (Psi 𝒳 x₀ (z, l)) = h (𝒳.point ((extChartAt 𝓘(ℝ, E) x₀).symm z) l) := rfl
    simp only [g]
    rw [h2, h3, h4, dT_DG 𝒳 h1 he hrot x₀ hy.1]
    ring
  have hμ : (mE h1 he).IsAddHaarMeasure := by unfold mE; infer_instance
  have hgc : ContinuousOn g ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ) := by
    have c1 := hcont.comp_continuousOn hPc
    have c2 : ContinuousOn (dT 𝒳 e x₀) ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ) := dT_cont 𝒳 x₀
    exact c1.mul c2
  have e2 := iterated (mE h1 he) (g := g) hK₁ hc.isCompact hK₁T hgc (fun y hy hyK => by
      refine (hval y hy).trans ?_
      by_cases hF2 : y.2 ∈ tsupport F
      · have h3 : (extChartAt 𝓘(ℝ, E) x₀).symm y.1 ∉ tsupport χ := fun h4 => hyK
          ⟨⟨_, h4, (extChartAt 𝓘(ℝ, E) x₀).right_inv hy.1⟩, hF2⟩
        rw [image_eq_zero_of_notMem_tsupport h3]; ring
      · rw [image_eq_zero_of_notMem_tsupport hF2]; ring)
  rw [e1, e2]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  have hw := part_cont 𝒳 h1 he hrot hχ hh l
  have hws := part_supp x₀ hχs fun x => h (𝒳.point x l) * DG 𝒳 e l x
  have e3 := curve_int (D := D) h1 he x₀ hw hws
  dsimp only
  rw [e3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact hval (z, l) ⟨hz, trivial⟩
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

include hrot h1 he in
/-- The theorem of Fubini on the total space. -/
theorem fubini {F : ℂ → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) {h : 𝒳.Y → ℝ}
    (hh : Continuous h) : intDiv 𝒳.Ω (fun y => pl 𝒳 F y * h y) =
      ∫ l : ℂ, F l * intDiv D.ω₀ fun x => h (𝒳.point x l) * DG 𝒳 e l x := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hDG := DG_cont 𝒳 h1 he hrot
  have htoM : Continuous 𝒳.toM := 𝒳.toM_holomorphic.continuous
  have hpl := continuous_pl 𝒳 hF hc
  obtain ⟨t, ht⟩ := (isCompact_univ (X := M)).elim_finite_subcover
    (fun x : M => (extChartAt 𝓘(ℝ, E) x).source) (fun x => isOpen_extChartAt_source x)
      fun x _ => Set.mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  let α : Fin t.card → M := fun i => t.equivFin.symm i
  have hcov : (Set.univ : Set M) ⊆ ⋃ i, (extChartAt 𝓘(ℝ, E) (α i)).source := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact Set.mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa only [α, Equiv.symm_apply_apply] using hxy⟩
  obtain ⟨χ, hχs, hχ1, -, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i => isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (α i)) isCompact_univ hcov
  have hsum (x : M) : ∑ i, χ i x = 1 := by
    have := hχ1 (Set.mem_univ x)
    simpa using this
  have cw (i : Fin t.card) : Continuous fun p : ℂ × M => χ i p.2 * (h (𝒳.point p.2 p.1) * DG 𝒳 e p.1 p.2) :=
    ((χ i).continuous.comp continuous_snd).mul ((hh.comp ((point_cont 𝒳).comp
      (continuous_snd.prodMk continuous_fst))).mul hDG)
  have e1 : (fun y => pl 𝒳 F y * h y) = fun y => ∑ i, χ i (𝒳.toM y) * (pl 𝒳 F y * h y) := funext fun y => by
    rw [← Finset.sum_mul, hsum, one_mul]
  have e2 (l : ℂ) : intDiv D.ω₀ (fun x => h (𝒳.point x l) * DG 𝒳 e l x) =
      ∑ i, intDiv D.ω₀ fun x => χ i x * (h (𝒳.point x l) * DG 𝒳 e l x) := by
    rw [← intDiv_sum D.ω₀ Finset.univ (f := fun i x => χ i x * (h (𝒳.point x l) * DG 𝒳 e l x))
      fun i => (cw i).comp (Continuous.prodMk_right l)]
    congr 1
    funext x
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [e1, intDiv_sum 𝒳.Ω Finset.univ (f := fun i y => χ i (𝒳.toM y) * (pl 𝒳 F y * h y))
    fun i => ((χ i).continuous.comp htoM).mul (hpl.mul hh)]
  simp only [e2, Finset.mul_sum]
  have hin (i : Fin t.card) : Integrable fun l : ℂ => F l * intDiv D.ω₀ fun x =>
      χ i x * (h (𝒳.point x l) * DG 𝒳 e l x) :=
    (hF.mul (cont_intDiv D.ω₀ (h := fun l x => χ i x * (h (𝒳.point x l) * DG 𝒳 e l x))
      (cw i))).integrable_of_hasCompactSupport hc.mul_right
  rw [integral_finsetSum _ fun i _ => hin i]
  exact Finset.sum_congr rfl fun i _ => fubini_part 𝒳 h1 he hrot (α i) (χ i).continuous (hχs i) hF hc hh

end WeightedYTD.Push
