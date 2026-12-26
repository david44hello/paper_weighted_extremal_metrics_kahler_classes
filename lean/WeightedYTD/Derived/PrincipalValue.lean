/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Derived.PrincipalOrder
import WeightedYTD.Proofs.WeightedSlope
import all WeightedYTD.Proofs.WeightedSlope

/-!
# The potential of the divisor of an ideal

When the pullback of an ideal on `M × ℂ` to a model `𝒴` is the ideal of a vertical divisor with the potential
`g`, then `exp (-g)` is comparable to the functions in the ideal. So the growth of `g` at a divisorial point is
the generic order of the ideal.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- Local bounds near the points of a compact set give one bound near the set. -/
private theorem exists_uniform {X ι : Type*} [TopologicalSpace X] [SemilatticeSup ι] [Nonempty ι] {K : Set X}
    (hK : IsCompact K) {Q : ι → X → Prop} (hmono : ∀ c c' x, c ≤ c' → Q c x → Q c' x)
    (h : ∀ x ∈ K, ∃ c, ∀ᶠ z in 𝓝 x, Q c z) : ∃ c, ∀ᶠ z in 𝓝ˢ K, Q c z := by
  refine hK.induction_on (p := fun S => ∃ c, ∀ᶠ z in 𝓝ˢ S, Q c z) ?_ ?_ ?_ ?_
  · exact ⟨Classical.arbitrary ι, by simp⟩
  · rintro S T hST ⟨c, hc⟩
    exact ⟨c, hc.filter_mono (nhdsSet_mono hST)⟩
  · rintro S T ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c ⊔ c', ?_⟩
    rw [nhdsSet_union, eventually_sup]
    exact ⟨hc.mono fun x => hmono _ _ x le_sup_left, hc'.mono fun x => hmono _ _ x le_sup_right⟩
  · intro x hx
    obtain ⟨c, hc⟩ := h x hx
    obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hc
    refine ⟨t, mem_nhdsWithin_of_mem_nhds (hto.mem_nhds hxt), c, ?_⟩
    rw [hto.nhdsSet_eq, eventually_principal]
    exact ht

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The chosen potential of a vertical divisor is a potential. -/
theorem exists_isPotential_divPotential (d : 𝒴.ι → ℝ) : ∃ θ, 𝒴.IsPotential 0 θ (𝒴.divPotential d) d := by
  have h : ∃ g, ∃ θ, 𝒴.IsPotential 0 θ g d := by
    obtain ⟨θ, g, h1, h2⟩ := 𝒴.exists_isDivisorForm' d
    refine ⟨g, θ, ⟨fun y hy => ?_, h2⟩⟩
    obtain ⟨G, hG, h3⟩ := h1 y hy
    refine ⟨G, hG, fun a b => ?_⟩
    rw [map_zero, zero_add]
    exact h3 a b
  exact Classical.epsilon_spec h

/-- Near a central point `exp (-g)` is comparable to the monomial of the divisor. -/
private theorem exp_neg_divPotential (G : 𝒴.ι → ℕ) {z : 𝒴.Y} (hz : 𝒴.Central z) : ∃ C : ℝ,
    ∀ᶠ p in 𝓝 z, ¬𝒴.Central p →
      Real.exp (-𝒴.divPotential (fun i => (G i : ℝ)) p) ≤ Real.exp C * ‖𝒴.monomial G z p‖ ∧
        ‖𝒴.monomial G z p‖ ≤ Real.exp (C - 𝒴.divPotential (fun i => (G i : ℝ)) p) := by
  obtain ⟨θ, hθ⟩ := 𝒴.exists_isPotential_divPotential fun i => (G i : ℝ)
  obtain ⟨H, hH⟩ := hθ.near_centre z hz
  refine ⟨|H z| + 1, ?_⟩
  have h1 : ∀ᶠ p in 𝓝 z, |H p| < |H z| + 1 :=
    H.contMDiff.continuous.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hH, h1, (𝒴.chart z).open_source.mem_nhds (𝒴.chart_mem z).2] with p h2 h3 h4 h5
  have h6 : ∀ i, 𝒴.localEqn z i p ≠ 0 := fun i h =>
    h5 (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hz i h4).1 h))
  have h7 : 0 < ‖𝒴.monomial G z p‖ :=
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h6 i))
  have h8 : 𝒴.logDiv (fun i => (G i : ℝ)) z p = Real.log ‖𝒴.monomial G z p‖ := by
    rw [𝒴.logDiv_eq, monomial, norm_prod, Real.log_prod fun i _ => by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (h6 i))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [norm_pow, Real.log_pow]
      rfl
  rw [h2 h5, h8]
  obtain ⟨h9, h10⟩ := abs_lt.1 h3
  constructor
  · nth_rewrite 2 [← Real.exp_log h7]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · nth_rewrite 1 [← Real.exp_log h7]
    exact Real.exp_le_exp.2 (by linarith)

variable {𝒴} {𝒵 : SncModel E M}

variable (𝒴) in
/-- The point of `𝒴` with the same image in the product as the point `y` of `𝒵`. -/
def transfer (y : 𝒵.Y) : 𝒴.Y := 𝒴.point (𝒵.toM y) (coordInfty (𝒵.base y))

theorem toM_transfer (y : 𝒵.Y) : 𝒴.toM (𝒴.transfer y) = 𝒵.toM y := 𝒴.toM_point _ _

theorem base_transfer {y : 𝒵.Y} (hy : ¬𝒵.Central y) : 𝒴.base (𝒴.transfer y) = 𝒵.base y := by
  rw [transfer, 𝒴.base_point]
  rw [Central] at hy
  generalize 𝒵.base y = b at hy
  induction b using OnePoint.rec with
  | infty => simp [coordInfty]
  | coe t =>
    have ht : t ≠ 0 := fun h => hy (by rw [h])
    simp [coordInfty, ht]

theorem toProd_transfer {y : 𝒵.Y} (hy : ¬𝒵.Central y) : 𝒴.toProd (𝒴.transfer y) = 𝒵.toProd y := by
  rw [toProd, toProd, toM_transfer, base_transfer hy]

variable (𝒴) in
/-- The points of `𝒴` over the image of a central point `q` of `𝒵`. -/
private def fibre (q : 𝒵.Y) : Set 𝒴.Y := {z | (𝒴.toM z, 𝒴.base z) = (𝒵.toM q, 𝒵.base q)}

private theorem t2Space_of (𝒴 : SncModel E M) : T2Space M := by
  refine T2Space.of_injective_continuous (f := fun x => 𝒴.point x 0) (fun x x' h => ?_) ?_
  · simpa only [𝒴.toM_point] using congrArg 𝒴.toM h
  · exact 𝒴.point_holomorphic.continuous.comp (by fun_prop : Continuous fun x : M => (x, (0 : ℂ)))

private theorem continuous_pair (𝒴 : SncModel E M) : Continuous fun z => (𝒴.toM z, 𝒴.base z) :=
  𝒴.toM_holomorphic.continuous.prodMk 𝒴.base_continuous

variable (𝒴) in
private theorem isCompact_fibre (q : 𝒵.Y) : IsCompact (𝒴.fibre q) := by
  have := 𝒴.t2Space_of
  exact (isClosed_singleton.preimage 𝒴.continuous_pair).isCompact

/-- What holds near the compact fibre holds at the transferred points near `q`. -/
private theorem eventually_transfer (q : 𝒵.Y) {P : 𝒴.Y → Prop} (h : ∀ᶠ z in 𝓝ˢ (𝒴.fibre q), P z) :
    ∀ᶠ y in 𝓝 q, ¬𝒵.Central y → P (𝒴.transfer y) := by
  have := 𝒴.t2Space_of
  have h1 : {z | P z} ∈ comap (fun z => (𝒴.toM z, 𝒴.base z)) (𝓝 (𝒵.toM q, 𝒵.base q)) :=
    isClosedMap_iff_comap_nhds_le.1 𝒴.continuous_pair.isClosedMap h
  obtain ⟨t, ht, hsub⟩ := mem_comap.1 h1
  filter_upwards [𝒵.continuous_pair.continuousAt.eventually_mem ht] with y hy hyc
  refine hsub ?_
  change (𝒴.toM (𝒴.transfer y), 𝒴.base (𝒴.transfer y)) ∈ t
  rw [toM_transfer, base_transfer hyc]
  exact hy

private theorem fibre_central {q : 𝒵.Y} (hq : 𝒵.Central q) {z : 𝒴.Y} (hz : z ∈ 𝒴.fibre q) :
    𝒴.Central z ∧ 𝒴.toProd z = 𝒵.toProd q := by
  have h1 : 𝒴.toM z = 𝒵.toM q := congrArg Prod.fst hz
  have h2 : 𝒴.base z = 𝒵.base q := congrArg Prod.snd hz
  exact ⟨h2.trans hq, by rw [toProd, toProd, h1, h2]⟩

/-- The pullback of the ideal `I` to the model `𝒴` is the ideal of the divisor `∑ G_i E_i`. -/
def IsDivisorOf (𝒴 : SncModel E M) (I : HolIdeal (E × ℂ) (ProdLine M)) (G : 𝒴.ι → ℕ) : Prop :=
  ∀ z, 𝒴.Central z → (∀ f, I.Mem (𝒴.toM z, coordZero (𝒴.base z)) f →
      ∃ a, IsHolomorphicNear (F := E × ℂ) a z ∧
        ∀ᶠ q in 𝓝 z, f (𝒴.toM q, coordZero (𝒴.base q)) = a q * 𝒴.monomial G z q) ∧
    ∃ (k : ℕ) (f : Fin k → ProdLine M → ℂ) (a : Fin k → 𝒴.Y → ℂ),
      (∀ j, I.Mem (𝒴.toM z, coordZero (𝒴.base z)) (f j)) ∧
      (∀ j, IsHolomorphicNear (F := E × ℂ) (a j) z) ∧
      ∀ᶠ q in 𝓝 z, 𝒴.monomial G z q = ∑ j, a j q * f j (𝒴.toM q, coordZero (𝒴.base q))

variable {I : HolIdeal (E × ℂ) (ProdLine M)} {G : 𝒴.ι → ℕ}

/-- The functions in the ideal are bounded by `exp (-g)`. -/
theorem IsDivisorOf.upper (hG : 𝒴.IsDivisorOf I G) {q : 𝒵.Y} (hq : 𝒵.Central q) {f : ProdLine M → ℂ}
    (hf : I.Mem (𝒵.toProd q) f) : ∃ C : ℝ, ∀ᶠ y in 𝓝 q, ¬𝒵.Central y →
      ‖f (𝒵.toProd y)‖ ≤ Real.exp (C - 𝒴.divPotential (fun i => (G i : ℝ)) (𝒴.transfer y)) := by
  obtain ⟨C, hC⟩ := exists_uniform (𝒴.isCompact_fibre q) (Q := fun (C : ℝ) z => ¬𝒴.Central z →
      ‖f (𝒴.toProd z)‖ ≤ Real.exp (C - 𝒴.divPotential (fun i => (G i : ℝ)) z))
    (fun c c' x hc h1 h2 => (h1 h2).trans (Real.exp_le_exp.2 (by linarith))) fun z hz => by
      obtain ⟨hzc, hzq⟩ := fibre_central hq hz
      rw [← hzq] at hf
      obtain ⟨a, ha, hfa⟩ := (hG z hzc).1 f hf
      obtain ⟨C, hC⟩ := 𝒴.exp_neg_divPotential G hzc
      have h1 : ∀ᶠ p in 𝓝 z, ‖a p‖ < ‖a z‖ + 1 :=
        ha.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
      have h0 : 0 < ‖a z‖ + 1 := by positivity
      refine ⟨Real.log (‖a z‖ + 1) + C, ?_⟩
      filter_upwards [hfa, hC, h1] with p h2 h3 h4 h5
      change ‖f (𝒴.toM p, coordZero (𝒴.base p))‖ ≤ _
      rw [h2, norm_mul, add_sub_assoc, Real.exp_add, Real.exp_log h0]
      exact mul_le_mul h4.le (h3 h5).2 (norm_nonneg _) h0.le
  refine ⟨C, ?_⟩
  filter_upwards [eventually_transfer q hC] with y hy hyc
  have hc : ¬𝒴.Central (𝒴.transfer y) := by
    rw [Central, base_transfer hyc]
    exact hyc
  have h1 := hy hyc hc
  rwa [toProd_transfer hyc] at h1

/-- Finitely many functions in the ideal bound `exp (-g)`. -/
theorem IsDivisorOf.lower (hG : 𝒴.IsDivisorOf I G) {q : 𝒵.Y} (hq : 𝒵.Central q) :
    ∃ (S : Finset {f // I.Mem (𝒵.toProd q) f}) (C : ℝ), ∀ᶠ y in 𝓝 q, ¬𝒵.Central y →
      Real.exp (-𝒴.divPotential (fun i => (G i : ℝ)) (𝒴.transfer y)) ≤
        Real.exp C * ∑ f ∈ S, ‖f.1 (𝒵.toProd y)‖ := by
  classical
  obtain ⟨⟨S, C⟩, hC⟩ := exists_uniform (𝒴.isCompact_fibre q)
    (Q := fun (c : Finset {f // I.Mem (𝒵.toProd q) f} × ℝ) z => ¬𝒴.Central z →
      Real.exp (-𝒴.divPotential (fun i => (G i : ℝ)) z) ≤
        Real.exp c.2 * ∑ f ∈ c.1, ‖f.1 (𝒴.toProd z)‖)
    (fun c c' x hc h1 h2 => by
      have hc' : c.1 ⊆ c'.1 ∧ c.2 ≤ c'.2 := hc
      exact (h1 h2).trans (mul_le_mul (Real.exp_le_exp.2 hc'.2)
        (Finset.sum_le_sum_of_subset_of_nonneg hc'.1 fun _ _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le)) fun z hz => by
      obtain ⟨hzc, hzq⟩ := fibre_central hq hz
      obtain ⟨k, f, a, hf, ha, hfa⟩ := (hG z hzc).2
      have hf' : ∀ j, I.Mem (𝒵.toProd q) (f j) := fun j => hzq ▸ hf j
      obtain ⟨C, hC⟩ := 𝒴.exp_neg_divPotential G hzc
      have h1 : ∀ᶠ p in 𝓝 z, ∀ j, ‖a j p‖ < ‖a j z‖ + 1 := eventually_all.2 fun j =>
        (ha j).self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
      set A : ℝ := ∑ j, (‖a j z‖ + 1) with hA
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => by positivity
      refine ⟨(Finset.univ.image fun j => ⟨f j, hf' j⟩, C + Real.log (A + 1)), ?_⟩
      filter_upwards [hfa, hC, h1] with p h2 h3 h4 h5
      set T : ℝ := ∑ f ∈ Finset.univ.image (fun j => (⟨f j, hf' j⟩ : {f // I.Mem (𝒵.toProd q) f})),
        ‖f.1 (𝒴.toProd p)‖ with hT
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h6 : ∀ j, ‖f j (𝒴.toProd p)‖ ≤ T := fun j =>
        Finset.single_le_sum (f := fun f : {f // I.Mem (𝒵.toProd q) f} => ‖f.1 (𝒴.toProd p)‖)
          (fun _ _ => norm_nonneg _)
          (Finset.mem_image_of_mem (fun j => (⟨f j, hf' j⟩ : {f // I.Mem (𝒵.toProd q) f}))
            (Finset.mem_univ j))
      have h7 : ‖𝒴.monomial G z p‖ ≤ (A + 1) * T := by
        rw [h2]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j, ‖a j p * f j (𝒴.toM p, coordZero (𝒴.base p))‖ ≤ ∑ j, (‖a j z‖ + 1) * T := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul]
              exact mul_le_mul (h4 j).le (h6 j) (norm_nonneg _) (by positivity)
          _ = A * T := (Finset.sum_mul _ _ _).symm
          _ ≤ (A + 1) * T := by gcongr; linarith
      change _ ≤ Real.exp (C + Real.log (A + 1)) * T
      rw [Real.exp_add, Real.exp_log (by positivity), mul_assoc]
      exact (h3 h5).1.trans (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le)
  refine ⟨S, C, ?_⟩
  filter_upwards [eventually_transfer q hC] with y hy hyc
  have hc : ¬𝒴.Central (𝒴.transfer y) := by
    rw [Central, base_transfer hyc]
    exact hyc
  have h1 := hy hyc hc
  simpa only [toProd_transfer hyc] using h1

/-! ### Upper limits -/

private theorem tendsto_bound {q : 𝒵.Y} (hq : 𝒵.Central q) (κ C : ℝ) :
    Tendsto (fun y => ((κ + C / 𝒵.sVar y : ℝ) : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) (𝓝 (κ : EReal)) := by
  refine (continuous_coe_real_ereal.tendsto κ).comp ?_
  simpa using tendsto_const_nhds.add ((tendsto_sVar hq).const_div_atTop C)

private theorem neBot_off (q : 𝒵.Y) : (𝓝[{y | ¬𝒵.Central y}] q).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (𝒵.dense_not_central q)

theorem limsup_le_of_bound {q : 𝒵.Y} (hq : 𝒵.Central q) {h : 𝒵.Y → EReal} {κ C : ℝ}
    (hh : ∀ᶠ y in 𝓝 q, ¬𝒵.Central y → 0 < 𝒵.sVar y → h y ≤ ((κ + C / 𝒵.sVar y : ℝ) : EReal)) :
    limsup h (𝓝[{y | ¬𝒵.Central y}] q) ≤ κ := by
  have := neBot_off q
  rw [← (tendsto_bound hq κ C).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (tendsto_sVar hq).eventually_gt_atTop 0] with y h1 h2 h3 using h1 h2 h3

theorem le_limsup_of_bound {q : 𝒵.Y} (hq : 𝒵.Central q) {h : 𝒵.Y → EReal} {κ C : ℝ}
    (hh : ∀ᶠ y in 𝓝 q, ¬𝒵.Central y → 0 < 𝒵.sVar y → ((κ + C / 𝒵.sVar y : ℝ) : EReal) ≤ h y) :
    (κ : EReal) ≤ limsup h (𝓝[{y | ¬𝒵.Central y}] q) := by
  have := neBot_off q
  rw [← (tendsto_bound hq κ C).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (tendsto_sVar hq).eventually_gt_atTop 0] with y h1 h2 h3 using h1 h2 h3

end SncModel

open SncModel

/-- The value of the ideal and the value of the potential of its divisor are given by the generic order. -/
theorem exists_common_value {𝒴 : SncModel E M} {I : HolIdeal (E × ℂ) (ProdLine M)} {G : 𝒴.ι → ℕ}
    (hoff : I.IsVertical) (hG : 𝒴.IsDivisorOf I G) (v : DivPoint E M) : ∃ κ : ℝ,
      v.idealValue I = ((-κ : ℝ) : EReal) ∧
        (v.value fun x l => (𝒴.divPotential (fun i => (G i : ℝ)) (𝒴.point x l) : EReal)) = (κ : EReal) := by
  classical
  obtain ⟨κ, h1, h2⟩ := exists_order (𝒴 := v.Z) hoff v.i
  have hc : ∀ q ∈ v.Z.regularPart v.i, v.Z.Central q := fun q hq => v.Z.comp_subset v.i q hq.1
  obtain ⟨q₀, hq₀⟩ := v.Z.regularPart_nonempty v.i
  refine ⟨κ, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine iSup₂_le fun q hq => iSup₂_le fun f hf => ?_
    obtain ⟨C, hC⟩ := h1 q hq f hf
    refine limsup_le_of_bound (hc q hq) (C := C) ?_
    filter_upwards [hC] with y h3 h4 h5
    split_ifs with h6
    · exact bot_le
    · refine EReal.coe_le_coe_iff.2 ?_
      have h7 := Real.log_le_log (norm_pos_iff.2 h6) (h3 h4)
      rw [Real.log_exp] at h7
      change _ / v.Z.sVar y ≤ _
      rw [div_le_iff₀ h5, add_mul, div_mul_cancel₀ _ h5.ne']
      refine h7.trans (le_of_eq ?_)
      ring
  · obtain ⟨q, ⟨-, hq⟩, f, hf, C, hC⟩ := h2 q₀ hq₀ Set.univ univ_mem
    refine le_iSup₂_of_le q hq (le_iSup₂_of_le f hf ?_)
    refine le_limsup_of_bound (hc q hq) (C := C) ?_
    filter_upwards [hC] with y h3 h4 h5
    have h6 := h3 h4
    have h7 : 0 < ‖f (v.Z.toProd y)‖ := (Real.exp_pos _).trans_le h6
    have h8 : f (v.Z.toM y, coordZero (v.Z.base y)) ≠ 0 := norm_pos_iff.1 h7
    rw [if_neg h8]
    refine EReal.coe_le_coe_iff.2 ?_
    have h9 := Real.log_le_log (Real.exp_pos _) h6
    rw [Real.log_exp] at h9
    change _ ≤ _ / v.Z.sVar y
    rw [le_div_iff₀ h5, add_mul, div_mul_cancel₀ _ h5.ne']
    refine le_trans (le_of_eq ?_) h9
    ring
  · refine iInf_le_of_le {q | ∃ C : ℝ, ∀ᶠ y in 𝓝 q, ¬v.Z.Central y →
      𝒴.divPotential (fun i => (G i : ℝ)) (𝒴.transfer y) ≤ κ * v.Z.sVar y + C} ?_
    refine iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_)
    · rw [isOpen_iff_mem_nhds]
      rintro q ⟨C, hC⟩
      filter_upwards [hC.eventually_nhds] with q' h3 using ⟨C, h3⟩
    · intro q hq
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨q', ⟨hU', hq'⟩, f, hf, C, hC⟩ := h2 q hq U hU
      obtain ⟨C', hC'⟩ := hG.upper (hc q' hq') hf
      refine ⟨q', hU', ⟨C' - C, ?_⟩, hq'⟩
      filter_upwards [hC, hC'] with y h3 h4 h5
      have h6 := Real.exp_le_exp.1 ((h3 h5).trans (h4 h5))
      linarith
    · refine iSup₂_le fun q hq => ?_
      obtain ⟨⟨C, hC⟩, hqR⟩ := hq
      refine limsup_le_of_bound (hc q hqR) (C := C) ?_
      filter_upwards [hC] with y h3 h4 h5
      change ((𝒴.divPotential (fun i => (G i : ℝ)) (𝒴.transfer y) : ℝ) : EReal) /
        ((v.Z.sVar y : ℝ) : EReal) ≤ _
      rw [← EReal.coe_div]
      refine EReal.coe_le_coe_iff.2 ?_
      rw [div_le_iff₀ h5, add_mul, div_mul_cancel₀ _ h5.ne']
      exact h3 h4
  · refine le_iInf fun O => le_iInf fun hO => le_iInf fun hcl => ?_
    obtain ⟨q, hq⟩ : (O ∩ v.Z.regularPart v.i).Nonempty := closure_nonempty_iff.1 ⟨q₀, hcl hq₀⟩
    refine le_iSup₂_of_le q hq ?_
    have hqR := hq.2
    obtain ⟨S, C, hC⟩ := hG.lower (hc q hqR)
    choose c hcb using fun f : {f // I.Mem (v.Z.toProd q) f} => h1 q hqR f.1 f.2
    set A : ℝ := ∑ f ∈ S, Real.exp (c f) with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    refine le_limsup_of_bound (hc q hqR) (C := -(C + Real.log (A + 1))) ?_
    filter_upwards [hC, (Finset.eventually_all S).2 fun f _ => hcb f] with y h3 h4 h5 h6
    change _ ≤ ((𝒴.divPotential (fun i => (G i : ℝ)) (𝒴.transfer y) : ℝ) : EReal) /
      ((v.Z.sVar y : ℝ) : EReal)
    rw [← EReal.coe_div]
    refine EReal.coe_le_coe_iff.2 ?_
    have h7 : ∑ f ∈ S, ‖f.1 (v.Z.toProd y)‖ ≤ (A + 1) * Real.exp (-(κ * v.Z.sVar y)) := by
      calc ∑ f ∈ S, ‖f.1 (v.Z.toProd y)‖ ≤ ∑ f ∈ S, Real.exp (c f) * Real.exp (-(κ * v.Z.sVar y)) := by
            refine Finset.sum_le_sum fun f hf => ?_
            rw [← Real.exp_add, ← sub_eq_add_neg]
            exact h4 f hf h5
        _ = A * Real.exp (-(κ * v.Z.sVar y)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (A + 1) * Real.exp (-(κ * v.Z.sVar y)) := by gcongr; linarith
    have h8 : Real.exp (-𝒴.divPotential (fun i => (G i : ℝ)) (𝒴.transfer y)) ≤
        Real.exp (C + Real.log (A + 1) + -(κ * v.Z.sVar y)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), mul_assoc]
      exact (h3 h5).trans (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le)
    have h9 := Real.exp_le_exp.1 h8
    rw [le_div_iff₀ h6, add_mul, div_mul_cancel₀ _ h6.ne']
    linarith

end WeightedYTD
