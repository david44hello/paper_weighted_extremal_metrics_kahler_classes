/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Rays
public import WeightedYTD.Inputs.NonArch
import WeightedYTD.Derived.IsoAction
import WeightedYTD.Derived.PrincipalValue
import WeightedYTD.Proofs.Reduction
import WeightedYTD.Proofs.TwistedSlopeCurve
import WeightedYTD.Proofs.TwistedSlopeGrowth

/-!
# Constants and the compatible ray

The rule for adding a constant to a non-Archimedean potential, and the non-Archimedean potential of the weak
geodesic ray of a test configuration.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-! ### Addition of a constant -/

/-- The Kähler potential `f + a`. -/
private def raise (a : ℝ) (f : D.NAKahler) : D.NAKahler := { f with c := f.c - a }

omit [T2Space M] [CompactSpace M] in
private theorem raise_toFun (a : ℝ) (f : D.NAKahler) (v : DivPoint E M) :
    (raise a f).toFun v = f.toFun v + a := by
  simp only [NAKahler.toFun, raise]
  ring

omit [T2Space M] [CompactSpace M] in
private theorem raise_energy (a : ℝ) (f : D.NAKahler) : (raise a f).energy = f.energy + a := by
  simp only [NAKahler.energy, raise]
  ring

omit [CompactSpace M] in
private theorem raise_twist (a : ℝ) (f : D.NAKahler) :
    (raise a f).twist = f.twist + -(a * (D.scalAverage / (4 * Real.pi))) := by
  have h : ∀ x c s : ℝ, x + (c - a) * s = x + c * s + -(a * s) := fun x c s => by ring
  exact h _ _ _

omit [T2Space M] [CompactSpace M] in
private theorem raise_approximates {f : ℕ → D.NAKahler} {φ ψ : DivPoint E M → ℝ} (a : ℝ)
    (h : ∀ v, ψ v = φ v + a) (hf : D.NAApproximates f φ) :
    D.NAApproximates (fun j => raise a (f j)) ψ := by
  refine ⟨fun v i j hij => ?_, fun v => ?_⟩
  · simp only [raise_toFun]
    exact add_le_add_left (hf.1 v hij) a
  · simp only [raise_toFun, h]
    exact (hf.2 v).add_const a

omit [T2Space M] [CompactSpace M] in
/-- The energies of the Kähler potentials above `φ + a` are the shifted energies of those above `φ`. -/
private theorem energies_raise {φ ψ : DivPoint E M → ℝ} (a : ℝ) (h : ∀ v, ψ v = φ v + a) :
    {e : ℝ | ∃ f : D.NAKahler, (∀ v, ψ v ≤ f.toFun v) ∧ e = f.energy} =
      OrderIso.addRight a '' {e : ℝ | ∃ f : D.NAKahler, (∀ v, φ v ≤ f.toFun v) ∧ e = f.energy} := by
  ext e
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f.energy + -a, ⟨raise (-a) f, fun v => ?_, (raise_energy _ f).symm⟩, ?_⟩
    · have h1 := hf v
      rw [h v] at h1
      rw [raise_toFun]
      linarith
    · simp
  · rintro ⟨-, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨raise a f, fun v => ?_, (raise_energy a f).symm⟩
    rw [h v, raise_toFun]
    exact add_le_add_left (hf v) a

/-- The potential `φ + a` of finite energy. -/
private def raiseFin (a : ℝ) (φ : D.NAFin) : D.NAFin where
  toFun v := φ.toFun v + a
  exists_approximates := by
    obtain ⟨f, hf⟩ := φ.exists_approximates
    exact ⟨_, raise_approximates a (fun _ => rfl) hf⟩
  bddBelow := by
    rw [energies_raise (φ := φ.toFun) a fun _ => rfl]
    exact (OrderIso.addRight a).monotone.map_bddBelow φ.bddBelow

omit [T2Space M] [CompactSpace M] in
private theorem raiseFin_energy (a : ℝ) (φ : D.NAFin) : (raiseFin a φ).energy = φ.energy + a := by
  have hne : {e : ℝ | ∃ f : D.NAKahler, (∀ v, φ.toFun v ≤ f.toFun v) ∧ e = f.energy}.Nonempty := by
    obtain ⟨f, hf⟩ := φ.exists_approximates
    exact ⟨_, f 0, fun v => (hf.1 v).le_of_tendsto (hf.2 v) 0, rfl⟩
  have h1 := (OrderIso.addRight a).map_csInf' hne φ.bddBelow
  rw [← energies_raise (φ := φ.toFun) (ψ := (raiseFin a φ).toFun) a fun _ => rfl] at h1
  exact h1.symm

omit [T2Space M] [CompactSpace M] in
/-- Approximants of `φ + a` are shifted back to approximants of `φ`. -/
private theorem lower_approximates {f : ℕ → D.NAKahler} {a : ℝ} {φ : D.NAFin}
    (hf : D.NAApproximates f (raiseFin a φ).toFun) :
    D.NAApproximates (fun j => raise (-a) (f j)) φ.toFun :=
  raise_approximates (φ := (raiseFin a φ).toFun) (-a) (fun v => by simp [raiseFin]) hf

omit [T2Space M] [CompactSpace M] in
private theorem raiseFin_isMA {a : ℝ} {φ : D.NAFin} {μ : NAMeasure E M} (h : φ.IsMA μ) :
    (raiseFin a φ).IsMA μ := fun _ hf k => h _ (lower_approximates hf) k

omit [CompactSpace M] in
private theorem raiseFin_isTwist {a : ℝ} {φ : D.NAFin} {t : ℝ} (h : φ.IsTwist t) :
    (raiseFin a φ).IsTwist (t - a * (D.scalAverage / (4 * Real.pi))) := fun f hf => by
  have h1 := h _ (lower_approximates hf)
  simp only [raise_twist] at h1
  have h2 := h1.sub_const (a * (D.scalAverage / (4 * Real.pi)))
  refine h2.congr fun j => ?_
  ring

/-- The maximum of two potentials of finite energy is one. The approximants of the two potentials have maxima that are
approximated by Kähler potentials up to `2^{-j}`, and the constants `3 * 2^{-j}` make this sequence decrease. -/
private theorem exists_max (h : ∀ (f g : D.NAKahler) (ε : ℝ), 0 < ε → ∃ k : D.NAKahler, ∀ v,
    max (f.toFun v) (g.toFun v) ≤ k.toFun v ∧ k.toFun v ≤ max (f.toFun v) (g.toFun v) + ε) (φ ψ : D.NAFin) :
    ∃ k : D.NAFin, ∀ v, k.toFun v = max (φ.toFun v) (ψ.toFun v) := by
  obtain ⟨f, hf, hf'⟩ := φ.exists_approximates
  obtain ⟨g, hg, hg'⟩ := ψ.exists_approximates
  have hpos : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  choose k hk using fun j : ℕ => h (f j) (g j) ((1 / 2) ^ j) (hpos j)
  have hlim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨⟨fun v => max (φ.toFun v) (ψ.toFun v),
    ⟨fun j => raise (3 * (1 / 2) ^ j) (k j), fun v => ?_, fun v => ?_⟩, ?_⟩, fun v => rfl⟩
  · refine antitone_nat_of_succ_le fun j => ?_
    rw [raise_toFun, raise_toFun]
    have h1 := (hk (j + 1) v).2
    have h2 := (hk j v).1
    have h3 : max ((f (j + 1)).toFun v) ((g (j + 1)).toFun v) ≤ max ((f j).toFun v) ((g j).toFun v) :=
      max_le_max (hf v j.le_succ) (hg v j.le_succ)
    have h4 := hpos j
    rw [pow_succ] at h1 ⊢
    linarith
  · have h1 : Tendsto (fun j => max ((f j).toFun v) ((g j).toFun v)) atTop (𝓝 (max (φ.toFun v) (ψ.toFun v))) :=
      (hf' v).max (hg' v)
    have h2 : Tendsto (fun j : ℕ => max ((f j).toFun v) ((g j).toFun v) + 4 * (1 / 2 : ℝ) ^ j) atTop
        (𝓝 (max (φ.toFun v) (ψ.toFun v))) := by simpa using h1.add (hlim.const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun j => ?_) fun j => ?_
    · have h3 := (hk j v).1
      have h4 := hpos j
      simp only [raise_toFun]
      linarith
    · have h3 := (hk j v).2
      simp only [raise_toFun]
      linarith
  · obtain ⟨b, hb⟩ := φ.bddBelow
    refine ⟨b, ?_⟩
    rintro e ⟨F, hF, rfl⟩
    exact hb ⟨F, fun v => (le_max_left _ _).trans (hF v), rfl⟩

/-- Adding a constant shifts the energy and keeps the Monge–Ampère measure and the Mabuchi functional. -/
theorem finiteEnergy (h : EnergyMeasure D) : FiniteEnergy D where
  exists_ma := h.exists_ma
  exists_twist := h.exists_twist
  integrable := h.integrable
  dualEnergy_eq := h.dualEnergy_eq
  max := exists_max h.max
  add_const φ a := by
    refine ⟨raiseFin a φ, fun _ => rfl, raiseFin_energy a φ, fun _ => raiseFin_isMA, ?_⟩
    rintro m ⟨μ, t, hμ, ht, hm⟩
    refine ⟨μ, _, raiseFin_isMA hμ, raiseFin_isTwist ht, ?_⟩
    rw [hm, raiseFin_energy]
    congr 2
    ring

/-! ### Points at bounded distance from a smooth potential -/

/-- A point of `𝓔^{1,T}` that is given by a function close to the smooth potential `p` is close to `p`. -/
private theorem dist_le_of_represents {x : D.FinPot} {f : M → ℝ} (h : D.Represents x f) (p : D.Pot) {K : ℝ}
    (hK : ∀ y, |f y - p.1 y| ≤ K) : dist x (D.toFin p) ≤ K := by
  obtain ⟨u, hanti, hlim, hx⟩ := h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- the smooth potentials are uniformly below `p + K + ε` from some index on
  obtain ⟨j₀, hj₀⟩ := (isCompact_univ (X := M)).elim_directed_cover
    (fun j => {y | (u j).1 y - p.1 y < K + ε})
    (fun j => isOpen_lt ((u j).1.contMDiff.continuous.sub p.1.contMDiff.continuous) continuous_const)
    (fun y _ => by
      have h1 : f y - p.1 y < K + ε := (abs_le.1 (hK y)).2.trans_lt (lt_add_of_pos_right K hε)
      obtain ⟨j, hj⟩ := (((hlim y).sub_const (p.1 y)).eventually (gt_mem_nhds h1)).exists
      exact Set.mem_iUnion.2 ⟨j, hj⟩)
    (directed_of_isDirected_le fun i j hij y hy =>
      (sub_le_sub_right (hanti y hij) _).trans_lt hy)
  refine le_of_tendsto (hx.dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop j₀] with j hj
  refine (UniformSpace.Completion.dist_eq (u j) p).trans_le ?_
  rw [dist_eq_d1]
  refine d1_le_of_abs_le _ _ _ fun y => abs_le.2 ⟨?_, ?_⟩
  · have h1 := (hanti y).le_of_tendsto (hlim y) j
    have h2 := (abs_le.1 (hK y)).1
    linarith
  · have h1 : (u j₀).1 y - p.1 y < K + ε := hj₀ (Set.mem_univ y)
    have h2 := hanti y hj
    simp only at h2
    linarith

/-- A real function that represents a point gives a representation with extended real values. -/
private theorem representsE_of_represents {x : D.FinPot} {f : M → ℝ} (h : D.Represents x f) :
    D.RepresentsE x fun y => (f y : EReal) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, h1, fun y => (continuous_coe_real_ereal.tendsto _).comp (h2 y), h3⟩

/-! ### The value at a divisorial point -/

section Value

omit [T2Space M] [CompactSpace M]

/-- A bounded change of a function does not change its growth at a central point. -/
private theorem limsup_le_of_near (𝒵 : SncModel E M) {q : 𝒵.Y} (hq : 𝒵.Central q) {A B : 𝒵.Y → ℝ} {C : ℝ}
    (h : ∀ y, ¬𝒵.Central y → 0 < 𝒵.sVar y → A y ≤ B y + C) :
    limsup (fun y => (A y : EReal) / (𝒵.sVar y : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) ≤
      limsup (fun y => (B y : EReal) / (𝒵.sVar y : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) := by
  have hbot : (𝓝[{y | ¬𝒵.Central y}] q).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (𝒵.dense_not_central q)
  have h0 : limsup (fun y => ((C / 𝒵.sVar y : ℝ) : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) = 0 :=
    ((continuous_coe_real_ereal.tendsto 0).comp ((SncModel.tendsto_sVar hq).const_div_atTop C)).limsup_eq
  have h1 : limsup (fun y => (A y : EReal) / (𝒵.sVar y : EReal)) (𝓝[{y | ¬𝒵.Central y}] q) ≤
      limsup ((fun y => (B y : EReal) / (𝒵.sVar y : EReal)) + fun y => ((C / 𝒵.sVar y : ℝ) : EReal))
        (𝓝[{y | ¬𝒵.Central y}] q) := by
    refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin, (SncModel.tendsto_sVar hq).eventually_gt_atTop 0] with y h2 h3
    simp only [Pi.add_apply, ← EReal.coe_div, ← EReal.coe_add]
    refine EReal.coe_le_coe_iff.2 ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (h y h2 h3) h3.le
  refine h1.trans ((EReal.limsup_add_le ?_ ?_).trans ?_)
  · exact Or.inr (by rw [h0]; exact EReal.zero_ne_top)
  · exact Or.inr (by rw [h0]; exact EReal.zero_ne_bot)
  · rw [h0, add_zero]

/-- Two functions with bounded difference have the same value at a divisorial point. -/
private theorem value_congr_of_near (v : DivPoint E M) {g g' : M → ℂ → ℝ} {C : ℝ}
    (h : ∀ x l, 0 < Real.log ‖l‖ → |g x l - g' x l| ≤ C) :
    (v.value fun x l => (g x l : EReal)) = v.value fun x l => (g' x l : EReal) := by
  unfold DivPoint.value
  refine iInf_congr fun O => iInf_congr fun _ => iInf_congr fun _ => iSup_congr fun q =>
    iSup_congr fun hq => ?_
  have hc : v.Z.Central q := v.Z.comp_subset v.i q hq.2.1
  refine le_antisymm (limsup_le_of_near v.Z hc (C := C) fun y _ hs => ?_)
    (limsup_le_of_near v.Z hc (C := C) fun y _ hs => ?_)
  · have h1 := (abs_le.1 (h (v.Z.toM y) _ hs)).2
    linarith
  · have h1 := (abs_le.1 (h (v.Z.toM y) _ hs)).1
    linarith

/-- A function with at most linear growth has a finite value at a divisorial point. -/
private theorem value_finite (v : DivPoint E M) {g : M → ℂ → ℝ} {c C : ℝ}
    (h : ∀ x l, 0 < Real.log ‖l‖ → |g x l| ≤ c * Real.log ‖l‖ + C) :
    (v.value fun x l => (g x l : EReal)) ≠ ⊤ ∧ (v.value fun x l => (g x l : EReal)) ≠ ⊥ := by
  have hc : ∀ q ∈ v.Z.regularPart v.i, v.Z.Central q := fun q hq => v.Z.comp_subset v.i q hq.1
  constructor
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top c) ?_
    unfold DivPoint.value
    refine iInf_le_of_le Set.univ (iInf_le_of_le isOpen_univ (iInf_le_of_le ?_ ?_))
    · rw [Set.univ_inter]
      exact subset_closure
    · refine iSup₂_le fun q hq => SncModel.limsup_le_of_bound (hc q hq.2) (C := C) ?_
      refine Eventually.of_forall fun y _ hs => ?_
      change ((g (v.Z.toM y) _ : ℝ) : EReal) / ((v.Z.sVar y : ℝ) : EReal) ≤ _
      rw [← EReal.coe_div]
      refine EReal.coe_le_coe_iff.2 ?_
      rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
      exact (le_abs_self _).trans (h _ _ hs)
  · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-c)) ?_
    unfold DivPoint.value
    refine le_iInf fun O => le_iInf fun _ => le_iInf fun hcl => ?_
    obtain ⟨q₀, hq₀⟩ := v.Z.regularPart_nonempty v.i
    obtain ⟨q, hq⟩ : (O ∩ v.Z.regularPart v.i).Nonempty := closure_nonempty_iff.1 ⟨q₀, hcl hq₀⟩
    refine le_iSup₂_of_le q hq (SncModel.le_limsup_of_bound (hc q hq.2) (C := -C) ?_)
    refine Eventually.of_forall fun y _ hs => ?_
    change _ ≤ ((g (v.Z.toM y) _ : ℝ) : EReal) / ((v.Z.sVar y : ℝ) : EReal)
    rw [← EReal.coe_div]
    refine EReal.coe_le_coe_iff.2 ?_
    rw [le_div_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    have h1 := (abs_le.1 (h (v.Z.toM y) _ hs)).1
    change -(c * v.Z.sVar y + C) ≤ _ at h1
    linarith

private theorem not_central_pt' (𝒴 : SncModel E M) (x : M) (l : ℂ) : ¬𝒴.Central (𝒴.point x l) := by
  by_cases hl : l = 0 <;> simp [SncModel.Central, 𝒴.base_point, hl]

/-- Local bounds on a compact space give one bound. -/
private theorem exists_bound_of_locally {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {P : Y → Prop}
    {f : Y → ℝ} (h : ∀ y, ∃ C, ∀ᶠ p in 𝓝 y, P p → f p ≤ C) : ∃ C, ∀ p, P p → f p ≤ C := by
  choose C hC using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {p | P p → f p ≤ C y}) fun y _ => hC y
  refine ⟨∑ y ∈ t, |C y|, fun p hP => ?_⟩
  obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
  have h1 : f p ≤ C y := hp hP
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) hy))

/-- Two potentials with the same vertical divisor differ by a bounded function. -/
private theorem exists_potential_near (𝒴 : SncModel E M) {σ σ' : SmoothTwoForm 𝓘(ℝ, E) M}
    {Θ Θ' : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g g' : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (h : 𝒴.IsPotential σ Θ g d) (h' : 𝒴.IsPotential σ' Θ' g' d) :
    ∃ C, ∀ y, ¬𝒴.Central y → |g y - g' y| ≤ C := by
  have hb : ∀ (G G' : SmoothFun (E × ℂ) 𝒴.Y) (y : 𝒴.Y), ∀ᶠ p in 𝓝 y, |G p - G' p| ≤ |G y - G' y| + 1 :=
    fun G G' y => ((G.contMDiff.continuous.sub G'.contMDiff.continuous).abs.continuousAt.eventually
      (gt_mem_nhds (lt_add_one |G y - G' y|))).mono fun p hp => hp.le
  refine exists_bound_of_locally fun y => ?_
  by_cases hy : 𝒴.Central y
  · obtain ⟨G, hG⟩ := h.near_centre y hy
    obtain ⟨G', hG'⟩ := h'.near_centre y hy
    refine ⟨|G y - G' y| + 1, ?_⟩
    filter_upwards [hG, hG', hb G G' y] with p h1 h2 h3 h4
    rw [h1 h4, h2 h4, sub_sub_sub_cancel_right]
    exact h3
  · obtain ⟨G, hG, -⟩ := h.off_centre y hy
    obtain ⟨G', hG', -⟩ := h'.off_centre y hy
    refine ⟨|G y - G' y| + 1, ?_⟩
    filter_upwards [hG, hG', hb G G' y] with p h1 h2 h3 _
    rw [h1, h2]
    exact h3

/-- The model function is the value of the chosen potential of the divisor. -/
private theorem coe_modelFun (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (v : DivPoint E M) :
    (𝒴.modelFun d v : EReal) = v.value fun x l => (𝒴.divPotential d (𝒴.point x l) : EReal) := by
  obtain ⟨θ, hθ⟩ := 𝒴.exists_isPotential_divPotential d
  obtain ⟨c, C, -, -, hb⟩ := 𝒴.exists_growth_point (d := d)
    (fun y hy => by
      obtain ⟨G, hG, -⟩ := hθ.off_centre y hy
      exact ⟨G, hG⟩) hθ.near_centre
  obtain ⟨h1, h2⟩ := value_finite v (g := fun x l => 𝒴.divPotential d (𝒴.point x l)) (c := c) (C := C)
    fun x l hl => by
      have h3 := hb x l
      rwa [max_eq_right hl.le] at h3
  exact EReal.coe_toReal h1 h2

/-- The potential depends only on the absolute value of the coordinate of the base. -/
private theorem pot_eq_ray (𝒳 : Test D) (x : M) {l : ℂ} (hl : 0 < Real.log ‖l‖) :
    𝒳.pot (𝒳.point x l) = 𝒳.ray (Real.log ‖l‖) x := by
  have h0 : l ≠ 0 := fun h => by simp [h] at hl
  have h1 : Complex.exp (Complex.I * (Complex.arg l : ℝ)) * ((Real.exp (Real.log ‖l‖) : ℝ) : ℂ) = l := by
    rw [Real.exp_log (norm_pos_iff.2 h0), mul_comm, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I l
  have h2 := 𝒳.pot_point_rotate x (Complex.arg l) ((Real.exp (Real.log ‖l‖) : ℝ) : ℂ)
  rw [h1] at h2
  exact h2

end Value

/-- The energy is affine along weak geodesics. So along a ray from `0` with slope `L` it is `s L` at every time. -/
private theorem energyFin_eq_mul_of_slope (hG : DarvasBermanLu D) {W : ℝ → D.FinPot} (hW : D.IsFreeRay W) {L : ℝ}
    (hL : Tendsto (fun s => D.energyFin (W s) / s) atTop (𝓝 L)) (s : ℝ) (hs : 0 ≤ s) :
    D.energyFin (W s) = s * L := by
  obtain ⟨⟨o, ho, hWo⟩, hseg⟩ := hW
  have h0 : D.energyFin (W 0) = 0 := by rw [hWo, energyFin_toFin hG, ho, energy_zero_iso]
  rcases hs.eq_or_lt with rfl | hs
  · rw [h0, zero_mul]
  have key : ∀ S, s ≤ S → D.energyFin (W S) / S = D.energyFin (W s) / s := fun S hS => by
    have hS0 : 0 < S := hs.trans_le hS
    have h1 := hG.energy_affine _ (hseg S hS0) (s / S) ⟨(div_pos hs hS0).le, (div_le_one hS0).2 hS⟩
    simp only [zero_mul, one_mul, h0, mul_zero, zero_add, div_mul_cancel₀ s hS0.ne'] at h1
    rw [h1]
    field_simp
  have h2 : Tendsto (fun S => D.energyFin (W S) / S) atTop (𝓝 (D.energyFin (W s) / s)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop s).mono fun S hS => (key S hS).symm)
  have h3 := tendsto_nhds_unique hL h2
  rw [h3]
  field_simp

/-- The weak geodesic ray at bounded distance has the model function of the divisor as its non-Archimedean
potential. -/
theorem compatibleRay (hG : DarvasBermanLu D) (h : EnergyMeasure D) (hB : BoundedRay D) : CompatibleRay D := by
  intro 𝒳 P hP
  obtain ⟨W, w, K, hW, hw, hE⟩ := hB 𝒳 P hP
  obtain ⟨ψ, hψ, hψe⟩ := h.of_kahler
    ⟨𝒳.toSncModel, 𝒳.Ω, 𝒳.kahler, 𝒳.pot, 𝒳.div, 𝒳.isPotential, 0⟩
  have hψ' : ∀ v, ψ.toFun v = 𝒳.modelFun 𝒳.div v := fun v => (hψ v).trans (sub_zero _)
  refine ⟨W, hW, ⟨K, fun s hs => dist_le_of_represents (hw s hs).1 (P s) (hw s hs).2⟩,
    energyFin_eq_mul_of_slope hG hW hE, ψ,
    ⟨fun s x => (w s x : EReal), fun s hs => representsE_of_represents (hw s hs.le).1, fun v => ?_⟩, hψ',
    hψe.trans (sub_zero _)⟩
  obtain ⟨θ, hθ⟩ := 𝒳.toSncModel.exists_isPotential_divPotential 𝒳.div
  obtain ⟨C, hC⟩ := exists_potential_near 𝒳.toSncModel 𝒳.isPotential hθ
  rw [hψ' v, coe_modelFun]
  refine value_congr_of_near v (C := C + K) fun x l hl => ?_
  have h1 := hC (𝒳.point x l) (not_central_pt' 𝒳.toSncModel x l)
  have h2 := (hw _ hl.le).2 x
  rw [hP, ← pot_eq_ray 𝒳 x hl] at h2
  rw [abs_sub_comm] at h1 h2
  exact (abs_sub_le _ (𝒳.pot (𝒳.point x l)) _).trans (add_le_add h1 h2)

end WeightedYTD
