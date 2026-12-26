/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Entropy
public import WeightedYTD.Inputs.Twist
import WeightedYTD.Derived.Compat

/-!
# From decreasing nets to decreasing sequences

The sources write a potential of finite energy as the limit of a decreasing net of Kähler potentials. The definition
`NAFin` asks for a decreasing sequence. Every limit of a net is the limit of a sequence, Section 4 of the paper before
Lemma 4.2. Choose a decreasing sequence in the net whose energies approach the infimum of the energies of the net. Its
limit lies above the potential. For each member of the net a second sequence with the same energies runs below the first one
and below this member. The two limits are ordered and have the same energy, so they are equal by the uniqueness in the
Calabi–Yau theorem.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

omit [T2Space M] [CompactSpace M] in
private theorem integral_le {a b : D.NAFin} (hab : ∀ v, b.toFun v ≤ a.toFun v) (μ : NAMeasure E M) :
    b.integral μ ≤ a.integral μ :=
  le_iInf fun f => le_iInf fun hf => le_iInf fun h =>
    iInf_le_of_le f (iInf_le_of_le (fun v => (hab v).trans (hf v)) (iInf_le _ h))

/-- The energy of Kähler potentials is monotone. -/
private theorem kahler_energy_le (hE : EnergyMeasure D) {f g : D.NAKahler} (h : ∀ v, f.toFun v ≤ g.toFun v) :
    f.energy ≤ g.energy := by
  obtain ⟨ψ, h1, h2⟩ := hE.of_kahler f
  rw [← h2]
  exact csInf_le ψ.bddBelow ⟨g, fun v => (h1 v).trans_le (h v), rfl⟩

/-- Two ordered potentials of finite energy with the same energy are equal. -/
theorem eq_of_le_of_energy_eq (hE : EnergyMeasure D) (hI : CalabiYauInverse D) (hC : DecreasingContinuity D)
    {a b : D.NAFin} (hab : ∀ v, b.toFun v ≤ a.toFun v) (he : a.energy = b.energy) : a.toFun = b.toFun := by
  obtain ⟨μ, hμ⟩ := hE.exists_ma a
  obtain ⟨κ, hκ⟩ := hE.exists_ma b
  obtain ⟨v₀, hv₀, -⟩ := hC.exists_trivial
  haveI : Nonempty (DivPoint E M) := ⟨v₀⟩
  have hsup : ∀ φ : D.NAFin, φ.sup = φ.toFun v₀ := fun φ =>
    le_antisymm (ciSup_le (hv₀ φ)) (le_ciSup (f := φ.toFun) ⟨φ.toFun v₀, by rintro _ ⟨v, rfl⟩; exact hv₀ φ v⟩ v₀)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, a.integral μ = x :=
    ⟨(a.integral μ).toReal, (EReal.coe_toReal (hE.integrable a μ hμ).2 (hE.integrable a μ hμ).1).symm⟩
  have hdual := hE.dualEnergy_eq a μ hμ
  have hint : b.integral μ = x := by
    refine le_antisymm ((integral_le hab μ).trans_eq hx) ?_
    have h1 : (b.energy : EReal) - b.integral μ ≤ D.dualEnergy μ :=
      le_iSup (fun φ : D.NAFin => (φ.energy : EReal) - φ.integral μ) b
    rw [hdual, hx, he] at h1
    induction hb : b.integral μ using EReal.rec with
    | bot =>
      rw [hb, EReal.coe_sub_bot, ← EReal.coe_sub, top_le_iff] at h1
      exact absurd h1 (EReal.coe_ne_top _)
    | coe y =>
      rw [hb, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
      exact EReal.coe_le_coe_iff.2 (by linarith)
    | top => exact le_top
  have hJ : D.naJ μ b = 0 := by
    rw [naJ, hdual, hint, hx, he, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_zero]
    congr 1
    ring
  obtain ⟨a', h1, h2, h3, -⟩ := (finiteEnergy hE).add_const a (b.sup - a.sup)
  have hs : a'.sup = b.sup := by
    rw [hsup a', h1, ← hsup a]
    ring
  have h4 := (hI b (fun _ => a') κ (fun _ => μ) hκ (fun _ => h3 μ hμ) (fun _ => hs)
    (by rw [hJ]; exact tendsto_const_nhds)).1
  have h5 : a'.energy = b.energy := tendsto_nhds_unique tendsto_const_nhds h4.2
  have h6 : b.sup - a.sup = 0 := by
    rw [h2, he] at h5
    linarith
  funext v
  have h7 : a'.toFun v = b.toFun v := tendsto_nhds_unique tendsto_const_nhds (h4.1 v)
  rw [h1, h6, add_zero] at h7
  exact h7

omit [T2Space M] [CompactSpace M] in
/-- In a directed set of Kähler potentials there is a decreasing sequence below a given one. -/
private theorem exists_decreasing {K : Set D.NAKahler}
    (hK : ∀ f ∈ K, ∀ g ∈ K, ∃ h ∈ K, (∀ v, h.toFun v ≤ f.toFun v) ∧ ∀ v, h.toFun v ≤ g.toFun v)
    (g : ℕ → D.NAKahler) (hg : ∀ n, g n ∈ K) :
    ∃ f : ℕ → D.NAKahler, (∀ n, f n ∈ K) ∧ (∀ n v, (f n).toFun v ≤ (g n).toFun v) ∧
      ∀ v, Antitone fun n => (f n).toFun v := by
  choose m hm hm1 hm2 using hK
  let F : ℕ → {f : D.NAKahler // f ∈ K} := fun n =>
    Nat.rec ⟨g 0, hg 0⟩ (fun k x => ⟨m x.1 x.2 (g (k + 1)) (hg _), hm _ _ _ _⟩) n
  refine ⟨fun n => (F n).1, fun n => (F n).2, fun n v => ?_, fun v => antitone_nat_of_succ_le fun n => ?_⟩
  · cases n with
    | zero => exact le_rfl
    | succ k => exact hm2 (F k).1 (F k).2 (g (k + 1)) (hg _) v
  · exact hm1 (F n).1 (F n).2 (g (n + 1)) (hg _) v

omit [T2Space M] [CompactSpace M] in
/-- A decreasing sequence of Kähler potentials above `p` has a limit of finite energy. -/
private theorem exists_limit {p : DivPoint E M → ℝ}
    (hb : BddBelow {e : ℝ | ∃ f : D.NAKahler, (∀ v, p v ≤ f.toFun v) ∧ e = f.energy})
    {f : ℕ → D.NAKahler} (hp : ∀ n v, p v ≤ (f n).toFun v) (hf : ∀ v, Antitone fun n => (f n).toFun v) :
    ∃ ψ : D.NAFin, D.NAApproximates f ψ.toFun ∧ ∀ v, p v ≤ ψ.toFun v := by
  have h1 : ∀ v, Tendsto (fun n => (f n).toFun v) atTop (𝓝 (⨅ n, (f n).toFun v)) := fun v =>
    tendsto_atTop_ciInf (hf v) ⟨p v, by rintro _ ⟨n, rfl⟩; exact hp n v⟩
  have h2 : ∀ v, p v ≤ ⨅ n, (f n).toFun v := fun v => le_ciInf fun n => hp n v
  refine ⟨⟨fun v => ⨅ n, (f n).toFun v, ⟨f, hf, h1⟩, hb.mono ?_⟩, ⟨hf, h1⟩, h2⟩
  rintro e ⟨F, hF, rfl⟩
  exact ⟨F, fun v => (h2 v).trans (hF v), rfl⟩

/-- **From nets to sequences.** A potential of finite energy that is given by a decreasing net is given by a decreasing
sequence. -/
theorem exists_finPotential (hE : EnergyMeasure D) (hI : CalabiYauInverse D) (hC : DecreasingContinuity D)
    {p : DivPoint E M → ℝ} (hp : IsNetPotential D p) : ∃ φ : D.NAFin, φ.toFun = p := by
  obtain ⟨⟨K, hne, hK, hinf⟩, hb⟩ := hp
  have hle : ∀ f ∈ K, ∀ v, p v ≤ f.toFun v := fun f hf v => (hinf v).1 ⟨f, hf, rfl⟩
  have hbS : BddBelow (NAKahler.energy '' K) := by
    refine hb.mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hle f hf, rfl⟩
  have hlow : ∀ f ∈ K, sInf (NAKahler.energy '' K) ≤ f.energy := fun f hf => csInf_le hbS ⟨f, hf, rfl⟩
  have hex : ∀ n : ℕ, ∃ g ∈ K, g.energy < sInf (NAKahler.energy '' K) + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne.image NAKahler.energy)
      (lt_add_of_pos_right (sInf (NAKahler.energy '' K)) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
    exact ⟨g, hg, h⟩
  choose g hgK hg using hex
  have hlim : Tendsto (fun n : ℕ => sInf (NAKahler.energy '' K) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (sInf (NAKahler.energy '' K))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (sInf (NAKahler.energy '' K))
  obtain ⟨f, hfK, hfg, hf⟩ := exists_decreasing hK g hgK
  obtain ⟨ψ, hψ, hpψ⟩ := exists_limit hb (fun n => hle _ (hfK n)) hf
  have hfe : Tendsto (fun n => (f n).energy) atTop (𝓝 (sInf (NAKahler.energy '' K))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => hlow _ (hfK n))
      fun n => (kahler_energy_le hE (hfg n)).trans (hg n).le
  have hψe := tendsto_nhds_unique (hC.energy ψ f hψ) hfe
  refine ⟨ψ, funext fun v => le_antisymm ((hinf v).2 ?_) (hpψ v)⟩
  rintro _ ⟨k, hk, rfl⟩
  choose m hmK hm1 hm2 using fun n => hK (f n) (hfK n) k hk
  obtain ⟨f', hfK', hfm, hf'⟩ := exists_decreasing hK m hmK
  obtain ⟨χ, hχ, -⟩ := exists_limit hb (fun n => hle _ (hfK' n)) hf'
  have hχe := tendsto_nhds_unique (hC.energy χ f' hχ)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfe (fun n => hlow _ (hfK' n))
      fun n => kahler_energy_le hE fun w => (hfm n w).trans (hm1 n w))
  have hχψ : ∀ w, χ.toFun w ≤ ψ.toFun w := fun w =>
    le_of_tendsto_of_tendsto' (hχ.2 w) (hψ.2 w) fun n => (hfm n w).trans (hm1 n w)
  rw [eq_of_le_of_energy_eq hE hI hC hχψ (hψe.trans hχe.symm)]
  exact le_of_tendsto' (hχ.2 v) fun n => (hfm n v).trans (hm2 n v)

/-- The Calabi–Yau theorem for vertices with a decreasing sequence. -/
theorem calabiYauVertices (hE : EnergyMeasure D) (hI : CalabiYauInverse D) (hC : DecreasingContinuity D)
    (h : CalabiYauNet D) : CalabiYauVertices D := fun 𝒴 w ν hw hν => by
  obtain ⟨p, d, hp, h1⟩ := h 𝒴 w ν hw hν
  obtain ⟨ψ, hψ⟩ := exists_finPotential hE hI hC hp
  exact ⟨ψ, d, h1 ψ hψ⟩

/-- Rays of finite slope with a decreasing sequence. -/
theorem finiteSlopeRays (hE : EnergyMeasure D) (hI : CalabiYauInverse D) (hC : DecreasingContinuity D)
    (h : FiniteSlopeRaysNet D) : FiniteSlopeRays D := fun U hU hfin => by
  obtain ⟨p, hp, h1⟩ := h U hU hfin
  obtain ⟨φ, hφ⟩ := exists_finPotential hE hI hC hp
  exact ⟨φ, h1 φ hφ⟩

end WeightedYTD
