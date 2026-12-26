/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.Vertex
public import WeightedYTD.Proofs.WeightedSlope
public import WeightedYTD.Proofs.Assembly

/-!
# Approximation of rays of finite slope by test configurations

Theorem 4.1 from the vertex lemma, the non-Archimedean Calabi–Yau theorem and the two
equivariant constructions.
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
/-- A potential lies below the Kähler potentials that decrease to it. -/
private theorem le_of_approximates {f : ℕ → D.NAKahler} {φ : DivPoint E M → ℝ}
    (h : D.NAApproximates f φ) (j : ℕ) (v : DivPoint E M) : φ v ≤ (f j).toFun v :=
  (h.1 v).le_of_tendsto (h.2 v) j

/-- The energy is monotone. -/
theorem KahlerTorus.NAFin.energy_mono {φ ψ : D.NAFin} (h : ∀ v, φ.toFun v ≤ ψ.toFun v) :
    φ.energy ≤ ψ.energy := by
  obtain ⟨f, hf⟩ := ψ.exists_approximates
  refine csInf_le_csInf φ.bddBelow ⟨_, f 0, le_of_approximates hf 0, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, fun v => (h v).trans (hg v), rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- A potential is bounded above, because a model function is bounded. -/
private theorem bddAbove_toFun (hP : ModelFunctions E M) (φ : D.NAFin) :
    BddAbove (Set.range φ.toFun) := by
  obtain ⟨f, hf⟩ := φ.exists_approximates
  obtain ⟨C, hC⟩ := (Set.finite_range (f 0).d).bddAbove
  refine ⟨max C 0 - (f 0).c, ?_⟩
  rintro _ ⟨v, rfl⟩
  refine (le_of_approximates hf 0 v).trans (sub_le_sub_right ?_ _)
  have h1 : (f 0).d ≤ max C 0 • fun i => ((f 0).Z.mult i : ℝ) := fun i => by
    have h2 : (1 : ℝ) ≤ (f 0).Z.mult i := by exact_mod_cast hP.mult_pos (f 0).Z i
    have h3 : (f 0).d i ≤ max C 0 := (hC ⟨i, rfl⟩).trans (le_max_left C 0)
    exact h3.trans (le_mul_of_one_le_right (le_max_right C 0) h2)
  have h4 := hP.mono (f 0).Z _ _ h1 v
  rwa [hP.smul, Pi.smul_apply, hP.one, smul_eq_mul, mul_one] at h4

omit [T2Space M] [CompactSpace M] in
/-- A shift by a constant shifts the supremum. If there is no divisorial point, all suprema are zero. -/
private theorem sup_eq_of_shift (hP : ModelFunctions E M) {φ ψ ψ' : D.NAFin}
    (h : ∀ v, ψ'.toFun v = ψ.toFun v + (φ.sup - ψ.sup)) : ψ'.sup = φ.sup := by
  rcases isEmpty_or_nonempty (DivPoint E M) with he | he
  · simp only [NAFin.sup, Real.iSup_of_isEmpty]
  · have h1 : ψ'.sup = ψ.sup + (φ.sup - ψ.sup) := by
      change (⨆ v, ψ'.toFun v) = (⨆ v, ψ.toFun v) + _
      simp only [h]
      exact (ciSup_add (bddAbove_toFun hP ψ) _).symm
    rw [h1, add_sub_cancel]

/-- A shift by a constant keeps the envelope property, with the divisor `d + c 𝒴_0`. -/
private theorem isNAEnvelope_shift (hP : ModelFunctions E M) (hF : FiniteEnergy D) {𝒴 : SncModel E M}
    {d : 𝒴.ι → ℝ} {ψ ψ' : D.NAFin} (hψ : D.IsNAEnvelope ψ (𝒴.modelFun d)) {c : ℝ}
    (h : ∀ v, ψ'.toFun v = ψ.toFun v + c) :
    D.IsNAEnvelope ψ' (𝒴.modelFun (d + c • fun i => (𝒴.mult i : ℝ))) := by
  have h1 : ∀ v, 𝒴.modelFun (d + c • fun i => (𝒴.mult i : ℝ)) v = 𝒴.modelFun d v + c := fun v => by
    rw [hP.add, hP.smul, Pi.add_apply, Pi.smul_apply, hP.one, smul_eq_mul, mul_one]
  refine ⟨fun v => ?_, fun g hg v => ?_⟩
  · rw [h1, h]
    exact add_le_add_left (hψ.1 v) c
  · obtain ⟨g', hg', -⟩ := hF.add_const g (-c)
    have h2 := hψ.2 g' (fun w => by rw [hg']; linarith [hg w, h1 w]) v
    rw [hg'] at h2
    rw [h]
    linarith

/-- **Corollary 4.6.** A potential of energy zero with finite Mabuchi functional `m` is
approximated strongly by envelopes `ψ_j` of model functions of equivariant models, and the values of the
Mabuchi functional converge. -/
theorem exists_envelopes (hP : ModelFunctions E M) (hI : LeInterpolate D) (hF : FiniteEnergy D)
    (hB : CalabiYauVertices D) (hBc : CalabiYauContinuity D) (hQ : D.EquivariantMultiplier)
    {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) {φ : D.NAFin} (hφ : D.IsNAOf U φ) {m : ℝ}
    (hm : φ.IsMabuchi m) :
    ∃ (ψ : ℕ → D.NAFin) (𝒴 : ℕ → Model D) (d : ∀ j, (𝒴 j).ι → ℝ) (m' : ℕ → ℝ),
      (∀ j, D.IsNAEnvelope (ψ j) ((𝒴 j).modelFun (d j)) ∧ (ψ j).IsMabuchi (m' j) ∧
        D.IsBlowupModel (𝒴 j).toSncModel) ∧
        D.NAStrong ψ φ ∧ Tendsto m' atTop (𝓝 m) := by
  obtain ⟨μ, t, hμ, ht, hmeq⟩ := hm
  obtain ⟨H, hH⟩ : ∃ H : ℝ, μ.entropy = H := by
    refine ⟨μ.entropy.toReal, (EReal.coe_toReal (fun h => ?_) fun h => ?_).symm⟩
    · rw [h, EReal.top_add_coe] at hmeq
      exact EReal.coe_ne_top _ hmeq
    · rw [h, EReal.bot_add] at hmeq
      exact EReal.coe_ne_bot _ hmeq
  -- one step: the vertex lemma, the Calabi–Yau theorem and a shift
  have hstep : ∀ j : ℕ, ∃ (ψ : D.NAFin) (𝒴 : Model D) (d : 𝒴.ι → ℝ) (ν : NAMeasure E M) (H' t' : ℝ),
      D.IsNAEnvelope ψ (𝒴.modelFun d) ∧ ψ.IsMA ν ∧ ψ.IsTwist t' ∧ ψ.sup = φ.sup ∧ ν.entropy = H' ∧
        H' ≤ H ∧ 0 ≤ D.naJ ν φ ∧ D.naJ ν φ ≤ (((H + 1) / (j + 1 : ℕ) : ℝ) : EReal) ∧
          D.IsBlowupModel 𝒴.toSncModel := by
    intro j
    obtain ⟨𝒴, d, hblow, hd⟩ := hQ U φ hU hφ (j + 1) (Nat.le_add_left 1 j)
    obtain ⟨w, ν, hw, hν, -, hent, hJ0, hJ⟩ := vertex_lemma hP hI (hF.integrable φ μ hμ)
      (hF.dualEnergy_eq φ μ hμ) hH (Nat.le_add_left 1 j) 𝒴.toSncModel d hd
    obtain ⟨ψ, e, hψ, he⟩ := hB 𝒴.toSncModel w ν hw hν
    obtain ⟨ψ', h1, -, h2, -⟩ := hF.add_const ψ (φ.sup - ψ.sup)
    obtain ⟨t', ht'⟩ := hF.exists_twist ψ'
    have hbot : ν.entropy ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (le_iSup (fun 𝒴 : SncModel E M => (ν.toFun ⟨𝒴.modelFun 𝒴.logCanonical,
        Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal)) 𝒴.toSncModel)
    have hreal : ν.entropy = (ν.entropy.toReal : EReal) :=
      (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hent) hbot).symm
    refine ⟨ψ', 𝒴, _, ν, ν.entropy.toReal, t', isNAEnvelope_shift hP hF he h1, h2 ν hψ, ht',
      sup_eq_of_shift hP h1, hreal, ?_, hJ0, hJ, hblow⟩
    rwa [hreal, EReal.coe_le_coe_iff] at hent
  choose ψ 𝒴 d ν H' t' henv hMA htw hsup hent hle hJ0 hJ hblow using hstep
  -- the dual energy gap tends to zero
  have hJlim : Tendsto (fun j => D.naJ (ν j) φ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (H + 1) / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((continuous_coe_real_ereal.tendsto 0).comp h1) hJ0 hJ
  obtain ⟨hstrong, hνlim, htlim⟩ := hBc φ ψ μ ν hμ hMA hsup hJlim
  -- the entropies converge
  have hHlim : Tendsto H' atTop (𝓝 H) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun j =>
      (hle j).trans_lt ha⟩
    have h1 : (a : EReal) < μ.entropy := by
      rw [hH]
      exact_mod_cast ha
    obtain ⟨𝒵, h𝒵⟩ := lt_iSup_iff.1 h1
    rw [EReal.coe_lt_coe_iff] at h𝒵
    filter_upwards [(hνlim _).eventually (lt_mem_nhds h𝒵)] with j hj
    have h2 := le_iSup (fun 𝒴 : SncModel E M => ((ν j).toFun ⟨𝒴.modelFun 𝒴.logCanonical,
      Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal)) 𝒵
    change _ ≤ (ν j).entropy at h2
    rw [hent j, EReal.coe_le_coe_iff] at h2
    exact hj.trans_le h2
  refine ⟨ψ, 𝒴, d, fun j => H' j + (D.scalAverage / (4 * Real.pi) * (ψ j).energy + t' j),
    fun j => ⟨henv j, ⟨ν j, t' j, hMA j, htw j, ?_⟩, hblow j⟩, hstrong, ?_⟩
  · rw [hent j, EReal.coe_add]
  · rw [hH, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hmeq
    rw [hmeq]
    exact hHlim.add ((hstrong.2.const_mul _).add (htlim t' t htw ht))

/-- Strong convergence controls the energy of the maximum. -/
theorem tendsto_energy_max (hF : FiniteEnergy D) (hS : StrongIntegral D) {φ : D.NAFin}
    {ψ k : ℕ → D.NAFin} (h : D.NAStrong ψ φ)
    (hk : ∀ j v, (k j).toFun v = max ((ψ j).toFun v) (φ.toFun v)) :
    Tendsto (fun j => (k j).energy) atTop (𝓝 φ.energy) := by
  obtain ⟨μ, hμ⟩ := hF.exists_ma φ
  obtain ⟨hbot, htop⟩ := hF.integrable φ μ hμ
  have hint := hS φ ψ k μ hμ h hk
  have hdual := hF.dualEnergy_eq φ μ hμ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, φ.integral μ = a := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  rw [ha] at hint hdual
  have hreal : Tendsto (fun j => ((k j).integral μ).toReal) atTop (𝓝 a) :=
    (EReal.tendsto_toReal (EReal.coe_ne_top a) (EReal.coe_ne_bot a)).comp hint
  have hupper : Tendsto (fun j => φ.energy - a + ((k j).integral μ).toReal) atTop
      (𝓝 φ.energy) := by
    simpa using hreal.const_add (φ.energy - a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun j => NAFin.energy_mono fun v => (hk j v).symm ▸ le_max_right _ _) ?_
  filter_upwards [hint.eventually (isOpen_ne.mem_nhds (EReal.coe_ne_top a)),
    hint.eventually (isOpen_ne.mem_nhds (EReal.coe_ne_bot a))] with j h1 h2
  have h3 : ((k j).energy : EReal) - (k j).integral μ ≤ D.dualEnergy μ :=
    le_iSup (fun φ : D.NAFin => ((φ.energy : EReal) - φ.integral μ)) (k j)
  rw [hdual, ← EReal.coe_toReal h1 h2, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h3
  linarith

/-- Two rays of energy zero have chordal distance at most twice the energy of the maximum of their
potentials. -/
theorem chordal_le_energy_max (hG : DarvasBermanLu D) (hR : OrderedRays D) {U U' : ℝ → D.FinPot}
    {φ φ' k : D.NAFin} (hU : D.IsWeakRay U) (hU' : D.IsWeakRay U') (hφ : D.IsNAOf U φ)
    (hφ' : D.IsNAOf U' φ') (h0 : φ.energy = 0) (h0' : φ'.energy = 0)
    (hk : ∀ v, k.toFun v = max (φ.toFun v) (φ'.toFun v)) : chordal U U' ≤ 2 * k.energy := by
  obtain ⟨W, hW⟩ := hR U U' φ φ' k hU hU' hφ hφ' h0 h0' hk
  have hev : ∀ᶠ s : ℝ in atTop, 0 < s := eventually_gt_atTop 0
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le (x := 0) atTop ?_) ?_
  · filter_upwards [hev] with s hs
    exact div_nonneg dist_nonneg hs.le
  · filter_upwards [hev] with s hs
    have h1 := dist_triangle_left (U s) (U' s) (W s)
    obtain ⟨h2, h3⟩ := hW s hs.le
    rw [div_le_iff₀ hs]
    linarith

omit [T2Space M] [CompactSpace M] in
private theorem isPosWeight_one : D.IsPosWeight fun _ => 1 :=
  ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩, fun _ _ => one_pos⟩

omit [T2Space M] [CompactSpace M] in
private theorem isWeight_const (c : ℝ) : D.IsWeight fun _ => c :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩

/-- One step of the approximation: near the envelope `ψ` there is a test configuration whose ray is close
to `U`, with a slope close to the value of the Mabuchi functional at `ψ`. -/
private theorem exists_test_near (hG : DarvasBermanLu D) (hSD : SjostromDyrefelt D)
    (hX : ConfigurationRays D) (hF : FiniteEnergy D) (hT : RayOfTest D) (hR : OrderedRays D)
    (hQ' : D.EquivariantFujita) {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) {φ : D.NAFin}
    (hφ : D.IsNAOf U φ) (hφ0 : φ.energy = 0) {ψ ψ' k : D.NAFin} {𝒴 : Model D} {d : 𝒴.ι → ℝ} {m : ℝ}
    (hblow : D.IsBlowupModel 𝒴.toSncModel) (hψ : D.IsNAEnvelope ψ (𝒴.modelFun d))
    (hψm : ψ.IsMabuchi m) (hψ' : ∀ v, ψ'.toFun v = ψ.toFun v + -ψ.energy)
    (hk : ∀ v, k.toFun v = max (ψ'.toFun v) (φ.toFun v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (𝒳 : Test D) (W : ℝ → D.FinPot) (c : ℝ), 𝒳.IsRay W ∧ chordal W U ≤ 2 * (k.energy + ε) ∧
      radial D.ordinary W = c ∧
        |c - 4 * Real.pi * D.vol / (finrank ℂ E).factorial * m| ≤ ε := by
  obtain ⟨𝒳, b, hb, hE, hM⟩ := hQ' 𝒴 d ψ m hblow hψ hψm
  choose θ hθ using fun l => (𝒳 l).exists_isDivisorForm fun i => 1 - ((𝒳 l).mult i : ℝ)
  obtain ⟨l, h1, h2⟩ := ((hE.eventually (Metric.ball_mem_nhds _ hε)).and
    ((hM θ hθ).eventually (Metric.ball_mem_nhds _ hε))).exists
  rw [Real.dist_eq] at h1 h2
  obtain ⟨W, hW⟩ := hX (𝒳 l)
  obtain ⟨χ, hχW, hχ0, hχ⟩ := hT (𝒳 l) W hW
  obtain ⟨κ, hκ⟩ := hF.max χ φ
  obtain ⟨k', hk', hk'E, -⟩ := hF.add_const k ε
  refine ⟨𝒳 l, W, (𝒳 l).mabuchiNA (θ l), hW, ?_, ((hSD (𝒳 l) (θ l) (hθ l)).1 W hW).limsup_eq,
    h2.le⟩
  refine (chordal_le_energy_max hG hR hW.1 hU hχW hφ hχ0 hφ0 hκ).trans ?_
  rw [← hk'E]
  refine mul_le_mul_of_nonneg_left (NAFin.energy_mono fun v => ?_) zero_le_two
  rw [hκ, hk', hk]
  refine max_le ?_ ?_
  · have h3 := le_max_left (ψ'.toFun v) (φ.toFun v)
    have h4 := hb l v
    have h5 := (abs_lt.1 h1).1
    rw [hψ'] at h3
    rw [hχ, hψ']
    linarith
  · linarith [le_max_right (ψ'.toFun v) (φ.toFun v)]

/-- **Theorem 4.1** from the two equivariant constructions. -/
theorem KahlerTorus.approximation (hG : DarvasBermanLu D) (hM : ApostolovJubertLahdili D)
    (hSD : SjostromDyrefelt D) (hX : ConfigurationRays D) (hP : ModelFunctions E M)
    (hI : LeInterpolate D) (hF : FiniteEnergy D) (hB : CalabiYauVertices D)
    (hBc : CalabiYauContinuity D) (hS : StrongIntegral D) (hMax : MaximalRay D) (hT : RayOfTest D)
    (hR : OrderedRays D) (hQ : D.EquivariantMultiplier) (hQ' : D.EquivariantFujita) :
    D.Approximation := by
  intro U hU hfin
  haveI : ConnectedSpace M := D.connected
  obtain ⟨φ, m, hφ, hφ0, hφm, hle⟩ := hMax U hU hfin
  obtain ⟨ψ, 𝒴, d, m', hψ, hstrong, hm'⟩ := exists_envelopes hP hI hF hB hBc hQ hU hφ hφm
  -- the envelopes, normalized to energy zero
  choose ψ' hψ' hψ'E _ _ using fun j => hF.add_const (ψ j) (-(ψ j).energy)
  choose k hk using fun j => hF.max (ψ' j) φ
  have hE0 : Tendsto (fun j => (ψ j).energy) atTop (𝓝 0) := hφ0 ▸ hstrong.2
  have hstrong' : D.NAStrong ψ' φ := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [hψ']
      simpa using (hstrong.1 v).add hE0.neg
    · simp only [hψ'E, add_neg_cancel, hφ0]
      exact tendsto_const_nhds
  have hkE : Tendsto (fun j => (k j).energy) atTop (𝓝 0) :=
    hφ0 ▸ tendsto_energy_max hF hS hstrong' hk
  have hε : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose 𝒳 W c hW hdist hrad hc using fun j : ℕ => exists_test_near hG hSD hX hF hT hR hQ' hU hφ hφ0
    (hψ j).2.2 (hψ j).1 (hψ j).2.1 (hψ' j) (hk j) (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
  -- everything is read in the slice
  obtain ⟨z, hz, hz'⟩ := hU.1
  let o : D.Slice := ⟨U 0, hU.2.1 0 le_rfl⟩
  have ho : ∃ z : D.Pot, z.1 = 0 ∧ o.1 = D.toFin z := ⟨z, hz, hz'⟩
  have hSeg := sliceSegmentAxioms hG
  have hUr := isRayFrom_sliceRay hG hU ho
  have hWr := fun j => isRayFrom_sliceRay hG (hW j).1 ho
  have hch : Tendsto (fun j => chordal (W j) U) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => ?_) hdist (by simpa using (hkE.add hε).const_mul 2)
    rw [← chordal_sliceRay (hW j).1.2.1 hU.2.1]
    refine ge_of_tendsto (tendsto_chordal hSeg (hWr j) hUr) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_nonneg dist_nonneg hs.le
  -- the slopes converge to the value at `φ`
  have hclim : Tendsto c atTop (𝓝 (4 * Real.pi * D.vol / (finrank ℂ E).factorial * m)) := by
    have h1 : Tendsto (fun j => c j - 4 * Real.pi * D.vol / (finrank ℂ E).factorial * m' j) atTop
        (𝓝 0) := squeeze_zero_norm hc hε
    simpa using h1.add (hm'.const_mul (4 * Real.pi * D.vol / (finrank ℂ E).factorial))
  have hrlim : Tendsto (fun j => radial D.ordinary (W j)) atTop
      (𝓝 ((4 * Real.pi * D.vol / (finrank ℂ E).factorial * m : ℝ) : EReal)) := by
    simp only [hrad]
    exact (continuous_coe_real_ereal.tendsto _).comp hclim
  -- lower semicontinuity gives the other inequality
  have hEn := energyAxioms D.dim_pos hG hM ho isPosWeight_one (isWeight_const D.scalAverage)
    (balanced_one D.dim_pos)
  have hlsc := hEn.radial_le_liminf hSeg hUr hWr (by
    simpa only [chordal_sliceRay] using hch)
  simp only [radial_sliceRay] at hlsc
  have heq : radial D.ordinary U =
      ((4 * Real.pi * D.vol / (finrank ℂ E).factorial * m : ℝ) : EReal) :=
    le_antisymm (hlsc.trans_eq hrlim.liminf_eq) hle
  exact ⟨𝒳, W, hW, hch, heq ▸ hrlim⟩

end WeightedYTD
