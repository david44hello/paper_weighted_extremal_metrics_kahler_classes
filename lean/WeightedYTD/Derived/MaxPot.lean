/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Rays
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax

/-!
# The maximum of two potentials

A smooth maximum of two invariant Kähler potentials is an invariant Kähler potential. So the maximum of two functions that
represent points of `𝓔^{1,T}` represents such a point, too. The smooth maximum and its Levi form come from the public library.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- A smooth invariant Kähler potential between `max a b + c` and `max a b + c + ε`. -/
theorem exists_smooth_max (a b : D.Pot) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∃ v : D.Pot, ∀ x, max (a.1 x) (b.1 x) + c ≤ v.1 x ∧ v.1 x ≤ max (a.1 x) (b.1 x) + c + ε := by
  have hf : ContDiff ℝ ∞ fun t => regMax ε t + c := (contDiff_regMax ε).add contDiff_const
  have hd : deriv (fun t => regMax ε t + c) = deriv (regMax ε) := funext fun t => deriv_add_const c
  let g : SmoothFun E M := a.1 - b.1
  let fg : SmoothFun E M := ⟨(fun t => regMax ε t + c) ∘ g, hf.contMDiff.comp g.contMDiff⟩
  have hform : addDdc D.ω₀ (b.1 + fg) = addDdc D.ω₀ b.1 + (Real.pi)⁻¹ • realIDelDelBar E fg := by
    simp only [addDdc, ddc, map_add, smul_add, add_assoc]
  have hk : (addDdc D.ω₀ (b.1 + fg)).IsKahlerForm E := by
    rw [hform]
    refine SmoothTwoForm.isKahlerForm_iff.mpr
      ⟨b.kahler.isClosed.add ((isClosed_realIDelDelBar fg).smul _),
        ⟨b.kahler.compatible.invariant.add ((invariant_realIDelDelBar fg).smul _), ?_⟩⟩
    rw [SmoothTwoForm.tames_iff]
    intro x v hv
    have h1 := SmoothTwoForm.tames_iff.1 a.kahler.tames x v hv
    have h2 := SmoothTwoForm.tames_iff.1 b.kahler.tames x v hv
    have h3 := realIDelDelBar_comp_ge_of_convex hf (fun t => by rw [hd]; exact deriv_deriv_regMax_nonneg hε t) g x v
    obtain ⟨h4, h5⟩ := deriv_regMax_mem_Icc ε (g x)
    rw [hd] at h3
    have h6 : realIDelDelBar E g = realIDelDelBar E a.1 - realIDelDelBar E b.1 := map_sub _ _ _
    rw [h6] at h3
    simp only [addDdc, ddc, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, SmoothBundleForm.eval₂_sub, smul_eq_mul] at h1 h2 h3 ⊢
    have hpi : 0 < (Real.pi)⁻¹ := inv_pos.2 Real.pi_pos
    have h7 := mul_le_mul_of_nonneg_left h3 hpi.le
    set t := deriv (regMax ε) (g x)
    rcases h4.eq_or_lt with h8 | h8
    · rw [← h8] at h7
      linarith
    · have h9 := mul_pos h8 h1
      have h10 := mul_nonneg (sub_nonneg.2 h5) h2.le
      linarith
  refine ⟨⟨b.1 + fg, hk, fun s x => ?_⟩, fun x => ?_⟩
  · change b.1 (D.T.real s x) + (regMax ε (a.1 (D.T.real s x) - b.1 (D.T.real s x)) + c) = b.1 x + (regMax ε (a.1 x - b.1 x) + c)
    rw [a.invariant, b.invariant]
  · change _ ≤ b.1 x + (regMax ε (a.1 x - b.1 x) + c) ∧ b.1 x + (regMax ε (a.1 x - b.1 x) + c) ≤ _
    have h1 := max_zero_le_regMax hε (a.1 x - b.1 x)
    have h2 := regMax_le_max_zero_add hε (a.1 x - b.1 x)
    have h3 : max (a.1 x) (b.1 x) = b.1 x + max (a.1 x - b.1 x) 0 := by
      rw [← max_add_add_left, add_zero, add_sub_cancel]
    rw [h3]
    constructor <;> linarith

variable [T2Space M] [CompactSpace M]

/-- A smooth potential represents its point of `𝓔^{1,T}`. -/
theorem representsE_toFin (u : D.Pot) : D.RepresentsE (D.toFin u) fun p => (u.1 p : EReal) :=
  ⟨fun _ => u, fun _ => antitone_const, fun _ => tendsto_const_nhds, tendsto_const_nhds⟩

/-- **The maximum of two potentials of finite energy.** If `f` and `g` represent points of `𝓔^{1,T}`, so does `max f g`. -/
theorem exists_representsE_max (hO : OrderedDistance D) {x y : D.FinPot} {f g : M → EReal} (hx : D.RepresentsE x f)
    (hy : D.RepresentsE y g) : ∃ z : D.FinPot, D.RepresentsE z fun p => max (f p) (g p) := by
  obtain ⟨a, ha, haf, hax⟩ := hx
  obtain ⟨b, hb, hbg, -⟩ := hy
  have hpos : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  have hlim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose v hv using fun j : ℕ => exists_smooth_max (a j) (b j) (hpos j) (2 * (1 / 2) ^ j)
  have hanti : ∀ p, Antitone fun j => (v j).1 p := fun p => antitone_nat_of_succ_le fun j => by
    have h1 := (hv (j + 1) p).2
    have h2 := (hv j p).1
    have h3 : max ((a (j + 1)).1 p) ((b (j + 1)).1 p) ≤ max ((a j).1 p) ((b j).1 p) :=
      max_le_max (ha p j.le_succ) (hb p j.le_succ)
    have h4 := hpos j
    rw [pow_succ] at h1
    linarith
  -- the energies decrease and are bounded below
  have hdist : ∀ u w : D.Pot, (∀ p, u.1 p ≤ w.1 p) →
      dist (D.toFin u) (D.toFin w) = D.energyFin (D.toFin w) - D.energyFin (D.toFin u) := fun u w h =>
    hO _ _ ⟨_, _, representsE_toFin u, representsE_toFin w, fun p => EReal.coe_le_coe_iff.2 (h p)⟩
  have hmono : ∀ u w : D.Pot, (∀ p, u.1 p ≤ w.1 p) → D.energyFin (D.toFin u) ≤ D.energyFin (D.toFin w) := fun u w h => by
    have h1 := hdist u w h
    have h2 : 0 ≤ dist (D.toFin u) (D.toFin w) := dist_nonneg
    linarith
  have hcont : Continuous D.energyFin := UniformSpace.Completion.continuous_extension
  have hea : Tendsto (fun j => D.energyFin (D.toFin (a j))) atTop (𝓝 (D.energyFin x)) := (hcont.tendsto x).comp hax
  have hanE : Antitone fun j => D.energyFin (D.toFin (v j)) := fun i j hij => hmono _ _ fun p => hanti p hij
  have hbdd : BddBelow (Set.range fun j => D.energyFin (D.toFin (v j))) := by
    obtain ⟨B, hB⟩ := hea.bddBelow_range
    refine ⟨B, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine (hB ⟨j, rfl⟩).trans (hmono _ _ fun p => ?_)
    have h1 := (hv j p).1
    have h2 := hpos j
    linarith [le_max_left ((a j).1 p) ((b j).1 p)]
  have hE := tendsto_atTop_ciInf hanE hbdd
  have hcau : CauchySeq fun j => D.toFin (v j) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => D.energyFin (D.toFin (v N)) - ⨅ j, D.energyFin (D.toFin (v j))) ?_
      (by simpa using hE.sub_const (⨅ j, D.energyFin (D.toFin (v j))))
    have key : ∀ n m N : ℕ, N ≤ n → n ≤ m → dist (D.toFin (v n)) (D.toFin (v m)) ≤
        D.energyFin (D.toFin (v N)) - ⨅ j, D.energyFin (D.toFin (v j)) := fun n m N h1 h2 => by
      rw [dist_comm, hdist _ _ fun p => hanti p h2]
      exact sub_le_sub (hanE h1) (ciInf_le hbdd m)
    intro n m N h1 h2
    rcases le_total n m with h | h
    · exact key n m N h1 h
    · rw [dist_comm]
      exact key m n N h2 h
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨z, v, hanti, fun p => ?_, hz⟩
  have h1 : Tendsto (fun j => ((max ((a j).1 p) ((b j).1 p) : ℝ) : EReal)) atTop (𝓝 (max (f p) (g p))) := by
    have h0 : ∀ s t : ℝ, ((max s t : ℝ) : EReal) = max (s : EReal) t := fun s t => EReal.coe_strictMono.monotone.map_max
    simp only [h0]
    exact (haf p).max (hbg p)
  have h2 : Tendsto (fun j : ℕ => ((3 * (1 / 2 : ℝ) ^ j : ℝ) : EReal)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => 3 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by simpa using hlim.const_mul 3
    exact (continuous_coe_real_ereal.tendsto 0).comp h3
  have h4 : Tendsto (fun j : ℕ => ((max ((a j).1 p) ((b j).1 p) : ℝ) : EReal) + ((3 * (1 / 2 : ℝ) ^ j : ℝ) : EReal)) atTop
      (𝓝 (max (f p) (g p))) := by
    have h5 : Tendsto _ atTop (𝓝 (max (f p) (g p) + 0)) :=
      (EReal.continuousAt_add (p := (max (f p) (g p), 0)) (Or.inr EReal.zero_ne_bot)
        (Or.inr EReal.zero_ne_top)).tendsto.comp (h1.prodMk_nhds h2)
    rw [add_zero] at h5
    exact h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h4 (fun j => ?_) fun j => ?_
  · have h5 := (hv j p).1
    have h6 := hpos j
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · have h5 := (hv j p).2
    change (((v j).1 p : ℝ) : EReal) ≤ _
    rw [← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (by linarith)

end WeightedYTD
