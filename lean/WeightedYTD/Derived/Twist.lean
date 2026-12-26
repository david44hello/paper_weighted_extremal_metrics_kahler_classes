/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Twist

/-!
# Continuity of the twisted energy

The estimate for Kähler potentials passes to potentials of finite energy along decreasing sequences. So the
twisted energy converges when `J(MA(ψ_j), φ) → 0` and the energies are bounded.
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

/-- The potential `f - c`. -/
private def shift (f : D.NAKahler) (c : ℝ) : D.NAKahler := { f with c := f.c + c }

omit [T2Space M] [CompactSpace M] in
private theorem shift_toFun (f : D.NAKahler) (c : ℝ) (v : DivPoint E M) :
    (shift f c).toFun v = f.toFun v - c := by
  simp only [NAKahler.toFun, shift]
  ring

omit [T2Space M] [CompactSpace M] in
private theorem shift_energy (f : D.NAKahler) (c : ℝ) : (shift f c).energy = f.energy - c := by
  simp only [NAKahler.energy, shift]
  ring

omit [CompactSpace M] in
private theorem shift_twist (f : D.NAKahler) (c : ℝ) :
    (shift f c).twist = f.twist + c * (D.scalAverage / (4 * Real.pi)) :=
  (congrArg (_ + ·) (add_mul _ _ _)).trans (add_assoc _ _ _).symm

omit [T2Space M] [CompactSpace M] in
private theorem integralMA_sub_const (f : D.NAKahler) (h k : DivPoint E M → ℝ) (c c' : ℝ) :
    (f.integralMA fun v => h v - c' - (k v - c)) =
      (f.integralMA fun v => h v - k v) + (c - c') * f.integralMA fun _ => 1 := by
  simp only [NAKahler.integralMA]
  rw [mul_left_comm, ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [T2Space M] [CompactSpace M] in
/-- A shift of both arguments changes `J` by a multiple of the defect of the total mass. -/
private theorem shift_pairJ (f g : D.NAKahler) (c c' : ℝ) :
    (shift f c).pairJ (shift g c') = f.pairJ g + (c - c') * ((f.integralMA fun _ => 1) - 1) := by
  have h1 : ((shift f c).integralMA fun v => (shift g c').toFun v - (shift f c).toFun v) =
      (f.integralMA fun v => g.toFun v - f.toFun v) + (c - c') * f.integralMA fun _ => 1 := by
    simp only [shift_toFun]
    exact integralMA_sub_const f g.toFun f.toFun c c'
  rw [NAKahler.pairJ, h1, shift_energy, shift_energy, NAKahler.pairJ]
  ring

omit [T2Space M] [CompactSpace M] in
/-- A function that is maximal at `v₀` has there its supremum. -/
private theorem iSup_eq_of_max {h : DivPoint E M → ℝ} {v₀ : DivPoint E M} (h0 : ∀ v, h v ≤ h v₀) :
    (⨆ v, h v) = h v₀ :=
  haveI : Nonempty (DivPoint E M) := ⟨v₀⟩
  le_antisymm (ciSup_le h0) (le_ciSup (f := h) ⟨h v₀, by rintro _ ⟨v, rfl⟩; exact h0 v⟩ v₀)

omit [CompactSpace M] in
/-- The estimate for arbitrary suprema: all terms are written for the potentials `φ - sup φ` and
`ψ - sup ψ`. -/
private theorem exists_twist_estimate_sup (hP : ModelFunctions E M) (hE : TwistEstimate D)
    (hC : DecreasingContinuity D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ ψ : D.NAFin) (μ : NAMeasure E M) (s t J : ℝ), φ.IsMA μ →
      φ.IsTwist s → ψ.IsTwist t → D.naJ μ ψ = J →
        |(s + φ.sup * (D.scalAverage / (4 * Real.pi))) -
            (t + ψ.sup * (D.scalAverage / (4 * Real.pi)))| ≤
          C * J ^ ((2 : ℝ) ^ (-(finrank ℂ E : ℝ))) *
            (1 + |φ.energy - φ.sup| + |ψ.energy - ψ.sup|) ^
              (1 - (2 : ℝ) ^ (-(finrank ℂ E : ℝ))) := by
  obtain ⟨C, hC0, hest⟩ := hE
  refine ⟨C, hC0, fun φ ψ μ s t J hμ hs ht hJ => ?_⟩
  obtain ⟨v₀, hv, hv'⟩ := hC.exists_trivial
  obtain ⟨f, hf⟩ := φ.exists_approximates
  obtain ⟨g, hg⟩ := ψ.exists_approximates
  have ha0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(finrank ℂ E : ℝ)) := by positivity
  have ha1 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(finrank ℂ E : ℝ)) :=
    sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (neg_nonpos.2 (Nat.cast_nonneg _)))
  -- the suprema are the values at the trivial valuation
  have hfs : Tendsto (fun j => (f j).toFun v₀) atTop (𝓝 φ.sup) := by
    rw [NAFin.sup, iSup_eq_of_max (hv φ)]
    exact hf.2 v₀
  have hgs : Tendsto (fun j => (g j).toFun v₀) atTop (𝓝 ψ.sup) := by
    rw [NAFin.sup, iSup_eq_of_max (hv ψ)]
    exact hg.2 v₀
  have hsup : ∀ h : D.NAKahler, (⨆ v, (shift h (h.toFun v₀)).toFun v) = 0 := fun h => by
    rw [iSup_eq_of_max (v₀ := v₀) fun v => ?_, shift_toFun, sub_self]
    rw [shift_toFun, shift_toFun]
    exact sub_le_sub_right (hv' h v) _
  -- the total mass converges to one
  have hone : (fun _ => 1 : DivPoint E M → ℝ) ∈ PLFun E M :=
    Submodule.subset_span ⟨v₀.Z, fun i => v₀.Z.mult i, funext fun v => (hP.one v₀.Z v).symm⟩
  have hmass : Tendsto (fun j => (f j).integralMA fun _ => 1) atTop (𝓝 1) := by
    have h1 := hμ f hf ⟨fun _ => 1, hone⟩
    rwa [μ.mass ⟨fun _ => 1, hone⟩ fun _ => rfl] at h1
  -- the limits of all terms
  have hJlim : Tendsto (fun j => (shift (f j) ((f j).toFun v₀)).pairJ
      (shift (g j) ((g j).toFun v₀))) atTop (𝓝 J) := by
    have h1 := hC.pairJ φ ψ f g μ hf hg hμ
    rw [hJ, EReal.tendsto_coe] at h1
    simp only [shift_pairJ]
    simpa using h1.add ((hfs.sub hgs).mul (hmass.sub_const 1))
  have hEf : Tendsto (fun j => (shift (f j) ((f j).toFun v₀)).energy) atTop
      (𝓝 (φ.energy - φ.sup)) := by
    simp only [shift_energy]
    exact (hC.energy φ f hf).sub hfs
  have hEg : Tendsto (fun j => (shift (g j) ((g j).toFun v₀)).energy) atTop
      (𝓝 (ψ.energy - ψ.sup)) := by
    simp only [shift_energy]
    exact (hC.energy ψ g hg).sub hgs
  have hTf : Tendsto (fun j => (shift (f j) ((f j).toFun v₀)).twist) atTop
      (𝓝 (s + φ.sup * (D.scalAverage / (4 * Real.pi)))) := by
    simp only [shift_twist]
    exact (hs f hf).add (hfs.mul_const _)
  have hTg : Tendsto (fun j => (shift (g j) ((g j).toFun v₀)).twist) atTop
      (𝓝 (t + ψ.sup * (D.scalAverage / (4 * Real.pi)))) := by
    simp only [shift_twist]
    exact (ht g hg).add (hgs.mul_const _)
  exact le_of_tendsto_of_tendsto' (hTf.sub hTg).abs
    ((((Real.continuous_rpow_const ha0).tendsto J).comp hJlim).const_mul C |>.mul
      (((Real.continuous_rpow_const ha1).tendsto _).comp ((hEf.abs.const_add 1).add hEg.abs)))
    fun j => hest _ _ (hsup (f j)) (hsup (g j))

/-- The estimate for the twisted energies of potentials of finite energy. -/
theorem exists_twist_estimate (hP : ModelFunctions E M) (hE : TwistEstimate D) (hC : DecreasingContinuity D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ ψ : D.NAFin) (μ : NAMeasure E M) (s t J : ℝ), φ.sup = 0 → ψ.sup = 0 → φ.IsMA μ →
      φ.IsTwist s → ψ.IsTwist t → D.naJ μ ψ = J →
        |s - t| ≤ C * J ^ ((2 : ℝ) ^ (-(finrank ℂ E : ℝ))) *
          (1 + |φ.energy| + |ψ.energy|) ^ (1 - (2 : ℝ) ^ (-(finrank ℂ E : ℝ))) := by
  obtain ⟨C, hC0, hest⟩ := exists_twist_estimate_sup hP hE hC
  refine ⟨C, hC0, fun φ ψ μ s t J hφ hψ hμ hs ht hJ => ?_⟩
  simpa only [hφ, hψ, zero_mul, add_zero, sub_zero] using hest φ ψ μ s t J hμ hs ht hJ

/-- The inverse Monge–Ampère operator is continuous, and the twisted energies converge. -/
theorem calabiYauContinuity (hP : ModelFunctions E M) (hF : FiniteEnergy D) (hE : TwistEstimate D)
    (hC : DecreasingContinuity D) (hI : CalabiYauInverse D) : CalabiYauContinuity D := by
  intro φ ψ μ ν hμ hν hsup hJ
  obtain ⟨hstrong, hweak⟩ := hI φ ψ μ ν hμ hν hsup hJ
  refine ⟨hstrong, hweak, fun t t₀ ht ht₀ => ?_⟩
  obtain ⟨C, -, hest⟩ := exists_twist_estimate_sup hP hE hC
  have ha0 : (0 : ℝ) < (2 : ℝ) ^ (-(finrank ℂ E : ℝ)) := by positivity
  have ha1 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(finrank ℂ E : ℝ)) :=
    sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (neg_nonpos.2 (Nat.cast_nonneg _)))
  have hJreal : Tendsto (fun j => (D.naJ (ν j) φ).toReal) atTop (𝓝 0) :=
    (EReal.tendsto_toReal EReal.zero_ne_top EReal.zero_ne_bot).comp hJ
  -- the right-hand side of the estimate tends to zero
  have hbound : Tendsto (fun j => C * (D.naJ (ν j) φ).toReal ^ ((2 : ℝ) ^ (-(finrank ℂ E : ℝ))) *
      (1 + |(ψ j).energy - φ.sup| + |φ.energy - φ.sup|) ^
        (1 - (2 : ℝ) ^ (-(finrank ℂ E : ℝ)))) atTop (𝓝 0) := by
    have h1 := (((Real.continuous_rpow_const ha0.le).tendsto 0).comp hJreal).const_mul C
    rw [Real.zero_rpow ha0.ne', mul_zero] at h1
    have h2 := ((Real.continuous_rpow_const ha1).tendsto _).comp
      (((hstrong.2.sub_const φ.sup).abs.const_add 1).add_const |φ.energy - φ.sup|)
    simpa only [zero_mul, Function.comp_def] using h1.mul h2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ hbound)
  filter_upwards [hJ.eventually (isOpen_ne.mem_nhds EReal.zero_ne_top),
    hJ.eventually (isOpen_ne.mem_nhds EReal.zero_ne_bot)] with j h1 h2
  have h3 := hest (ψ j) φ (ν j) (t j) t₀ _ (hν j) (ht j) ht₀ (EReal.coe_toReal h1 h2).symm
  rwa [hsup j, add_sub_add_right_eq_sub, ← Real.dist_eq] at h3

end WeightedYTD
