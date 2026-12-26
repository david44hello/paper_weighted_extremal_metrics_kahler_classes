/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.LocusIdealSing
public import WeightedYTD.Proofs.Reduction
import all WeightedYTD.Proofs.Reduction

/-!
# Potentials on models

Forms with potentials exist, they are closed, and their differences are divisor forms. On a model that is
obtained from the product by blowups there is a Kähler form in a class `α + 𝒴_0 - ∑ δ_i E_i` with `δ_i ≥ 0`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

namespace LocusModel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {𝒴 : SncModel E M} {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M}

private theorem logDiv_sub_smul (d d' : 𝒴.ι → ℝ) (c : ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv (fun i => d i - c * d' i) y p = 𝒴.logDiv d y p - c * 𝒴.logDiv d' y p := by
  unfold SncModel.logDiv
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- A divisor form plus the pullback of `ω₀` has a potential. -/
theorem exists_isPotential (𝒴 : SncModel E M) (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (d : 𝒴.ι → ℝ) :
    ∃ Θ g, 𝒴.IsPotential ω₀ Θ g d := by
  obtain ⟨θ, g, h1, h2⟩ := LocusSing.exists_isDivisorForm 𝒴 d
  refine ⟨SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + θ, g, fun y hy => ?_, h2⟩
  obtain ⟨G, hG, h3⟩ := h1 y hy
  refine ⟨G, hG, fun a b => ?_⟩
  rw [ev_add, ev_add, h3]

/-- A form with a potential is closed. -/
theorem isClosed_of_isPotential (hω : ω₀.IsClosed) {Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g : 𝒴.Y → ℝ}
    {d : 𝒴.ι → ℝ} (h : 𝒴.IsPotential ω₀ Θ g d) : Θ.IsClosed := by
  let P : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y := SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀
  have h1 : 𝒴.IsDivisorForm (Θ - P) d := by
    refine ⟨g, fun y hy => ?_, h.near_centre⟩
    obtain ⟨G, hG, h3⟩ := h.off_centre y hy
    refine ⟨G, hG, fun a b => ?_⟩
    have h4 := h3 a b
    rw [ev_add] at h4
    rw [ev_sub, h4]
    exact add_sub_cancel_left _ _
  obtain ⟨g', hg', hθ⟩ := exists_isDdc h1
  have h2 := (IsDdc.closed_invariant hg' hθ).1.add (hω.mpullback 𝒴.toM 𝒴.toM_contMDiff_real)
  have h3 : Θ - P + P = Θ := sub_add_cancel Θ P
  rwa [h3] at h2

/-- The difference of two forms with potentials is a divisor form. -/
theorem isDivisorForm_sub {Θ η : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g g' : 𝒴.Y → ℝ} {d d' : 𝒴.ι → ℝ}
    (h : 𝒴.IsPotential ω₀ Θ g d) (h' : 𝒴.IsPotential ω₀ η g' d') :
    𝒴.IsDivisorForm (Θ - η) fun i => d i - d' i := by
  refine ⟨fun y => g y - g' y, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨G, hG, h1⟩ := h.off_centre y hy
    obtain ⟨G', hG', h2⟩ := h'.off_centre y hy
    refine ⟨G - G', ?_, fun a b => ?_⟩
    · filter_upwards [hG, hG'] with p h3 h4
      rw [h3, h4]; rfl
    · rw [ev_sub, h1, h2, ddc_sub, ev_sub, ev_add, ev_add]
      ring
  · obtain ⟨G, hG⟩ := h.near_centre y hy
    obtain ⟨G', hG'⟩ := h'.near_centre y hy
    refine ⟨G - G', ?_⟩
    filter_upwards [hG, hG'] with p h3 h4 hp
    have h5 := logDiv_sub_smul d d' 1 y p
    simp only [one_mul] at h5
    rw [h3 hp, h4 hp, h5]
    change _ = G p - G' p - _
    ring

/-- The potential of a combination of two forms with potentials. -/
theorem isPotential_sub_smul {Θ η : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y} {g g' : 𝒴.Y → ℝ} {d d' : 𝒴.ι → ℝ}
    (h : 𝒴.IsPotential ω₀ Θ g d) (h' : 𝒴.IsPotential ω₀ η g' d') (c : ℝ) :
    𝒴.IsPotential ((1 - c) • ω₀) (Θ - c • η) (fun y => g y - c * g' y) fun i => d i - c * d' i where
  off_centre y hy := by
    obtain ⟨G, hG, h1⟩ := h.off_centre y hy
    obtain ⟨G', hG', h2⟩ := h'.off_centre y hy
    refine ⟨G - c • G', ?_, fun a b => ?_⟩
    · filter_upwards [hG, hG'] with p h3 h4
      rw [h3, h4]; rfl
    · have h3 : (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ((1 - c) • ω₀)).eval₂ y a b =
          (1 - c) * (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀).eval₂ y a b := by
        rw [eval₂_mpullback_rd, eval₂_mpullback_rd, ev_smul]
      rw [ev_sub, ev_smul, h1, h2, ddc_sub, ddc_smul, ev_add, ev_add, ev_add, ev_sub, ev_smul, h3]
      ring
  near_centre y hy := by
    obtain ⟨G, hG⟩ := h.near_centre y hy
    obtain ⟨G', hG'⟩ := h'.near_centre y hy
    refine ⟨G - c • G', ?_⟩
    filter_upwards [hG, hG'] with p h3 h4 hp
    rw [h3 hp, h4 hp, logDiv_sub_smul]
    change _ = G p - c * G' p - _
    ring

/-- The logarithm of the coordinate of the base is the potential of the central fibre. -/
private theorem log_base (𝒴 : SncModel E M) {y p : 𝒴.Y} (hy : 𝒴.Central y)
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) :
    𝒴.logDiv (fun i => 𝒴.mult i) y p = Real.log ‖coordZero (𝒴.base p)‖ := by
  classical
  obtain ⟨h1, h2⟩ := 𝒴.fibre_eq y hy p hp
  have h3 : coordZero (𝒴.base p) ≠ 0 := by
    intro h0
    apply hc
    change 𝒴.base p = _
    revert h0 h1
    generalize 𝒴.base p = b
    induction b using OnePoint.rec with
    | infty => exact fun h1 _ => absurd rfl h1
    | coe z => exact fun _ h0 => by rw [show z = 0 from h0]
  rw [h2] at h3 ⊢
  rw [norm_prod, Real.log_prod fun i hi => norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 h3 i hi)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

section Refinement

variable {𝒵 : SncModel E M} (p : Refinement 𝒴 𝒵)

private theorem ext_point' {X : Type*} [TopologicalSpace X] [T2Space X] {a b : 𝒴.Y → X}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ x l, a (𝒴.point x l) = b (𝒴.point x l)) (y : 𝒴.Y) :
    a y = b y := by
  refine congrFun (ha.ext_on 𝒴.dense_not_central hb fun q hq => ?_) y
  have h1 := 𝒴.point_eq q hq
  rw [← h1]
  exact h _ _

private theorem base_map (y : 𝒴.Y) : 𝒵.base (p.map y) = 𝒴.base y :=
  ext_point' (𝒵.base_continuous.comp p.holomorphic.continuous) 𝒴.base_continuous (fun x l => by
    rw [Function.comp_apply, p.map_point, 𝒵.base_point, 𝒴.base_point]) y

private theorem central_map (y : 𝒴.Y) : 𝒵.Central (p.map y) ↔ 𝒴.Central y := by
  unfold SncModel.Central
  rw [base_map]

private theorem toM_map [T2Space M] : 𝒴.toM = fun y => 𝒵.toM (p.map y) := by
  funext y
  exact ext_point' 𝒴.toM_holomorphic.continuous
    (𝒵.toM_holomorphic.continuous.comp p.holomorphic.continuous) (fun x l => by
      rw [Function.comp_apply, p.map_point, 𝒴.toM_point, 𝒵.toM_point]) y

end Refinement

variable [T2Space M] [CompactSpace M] {D : KahlerTorus E M r}

open KahlerTorus Published

/-- **A Kähler form on a blowup of the product** in a class `α + 𝒴_0 - ∑ δ_i E_i` with `δ_i ≥ 0`. -/
theorem exists_kahler_potential (hE : ExceptionalDivisor E M) (h : D.IsBlowupModel 𝒴) :
    ∃ (η : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g : 𝒴.Y → ℝ) (δ : 𝒴.ι → ℝ), η.IsKahlerForm (E × ℂ) ∧
      (∀ i, 0 ≤ δ i) ∧ 𝒴.IsPotential D.ω₀ η g fun i => 𝒴.mult i - δ i := by
  obtain ⟨𝒳, p, ⟨-, hred, hdiv⟩, hp⟩ := h
  obtain ⟨δ, θ, hδ, -, hθ, β, hβ, hβe⟩ := hE 𝒴 𝒳.toSncModel p 𝒳.Ω hp 𝒳.kahler
  obtain ⟨g₀, hs, hdd⟩ := exists_isDdc hθ
  refine ⟨β, fun y => 𝒳.pot (p.map y) - g₀ y, δ, hβ, hδ, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨G₁, hG₁, h1⟩ := 𝒳.isPotential.off_centre (p.map y) fun h => hy ((central_map p y).1 h)
    obtain ⟨G₂, hG₂⟩ := hs.off y hy
    let G₁f : SmoothFun (E × ℂ) 𝒴.Y := G₁.comp ⟨p.map, p.contMDiff_real⟩
    refine ⟨G₁f - G₂, ?_, fun a b => ?_⟩
    · filter_upwards [p.holomorphic.continuous.continuousAt.eventually hG₁, hG₂] with q h2 h3
      rw [h2, h3]; rfl
    · have h4 : (ddc G₁f).eval₂ y a b = (ddc G₁).eval₂ (p.map y)
          (rd (E × ℂ) (E × ℂ) p.map y a) (rd (E × ℂ) (E × ℂ) p.map y b) :=
        ddc_comp p.holomorphic G₁ (Eventually.of_forall fun _ => rfl) a b
      have h5 := PullData.eval₂_comp p.contMDiff_real 𝒳.toM_contMDiff_real 𝒴.toM_contMDiff_real
        (toM_map p) D.ω₀ y a b
      have h6 := h1 (rd (E × ℂ) (E × ℂ) p.map y a) (rd (E × ℂ) (E × ℂ) p.map y b)
      rw [ev_add] at h6
      rw [hβe, ev_sub, eval₂_mpullback_rd, h6, hdd y hy G₂ hG₂, ddc_sub, ev_add, ev_sub, h4, h5]
      ring
  · have hy' : 𝒳.Central (p.map y) := (central_map p y).2 hy
    obtain ⟨G₁, hG₁⟩ := 𝒳.isPotential.near_centre (p.map y) hy'
    obtain ⟨G₂, hG₂⟩ := hs.near y hy
    let G₁f : SmoothFun (E × ℂ) 𝒴.Y := G₁.comp ⟨p.map, p.contMDiff_real⟩
    refine ⟨G₁f - G₂, ?_⟩
    have hpc : ContinuousAt p.map y := p.holomorphic.continuous.continuousAt
    filter_upwards [hpc.eventually hG₁, hG₂, (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2,
      hpc.eventually ((𝒳.chart (p.map y)).open_source.mem_nhds (𝒳.chart_mem (p.map y)).2)]
      with q h2 h3 h4 h5 hq
    have hq' : ¬𝒳.Central (p.map q) := fun h => hq ((central_map p q).1 h)
    have h6 : 𝒳.div = fun i => (𝒳.mult i : ℝ) := funext fun i => by
      rw [hdiv i, hred i, Nat.cast_one]
    have h7 := logDiv_sub_smul (𝒴 := 𝒴) (fun i => (𝒴.mult i : ℝ)) δ 1 y q
    simp only [one_mul] at h7
    rw [h2 hq', h3 hq, h7, h6, log_base 𝒳.toSncModel hy' h5 hq', log_base 𝒴 hy h4 hq, base_map]
    change _ = G₁ (p.map q) - G₂ q - _
    ring

end LocusModel

end WeightedYTD
