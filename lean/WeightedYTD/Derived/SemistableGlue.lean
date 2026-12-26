/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Inputs.Reduction
import all WeightedYTD.Proofs.WeightedSlope
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Forms from local potentials, and the central fibre

A function with the logarithmic singularity of a vertical divisor and smooth local potentials give a form in the
class of the divisor that is `dd^c` of the chosen local potential at each point. The central fibre is not empty.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.SemistableGlue

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- The proof is the one of `SncModel.exists_isDivisorForm'` in `Proofs.WeightedSlope`. -/
theorem exists_form_of_potential (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (g : 𝒴.Y → ℝ)
    (G : 𝒴.Y → SmoothFun (E × ℂ) 𝒴.Y) (hGn : ∀ y, ¬𝒴.Central y → g =ᶠ[𝓝 y] G y)
    (hGc : ∀ y, 𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G y p - 𝒴.logDiv d y p) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y, 𝒴.IsDivisorForm θ d ∧
      ∀ y, ∀ a b : E × ℂ, θ.eval₂ y a b = (ddc (G y)).eval₂ y a b := by
  have hopen : ∀ {y}, ¬𝒴.Central y → ∀ᶠ p in 𝓝 y, ¬𝒴.Central p := fun {y} hy =>
    𝒴.isClosed_central.isOpen_compl.mem_nhds hy
  -- the local forms agree
  have key : ∀ y₀, ∀ᶠ p in 𝓝 y₀, ∀ a b : E × ℂ,
      (ddc (G p)).eval₂ p a b = (ddc (G y₀)).eval₂ p a b := fun y₀ => by
    have hsub : ∀ {p : 𝒴.Y} {L : SmoothFun (E × ℂ) 𝒴.Y},
        (∀ a b : E × ℂ, (ddc L).eval₂ p a b = 0) → (G p : 𝒴.Y → ℝ) =ᶠ[𝓝 p] (G y₀ + (-1 : ℝ) • L :
          SmoothFun (E × ℂ) 𝒴.Y) → ∀ a b : E × ℂ, (ddc (G p)).eval₂ p a b =
            (ddc (G y₀)).eval₂ p a b := fun {p L} hL0 h a b => by
      rw [ddc_congr h, ddc_add_eval, ddc_smul_eval, hL0, mul_zero, add_zero]
    by_cases hy : 𝒴.Central y₀
    · filter_upwards [(hGc y₀ hy).eventually_nhds,
        (𝒴.chart y₀).open_source.mem_nhds (𝒴.chart_mem y₀).2] with p h1 h2
      by_cases hp : 𝒴.Central p
      · obtain ⟨h, ⟨L, hL, hL0⟩, hh⟩ := 𝒴.logDiv_change d hy hp h2
        refine hsub hL0 (𝒴.eventuallyEq_of_not_central (G p).contMDiff.continuous
          (G y₀ + (-1 : ℝ) • L).contMDiff.continuous ?_)
        filter_upwards [h1, hGc p hp, hL, hh] with q h3 h4 h5 h6 h7
        have h8 := h4 h7
        rw [h3 h7, h6 h7, h5] at h8
        change G p q = G y₀ q + (-1 : ℝ) * L q
        linarith
      · obtain ⟨L, hL, hL0⟩ := 𝒴.logDiv_pluriharmonic d hy hp h2
        refine hsub hL0 ?_
        filter_upwards [h1, hGn p hp, hL, hopen hp] with q h3 h4 h5 h6
        have h8 := h3 h6
        rw [h4, h5] at h8
        change G p q = G y₀ q + (-1 : ℝ) * L q
        linarith
    · filter_upwards [(hGn y₀ hy).eventuallyEq_nhds, hopen hy] with p h1 h2 a b
      exact ddc_congr ((hGn p h2).symm.trans h1) a b
  let Θ : RoughForm 𝓘(ℝ, E × ℂ) 𝒴.Y ℝ 2 := fun y => (ddc (G y)).val y
  have hΘ : ∀ y₀, ∀ᶠ p in 𝓝 y₀, Θ p = (ddc (G y₀)).val p := fun y₀ => by
    filter_upwards [key y₀] with p hp
    exact SmoothBundleForm.apply_eq_of_eval₂_eq hp
  have hsm : IsSmoothForm 𝓘(ℝ, E × ℂ) ∞ Θ := by
    rw [isSmoothForm_def]
    intro y₀
    refine ((ddc (G y₀)).isSmoothForm.contMDiff y₀).congr_of_eventuallyEq ?_
    filter_upwards [hΘ y₀] with p hp
    rw [hp]
  let θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y := ⟨Θ, hsm.mem_smoothBundleForms⟩
  have heval : ∀ y, ∀ a b : E × ℂ, θ.eval₂ y a b = (ddc (G y)).eval₂ y a b := fun y a b =>
    (SmoothBundleForm.eval₂_apply _ _ _ _).trans (SmoothBundleForm.eval₂_apply (ddc (G y)) y a b).symm
  exact ⟨θ, ⟨g, fun y hy => ⟨G y, hGn y hy, heval y⟩, fun y hy => ⟨G y, hGc y hy⟩⟩, heval⟩

/-- Off the central fibre near `z` the monomial with the exponents `N e` has the logarithm `N ∑ e_k log |z_k|`,
and it has no zeros. -/
theorem eventually_log_monomial (𝒴 : SncModel E M) (N : ℕ) (e : 𝒴.ι → ℕ) (z : 𝒴.Y) :
    ∀ᶠ p in 𝓝 z, ¬𝒴.Central p → 𝒴.monomial (fun k => N * e k) z p ≠ 0 ∧
      Real.log ‖𝒴.monomial (fun k => N * e k) z p‖ = N * 𝒴.logDiv (fun k => (e k : ℝ)) z p := by
  have hne : ∀ᶠ p in 𝓝 z, ¬𝒴.Central p → ∀ i, 𝒴.localEqn z i p ≠ 0 := by
    by_cases hy : 𝒴.Central z
    · filter_upwards [(𝒴.chart z).open_source.mem_nhds (𝒴.chart_mem z).2] with p hp hc i h
      exact hc (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hy i hp).1 h))
    · refine Eventually.of_forall fun p _ i => ?_
      have h : z ∉ 𝒴.comp i := fun h => hy (𝒴.comp_subset i z h)
      simp [SncModel.localEqn, h]
  filter_upwards [hne] with p hp hc
  have h1 := hp hc
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h1 i), ?_⟩
  rw [𝒴.logDiv_eq, SncModel.monomial, norm_prod, Real.log_prod fun i _ => by
    rw [norm_ne_zero_iff]; exact pow_ne_zero _ (h1 i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_pow, Real.log_pow, Nat.cast_mul, mul_assoc]
  rfl

theorem logDiv_noncentral (𝒴 : SncModel E M) (e : 𝒴.ι → ℝ) {y : 𝒴.Y} (hy : ¬𝒴.Central y) (p : 𝒴.Y) :
    𝒴.logDiv e y p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : y ∉ 𝒴.comp i := fun h => hy (𝒴.comp_subset i y h)
  simp [h]

/-- The central fibre of a model is not empty. -/
theorem nonempty_index (D : KahlerTorus E M r) (𝒴 : SncModel E M) : Nonempty 𝒴.ι := by
  obtain ⟨x⟩ := D.connected.toNonempty
  -- a cluster point of the points over `n + 1`
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => 𝒴.point x (n + 1 : ℂ)) atTop)
  have hb : ∀ n : ℕ, 𝒴.base (𝒴.point x (n + 1 : ℂ)) = (((n + 1 : ℂ)⁻¹ : ℂ) : OnePoint ℂ) := fun n => by
    rw [𝒴.base_point, if_neg (Nat.cast_add_one_ne_zero n)]
  have h0 : Tendsto (fun n : ℕ => (((n + 1 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    refine (OnePoint.continuous_coe.tendsto 0).comp ?_
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
  have hyc : 𝒴.Central y := by
    have h1 : MapClusterPt (𝒴.base y) atTop fun n : ℕ => 𝒴.base (𝒴.point x (n + 1 : ℂ)) :=
      MapClusterPt.continuousAt_comp (f := 𝒴.base) 𝒴.base_continuous.continuousAt hy
    simp only [hb] at h1
    have h2 : ClusterPt (𝒴.base y) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := ClusterPt.mono h1 h0
    exact eq_of_nhds_neBot h2
  by_contra hι
  rw [not_nonempty_iff] at hι
  have h2 := (𝒴.fibre_eq y hyc y (𝒴.chart_mem y).2).2
  rw [Finset.univ_eq_empty, Finset.prod_empty, hyc] at h2
  exact zero_ne_one (α := ℂ) h2

end WeightedYTD.SemistableGlue
