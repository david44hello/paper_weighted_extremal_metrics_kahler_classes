/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The growth of the potential of a test configuration

The potential of a test configuration grows at most linearly in `log |l|`, and a harmonic function on the
plane with this growth is constant. The lemmas on the charts at the central fibre are copied from
`Proofs.Reduction`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Harmonic functions of logarithmic growth -/

/-- A harmonic function on the plane that is bounded by `c log⁺ |z| + C` is constant. -/
theorem eq_of_harmonic_of_log_growth {f : ℂ → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f Set.univ)
    {c C : ℝ} (hb : ∀ z, |f z| ≤ c * max 0 (Real.log ‖z‖) + C) (z w : ℂ) : f z = f w := by
  obtain ⟨F, hF, hre⟩ := hf.exists_analyticOnNhd_univ_re_eq
  have hFd : Differentiable ℂ F := fun x => (hF x (Set.mem_univ x)).differentiableAt
  have hre' : ∀ x, (F x).re = f x := fun x => congrFun hre x
  obtain ⟨n, hn⟩ := exists_nat_ge c
  have hexp : Differentiable ℂ fun x => Complex.exp (F x) := hFd.cexp
  have hO : (fun x => Complex.exp (F x)) =O[Bornology.cobounded ℂ] (· ^ n) := by
    refine Asymptotics.IsBigO.of_bound (Real.exp C) ?_
    have h1 : ∀ᶠ x : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖x‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)
    filter_upwards [h1] with x hx
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx
    have hlog : 0 ≤ Real.log ‖x‖ := Real.log_nonneg hx
    rw [Complex.norm_exp, hre', norm_pow]
    have h2 : f x ≤ n * Real.log ‖x‖ + C := by
      have h3 := (le_abs_self _).trans (hb x)
      rw [max_eq_right hlog] at h3
      have h4 := mul_le_mul_of_nonneg_right hn hlog
      linarith
    calc Real.exp (f x) ≤ Real.exp (n * Real.log ‖x‖ + C) := Real.exp_le_exp.2 h2
      _ = Real.exp C * ‖x‖ ^ n := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hx0, mul_comm]
  obtain ⟨p, -, hp⟩ := hexp.exists_eq_polynomial_eval_of_isBigO_pow hO
  have hdeg : p.degree ≤ 0 := by
    by_contra h
    obtain ⟨y, hy⟩ := Complex.exists_root (not_le.1 h)
    have h1 : Complex.exp (F y) = p.eval y := congrFun hp y
    exact Complex.exp_ne_zero _ (h1.trans hy)
  have hconst : ∀ x, Complex.exp (F x) = p.coeff 0 := fun x => by
    have h1 : Complex.exp (F x) = p.eval x := congrFun hp x
    rw [h1, Polynomial.eq_C_of_degree_le_zero hdeg]
    simp
  have h1 : Real.exp (f z) = Real.exp (f w) := by
    rw [← hre' z, ← hre' w, ← Complex.norm_exp, ← Complex.norm_exp, hconst, hconst]
  exact Real.exp_injective h1

/-! ### Charts at the central fibre -/

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Linearly independent functionals take arbitrary values. -/
private theorem exists_apply_eq {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite κ]
    {l : κ → V →L[ℂ] ℂ} (h : LinearIndependent ℂ l) (c : κ → ℂ) : ∃ v, ∀ k, l k v = c k := by
  classical
  have := Fintype.ofFinite κ
  let Φ : V →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun k => (l k : V →ₗ[ℂ] ℂ)
  suffices hs : LinearMap.range Φ = ⊤ by
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hs c
    exact ⟨v, fun k => congrFun hv k⟩
  by_contra hne
  obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hg
  have h0 : ∑ k, g (fun j => if k = j then 1 else 0) • l k = 0 := by
    ext v
    have h1 : g (Φ v) = 0 := hle ⟨v, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    simpa [Φ, mul_comm] using h1
  have h2 := Fintype.linearIndependent_iff.1 h _ h0
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ g x]
  simp [h2]

namespace SncModel

variable (𝒴 : SncModel E M)

open scoped Classical in
/-- The local equation of the component `i` in the chart at `y`, and `1` if `y` is not in it. -/
private def localEqn (y : 𝒴.Y) (i : 𝒴.ι) (p : 𝒴.Y) : ℂ :=
  if y ∈ 𝒴.comp i then 𝒴.eqn y i (𝒴.chart y p - 𝒴.chart y y) else 1

/-- The point with the coordinates `v` in the chart centred at `y`. -/
private def pt (y : 𝒴.Y) (v : E × ℂ) : 𝒴.Y := (𝒴.chart y).symm (𝒴.chart y y + v)

private theorem pt_zero (y : 𝒴.Y) : 𝒴.pt y 0 = y := by
  simp [pt, (𝒴.chart y).left_inv (𝒴.chart_mem y).2]

private theorem eventually_target (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.chart y y + v ∈ (𝒴.chart y).target := by
  have h : ContinuousAt (fun v : E × ℂ => 𝒴.chart y y + v) 0 := by fun_prop
  refine h.eventually_mem ?_
  simpa using (𝒴.chart y).open_target.mem_nhds ((𝒴.chart y).map_source (𝒴.chart_mem y).2)

private theorem eventually_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), 𝒴.pt y v ∈ (𝒴.chart y).source ∧
      𝒴.chart y (𝒴.pt y v) - 𝒴.chart y y = v ∧
        ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.pt y) v := by
  filter_upwards [𝒴.eventually_target y] with v hv
  refine ⟨(𝒴.chart y).map_target hv, by simp [pt, (𝒴.chart y).right_inv hv], ?_⟩
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun v : E × ℂ => 𝒴.chart y y + v) v :=
    (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp v h1 h2

private theorem pt_continuousAt (y : 𝒴.Y) : ContinuousAt (𝒴.pt y) 0 :=
  (𝒴.eventually_pt y).self_of_nhds.2.2.continuousAt

private theorem pt_tendsto (y : 𝒴.Y) : Tendsto (𝒴.pt y) (𝓝 0) (𝓝 y) := by
  simpa [ContinuousAt, pt_zero] using 𝒴.pt_continuousAt y

private theorem line_tendsto (w : E × ℂ) : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℂ => t • w) 0 := by fun_prop
  simpa [ContinuousAt] using h

private theorem localEqn_self {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) : 𝒴.localEqn y i y = 0 := by
  simp [localEqn, hy]

private theorem localEqn_contMDiffAt (y : 𝒴.Y) (i : 𝒴.ι) {p : 𝒴.Y} (hp : p ∈ (𝒴.chart y).source) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (𝒴.localEqn y i) p := by
  by_cases hy : y ∈ 𝒴.comp i
  · have h : 𝒴.localEqn y i = (fun v => 𝒴.eqn y i (v - 𝒴.chart y y)) ∘ 𝒴.chart y := by
      funext q; simp [localEqn, hy]
    rw [h]
    have h2 : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ fun v => 𝒴.eqn y i (v - 𝒴.chart y y) :=
      ((𝒴.eqn y i).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    exact h2.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas (𝒴.chart_mem y).1 hp)
  · have h : 𝒴.localEqn y i = fun _ => 1 := by funext q; simp [localEqn, hy]
    rw [h]
    exact contMDiffAt_const

private theorem localEqn_eq_zero_iff {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) : 𝒴.localEqn y i p = 0 ↔ p ∈ 𝒴.comp i := by
  rw [𝒴.mem_comp_iff y hy i p hp]
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem central_iff {y : 𝒴.Y} (hy : 𝒴.Central y) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) :
    𝒴.Central p ↔ ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = 0 := by
  obtain ⟨h1, h2⟩ := 𝒴.fibre_eq y hy p hp
  have h3 : ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i = coordZero (𝒴.base p) := by
    rw [h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]
  rw [h3, Central]
  generalize 𝒴.base p = b at h1
  induction b using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => simp [coordZero]

private theorem exists_dir {y : 𝒴.Y} (hy : 𝒴.Central y) (c : 𝒴.ι → ℂ) :
    ∃ w, ∀ k, y ∈ 𝒴.comp k → 𝒴.eqn y k w = c k := by
  obtain ⟨w, hw⟩ := exists_apply_eq (𝒴.independent y hy) fun k => c k
  exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩

private theorem eventually_localEqn_pt (y : 𝒴.Y) :
    ∀ᶠ v in 𝓝 (0 : E × ℂ), ∀ i, y ∈ 𝒴.comp i → 𝒴.localEqn y i (𝒴.pt y v) = 𝒴.eqn y i v := by
  filter_upwards [𝒴.eventually_pt y] with v hv i hi
  simp [localEqn, hi, hv.2.1]

private theorem logDiv_eq (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) :
    𝒴.logDiv d y p = ∑ i, d i * Real.log ‖𝒴.localEqn y i p‖ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]

private theorem localEqn_ne_zero {y : 𝒴.Y} (hy : 𝒴.Central y) (i : 𝒴.ι) {p : 𝒴.Y}
    (hp : p ∈ (𝒴.chart y).source) (hc : ¬𝒴.Central p) : 𝒴.localEqn y i p ≠ 0 := fun h =>
  hc (𝒴.comp_subset i p ((𝒴.localEqn_eq_zero_iff hy i hp).1 h))

private theorem eventually_source (y : 𝒴.Y) : ∀ᶠ p in 𝓝 y, p ∈ (𝒴.chart y).source :=
  (𝒴.chart y).open_source.mem_nhds (𝒴.chart_mem y).2

/-- The components have positive multiplicity: near a point of a component with multiplicity zero the
component would leave the central fibre. -/
private theorem one_le_mult {y : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) : 1 ≤ 𝒴.mult i := by
  classical
  by_contra hlt
  have h0 : 𝒴.mult i = 0 := by omega
  have hc : 𝒴.Central y := 𝒴.comp_subset i y hy
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun k => if k = i then 0 else 1
  have h1 := ((line_tendsto w).eventually
    ((𝒴.eventually_pt y).and (𝒴.eventually_localEqn_pt y))).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have ht0' : t ≠ 0 := ht0
  have hmem : 𝒴.pt y (t • w) ∈ 𝒴.comp i := by
    rw [← 𝒴.localEqn_eq_zero_iff hc i ht.1.1, ht.2 i hy, map_smul, hw i hy]
    simp
  have h2 := (𝒴.central_iff hc ht.1.1).1 (𝒴.comp_subset i _ hmem)
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h2
  by_cases hki : k = i
  · subst hki
    rw [h0, pow_zero] at hk
    exact one_ne_zero hk
  · refine pow_ne_zero _ ?_ hk
    by_cases hyk : y ∈ 𝒴.comp k
    · rw [ht.2 k hyk, map_smul, hw k hyk]
      simpa [hki] using ht0'
    · simp [localEqn, hyk]

private theorem not_central_point' (x : M) (l : ℂ) : ¬𝒴.Central (𝒴.point x l) := by
  by_cases hl : l = 0 <;> simp [Central, 𝒴.base_point, hl]

end SncModel

private theorem bddAbove_of_locally {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : Y → ℝ}
    (h : ∀ y, ∃ C, ∀ᶠ p in 𝓝 y, f p ≤ C) : ∃ C, 0 ≤ C ∧ ∀ p, f p ≤ C := by
  choose C hC using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {p | f p ≤ C y}) fun y _ => hC y
  refine ⟨∑ y ∈ t, |C y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p => ?_⟩
  obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
  have h1 : f p ≤ C y := hp
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) hy))

open SncModel in
/-- A function with the singularity of a vertical divisor is at most `c log⁺ |l| + C` in absolute value. The
central fibre need not be reduced. -/
theorem SncModel.exists_growth_point (𝒴 : SncModel E M) {g : 𝒴.Y → ℝ} {d : 𝒴.ι → ℝ}
    (hoff : ∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G)
    (hnear : ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p) :
    ∃ c C : ℝ, 0 ≤ c ∧ 0 ≤ C ∧ ∀ (x : M) (l : ℂ),
      |g (𝒴.point x l)| ≤ c * max 0 (Real.log ‖l‖) + C := by
  classical
  let c : ℝ := ∑ i, |d i|
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => abs_nonneg _
  let τ : 𝒴.Y → ℂ := fun p => coordZero (𝒴.base p)
  let f : 𝒴.Y → ℝ := fun p => if 𝒴.Central p then 0 else |g p| - c * max 0 (-Real.log ‖τ p‖)
  obtain ⟨C, hC0, hC⟩ := bddAbove_of_locally (f := f) (by
    intro y
    by_cases hy : 𝒴.Central y
    · obtain ⟨G, hG⟩ := hnear y hy
      refine ⟨|G y| + 1, ?_⟩
      have hsmall : ∀ᶠ p in 𝓝 y, ∀ i, y ∈ 𝒴.comp i → ‖𝒴.localEqn y i p‖ ≤ 1 := by
        refine eventually_all.2 fun i => ?_
        by_cases hi : y ∈ 𝒴.comp i
        · have h1 := (𝒴.localEqn_contMDiffAt y i (𝒴.chart_mem y).2).continuousAt.norm
          have h2 : ‖𝒴.localEqn y i y‖ < 1 := by rw [𝒴.localEqn_self hi]; simp
          filter_upwards [h1.eventually (gt_mem_nhds h2)] with p hp _
          exact hp.le
        · exact Eventually.of_forall fun p h => absurd h hi
      have hGc : ∀ᶠ p in 𝓝 y, |G p| ≤ |G y| + 1 :=
        (G.contMDiff.continuous.abs.continuousAt.eventually
          (gt_mem_nhds (lt_add_one |G y|))).mono fun p hp => hp.le
      filter_upwards [hG, hsmall, hGc, 𝒴.eventually_source y] with p h1 h2 h3 h4
      by_cases hp : 𝒴.Central p
      · simp only [f, if_pos hp]; positivity
      simp only [f, if_neg hp]
      have hle1 : ∀ i, ‖𝒴.localEqn y i p‖ ≤ 1 := fun i => by
        by_cases hi : y ∈ 𝒴.comp i
        · exact h2 i hi
        · simp [localEqn, hi]
      have hpos : ∀ i, 0 < ‖𝒴.localEqn y i p‖ := fun i =>
        norm_pos_iff.2 (𝒴.localEqn_ne_zero hy i h4 hp)
      have hlog : ∀ i, 0 ≤ -Real.log ‖𝒴.localEqn y i p‖ := fun i =>
        neg_nonneg.2 (Real.log_nonpos (hpos i).le (hle1 i))
      have hτ : -Real.log ‖τ p‖ = ∑ i, (𝒴.mult i : ℝ) * -Real.log ‖𝒴.localEqn y i p‖ := by
        have h5 : τ p = ∏ i, 𝒴.localEqn y i p ^ 𝒴.mult i := by
          change coordZero (𝒴.base p) = _
          rw [(𝒴.fibre_eq y hy p h4).2]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases h : y ∈ 𝒴.comp i <;> simp [localEqn, h]
        rw [h5, norm_prod, Real.log_prod fun i _ => by
          rw [norm_pow]; exact (pow_pos (hpos i) _).ne', ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_pow, Real.log_pow, mul_neg]
      have hle : ∀ i, -Real.log ‖𝒴.localEqn y i p‖ ≤ -Real.log ‖τ p‖ := fun i => by
        have h5 : -Real.log ‖𝒴.localEqn y i p‖ ≤
            (𝒴.mult i : ℝ) * -Real.log ‖𝒴.localEqn y i p‖ := by
          by_cases hi : y ∈ 𝒴.comp i
          · have h6 : (1 : ℝ) ≤ 𝒴.mult i := by exact_mod_cast 𝒴.one_le_mult hi
            exact le_mul_of_one_le_left (hlog i) h6
          · simp [localEqn, hi]
        rw [hτ]
        exact h5.trans (Finset.single_le_sum
          (f := fun i => (𝒴.mult i : ℝ) * -Real.log ‖𝒴.localEqn y i p‖)
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hlog j)) (Finset.mem_univ i))
      have hdiv : |𝒴.logDiv d y p| ≤ c * -Real.log ‖τ p‖ := by
        rw [logDiv_eq, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonpos (neg_nonneg.1 (hlog i))]
        exact mul_le_mul_of_nonneg_left (hle i) (abs_nonneg _)
      have h7 : c * -Real.log ‖τ p‖ ≤ c * max 0 (-Real.log ‖τ p‖) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hc
      have h8 : |g p| ≤ |G p| + |𝒴.logDiv d y p| := by rw [h1 hp]; exact abs_sub _ _
      linarith
    · obtain ⟨G, hG⟩ := hoff y hy
      refine ⟨|G y| + 1, ?_⟩
      have hGc : ∀ᶠ p in 𝓝 y, |G p| ≤ |G y| + 1 :=
        (G.contMDiff.continuous.abs.continuousAt.eventually
          (gt_mem_nhds (lt_add_one |G y|))).mono fun p hp => hp.le
      filter_upwards [hG, hGc] with p h1 h2
      by_cases hp : 𝒴.Central p
      · simp only [f, if_pos hp]; positivity
      simp only [f, if_neg hp]
      have h3 : 0 ≤ c * max 0 (-Real.log ‖τ p‖) := mul_nonneg hc (le_max_left _ _)
      rw [h1]; linarith)
  refine ⟨c, C, hc, hC0, fun x l => ?_⟩
  have h1 := hC (𝒴.point x l)
  have h3 : -Real.log ‖τ (𝒴.point x l)‖ = Real.log ‖l‖ := by
    by_cases hl : l = 0
    · have h2 : τ (𝒴.point x l) = 0 := by
        change coordZero (𝒴.base _) = _
        rw [𝒴.base_point, if_pos hl]
        rfl
      rw [h2, hl]; simp
    · have h2 : τ (𝒴.point x l) = l⁻¹ := by
        change coordZero (𝒴.base _) = _
        rw [𝒴.base_point, if_neg hl]
        rfl
      rw [h2, norm_inv, Real.log_inv, neg_neg]
  simp only [f, if_neg (𝒴.not_central_point' x _), h3] at h1
  linarith

/-- The potential of a test configuration grows at most linearly in `log |l|`. -/
theorem Test.exists_pot_growth {r : ℕ} {D : KahlerTorus E M r} (𝒳 : Test D) :
    ∃ c C : ℝ, 0 ≤ c ∧ 0 ≤ C ∧ ∀ (x : M) (l : ℂ),
      |𝒳.pot (𝒳.point x l)| ≤ c * max 0 (Real.log ‖l‖) + C :=
  𝒳.toSncModel.exists_growth_point (d := 𝒳.div)
    (fun y hy => by
      obtain ⟨G, hG, -⟩ := 𝒳.isPotential.off_centre y hy
      exact ⟨G, hG⟩)
    𝒳.isPotential.near_centre

end Charts

end WeightedYTD
