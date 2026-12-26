/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Multiplier
public import WeightedYTD.Proofs.TorusLift
import all WeightedYTD.Proofs.TorusLift

/-!
# The generic order of an ideal along a component of the central fibre

An ideal on `M × ℂ` that is trivial off `τ = 0` is pulled back to a model. Its generic order along a component
`E_i` of the central fibre is locally constant on `E_i`, so it is constant, because `E_i` is connected.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology Asymptotics
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-! ### Division by powers of a linear function -/

section Division

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : V →L[ℂ] ℂ} {w : V}

private theorem tendsto_add_smul (x w : V) : Tendsto (fun t : ℂ => x + t • w) (𝓝[≠] 0) (𝓝 x) := by
  have h : Continuous fun t : ℂ => x + t • w := by fun_prop
  have h1 := h.tendsto 0
  simp only [zero_smul, add_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

private theorem isBigO_quotient (hw : l w = 1) {P G : V → ℂ} {x₀ : V} {m : ℕ}
    (hG : ∀ᶠ x in 𝓝 x₀, ContinuousAt G x) (hPG : ∀ᶠ x in 𝓝 x₀, P x = G x * l x)
    (hP : P =O[𝓝 x₀] fun x => l x ^ (m + 1)) : G =O[𝓝 x₀] fun x => l x ^ m := by
  obtain ⟨C, hC⟩ := hP.bound
  refine IsBigO.of_bound C ?_
  have h1 : ∀ᶠ x in 𝓝 x₀, l x ≠ 0 → ‖G x‖ ≤ C * ‖l x ^ m‖ := by
    filter_upwards [hPG, hC] with x h2 h3 h4
    rw [h2, norm_mul, pow_succ, norm_mul, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 h4)
  filter_upwards [h1.eventually_nhds, hG] with x h2 h3
  by_cases hx : l x = 0
  swap
  · exact h2.self_of_nhds hx
  have h4 := tendsto_add_smul x w
  have h5 : Tendsto (fun t : ℂ => ‖G (x + t • w)‖) (𝓝[≠] 0) (𝓝 ‖G x‖) := (h3.tendsto.comp h4).norm
  have h6 : Tendsto (fun t : ℂ => C * ‖l (x + t • w) ^ m‖) (𝓝[≠] 0) (𝓝 (C * ‖l x ^ m‖)) :=
    (((l.continuous.tendsto x).comp h4).pow m).norm.const_mul C
  refine le_of_tendsto_of_tendsto h5 h6 ?_
  filter_upwards [h4.eventually h2, self_mem_nhdsWithin] with t h7 h8
  refine h7 ?_
  simpa [hx, hw] using h8

variable [FiniteDimensional ℂ V]

private theorem exists_pow_division (hw : l w = 1) {x₀ : V} (hx : l x₀ = 0) (m : ℕ) :
    ∀ {P : V → ℂ}, AnalyticAt ℂ P x₀ → (P =O[𝓝 x₀] fun x => l x ^ m) →
      ∃ G : V → ℂ, AnalyticAt ℂ G x₀ ∧ ∀ᶠ x in 𝓝 x₀, P x = l x ^ m * G x := by
  induction m with
  | zero => exact fun {P} hP _ => ⟨P, hP, Eventually.of_forall fun x => by simp⟩
  | succ m ih =>
    intro P hP hO
    have h0 : ∀ᶠ x in 𝓝 x₀, l x = 0 → P x = 0 := by
      filter_upwards [hO.eq_zero_imp] with x hx' h
      exact hx' (by simp [h])
    obtain ⟨g, hg, hfac⟩ := exists_division hw hx hP h0
    obtain ⟨G, hG, hfac'⟩ := ih hg (isBigO_quotient hw
      (hg.eventually_analyticAt.mono fun _ h => h.continuousAt) hfac hO)
    refine ⟨G, hG, ?_⟩
    filter_upwards [hfac, hfac'] with x h1 h2
    rw [h1, h2]
    ring

private theorem frequently_ne_zero (hw : l w = 1) {x₀ : V} (hx : l x₀ = 0) {m : ℕ} {P G : V → ℂ}
    (hG : AnalyticAt ℂ G x₀) (hfac : ∀ᶠ x in 𝓝 x₀, P x = l x ^ m * G x)
    (hO : ¬P =O[𝓝 x₀] fun x => l x ^ (m + 1)) : ∃ᶠ x in 𝓝 x₀, l x = 0 ∧ G x ≠ 0 := by
  intro h
  apply hO
  obtain ⟨g, hg, hfac'⟩ := exists_division hw hx hG
    (h.mono fun x hx hl => not_not.1 fun h' => hx ⟨hl, h'⟩)
  have h1 : g =O[𝓝 x₀] fun _ => (1 : ℂ) := hg.continuousAt.isBigO_one ℂ
  have h2 := (isBigO_refl (fun x => l x ^ (m + 1)) (𝓝 x₀)).mul h1
  refine h2.congr' ?_ (Eventually.of_forall fun x => mul_one _)
  filter_upwards [hfac, hfac'] with x h3 h4
  rw [h3, h4]
  ring

/-- A holomorphic function on a convex set that vanishes to the order `m` along a hyperplane near one point
of the set does so near every point. -/
private theorem isBigO_propagate (hw : l w = 1) {B : Set V} (hB : IsOpen B) (hBc : Convex ℝ B)
    {x' : V} (hx' : x' ∈ B) (hl' : l x' = 0) (m : ℕ) : ∀ {P : V → ℂ}, AnalyticOnNhd ℂ P B →
      (P =O[𝓝 x'] fun x => l x ^ m) → ∀ x ∈ B, l x = 0 → P =O[𝓝 x] fun x => l x ^ m := by
  induction m with
  | zero =>
    intro P hP _ x hx _
    simpa using (hP x hx).continuousAt.isBigO_one ℂ
  | succ m ih =>
    intro P hP hO x hx hlx
    -- the function vanishes on the hyperplane
    have hz : ∀ y ∈ B, l y = 0 → P y = 0 := by
      intro y hy hly
      let γ : ℂ → V := fun t => x' + t • (y - x')
      have hγ : Continuous γ := by fun_prop
      have hT : Convex ℝ (γ ⁻¹' B) := by
        intro t₁ h₁ t₂ h₂ a b ha hb hab
        have h3 : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
          have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
          simp only [γ, Complex.real_smul, ← Complex.coe_smul]
          have h4 : x' = ((a : ℂ) + b) • x' := by rw [hab', one_smul]
          conv_lhs => rw [h4]
          rw [hab', one_smul]
          have h5 : (b : ℂ) = 1 - a := by rw [← hab']; ring
          rw [h5]
          module
        change γ (a • t₁ + b • t₂) ∈ B
        rw [h3]
        exact hBc h₁ h₂ ha hb hab
      have hA : AnalyticOnNhd ℂ (P ∘ γ) (γ ⁻¹' B) := fun t ht => by
        refine AnalyticAt.comp (hP _ ht) ?_
        exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have h0 : (0 : ℂ) ∈ γ ⁻¹' B := by simpa [γ] using hx'
      have h1 : (1 : ℂ) ∈ γ ⁻¹' B := by simpa [γ] using hy
      have hzero : (P ∘ γ) =ᶠ[𝓝 0] 0 := by
        have h2 : Tendsto γ (𝓝 0) (𝓝 x') := by simpa [γ] using hγ.tendsto 0
        filter_upwards [h2.eventually hO.eq_zero_imp] with t ht
        refine ht ?_
        simp [γ, hl', hly]
      have h3 := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hT.isPreconnected h0 hzero h1
      simpa [γ] using h3
    -- the quotient
    let G : V → ℂ := fun y => open scoped Classical in if l y = 0 then fderiv ℂ P y w else P y / l y
    have hloc : ∀ y ∈ B, AnalyticAt ℂ G y ∧ ∀ᶠ p in 𝓝 y, P p = G p * l p := by
      intro y hy
      by_cases hly : l y = 0
      · obtain ⟨g, hg, hfac⟩ := exists_division hw hly (hP y hy)
          (by filter_upwards [hB.mem_nhds hy] with p hp using hz p hp)
        have h1 : ∀ᶠ p in 𝓝 y, g p = G p := by
          filter_upwards [hfac.eventually_nhds, hg.eventually_analyticAt] with p h2 h3
          by_cases hp : l p = 0
          · have h4 : HasFDerivAt (fun p => g p * l p) (g p • l + l p • fderiv ℂ g p) p :=
              h3.differentiableAt.hasFDerivAt.mul l.hasFDerivAt
            have h5 : fderiv ℂ P p = g p • l + l p • fderiv ℂ g p :=
              (h4.congr_of_eventuallyEq h2).fderiv
            simp [G, hp, h5, hw]
          · simp only [G, hp, if_false]
            rw [h2.self_of_nhds, mul_div_cancel_right₀ _ hp]
        refine ⟨hg.congr h1, ?_⟩
        filter_upwards [hfac, h1] with p h2 h3
        rw [h2, h3]
      · have h1 : ∀ᶠ p in 𝓝 y, l p ≠ 0 := l.continuous.continuousAt.eventually_ne hly
        refine ⟨((hP y hy).div (l.analyticAt y) hly).congr ?_, ?_⟩
        · filter_upwards [h1] with p hp
          simp [G, hp]
        · filter_upwards [h1] with p hp
          simp [G, hp]
    have hGO : G =O[𝓝 x'] fun x => l x ^ m := by
      refine isBigO_quotient hw ?_ (hloc x' hx').2 hO
      exact (hloc x' hx').1.eventually_analyticAt.mono fun _ h => h.continuousAt
    have h1 := ih (fun y hy => (hloc y hy).1) hGO x hx hlx
    refine (h1.mul (isBigO_refl (fun x => l x) (𝓝 x))).congr' ?_ ?_
    · filter_upwards [(hloc x hx).2] with p hp
      rw [hp]
    · exact Eventually.of_forall fun p => (pow_succ _ _).symm

end Division

/-- A holomorphic function of one variable that vanishes to every order is zero. -/
private theorem eventually_zero_of_isBigO {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (h : ∀ m : ℕ, φ =O[𝓝 0] fun t => t ^ m) : ∀ᶠ t in 𝓝 0, φ t = 0 := by
  by_contra hne
  obtain ⟨n, g, hg, hg0, hfac⟩ := hφ.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  obtain ⟨C, hC⟩ := (h (n + 1)).bound
  apply hg0
  have h1 : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖g t‖ ≤ C * ‖t‖ := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, hfac.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h2 h3 h4
    have h5 : t ≠ 0 := h4
    rw [h3, sub_zero, smul_eq_mul, norm_mul, pow_succ, norm_mul, mul_left_comm] at h2
    exact le_of_mul_le_mul_left h2 (norm_pos_iff.2 (pow_ne_zero _ h5))
  have h2 : Tendsto (fun t : ℂ => C * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    have h3 : Continuous fun t : ℂ => C * ‖t‖ := by fun_prop
    simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h3 := le_of_tendsto_of_tendsto (hg.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) h2 h1
  exact norm_le_zero_iff.1 h3

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- A map to `M × ℂ` with holomorphic components is holomorphic. -/
theorem contMDiffAt_toProdLine {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {W : Type*} [TopologicalSpace W] [ChartedSpace F' W] {g₁ : W → M} {g₂ : W → ℂ} {q : W}
    (h₁ : ContMDiffAt 𝓘(ℂ, F') 𝓘(ℂ, E) ∞ g₁ q) (h₂ : ContMDiffAt 𝓘(ℂ, F') 𝓘(ℂ, ℂ) ∞ g₂ q) :
    ContMDiffAt (M' := ProdLine M) 𝓘(ℂ, F') 𝓘(ℂ, E × ℂ) ∞ (fun p => (g₁ p, g₂ p)) q := by
  rw [modelWithCornersSelf_prod]
  exact ContMDiffAt.prodMk (I' := 𝓘(ℂ, E)) (J' := 𝓘(ℂ, ℂ)) h₁ h₂

theorem coordInfty_eq (b : OnePoint ℂ) : coordInfty b = (coordZero b)⁻¹ := by
  induction b using OnePoint.rec with
  | infty => simp [coordInfty, coordZero]
  | coe z => rfl

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The map `y ↦ (toM y, τ(y))` to the product `M × ℂ`. -/
def toProd (y : 𝒴.Y) : ProdLine M := (𝒴.toM y, coordZero (𝒴.base y))

/-- The variable `s = -log |τ|`. -/
def sVar (y : 𝒴.Y) : ℝ := Real.log ‖coordInfty (𝒴.base y)‖

variable {𝒴}

theorem Central.base_ne {y : 𝒴.Y} (hy : 𝒴.Central y) : 𝒴.base y ≠ OnePoint.infty := by
  rw [show 𝒴.base y = ((0 : ℂ) : OnePoint ℂ) from hy]
  exact OnePoint.coe_ne_infty _

theorem isOpen_base_ne (𝒴 : SncModel E M) : IsOpen {y | 𝒴.base y ≠ OnePoint.infty} :=
  isOpen_compl_singleton.preimage 𝒴.base_continuous

theorem isClosed_central' (𝒴 : SncModel E M) : IsClosed {y | 𝒴.Central y} :=
  isClosed_singleton.preimage 𝒴.base_continuous

theorem toProd_contMDiffAt {y : 𝒴.Y} (hy : 𝒴.base y ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ 𝒴.toProd y :=
  contMDiffAt_toProdLine (𝒴.toM_holomorphic y)
    (𝒴.base_holomorphic.contMDiffAt (𝒴.isOpen_base_ne.mem_nhds hy))

theorem isHolomorphicNear_toProd {y : 𝒴.Y} (hy : 𝒴.base y ≠ OnePoint.infty) {f : ProdLine M → ℂ}
    (hf : IsHolomorphicNear (F := E × ℂ) f (𝒴.toProd y)) :
    IsHolomorphicNear (F := E × ℂ) (fun p => f (𝒴.toProd p)) y := by
  filter_upwards [(toProd_contMDiffAt hy).continuousAt.eventually hf,
    𝒴.isOpen_base_ne.mem_nhds hy] with p h1 h2
  exact ContMDiffAt.comp p h1 (toProd_contMDiffAt h2)

private theorem target_at {y q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    ∀ᶠ v in 𝓝 (𝒴.chart y q - 𝒴.chart y y), 𝒴.pt y v ∈ (𝒴.chart y).source ∧
      𝒴.chart y (𝒴.pt y v) - 𝒴.chart y y = v ∧
        ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒴.pt y) v := by
  have h : ContinuousAt (fun v : E × ℂ => 𝒴.chart y y + v) (𝒴.chart y q - 𝒴.chart y y) := by fun_prop
  have h0 : ∀ᶠ v in 𝓝 (𝒴.chart y q - 𝒴.chart y y), 𝒴.chart y y + v ∈ (𝒴.chart y).target := by
    refine h.eventually_mem ?_
    simpa using (𝒴.chart y).open_target.mem_nhds ((𝒴.chart y).map_source hq)
  filter_upwards [h0] with v hv
  refine ⟨(𝒴.chart y).map_target hv, by simp [pt, (𝒴.chart y).right_inv hv], ?_⟩
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (𝒴.chart_mem y).1 hv
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (fun v : E × ℂ => 𝒴.chart y y + v) v :=
    (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp v h1 h2

private theorem pt_tendsto_at {y q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    Tendsto (𝒴.pt y) (𝓝 (𝒴.chart y q - 𝒴.chart y y)) (𝓝 q) := by
  have h := (target_at hq).self_of_nhds.2.2.continuousAt.tendsto
  rwa [𝒴.pt_chart y hq] at h

private theorem chart_tendsto_at {y q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) :
    Tendsto (fun p => 𝒴.chart y p - 𝒴.chart y y) (𝓝 q) (𝓝 (𝒴.chart y q - 𝒴.chart y y)) :=
  ((𝒴.chart y).continuousAt hq).tendsto.sub_const _

private theorem analyticAt_pt {y q : 𝒴.Y} (hq : q ∈ (𝒴.chart y).source) {F : 𝒴.Y → ℂ}
    (hF : IsHolomorphicNear (F := E × ℂ) F q) :
    AnalyticAt ℂ (fun v => F (𝒴.pt y v)) (𝒴.chart y q - 𝒴.chart y y) := by
  have hP : ∀ᶠ v in 𝓝 (𝒴.chart y q - 𝒴.chart y y), DifferentiableAt ℂ (fun v => F (𝒴.pt y v)) v := by
    filter_upwards [(pt_tendsto_at hq).eventually hF, target_at hq] with v h1 h2
    exact (ContMDiffAt.comp v h1 h2.2.2).contDiffAt.differentiableAt (by simp)
  exact DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {v | DifferentiableAt ℂ (fun v => F (𝒴.pt y v)) v})
    (fun v hv => hv.differentiableWithinAt) hP

private theorem isBigO_pt_iff {y q : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) (hq : q ∈ (𝒴.chart y).source)
    {F : 𝒴.Y → ℂ} {m : ℕ} : (F =O[𝓝 q] fun p => 𝒴.localEqn y i p ^ m) ↔
      (fun v => F (𝒴.pt y v)) =O[𝓝 (𝒴.chart y q - 𝒴.chart y y)] fun v => 𝒴.eqn y i v ^ m := by
  constructor
  · intro h
    refine (h.comp_tendsto (pt_tendsto_at hq)).congr' (Eventually.of_forall fun v => rfl) ?_
    filter_upwards [target_at hq] with v hv
    simp only [Function.comp_apply, localEqn, hy, if_true, hv.2.1]
  · intro h
    refine (h.comp_tendsto (chart_tendsto_at hq)).congr' ?_ ?_
    · filter_upwards [(𝒴.chart y).open_source.mem_nhds hq] with p hp
      simp only [Function.comp_apply, 𝒴.pt_chart y hp]
    · exact Eventually.of_forall fun p => by simp [localEqn, hy]

/-- The local equations of a component at two points are comparable. -/
private theorem localEqn_isBigO {y y' q : 𝒴.Y} {i : 𝒴.ι} (hy : y ∈ 𝒴.comp i) (hy' : y' ∈ 𝒴.comp i)
    (hq : q ∈ 𝒴.comp i) (h1 : q ∈ (𝒴.chart y).source) (h2 : q ∈ (𝒴.chart y').source) :
    𝒴.localEqn y' i =O[𝓝 q] 𝒴.localEqn y i := by
  have hc := 𝒴.comp_subset i y hy
  have hc' := 𝒴.comp_subset i y' hy'
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have hhol : IsHolomorphicNear (F := E × ℂ) (𝒴.localEqn y' i) q := by
    filter_upwards [(𝒴.chart y').open_source.mem_nhds h2] with p hp
    exact 𝒴.localEqn_contMDiffAt y' i hp
  have hl : 𝒴.eqn y i (𝒴.chart y q - 𝒴.chart y y) = 0 := ((𝒴.mem_comp_iff y hc i q h1).1 hq).2
  obtain ⟨g, hg, hfac⟩ := exists_division (hw i hy) hl (analyticAt_pt h1 hhol) (by
    filter_upwards [target_at h1, (pt_tendsto_at h1).eventually
      ((𝒴.chart y').open_source.mem_nhds h2)] with v h3 h4 h5
    have h6 : 𝒴.pt y v ∈ 𝒴.comp i := (𝒴.mem_comp_iff y hc i _ h3.1).2 ⟨hy, by rw [h3.2.1, h5]⟩
    exact (𝒴.localEqn_eq_zero_iff hc' i h4).2 h6)
  have h3 : (fun v => 𝒴.localEqn y' i (𝒴.pt y v)) =O[𝓝 (𝒴.chart y q - 𝒴.chart y y)]
      fun v => 𝒴.eqn y i v ^ 1 := by
    refine ((hg.continuousAt.isBigO_one ℂ).mul
      (isBigO_refl (fun v => 𝒴.eqn y i v) (𝓝 (𝒴.chart y q - 𝒴.chart y y)))).congr' ?_ ?_
    · filter_upwards [hfac] with v hv using hv.symm
    · exact Eventually.of_forall fun v => by simp
  refine ((isBigO_pt_iff hy h1).2 h3).congr' EventuallyEq.rfl (Eventually.of_forall fun p => pow_one _)

/-- The order of vanishing of a holomorphic function along a component is locally constant. -/
private theorem isBigO_local {q : 𝒴.Y} {i : 𝒴.ι} (hq : q ∈ 𝒴.comp i) {F : 𝒴.Y → ℂ}
    (hF : IsHolomorphicNear (F := E × ℂ) F q) (m : ℕ) : ∀ᶠ q' in 𝓝 q, q' ∈ 𝒴.comp i →
      ((F =O[𝓝 q'] fun p => 𝒴.localEqn q' i p ^ m) ↔ F =O[𝓝 q] fun p => 𝒴.localEqn q i p ^ m) := by
  have hc := 𝒴.comp_subset i q hq
  have hqs := (𝒴.chart_mem q).2
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have hA := analyticAt_pt hqs hF
  have ht := chart_tendsto_at hqs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hA.eventually_analyticAt
  have h0 := Metric.mem_ball_self (x := 𝒴.chart q q - 𝒴.chart q q) hδ
  filter_upwards [(𝒴.chart q).open_source.mem_nhds hqs, ht.eventually (Metric.ball_mem_nhds _ hδ)]
    with q' h1 h2 h3
  have hl' : 𝒴.eqn q i (𝒴.chart q q' - 𝒴.chart q q) = 0 := ((𝒴.mem_comp_iff q hc i q' h1).1 h3).2
  have hl0 : 𝒴.eqn q i (𝒴.chart q q - 𝒴.chart q q) = 0 := by simp
  have hq's := (𝒴.chart_mem q').2
  have hc1 : (F =O[𝓝 q'] fun p => 𝒴.localEqn q' i p ^ m) ↔ F =O[𝓝 q'] fun p => 𝒴.localEqn q i p ^ m :=
    ⟨fun h => h.trans ((localEqn_isBigO hq h3 h3 h1 hq's).pow m),
      fun h => h.trans ((localEqn_isBigO h3 hq h3 hq's h1).pow m)⟩
  rw [hc1, isBigO_pt_iff hq h1, isBigO_pt_iff hq hqs]
  exact ⟨fun h => isBigO_propagate (hw i hq) Metric.isOpen_ball (convex_ball _ _) h2 hl' m hball h _ h0 hl0,
    fun h => isBigO_propagate (hw i hq) Metric.isOpen_ball (convex_ball _ _) h0 hl0 m hball h _ h2 hl'⟩

/-- All functions in the ideal vanish along `E_i` at least to the order `m` near `q`. -/
private def OrderGE (I : HolIdeal (E × ℂ) (ProdLine M)) (i : 𝒴.ι) (m : ℕ) (q : 𝒴.Y) : Prop :=
  ∀ f, I.Mem (𝒴.toProd q) f → (fun p => f (𝒴.toProd p)) =O[𝓝 q] fun p => 𝒴.localEqn q i p ^ m

private theorem orderGE_local (I : HolIdeal (E × ℂ) (ProdLine M)) {i : 𝒴.ι} (m : ℕ) {q : 𝒴.Y}
    (hq : q ∈ 𝒴.comp i) : ∀ᶠ q' in 𝓝 q, q' ∈ 𝒴.comp i → (OrderGE I i m q' ↔ OrderGE I i m q) := by
  obtain ⟨k, g, hg, hgen⟩ := I.coherent (𝒴.toProd q)
  have hψ : ∀ {q'}, q' ∈ 𝒴.comp i → ContinuousAt 𝒴.toProd q' := fun {q'} h =>
    (toProd_contMDiffAt (Central.base_ne (𝒴.comp_subset i q' h))).continuousAt
  have key : ∀ q' ∈ 𝒴.comp i, (∀ f, I.Mem (𝒴.toProd q') f → ∃ a : Fin k → ProdLine M → ℂ,
      (∀ j, IsHolomorphicNear (F := E × ℂ) (a j) (𝒴.toProd q')) ∧
        f =ᶠ[𝓝 (𝒴.toProd q')] ∑ j, a j * g j) → (∀ j, I.Mem (𝒴.toProd q') (g j)) →
      (OrderGE I i m q' ↔ ∀ j, (fun p => g j (𝒴.toProd p)) =O[𝓝 q'] fun p => 𝒴.localEqn q' i p ^ m) := by
    intro q' hq' h1 h2
    refine ⟨fun h j => h _ (h2 j), fun h f hf => ?_⟩
    obtain ⟨a, ha, hfa⟩ := h1 f hf
    have h3 : (fun p => ∑ j, a j (𝒴.toProd p) * g j (𝒴.toProd p)) =O[𝓝 q']
        fun p => 𝒴.localEqn q' i p ^ m := by
      refine IsBigO.fun_sum fun j _ => ?_
      have h4 : (fun p => a j (𝒴.toProd p)) =O[𝓝 q'] fun _ => (1 : ℂ) :=
        (ContinuousAt.comp (f := 𝒴.toProd) (ha j).self_of_nhds.continuousAt (hψ hq')).isBigO_one ℂ
      exact (h4.mul (h j)).congr' EventuallyEq.rfl (Eventually.of_forall fun p => one_mul _)
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [(hψ hq').eventually hfa] with p hp
    rw [hp]
    simp
  have hqs := key q hq hgen.self_of_nhds hg
  filter_upwards [(hψ hq).eventually hgen,
    eventually_all.2 fun j => (hψ hq).eventually (I.isOpen (hg j)),
    eventually_all.2 fun j => isBigO_local hq (isHolomorphicNear_toProd
      (Central.base_ne (𝒴.comp_subset i q hq)) (I.holomorphic (hg j))) m] with q' h1 h2 h3 h4
  rw [key q' h4 h1 h2, hqs]
  exact forall_congr' fun j => h3 j h4

/-- The order does not depend on the point of the component. -/
private theorem orderGE_iff (I : HolIdeal (E × ℂ) (ProdLine M)) {i : 𝒴.ι} (m : ℕ) {q q' : 𝒴.Y}
    (hq : q ∈ 𝒴.comp i) (hq' : q' ∈ 𝒴.comp i) : OrderGE I i m q ↔ OrderGE I i m q' := by
  have : PreconnectedSpace (𝒴.comp i) := Subtype.preconnectedSpace (𝒴.comp_connected i).isPreconnected
  have h1 : IsLocallyConstant fun p : 𝒴.comp i => OrderGE I i m p.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      filter_upwards [(continuous_subtype_val.tendsto p).eventually (orderGE_local I m p.2)] with p' h
      exact propext (h p'.2)
  exact iff_of_eq (h1.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨q', hq'⟩)

/-- The order of an ideal that is trivial off the central fibre is finite. -/
private theorem exists_not_orderGE {I : HolIdeal (E × ℂ) (ProdLine M)} (hI : I.IsVertical) {i : 𝒴.ι}
    {q : 𝒴.Y} (hq : q ∈ 𝒴.comp i) : ∃ m, ¬OrderGE I i m q := by
  by_contra hall
  push_neg at hall
  have hc := 𝒴.comp_subset i q hq
  have hb := Central.base_ne hc
  obtain ⟨k, g, hg, hgen⟩ := I.coherent (𝒴.toProd q)
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
  have ht : Tendsto (fun t : ℂ => 𝒴.pt q (t • w)) (𝓝 0) (𝓝 q) := (𝒴.pt_tendsto q).comp (line_tendsto w)
  have h1 : ∀ j, ∀ᶠ t : ℂ in 𝓝 0, g j (𝒴.toProd (𝒴.pt q (t • w))) = 0 := by
    intro j
    have hA := analyticAt_pt (𝒴.chart_mem q).2 (isHolomorphicNear_toProd hb (I.holomorphic (hg j)))
    rw [sub_self] at hA
    have hA' : AnalyticAt ℂ (fun t : ℂ => g j (𝒴.toProd (𝒴.pt q (t • w)))) 0 := by
      refine AnalyticAt.comp (g := fun v => g j (𝒴.toProd (𝒴.pt q v))) (f := fun t : ℂ => t • w) ?_
        (analyticAt_id.smul analyticAt_const)
      simpa using hA
    refine eventually_zero_of_isBigO hA' fun m => ?_
    refine ((hall m _ (hg j)).comp_tendsto ht).congr' EventuallyEq.rfl ?_
    filter_upwards [(line_tendsto w).eventually (𝒴.eventually_localEqn_pt q)] with t h2
    simp [h2 i hq, hw i hq]
  have h2 : ∀ᶠ t : ℂ in 𝓝[≠] 0, False := by
    have h3 := ((toProd_contMDiffAt hb).continuousAt.tendsto.comp ht).eventually hgen
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds,
      (eventually_all.2 h1).filter_mono nhdsWithin_le_nhds,
      ((line_tendsto w).eventually ((𝒴.eventually_pt q).and
        (𝒴.eventually_localEqn_pt q))).filter_mono nhdsWithin_le_nhds,
      (ht.eventually (𝒴.isOpen_base_ne.mem_nhds hb)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h4 h5 h6 h7 h8
    have h8' : t ≠ 0 := h8
    have hnc : ¬𝒴.Central (𝒴.pt q (t • w)) := by
      rw [𝒴.central_iff hc h6.1.1, Finset.prod_eq_zero_iff]
      rintro ⟨j, -, hj⟩
      have h0 : 𝒴.localEqn q j (𝒴.pt q (t • w)) = 0 := by
        by_contra hne
        exact pow_ne_zero _ hne hj
      by_cases hqj : q ∈ 𝒴.comp j
      · rw [h6.2 j hqj, map_smul, hw j hqj] at h0
        simp at h0
        exact h8' h0
      · simp [localEqn, hqj] at h0
    have hne : (𝒴.toProd (𝒴.pt q (t • w))).2 ≠ 0 := by
      intro h9
      apply hnc
      change coordZero (𝒴.base (𝒴.pt q (t • w))) = 0 at h9
      have h7' : 𝒴.base (𝒴.pt q (t • w)) ≠ OnePoint.infty := h7
      rw [Central]
      generalize 𝒴.base (𝒴.pt q (t • w)) = b at h9 h7'
      induction b using OnePoint.rec with
      | infty => exact absurd rfl h7'
      | coe z => rw [show z = 0 from h9]
    obtain ⟨a, -, h9⟩ := h4 1 (hI _ hne)
    have h10 := h9.self_of_nhds
    simp [h5] at h10
  exact (h2.exists).elim fun _ h => h

/-! ### The regular part of a component -/

theorem coordZero_ne_zero {p : 𝒴.Y} (h1 : 𝒴.base p ≠ OnePoint.infty) (h2 : ¬𝒴.Central p) :
    coordZero (𝒴.base p) ≠ 0 := by
  intro h
  apply h2
  rw [Central]
  generalize 𝒴.base p = b at h h1
  induction b using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => rw [show z = 0 from h]

theorem sVar_eq (p : 𝒴.Y) : 𝒴.sVar p = -Real.log ‖coordZero (𝒴.base p)‖ := by
  rw [sVar, coordInfty_eq, norm_inv, Real.log_inv]

theorem tendsto_sVar {q : 𝒴.Y} (hq : 𝒴.Central q) :
    Tendsto 𝒴.sVar (𝓝[{y | ¬𝒴.Central y}] q) atTop := by
  have hb := Central.base_ne hq
  have h1 : Tendsto (fun p => ‖coordZero (𝒴.base p)‖) (𝓝[{y | ¬𝒴.Central y}] q) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := (𝒴.base_holomorphic.contMDiffAt (𝒴.isOpen_base_ne.mem_nhds hb)).continuousAt.norm.tendsto
      have h3 : ‖coordZero (𝒴.base q)‖ = 0 := by
        rw [show 𝒴.base q = ((0 : ℂ) : OnePoint ℂ) from hq]
        exact norm_zero
      rw [h3] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (𝒴.isOpen_base_ne.mem_nhds hb), self_mem_nhdsWithin] with p h2 h3
      exact norm_pos_iff.2 (coordZero_ne_zero h2 h3)
  have h2 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  exact h2.congr fun p => (sVar_eq p).symm

private theorem regularPart_near {q q' : 𝒴.Y} {i : 𝒴.ι} (hq : q ∈ 𝒴.regularPart i)
    (hs : q' ∈ (𝒴.chart q).source) (h : q' ∈ 𝒴.comp i) : q' ∈ 𝒴.regularPart i :=
  ⟨h, fun j hj hj' => hq.2 j hj ((𝒴.mem_comp_iff q (𝒴.comp_subset i q hq.1) j q' hs).1 hj').1⟩

theorem regularPart_nonempty (𝒴 : SncModel E M) (i : 𝒴.ι) : (𝒴.regularPart i).Nonempty := by
  obtain ⟨q, hq⟩ := (𝒴.comp_connected i).nonempty
  have hc := 𝒴.comp_subset i q hq
  obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun k => if k = i then 0 else 1
  have h1 : ∀ᶠ t : ℂ in 𝓝[≠] 0, 𝒴.pt q (t • w) ∈ 𝒴.regularPart i := by
    filter_upwards [((line_tendsto w).eventually ((𝒴.eventually_pt q).and
      (𝒴.eventually_localEqn_pt q))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3
    have h3' : t ≠ 0 := h3
    refine ⟨?_, fun j hj hj' => ?_⟩
    · rw [← 𝒴.localEqn_eq_zero_iff hc i h2.1.1, h2.2 i hq, map_smul, hw i hq]
      simp
    · rw [← 𝒴.localEqn_eq_zero_iff hc j h2.1.1] at hj'
      by_cases hqj : q ∈ 𝒴.comp j
      · rw [h2.2 j hqj, map_smul, hw j hqj] at hj'
        simp [hj] at hj'
        exact h3' hj'
      · simp [localEqn, hqj] at hj'
  obtain ⟨t, ht⟩ := h1.exists
  exact ⟨_, ht⟩

private theorem coordZero_regular {q p : 𝒴.Y} {i : 𝒴.ι} (hq : q ∈ 𝒴.regularPart i)
    (hp : p ∈ (𝒴.chart q).source) : 𝒴.base p ≠ OnePoint.infty ∧
      coordZero (𝒴.base p) = 𝒴.localEqn q i p ^ 𝒴.mult i := by
  obtain ⟨h1, h2⟩ := 𝒴.fibre_eq q (𝒴.comp_subset i q hq.1) p hp
  refine ⟨h1, ?_⟩
  rw [h2, Finset.prod_eq_single i]
  · simp [localEqn, hq.1]
  · intro j _ hj
    simp [hq.2 j hj]
  · simp

theorem mult_pos' (𝒴 : SncModel E M) (i : 𝒴.ι) : 0 < 𝒴.mult i := by
  obtain ⟨q, hq⟩ := 𝒴.regularPart_nonempty i
  refine Nat.pos_of_ne_zero fun h => ?_
  have h1 := (coordZero_regular hq (𝒴.chart_mem q).2).2
  rw [h, pow_zero, show 𝒴.base q = ((0 : ℂ) : OnePoint ℂ) from 𝒴.comp_subset i q hq.1] at h1
  exact zero_ne_one h1

private theorem sVar_regular {q p : 𝒴.Y} {i : 𝒴.ι} (hq : q ∈ 𝒴.regularPart i)
    (hp : p ∈ (𝒴.chart q).source) (hpc : ¬𝒴.Central p) (K : ℕ) :
    ‖𝒴.localEqn q i p‖ ^ K = Real.exp (-(K / 𝒴.mult i * 𝒴.sVar p)) := by
  obtain ⟨h1, h2⟩ := coordZero_regular hq hp
  have h3 := coordZero_ne_zero h1 hpc
  have hb : (𝒴.mult i : ℝ) ≠ 0 := by exact_mod_cast (𝒴.mult_pos' i).ne'
  have h4 : 0 < ‖𝒴.localEqn q i p‖ := by
    refine norm_pos_iff.2 fun h => h3 ?_
    rw [h2, h, zero_pow (𝒴.mult_pos' i).ne']
  rw [sVar_eq, h2, norm_pow, Real.log_pow]
  have h5 : -((K : ℝ) / 𝒴.mult i * -(𝒴.mult i * Real.log ‖𝒴.localEqn q i p‖)) =
      K * Real.log ‖𝒴.localEqn q i p‖ := by field_simp
  rw [h5, Real.exp_nat_mul, Real.exp_log h4]

/-- The generic order of a vertical ideal along a component, divided by the multiplicity. Every function in the
ideal is bounded by the power `|τ| ^ κ` near the regular points, and at the points of a dense set there is a
function in the ideal with a lower bound of the same form. -/
theorem exists_order {I : HolIdeal (E × ℂ) (ProdLine M)} (hI : I.IsVertical) (i : 𝒴.ι) : ∃ κ : ℝ,
    (∀ q ∈ 𝒴.regularPart i, ∀ f, I.Mem (𝒴.toProd q) f → ∃ C : ℝ, ∀ᶠ p in 𝓝 q, ¬𝒴.Central p →
      ‖f (𝒴.toProd p)‖ ≤ Real.exp (C - κ * 𝒴.sVar p)) ∧
    ∀ q ∈ 𝒴.regularPart i, ∀ U ∈ 𝓝 q, ∃ q' ∈ U ∩ 𝒴.regularPart i, ∃ f, I.Mem (𝒴.toProd q') f ∧
      ∃ C : ℝ, ∀ᶠ p in 𝓝 q', ¬𝒴.Central p → Real.exp (C - κ * 𝒴.sVar p) ≤ ‖f (𝒴.toProd p)‖ := by
  classical
  obtain ⟨q₀, hq₀⟩ := 𝒴.regularPart_nonempty i
  obtain ⟨K, hK, hK'⟩ : ∃ K, OrderGE I i K q₀ ∧ ¬OrderGE I i (K + 1) q₀ := by
    have h1 := exists_not_orderGE hI hq₀.1
    have h2 := Nat.find_spec h1
    have h3 : Nat.find h1 ≠ 0 := fun h => by
      rw [h] at h2
      apply h2
      intro f hf
      have h4 := (isHolomorphicNear_toProd (Central.base_ne (𝒴.comp_subset i q₀ hq₀.1))
        (I.holomorphic hf)).self_of_nhds.continuousAt.isBigO_one ℂ
      simpa using h4
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero h3
    refine ⟨K, not_not.1 (Nat.find_min h1 (by omega)), ?_⟩
    rw [hK] at h2
    exact h2
  refine ⟨K / 𝒴.mult i, fun q hq f hf => ?_, fun q hq U hU => ?_⟩
  · have h1 := (orderGE_iff I K hq₀.1 hq.1).1 hK f hf
    obtain ⟨C, hC, hb⟩ := h1.exists_pos
    refine ⟨Real.log C, ?_⟩
    filter_upwards [hb.bound, (𝒴.chart q).open_source.mem_nhds (𝒴.chart_mem q).2] with p h2 h3 h4
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hC, ← sVar_regular hq h3 h4 K, ← norm_pow]
    exact h2
  · have hc := 𝒴.comp_subset i q hq.1
    have hb := Central.base_ne hc
    have hqs := (𝒴.chart_mem q).2
    have h1 : ¬OrderGE I i (K + 1) q := fun h => hK' ((orderGE_iff I (K + 1) hq₀.1 hq.1).2 h)
    rw [OrderGE] at h1
    push_neg at h1
    obtain ⟨f, hf, hfO⟩ := h1
    have hhol := isHolomorphicNear_toProd hb (I.holomorphic hf)
    have hO := (orderGE_iff I K hq₀.1 hq.1).1 hK f hf
    obtain ⟨w, hw⟩ := 𝒴.exists_dir hc fun _ => 1
    have hl0 : 𝒴.eqn q i (𝒴.chart q q - 𝒴.chart q q) = 0 := by simp
    obtain ⟨G, hG, hfac⟩ := exists_pow_division (hw i hq.1) hl0 K (analyticAt_pt hqs hhol)
      ((isBigO_pt_iff hq.1 hqs).1 hO)
    have hfr := frequently_ne_zero (hw i hq.1) hl0 hG hfac fun h => hfO ((isBigO_pt_iff hq.1 hqs).2 h)
    have hmem : ∀ᶠ p in 𝓝 q, I.Mem (𝒴.toProd p) f :=
      (toProd_contMDiffAt hb).continuousAt.eventually (I.isOpen hf)
    obtain ⟨v, ⟨hlv, hGv⟩, hv1, hv2, hv3, hv4, hv5⟩ := (hfr.and_eventually ((target_at hqs).and
      (((pt_tendsto_at hqs).eventually hU).and (((pt_tendsto_at hqs).eventually hmem).and
        (hG.eventually_analyticAt.and hfac.eventually_nhds))))).exists
    have hq' : 𝒴.pt q v ∈ 𝒴.comp i :=
      (𝒴.mem_comp_iff q hc i _ hv1.1).2 ⟨hq.1, by rw [hv1.2.1, hlv]⟩
    refine ⟨𝒴.pt q v, ⟨hv2, regularPart_near hq hv1.1 hq'⟩, f, hv3, Real.log (‖G v‖ / 2), ?_⟩
    have hpos : 0 < ‖G v‖ := norm_pos_iff.2 hGv
    have h2 : ∀ᶠ v' in 𝓝 v, ‖G v‖ / 2 < ‖G v'‖ :=
      hv4.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hpos))
    have h3 := chart_tendsto_at hv1.1
    rw [hv1.2.1] at h3
    filter_upwards [h3.eventually (h2.and hv5), (𝒴.chart q).open_source.mem_nhds hv1.1] with p h4 h5 h6
    have h7 := h4.2
    simp only [𝒴.pt_chart q h5] at h7
    have h8 : 𝒴.eqn q i (𝒴.chart q p - 𝒴.chart q q) = 𝒴.localEqn q i p := by simp [localEqn, hq.1]
    rw [h7, h8, sub_eq_add_neg, Real.exp_add, Real.exp_log (half_pos hpos), ← sVar_regular hq h5 h6 K,
      norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left h4.1.le (by positivity)

end SncModel

end WeightedYTD
