/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Derived.PrincipalOrder

/-!
# The pullback of an ideal on `M × ℂ` to a model

The ideal on the model is generated near the central fibre by the pullbacks of the functions in the ideal, and it
is trivial elsewhere. It is coherent, and it is preserved by the lift of the complex torus and of `ℂ^*`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Near

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Type*} [TopologicalSpace W]
  [ChartedSpace F W] {f g : W → ℂ} {p : W}

theorem IsHolomorphicNear.const (c : ℂ) (p : W) : IsHolomorphicNear (F := F) (fun _ => c) p :=
  Eventually.of_forall fun _ => contMDiffAt_const

theorem IsHolomorphicNear.add (hf : IsHolomorphicNear (F := F) f p) (hg : IsHolomorphicNear (F := F) g p) :
    IsHolomorphicNear (F := F) (fun q => f q + g q) p := by
  filter_upwards [hf, hg] with q h1 h2 using ContMDiffAt.add h1 h2

theorem IsHolomorphicNear.mul (hf : IsHolomorphicNear (F := F) f p) (hg : IsHolomorphicNear (F := F) g p) :
    IsHolomorphicNear (F := F) (fun q => f q * g q) p := by
  filter_upwards [hf, hg] with q h1 h2 using ContMDiffAt.mul h1 h2

theorem IsHolomorphicNear.congr (hf : IsHolomorphicNear (F := F) f p) (h : f =ᶠ[𝓝 p] g) :
    IsHolomorphicNear (F := F) g p := by
  filter_upwards [hf, h.eventuallyEq_nhds] with q h1 h2 using h1.congr_of_eventuallyEq h2.symm

theorem IsHolomorphicNear.inv (hf : IsHolomorphicNear (F := F) f p) (h : f p ≠ 0) :
    IsHolomorphicNear (F := F) (fun q => (f q)⁻¹) p := by
  filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually_ne h] with q h1 h2
  have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun c : ℂ => c⁻¹) (f q) :=
    (contDiffAt_inv ℂ h2).contMDiffAt
  exact ContMDiffAt.comp q h3 h1

theorem IsHolomorphicNear.comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] {W' : Type*}
    [TopologicalSpace W'] [ChartedSpace F' W'] {T : W' → W} (hT : ContMDiff 𝓘(ℂ, F') 𝓘(ℂ, F) ∞ T) {p : W'}
    (hf : IsHolomorphicNear (F := F) f (T p)) : IsHolomorphicNear (F := F') (fun q => f (T q)) p := by
  filter_upwards [hT.continuous.continuousAt.eventually hf] with q hq
  exact ContMDiffAt.comp q hq (hT q)

end Near

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

namespace SncModel

variable (𝒳 : SncModel E M) (I : HolIdeal (E × ℂ) (ProdLine M))

/-- The value at `p` of the combination of pullbacks with coefficients that is given by a list. -/
def combi (L : List ((𝒳.Y → ℂ) × (ProdLine M → ℂ))) (p : 𝒳.Y) : ℂ :=
  (L.map fun c => c.1 p * c.2 (𝒳.toProd p)).sum

/-- The germ of `f` at `y` is a combination of pullbacks of functions in the ideal. -/
def IsCombi (y : 𝒳.Y) (f : 𝒳.Y → ℂ) : Prop :=
  ∃ L : List ((𝒳.Y → ℂ) × (ProdLine M → ℂ)),
    (∀ c ∈ L, IsHolomorphicNear (F := E × ℂ) c.1 y ∧ I.Mem (𝒳.toProd y) c.2) ∧ f =ᶠ[𝓝 y] 𝒳.combi L

variable {𝒳 I}

private theorem combi_generators {y : 𝒳.Y} (hy : 𝒳.base y ≠ OnePoint.infty) {k : ℕ}
    {g : Fin k → ProdLine M → ℂ} (hg : ∀ h, I.Mem (𝒳.toProd y) h → ∃ a : Fin k → ProdLine M → ℂ,
      (∀ j, IsHolomorphicNear (F := E × ℂ) (a j) (𝒳.toProd y)) ∧ h =ᶠ[𝓝 (𝒳.toProd y)] ∑ j, a j * g j)
    (L : List ((𝒳.Y → ℂ) × (ProdLine M → ℂ)))
    (hL : ∀ c ∈ L, IsHolomorphicNear (F := E × ℂ) c.1 y ∧ I.Mem (𝒳.toProd y) c.2) :
    ∃ a : Fin k → 𝒳.Y → ℂ, (∀ j, IsHolomorphicNear (F := E × ℂ) (a j) y) ∧
      ∀ᶠ p in 𝓝 y, 𝒳.combi L p = ∑ j, a j p * g j (𝒳.toProd p) := by
  induction L with
  | nil =>
    exact ⟨fun _ _ => 0, fun _ => .const 0 y, Eventually.of_forall fun p => by simp [combi]⟩
  | cons c L ih =>
    obtain ⟨a, ha, hfa⟩ := ih fun c' h => hL c' (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2⟩ := hL c List.mem_cons_self
    obtain ⟨b, hb, hfb⟩ := hg _ h2
    refine ⟨fun j p => c.1 p * b j (𝒳.toProd p) + a j p,
      fun j => (h1.mul (isHolomorphicNear_toProd hy (hb j))).add (ha j), ?_⟩
    filter_upwards [hfa, (toProd_contMDiffAt hy).continuousAt.eventually hfb] with p h3 h4
    have h5 : 𝒳.combi (c :: L) p = c.1 p * c.2 (𝒳.toProd p) + 𝒳.combi L p := by simp [combi]
    rw [h5, h3, h4, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.mul_apply]
    ring

variable (𝒳) in
/-- The pullback of a vertical ideal on `M × ℂ` to a model. -/
def pullIdeal (hI : I.IsVertical) : HolIdeal (E × ℂ) 𝒳.Y where
  Mem y f := IsHolomorphicNear (F := E × ℂ) f y ∧ (𝒳.Central y → 𝒳.IsCombi I y f)
  holomorphic h := h.1
  zero y := ⟨.const 0 y, fun _ => ⟨[], by simp, Eventually.of_forall fun p => by simp [combi]⟩⟩
  congr h1 h2 := ⟨h1.1.congr h2, fun hy => by
    obtain ⟨L, hL, hf⟩ := h1.2 hy
    exact ⟨L, hL, h2.symm.trans hf⟩⟩
  add {y f g} h1 h2 := ⟨h1.1.add h2.1, fun hy => by
    obtain ⟨L, hL, hf⟩ := h1.2 hy
    obtain ⟨L', hL', hf'⟩ := h2.2 hy
    refine ⟨L ++ L', fun c hc => (List.mem_append.1 hc).elim (hL c) (hL' c), ?_⟩
    filter_upwards [hf, hf'] with p h3 h4
    rw [Pi.add_apply, h3, h4]
    simp [combi]⟩
  mul {y f a} ha h := ⟨ha.mul h.1, fun hy => by
    obtain ⟨L, hL, hf⟩ := h.2 hy
    refine ⟨L.map fun c => (fun p => a p * c.1 p, c.2), fun c hc => ?_, ?_⟩
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact ⟨ha.mul (hL c' hc').1, (hL c' hc').2⟩
    · filter_upwards [hf] with p h3
      rw [Pi.mul_apply, h3, combi, combi, ← List.sum_map_mul_left, List.map_map]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      simp [mul_assoc]⟩
  isOpen {y f} h := by
    have h0 : ∀ᶠ q in 𝓝 y, IsHolomorphicNear (F := E × ℂ) f q := h.1.eventually_nhds
    by_cases hy : 𝒳.Central y
    · obtain ⟨L, hL, hf⟩ := h.2 hy
      have h1 : ∀ᶠ q in 𝓝 y, ∀ c ∈ {c | c ∈ L}, IsHolomorphicNear (F := E × ℂ) c.1 q ∧
          I.Mem (𝒳.toProd q) c.2 := by
        refine (Filter.eventually_all_finite L.finite_toSet).2 fun c hc => ?_
        have h2 : ∀ᶠ q in 𝓝 y, IsHolomorphicNear (F := E × ℂ) c.1 q := (hL c hc).1.eventually_nhds
        exact h2.and ((toProd_contMDiffAt (Central.base_ne hy)).continuousAt.eventually
          (I.isOpen (hL c hc).2))
      filter_upwards [h0, h1, hf.eventuallyEq_nhds] with q h2 h3 h4
      exact ⟨h2, fun _ => ⟨L, h3, h4⟩⟩
    · filter_upwards [h0, 𝒳.isClosed_central'.isOpen_compl.mem_nhds hy] with q h1 h2
      exact ⟨h1, fun h3 => absurd h3 h2⟩
  coherent y := by
    by_cases hy : 𝒳.Central y
    · have hb := Central.base_ne hy
      obtain ⟨k, g, hg, hgen⟩ := I.coherent (𝒳.toProd y)
      refine ⟨k, fun j p => g j (𝒳.toProd p), fun j =>
        ⟨isHolomorphicNear_toProd hb (I.holomorphic (hg j)), fun _ =>
          ⟨[(fun _ => 1, g j)], ?_, Eventually.of_forall fun p => by simp [combi]⟩⟩, ?_⟩
      · intro c hc
        obtain rfl := List.mem_singleton.1 hc
        exact ⟨.const 1 y, hg j⟩
      · filter_upwards [(toProd_contMDiffAt hb).continuousAt.eventually hgen,
          𝒳.isOpen_base_ne.mem_nhds hb] with q h1 h2 f hf
        have h2' : 𝒳.base q ≠ OnePoint.infty := h2
        by_cases hq : 𝒳.Central q
        · obtain ⟨L, hL, hfL⟩ := hf.2 hq
          obtain ⟨a, ha, hfa⟩ := combi_generators h2' h1 L hL
          refine ⟨a, ha, ?_⟩
          filter_upwards [hfL, hfa] with p h3 h4
          rw [h3, h4]
          simp
        · obtain ⟨a, ha, hfa⟩ := combi_generators h2' h1 [(f, 1)] fun c hc => by
            obtain rfl := List.mem_singleton.1 hc
            exact ⟨hf.1, hI _ (coordZero_ne_zero h2' hq)⟩
          refine ⟨a, ha, ?_⟩
          filter_upwards [hfa] with p h4
          simp only [combi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Pi.one_apply, mul_one] at h4
          rw [h4]
          simp
    · refine ⟨1, fun _ => 1, fun _ => ⟨.const 1 y, fun h => absurd h hy⟩, ?_⟩
      refine Eventually.of_forall fun q f hf => ⟨fun _ => f, fun _ => hf.1, ?_⟩
      exact Eventually.of_forall fun p => by simp

end SncModel

namespace Refinement

variable [T2Space M] {𝒵 𝒳 : SncModel E M} (p : Refinement 𝒵 𝒳)

omit [T2Space M] in
private theorem exists_point {𝒵 : SncModel E M} {z : 𝒵.Y} (hz : ¬𝒵.Central z) :
    ∃ x l, z = 𝒵.point x l := ⟨_, _, (𝒵.point_eq z hz).symm⟩

theorem toM_map_eq (z : 𝒵.Y) : 𝒳.toM (p.map z) = 𝒵.toM z := by
  refine congrFun (Continuous.ext_on 𝒵.dense_not_central
    (𝒳.toM_holomorphic.continuous.comp p.holomorphic.continuous) 𝒵.toM_holomorphic.continuous
    fun z hz => ?_) z
  obtain ⟨x, l, rfl⟩ := exists_point hz
  rw [Function.comp_apply, p.map_point, 𝒳.toM_point, 𝒵.toM_point]

omit [T2Space M] in
theorem base_map_eq (z : 𝒵.Y) : 𝒳.base (p.map z) = 𝒵.base z := by
  refine congrFun (Continuous.ext_on 𝒵.dense_not_central
    (𝒳.base_continuous.comp p.holomorphic.continuous) 𝒵.base_continuous fun z hz => ?_) z
  obtain ⟨x, l, rfl⟩ := exists_point hz
  rw [Function.comp_apply, p.map_point, 𝒳.base_point, 𝒵.base_point]

theorem toProd_map (z : 𝒵.Y) : 𝒳.toProd (p.map z) = 𝒵.toProd z := by
  rw [SncModel.toProd, SncModel.toProd, p.toM_map_eq, p.base_map_eq]

end Refinement

namespace Model

variable {D : KahlerTorus E M r} (𝒳 : Model D) (z : Fin r → ℂ) (s : ℂ)

theorem lift_contMDiff : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (𝒳.lift z s) :=
  𝒳.lift_holomorphic.comp
    ((contMDiff_const (c := (z, s)) : ContMDiff 𝓘(ℂ, E × ℂ) (𝓘(ℂ, Fin r → ℂ).prod 𝓘(ℂ, ℂ)) ∞
      fun _ : 𝒳.Y => (z, s)).prodMk contMDiff_id)

theorem toM_lift [T2Space M] (y : 𝒳.Y) : 𝒳.toM (𝒳.lift z s y) = D.T.act z (𝒳.toM y) := by
  have h : Continuous (D.T.act z) := D.T.holomorphic.continuous.comp (Continuous.prodMk_right z)
  refine congrFun (Continuous.ext_on 𝒳.dense_not_central
    (𝒳.toM_holomorphic.continuous.comp (𝒳.lift_contMDiff z s).continuous)
    (h.comp 𝒳.toM_holomorphic.continuous) fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := Refinement.exists_point hy
  simp only [Function.comp_apply, 𝒳.lift_point, 𝒳.toM_point]

theorem base_lift (y : 𝒳.Y) :
    𝒳.base (𝒳.lift z s y) = (𝒳.base y).map fun t => Complex.exp s * t := by
  have h : Continuous (OnePoint.map fun t : ℂ => Complex.exp s * t) :=
    ((Homeomorph.mulLeft₀ (Complex.exp s) (Complex.exp_ne_zero s)).onePointCongr).continuous
  refine congrFun (Continuous.ext_on 𝒳.dense_not_central
    (𝒳.base_continuous.comp (𝒳.lift_contMDiff z s).continuous)
    (h.comp 𝒳.base_continuous) fun y hy => ?_) y
  obtain ⟨x, l, rfl⟩ := Refinement.exists_point hy
  simp only [Function.comp_apply, 𝒳.lift_point, 𝒳.base_point]
  by_cases hl : l = 0
  · simp [hl]
  · simp [hl, Complex.exp_neg, mul_comm]

theorem toProd_lift [T2Space M] (y : 𝒳.Y) : 𝒳.toProd (𝒳.lift z s y) =
    (D.T.act z (𝒳.toProd y).1, Complex.exp s * (𝒳.toProd y).2) := by
  refine Prod.ext (𝒳.toM_lift z s y) ?_
  change coordZero (𝒳.base (𝒳.lift z s y)) = Complex.exp s * coordZero (𝒳.base y)
  rw [𝒳.base_lift]
  generalize 𝒳.base y = b
  induction b using OnePoint.rec with
  | infty => simp [coordZero]
  | coe t => rfl

theorem central_lift {y : 𝒳.Y} (hy : 𝒳.Central y) : 𝒳.Central (𝒳.lift z s y) := by
  rw [SncModel.Central, 𝒳.base_lift, show 𝒳.base y = ((0 : ℂ) : OnePoint ℂ) from hy, OnePoint.map_some,
    mul_zero]

/-- The pullback of an ideal that is preserved by the complex torus and `ℂ^*` is preserved by their lift. -/
theorem pullIdeal_preserved [T2Space M] {I : HolIdeal (E × ℂ) (ProdLine M)} (hI : I.IsVertical)
    (h : I.Preserved fun p => (D.T.act z p.1, Complex.exp s * p.2)) :
    (𝒳.pullIdeal hI).Preserved (𝒳.lift z s) := by
  intro y f hf
  refine ⟨hf.1.comp (𝒳.lift_contMDiff z s), fun hy => ?_⟩
  obtain ⟨L, hL, hfL⟩ := hf.2 (𝒳.central_lift z s hy)
  refine ⟨L.map fun c => (fun p => c.1 (𝒳.lift z s p),
    c.2 ∘ fun p : ProdLine M => ((D.T.act z p.1, Complex.exp s * p.2) : ProdLine M)), fun c hc => ?_, ?_⟩
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    refine ⟨(hL c' hc').1.comp (𝒳.lift_contMDiff z s), h _ _ ?_⟩
    have h1 := (hL c' hc').2
    rw [𝒳.toProd_lift] at h1
    exact h1
  · filter_upwards [(𝒳.lift_contMDiff z s).continuous.continuousAt.eventually hfL] with p hp
    rw [Function.comp_apply, hp, SncModel.combi, SncModel.combi, List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, 𝒳.toProd_lift]
    rfl

end Model

end WeightedYTD
