/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Derived.PrincipalPull
public import WeightedYTD.Derived.PrincipalValue

/-!
# Principalization on the product and the values of the ideal

An ideal on `M × ℂ` is pulled back to the product with the projective line and principalized there. The
values of the ideal at the divisorial points are the values of the model function of its divisor.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- When the ideal `I` on `M × ℂ`, pulled back to the model `𝒴`, is the ideal of the vertical divisor
`∑ G_i E_i`, then the value of `I` at each divisorial point is the value of the model function of `-G`. -/
theorem idealValue_eq_neg_modelFun {𝒴 : SncModel E M} {I : HolIdeal (E × ℂ) (ProdLine M)} {G : 𝒴.ι → ℕ}
    (hoff : I.IsVertical)
    (hG : ∀ z, 𝒴.Central z → (∀ f, I.Mem (𝒴.toM z, coordZero (𝒴.base z)) f →
        ∃ a, IsHolomorphicNear (F := E × ℂ) a z ∧
          ∀ᶠ q in 𝓝 z, f (𝒴.toM q, coordZero (𝒴.base q)) = a q * 𝒴.monomial G z q) ∧
      ∃ (k : ℕ) (f : Fin k → ProdLine M → ℂ) (a : Fin k → 𝒴.Y → ℂ),
        (∀ j, I.Mem (𝒴.toM z, coordZero (𝒴.base z)) (f j)) ∧
        (∀ j, IsHolomorphicNear (F := E × ℂ) (a j) z) ∧
        ∀ᶠ q in 𝓝 z, 𝒴.monomial G z q = ∑ j, a j q * f j (𝒴.toM q, coordZero (𝒴.base q)))
    (v : DivPoint E M) :
    v.idealValue I = ((-𝒴.modelFun (fun i => (G i : ℝ)) v : ℝ) : EReal) := by
  obtain ⟨κ, h1, h2⟩ := exists_common_value hoff hG v
  rw [h1, SncModel.modelFun, h2, EReal.toReal_coe]

variable [T2Space M] [CompactSpace M] {D : KahlerTorus E M r}

/-- Principalization of an ideal on `M × ℂ` from the principalization of ideals on models. -/
theorem principalization (hB : Published.PrincipalizationOn D) : Published.Principalization D := by
  intro 𝒳 I _ hI hpres
  obtain ⟨𝒵, p, G, hp, hG⟩ := hB 𝒳.toModel (𝒳.pullIdeal hI)
    (fun y hy => ⟨.const 1 y, fun h => absurd h hy⟩)
    (fun z s => 𝒳.toModel.pullIdeal_preserved z s hI (hpres z s))
  refine ⟨𝒵, p, G, hp, fun v => idealValue_eq_neg_modelFun hI (fun z hz => ⟨fun f hf => ?_, ?_⟩) v⟩
  · have hc : 𝒳.Central (p.map z) := (p.base_map_eq z).trans hz
    have hf' : I.Mem (𝒳.toProd (p.map z)) f := by
      rw [p.toProd_map]
      exact hf
    obtain ⟨a, ha, hfa⟩ := (hG z).1 (fun y => f (𝒳.toProd y))
      ⟨SncModel.isHolomorphicNear_toProd (SncModel.Central.base_ne hc) (I.holomorphic hf'), fun _ =>
        ⟨[(fun _ => 1, f)], fun c hc => by
          obtain rfl := List.mem_singleton.1 hc
          exact ⟨.const 1 _, hf'⟩, Eventually.of_forall fun y => by simp [SncModel.combi]⟩⟩
    refine ⟨a, ha, ?_⟩
    filter_upwards [hfa] with q hq
    rw [p.toProd_map] at hq
    exact hq
  · have hc : 𝒳.Central (p.map z) := (p.base_map_eq z).trans hz
    obtain ⟨f, a, hf, ha, ha0, hfa⟩ := (hG z).2
    obtain ⟨L, hL, hfL⟩ := hf.2 hc
    refine ⟨L.length, fun j => (L[j.1]).2, fun j q => (a q)⁻¹ * (L[j.1]).1 (p.map q), fun j => ?_,
      fun j => ?_, ?_⟩
    · have h1 := (hL _ (List.getElem_mem j.2)).2
      rw [p.toProd_map] at h1
      exact h1
    · exact (ha.inv ha0).mul ((hL _ (List.getElem_mem j.2)).1.comp p.holomorphic)
    · filter_upwards [hfa, p.holomorphic.continuous.continuousAt.eventually hfL,
        ha.self_of_nhds.continuousAt.eventually_ne ha0] with q h1 h2 h3
      have h4 : 𝒳.combi L (p.map q) = ∑ j : Fin L.length, (L[j.1]).1 (p.map q) *
          (L[j.1]).2 (𝒵.toProd q) := by
        rw [SncModel.combi, p.toProd_map,
          ← Fin.sum_univ_fun_getElem L fun c => c.1 (p.map q) * c.2 (𝒵.toProd q)]
      have h5 : 𝒵.monomial G z q = (a q)⁻¹ * ∑ j : Fin L.length, (L[j.1]).1 (p.map q) *
          (L[j.1]).2 (𝒵.toProd q) := by
        rw [← h4, ← h2, h1, inv_mul_cancel_left₀ h3]
      rw [h5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end WeightedYTD
