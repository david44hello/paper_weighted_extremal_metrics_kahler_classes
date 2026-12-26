/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.Semistable
public import WeightedYTD.Derived.Scale

/-!
# Semistable reduction

The semistable model from the triangulation, the toroidal blowup, the lifted action and the relatively positive
form.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r} [T2Space M]

/-- Semistable reduction in the form that the later steps use. -/
theorem semistableReduction (hP : Published.ModelFunctions E M) (hK : UnimodularTriangulation)
    (hT : Published.ToroidalReduction D) (hN : Published.BaseChangeNA D) : Published.SemistableReduction D := by
  intro 𝒳
  have := SncModel.nonempty_index D 𝒳.toSncModel
  obtain ⟨d, m, a, hd, ha⟩ := exists_isUnimodularFan hK 𝒳.mult (hP.mult_pos 𝒳.toSncModel)
  obtain ⟨S⟩ := hT 𝒳 d m a hd ha
  obtain ⟨σ, hσ, hσp⟩ := S.exists_scale hd
  obtain ⟨θ, h1, h2⟩ := IsRelativelyAmple.exists_form (Z := S.Z.toModel σ hσ hσp) (𝒴 := 𝒳.toSncModel)
    (f := S.f) S.isBlowup.holomorphic S.relatively_ample
  exact ⟨{ d := d, one_le_d := hd, Z := S.Z.toModel σ hσ hσp, reduced := S.reduced, f := S.f,
           f_holomorphic := S.isBlowup.holomorphic, f_point := S.isBlowup.point, ord := S.ord,
           f_monomial := S.f_monomial, J := Fin m, a := a, principal := S.isBlowup.principal,
           lift_exists := S.isBlowup.universal, e := fun k => (S.e k : ℝ), e_nonneg := fun k => Nat.cast_nonneg _,
           θ := θ, isDivisorForm := h1, relatively_ample := h2 }, hN 𝒳 d m a S hd⟩

end WeightedYTD
