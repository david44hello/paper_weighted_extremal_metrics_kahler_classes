/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Basic

/-!
# The product of a complex manifold with the complex line

`Cylinder M` is `ℂ × M` with its structure of a complex manifold modelled on `ℂ × E`.
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

/-- The product `ℂ × M`. -/
def Cylinder (M : Type*) : Type _ := ℂ × M

namespace Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

instance : TopologicalSpace (Cylinder M) := inferInstanceAs (TopologicalSpace (ℂ × M))

instance [T2Space M] : T2Space (Cylinder M) := inferInstanceAs (T2Space (ℂ × M))

instance : ChartedSpace (ℂ × E) (Cylinder M) := prodChartedSpace ℂ ℂ E M

instance [IsManifold 𝓘(ℂ, E) ∞ M] : IsManifold 𝓘(ℂ, ℂ × E) ∞ (Cylinder M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E)) ℂ M

/-- The projection to `M`. -/
def snd (p : Cylinder M) : M := p.2

theorem contMDiff_snd : ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) ∞ (snd : Cylinder M → M) := by
  rw [modelWithCornersSelf_prod]
  exact _root_.contMDiff_snd (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) (M := ℂ) (N := M)

end Cylinder

/-- The product `M × ℂ` with its structure of a complex manifold modelled on `E × ℂ`. The second
coordinate is the coordinate `τ` of the base. -/
def ProdLine (M : Type*) : Type _ := M × ℂ

namespace ProdLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

instance : TopologicalSpace (ProdLine M) := inferInstanceAs (TopologicalSpace (M × ℂ))

instance [T2Space M] : T2Space (ProdLine M) := inferInstanceAs (T2Space (M × ℂ))

instance : ChartedSpace (E × ℂ) (ProdLine M) := prodChartedSpace E M ℂ ℂ

instance [IsManifold 𝓘(ℂ, E) ∞ M] : IsManifold 𝓘(ℂ, E × ℂ) ∞ (ProdLine M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, ℂ)) M ℂ

end ProdLine

end WeightedYTD
