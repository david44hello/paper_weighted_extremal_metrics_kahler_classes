/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Toroidal
public import WeightedYTD.Inputs.NonArch
public import WeightedYTD.Derived.Triangulation
import WeightedYTD.Derived.SemistableForm

/-!
# The relatively positive form on a toroidal blowup

A partition of unity below and the logarithms of the metrics of local embeddings give a form in the class of
the divisor of the blown-up ideal whose negative is positive on the kernels of the differential of the blowup.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- A relatively ample divisor has a smooth metric that is positive on the kernels of the differential. -/
theorem IsRelativelyAmple.exists_form {Z 𝒴 : SncModel E M} {f : Z.Y → 𝒴.Y} {e : Z.ι → ℕ}
    (hf : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ f) (h : IsRelativelyAmple Z 𝒴 f e) :
    ∃ θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) Z.Y, Z.IsDivisorForm θ (fun k => (e k : ℝ)) ∧
      ∀ (z : Z.Y) (w : E × ℂ), w ≠ 0 → (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) f z w : E × ℂ) = 0 →
        θ.eval₂ z w (Complex.I • w : E × ℂ) < 0 :=
  SemistableForm.exists_form hf h

variable {D : KahlerTorus E M r}

/-- The central fibre of a model is not empty. -/
theorem SncModel.nonempty_index (D : KahlerTorus E M r) (𝒴 : SncModel E M) : Nonempty 𝒴.ι :=
  SemistableGlue.nonempty_index D 𝒴

end WeightedYTD
