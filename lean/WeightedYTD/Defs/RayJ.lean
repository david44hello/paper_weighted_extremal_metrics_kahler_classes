/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Space

/-!
# The slope of `J` along a weak geodesic ray

The functional `J` on potentials of finite energy, the pullback of such a potential by an element of the complex
torus, and the reduced slope of `J` in the last sentence of Theorem 1.1.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

namespace KahlerTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} (D : KahlerTorus E M r)

/-- The functional `J` on `𝓔^{1,T}`, the largest lower semicontinuous extension of `J` from the smooth
potentials. -/
def aubinJFin : D.FinPot → EReal := D.lscExt fun u => D.aubinJ u.1

/-- The point `y` of `𝓔^{1,T}` is the pullback `exp(i a) · x`, normalized to energy zero: smooth potentials
converge to `x`, and their normalized pullbacks converge to `y`. -/
def IsTranslateFin (a : Fin r → ℝ) (x y : D.FinPot) : Prop :=
  ∃ w u : ℕ → D.Pot, (∀ j, D.IsTranslate a (w j) (u j)) ∧
    Tendsto (fun j => D.toFin (w j)) atTop (𝓝 x) ∧ Tendsto (fun j => D.toFin (u j)) atTop (𝓝 y)

/-- The reduced slope `inf_ξ lim J(exp(-i s ξ) · U_s) / s` of `J` along the ray `U`, the infimum over all `ξ` in the
Lie algebra of the torus. The limit is written as a limit superior. The infimum over `y` has one element, the
pullback of `U_s`. -/
def reducedJFin (U : ℝ → D.FinPot) : EReal :=
  ⨅ a : Fin r → ℝ, limsup (fun s : ℝ =>
    (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) / (s : EReal)) atTop

end KahlerTorus

end WeightedYTD
