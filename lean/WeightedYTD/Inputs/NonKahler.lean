/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Fujita

/-!
# Published results on the non-Kähler locus

The regularization of potentials with multiplier ideals, the behaviour of the non-Kähler locus under
modifications, the exceptional divisor of a composition of blowups, and the Monge–Ampère measure of an
envelope. The reduction to a divisorial non-Kähler locus that is compatible
with the torus is derived from these in `Derived.Locus`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Singularities

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Type*} [TopologicalSpace W]
  [ChartedSpace F W]

/-- The function `u` has analytic singularities of type `(I, c)`: near each point it differs from
`(c / 2) log ∑ |g_j|²` by a bounded function, where the `g_j` generate the ideal `I`. -/
def HasAnalyticSing (u : W → EReal) (I : HolIdeal F W) (c : ℝ) : Prop :=
  ∀ p, ∃ (k : ℕ) (g : Fin k → W → ℂ) (B : ℝ), (∀ j, I.Mem p (g j)) ∧
    (∀ f, I.Mem p f → ∃ a : Fin k → W → ℂ, (∀ j, IsHolomorphicNear (F := F) (a j) p) ∧
      f =ᶠ[𝓝 p] ∑ j, a j * g j) ∧
    ∀ᶠ q in 𝓝 p, (∑ j, ‖g j q‖ ^ 2 = 0 ∧ u q = ⊥) ∨ (∑ j, ‖g j q‖ ^ 2 ≠ 0 ∧
      ∃ x : ℝ, u q = x ∧ |x - c / 2 * Real.log (∑ j, ‖g j q‖ ^ 2)| ≤ B)

/-- The non-Kähler locus as in Boucksom, *Divisorial Zariski decompositions on compact complex manifolds*,
Definition 3.16, and Trusiani, Section 2.4: the intersection of the singular sets of the Kähler currents with
analytic singularities in the class of `Θ`. The singular set is the zero set of the ideal `I`. -/
def analyticLocus [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ W] (Θ : SmoothTwoForm 𝓘(ℝ, F) W) : Set W :=
  {p | ¬∃ (κ : SmoothTwoForm 𝓘(ℝ, F) W) (u : W → EReal) (I : HolIdeal F W) (c : ℝ), κ.IsKahlerForm F ∧
    IsThetaPsh (Θ - κ) u ∧ 0 < c ∧ HasAnalyticSing u I c ∧ I.Mem p 1}

end Singularities

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

theorem Refinement.contMDiff_real {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴) :
    ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ p.map := by
  simpa only [modelWithCornersSelf_restrictScalars] using p.holomorphic.restrictScalars ℝ

namespace Published

variable [T2Space M] [CompactSpace M]

variable (E M) in
/-- **Regularization with multiplier ideals.** Nadel's coherence theorem and Trusiani, Lemma 4.3 (after Demailly
and Popovici): if the class of `Θ` contains a positive current, the multiplier ideal `I` of `l V_Θ`
is coherent, and there is a function `w` with analytic singularities of type `(I, 1)` and
`l Θ + dd^c w ≥ -A κ`, where `A` depends only on `Θ` and the Kähler form `κ`. -/
def Regularization : Prop :=
  ∀ (𝒴 : SncModel E M) (Θ κ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y), Θ.IsClosed → κ.IsKahlerForm (E × ℂ) →
    (∃ u, IsThetaPsh Θ u) → ∃ A : ℝ, 0 < A ∧ ∀ l : ℕ, ∃ (I : HolIdeal (E × ℂ) 𝒴.Y) (w : 𝒴.Y → EReal),
      IsMinimalIdeal Θ l I ∧ IsThetaPsh ((l : ℝ) • Θ + A • κ) w ∧ HasAnalyticSing w I 1

variable (E M) in
/-- **The current that is singular exactly on the non-Kähler locus.** Boucksom, *Divisorial Zariski
decompositions on compact complex manifolds*, Theorem 3.17 (ii), see Trusiani, Section 2.4: a big class contains
a Kähler current with analytic singularities whose singular set is the non-Kähler locus. -/
def AnalyticCurrent : Prop :=
  ∀ (𝒴 : SncModel E M) (Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y), Θ.IsClosed → analyticLocus Θ ≠ Set.univ →
    ∃ (κ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (u : 𝒴.Y → EReal) (I : HolIdeal (E × ℂ) 𝒴.Y) (c : ℝ),
      κ.IsKahlerForm (E × ℂ) ∧ IsThetaPsh (Θ - κ) u ∧ 0 < c ∧ HasAnalyticSing u I c ∧
        ∀ p, I.Mem p 1 ↔ p ∉ analyticLocus Θ

variable (E M) in
/-- **The non-Kähler locus under a modification.** Tosatti, *Nakamaye's theorem on complex manifolds*,
Proposition 2.5, used in Trusiani, Section 4: for a big class the locus of the pullback is the preimage of the
locus together with the exceptional locus. -/
def AnalyticLocusPullback : Prop :=
  ∀ (𝒵 𝒴 : SncModel E M) (p : Refinement 𝒵 𝒴) (Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y), Θ.IsClosed →
    analyticLocus Θ ≠ Set.univ → analyticLocus (SmoothForm.mpullback p.map p.contMDiff_real Θ) =
      p.map ⁻¹' analyticLocus Θ ∪ p.exceptional

variable (E M) in
/-- **The current that is bounded off the non-Kähler locus.** This is derived in `Derived.AnalyticLocus`, it is not a
hypothesis of the main theorem. Boucksom, *Divisorial Zariski
decompositions on compact complex manifolds*, Theorem 3.17 (ii), see Trusiani, Section 2.4: a big class contains
a Kähler current with potential `u` that is locally bounded away from the non-Kähler locus. -/
def BigCurrent : Prop :=
  ∀ (𝒴 : SncModel E M) (Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y), Θ.IsClosed → nonKahlerLocus Θ ≠ Set.univ →
    ∃ (κ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (u : 𝒴.Y → EReal), κ.IsKahlerForm (E × ℂ) ∧
      IsThetaPsh (Θ - κ) u ∧ ∀ p, p ∉ nonKahlerLocus Θ → ∃ B : ℝ, ∀ᶠ q in 𝓝 p, (B : EReal) ≤ u q

variable (E M) in
/-- **The locus of `nonKahlerLocus` under a modification.** This is derived in `Derived.AnalyticLocus`, it is not a
hypothesis of the main theorem. The class is big exactly when the locus is not the whole space. -/
def LocusPullback : Prop :=
  ∀ (𝒵 𝒴 : SncModel E M) (p : Refinement 𝒵 𝒴) (Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y), Θ.IsClosed →
    nonKahlerLocus Θ ≠ Set.univ → nonKahlerLocus (SmoothForm.mpullback p.map p.contMDiff_real Θ) =
      p.map ⁻¹' nonKahlerLocus Θ ∪ p.exceptional

variable (E M) in
/-- **Classes with bounded potentials are nef.** Demailly, *Regularization of closed positive currents and
intersection theory*: if the class of `Θ` contains a positive current with a bounded potential, then the sum of
the class and a Kähler class is a Kähler class. -/
def BoundedNef : Prop :=
  ∀ (𝒴 : SncModel E M) (Θ κ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (u : 𝒴.Y → EReal) (B : ℝ), Θ.IsClosed →
    κ.IsKahlerForm (E × ℂ) → IsThetaPsh Θ u → (∀ q, (B : EReal) ≤ u q) →
      ∃ f : SmoothFun (E × ℂ) 𝒴.Y, (Θ + κ + ddc f).IsKahlerForm (E × ℂ)

variable (E M) in
/-- **The exceptional divisor of a composition of blowups.** Trusiani, Section 4, Step 1: for a composition of
blowups along smooth centres and a Kähler form `κ` below there is an effective exceptional divisor
`∑ δ_i E_i` such that the pullback of the class of `κ` minus this divisor is a Kähler class. -/
def ExceptionalDivisor : Prop :=
  ∀ (𝒵 𝒴 : SncModel E M) (p : Refinement 𝒵 𝒴) (κ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y), p.IsBlowups →
    κ.IsKahlerForm (E × ℂ) → ∃ (δ : 𝒵.ι → ℝ) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y), (∀ i, 0 ≤ δ i) ∧
      (∀ i, 0 < δ i → 𝒵.comp i ⊆ p.exceptional) ∧ 𝒵.IsDivisorForm θ δ ∧
        ∃ β : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒵.Y, β.IsKahlerForm (E × ℂ) ∧
          β = SmoothForm.mpullback p.map p.contMDiff_real κ - θ

/-- **The Monge–Ampère measure of an envelope.** Mesquita-Piccione–Witt Nyström, Proposition 4.2.2: for
`D ≥ 𝒴_0` the Monge–Ampère measure of the envelope of the model function of `D` is
`V⁻¹ ∑ b_i ⟨(α + D)^n⟩_{𝒴|E_i} δ_{v_i}`, so it is a nonnegative combination of the vertices of the same model. -/
def EnvelopeMass (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (ψ : D.NAFin) (ν : NAMeasure E M), (∀ i, (𝒴.mult i : ℝ) ≤ d i) →
    D.IsNAEnvelope ψ (𝒴.modelFun d) → ψ.IsMA ν → ∃ w : 𝒴.ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ h, ν.toFun h = ∑ i, w i * h.1 (𝒴.vertex i)

end Published

end WeightedYTD
