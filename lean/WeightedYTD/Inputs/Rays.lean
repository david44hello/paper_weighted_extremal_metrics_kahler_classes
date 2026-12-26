/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Multiplier

/-!
# Published results on maximal rays

The maximal ray of a non-Archimedean potential, the distance of ordered potentials, the compatible ray of a
test configuration before the energy is normalized, and the bound for the supremum. The forms that the later
steps use are derived from these in `Derived.Rays`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

namespace KahlerTorus

variable (D : KahlerTorus E M r)

variable [T2Space M] [CompactSpace M]

/-- A weak geodesic ray from `0`, without a condition on the energy. -/
def IsFreeRay (W : ℝ → D.FinPot) : Prop :=
  (∃ o : D.Pot, o.1 = 0 ∧ W 0 = D.toFin o) ∧ ∀ S : ℝ, 0 < S → D.IsWeakSegment fun t => W (t * S)

/-- The point `x` of `𝓔^{1,T}` lies below the point `y`: this holds for functions that represent them. -/
def Below (x y : D.FinPot) : Prop :=
  ∃ f g : M → EReal, D.RepresentsE x f ∧ D.RepresentsE y g ∧ ∀ p, f p ≤ g p

end KahlerTorus

namespace Published

open KahlerTorus

variable [T2Space M] [CompactSpace M]

/-- **The distance of ordered potentials.** Darvas, *The Mabuchi geometry of finite energy classes*,
Corollary 4.14: if `x ≤ y`, then `d_1(x, y) = E(y) - E(x)`. -/
def OrderedDistance (D : KahlerTorus E M r) : Prop :=
  ∀ x y : D.FinPot, D.Below x y → dist x y = D.energyFin y - D.energyFin x

/-- **The bound for the supremum.** Darvas, *The Mabuchi geometry of finite energy classes*, Corollary 4:
`sup x ≤ C d_1(0, x) + C` for all potentials of finite energy. -/
def SupBound (D : KahlerTorus E M r) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : D.Pot) (x : D.FinPot) (f : M → EReal), o.1 = 0 → D.RepresentsE x f →
    ∀ p, f p ≤ ((C * dist (D.toFin o) x + C : ℝ) : EReal)

/-- **Maximal rays.** Mesquita-Piccione, Definition 5.1.6 and Theorem 5.1.7, and p. 50 for the energy: for every potential `ψ` of
finite energy on `M^NA` there is a largest weak geodesic ray from `0` with non-Archimedean potential at most `ψ`, and its energy at
time `s` is `s E(ψ)`, because the energy is affine along the ray (Darvas, *Geometric pluripotential theory on Kähler manifolds*,
Proposition 3.42). The ray is given by functions `w s` with values in `[-∞, ∞)`. Every weak geodesic ray `U` from `0` whose
non-Archimedean potential lies below `ψ` lies below it. Because the energy is monotone (Proposition 3.43 there), every potential of finite energy below `w s`
has energy at most `s E(ψ)`. The two comparisons are stated for invariant rays and potentials only. Nothing is said about the
invariance of `w s`, and `ψ` need not be invariant. -/
def MaximalRays (D : KahlerTorus E M r) : Prop :=
  ∀ ψ : D.NAFin, ∃ w : ℝ → M → EReal, ∀ s, 0 < s →
    (∀ (x : D.FinPot) (f : M → EReal), D.RepresentsE x f → (∀ p, f p ≤ w s p) → D.energyFin x ≤ s * ψ.energy) ∧
      ∀ (U : ℝ → D.FinPot) (φ : D.NAFin) (u : ℝ → M → EReal), D.IsFreeRay U → (∀ t, 0 < t → D.RepresentsE (U t) (u t)) →
        (∀ v : DivPoint E M, (φ.toFun v : EReal) = v.value fun x l => u (Real.log ‖l‖) x) →
          (∀ v, φ.toFun v ≤ ψ.toFun v) → ∀ p, u s p ≤ w s p

/-- **The weak geodesic ray at bounded distance from the smooth ray.** Sjöström Dyrefelt, Section 4.1, where the
coefficients of the divisor are real, with Lemma 4.6, Remarks 4.7 and 4.11 and Corollary 4.12: a test configuration
has a weak geodesic ray `W` from `0` whose potentials are bounded functions that differ from the smooth ray `P` by a
bounded function, and the energy along `W` has slope `(α + D)^{n+1} / ((n+1) V)`. The potentials are decreasing limits
of smooth invariant potentials, Apostolov–Jubert–Lahdili, (31) to (33) and Proposition 6.13. The operator `dd^c` in
Section 2.1 of the first source is normalized differently from its Lemma 4.4, here it is `(i/π) ∂∂bar`. -/
def BoundedRay (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (P : ℝ → D.Pot), 𝒳.IsSmoothRay P → ∃ (W : ℝ → D.FinPot) (w : ℝ → M → ℝ) (K : ℝ), D.IsFreeRay W ∧
    (∀ s, 0 ≤ s → D.Represents (W s) (w s) ∧ ∀ x, |w s x - (P s).1 x| ≤ K) ∧
    Tendsto (fun s => D.energyFin (W s) / s) atTop
      (𝓝 (((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω fun _ => 1))

/-- **The compatible ray of a test configuration.** This is derived from `BoundedRay` in `Derived.Compat`, it is not a
hypothesis of the main theorem. Mesquita-Piccione, (5.1.2) and Remark 5.1.9, and Sjöström
Dyrefelt, Lemma 4.6 and Section 4: a test configuration has a weak geodesic ray `W` from `0` at bounded
distance from its smooth ray `P`, before the energy is normalized. Its non-Archimedean potential is the model
function of the divisor, and the energy along `W` has slope `(α + D)^{n+1} / ((n+1) V)`. -/
def CompatibleRay (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (P : ℝ → D.Pot), 𝒳.IsSmoothRay P → ∃ W : ℝ → D.FinPot, D.IsFreeRay W ∧
    (∃ K : ℝ, ∀ s, 0 ≤ s → dist (W s) (D.toFin (P s)) ≤ K) ∧
    (∀ s, 0 ≤ s → D.energyFin (W s) =
      s * (((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω fun _ => 1)) ∧
    ∃ ψ : D.NAFin, D.IsNAOf W ψ ∧ (∀ v, ψ.toFun v = 𝒳.modelFun 𝒳.div v) ∧
      ψ.energy = ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω fun _ => 1

/-- **Multiplier ideals of a ray, for a given bound of the ray.** Nadel's coherence theorem, the vanishing of
the Lelong numbers of potentials of finite energy (Darvas–Di Nezza–Lu, *On the singularity type of full mass
currents*, Theorem 1.1) with Skoda's theorem, and the valuative estimate of Berman–Boucksom–Jonsson, *A
variational approach to the Yau–Tian–Donaldson conjecture*, Lemma B.4, recalled in Trusiani's paper,
Section 2.7. If `U_s ≤ C s` for `s ≥ 1`, then the multiplier ideal `I` of `k (𝒰 - C s)` is coherent, also over `τ = 0`, and
`ord_E I ≤ k ν_E`. The value of `φ` at a component is minus the generic Lelong number divided by the multiplicity, by the
decomposition of Siu. -/
def CoherentMultiplierIdeals (D : KahlerTorus E M r) : Prop :=
  ∀ (U : ℝ → D.FinPot) (φ : D.NAFin) (u : ℝ → M → EReal) (C : ℝ), D.IsWeakRay U →
    (∀ s, 0 < s → D.RepresentsE (U s) (u s)) →
    (∀ v : DivPoint E M, (φ.toFun v : EReal) = v.value fun x l => u (Real.log ‖l‖) x) →
    (∀ s, 1 ≤ s → ∀ x, u s x ≤ ((C * s : ℝ) : EReal)) →
      ∀ k : ℕ, 1 ≤ k → ∃ I : HolIdeal (E × ℂ) (ProdLine M),
        IsMultiplierIdeal (fun s x => u s x - ((C * s : ℝ) : EReal)) k I ∧
          ∀ v : DivPoint E M, ((k * (φ.toFun v - C) : ℝ) : EReal) ≤ v.idealValue I

/-- **Multiplier ideals with both estimates.** This is derived from `CoherentMultiplierIdeals` in
`Derived.MultiplierReverse`, it is not a hypothesis of the main theorem. Nadel's coherence theorem, the vanishing of
the Lelong numbers of potentials of finite energy (Darvas–Di Nezza–Lu, *On the singularity type of full mass
currents*, Theorem 1.1) with Skoda's theorem, and the valuative estimate of Berman–Boucksom–Jonsson, *A
variational approach to the Yau–Tian–Donaldson conjecture*, Lemma B.4, recalled in Trusiani's paper,
Section 2.7. If `U_s ≤ C s` for `s ≥ 1`, then `𝒰 - C s` extends over `τ = 0` as a plurisubharmonic function. The
multiplier ideal `I` of `k (𝒰 - C s)` is coherent, and `φ(v) - C ≤ -v(I)/k ≤ φ(v) - C + (A(v) + 1)/k`. -/
def BoundedMultiplierIdeals (D : KahlerTorus E M r) : Prop :=
  ∀ (U : ℝ → D.FinPot) (φ : D.NAFin) (u : ℝ → M → EReal) (C : ℝ), D.IsWeakRay U →
    (∀ s, 0 < s → D.RepresentsE (U s) (u s)) →
    (∀ v : DivPoint E M, (φ.toFun v : EReal) = v.value fun x l => u (Real.log ‖l‖) x) →
    (∀ s, 1 ≤ s → ∀ x, u s x ≤ ((C * s : ℝ) : EReal)) →
      ∀ k : ℕ, 1 ≤ k → ∃ I : HolIdeal (E × ℂ) (ProdLine M),
        IsMultiplierIdeal (fun s x => u s x - ((C * s : ℝ) : EReal)) k I ∧
          ∀ v : DivPoint E M, ((k * (φ.toFun v - C) : ℝ) : EReal) ≤ v.idealValue I ∧
            v.idealValue I ≤ ((k * (φ.toFun v - C) + (v.logDisc + 1) : ℝ) : EReal)

end Published

end WeightedYTD
