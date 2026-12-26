/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Paper.Cited
public import WeightedYTD.Paper.OwnSteps
public import WeightedYTD.Defs.RayJ

/-!
# The main statements alone

The ten main statements with open proofs. The definitions come from the library, the proofs stand in
`WeightedYTD/Paper/Final.lean`. The program Comparator checks that the theorems proved there are exactly these.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ}

open KahlerTorus Published

section Main

variable {D : KahlerTorus E M r} (h : CitedResults D) {v w : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v)
  (hw : D.IsPosWeight w) {c₀ : ℝ} {c : Fin r → ℝ}
  (hb : D.AffineBalanced v fun y => w y * (c₀ + ∑ i, c i * y i))

include h hv hw hb

/-- **Theorem 1.1, the threshold formula.** The coercivity threshold of the weighted Mabuchi energy modulo
the complex torus is the infimum of `F_{v,q}(𝒳, 𝒜) / N_T(U)` over the test configurations with reduced
central fibre and `N_T(U) > 0`. The infimum of the empty set is `+∞`. -/
theorem theorem_1_1_threshold :
    D.sigma (D.mabuchiFin v fun y => w y * (c₀ + ∑ i, c i * y i)) =
      ⨅ p ∈ {p : Test D × (ℝ → D.FinPot) | p.1.IsReduced ∧ p.1.IsRay p.2 ∧ 0 < D.normT p.2},
        ((p.1.futaki v (fun y => w y * (c₀ + ∑ i, c i * y i)) / D.normT p.2 : ℝ) : EReal) :=
  sorry

/-- **Theorem 1.1, the existence criterion.** There is a `(v, w)`-extremal metric in the class exactly when
`F_{v,q}(𝒳, 𝒜) ≥ δ N_T(U)` for some `δ > 0` and all test configurations with reduced central fibre. -/
theorem theorem_1_1_existence :
    (∃ u, D.IsSolution v (fun y => w y * (c₀ + ∑ i, c i * y i)) u) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        δ * D.normT U ≤ 𝒳.futaki v fun y => w y * (c₀ + ∑ i, c i * y i) :=
  sorry

/-- **Theorem 1.1, the criterion with the functional `J`.** In the existence criterion the orbit norm can be
replaced by the reduced slope `inf_ξ lim J(exp(-i s ξ) · U_s) / s` of `J` along the weak geodesic ray `U`, with
another `δ`. The limit is written as a limit superior. By `theorem_1_1_limits` it is a limit. -/
theorem theorem_1_1_reducedJ :
    (∃ u, D.IsSolution v (fun y => w y * (c₀ + ∑ i, c i * y i)) u) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        (δ : EReal) * D.reducedJFin U ≤
          ((𝒳.futaki v fun y => w y * (c₀ + ∑ i, c i * y i) : ℝ) : EReal) :=
  sorry

/-- **Theorem 1.1, the criterion with the functional `J` along the smooth ray.** The same criterion with the
infimum over the real torus twists of the asymptotic slope of `J` along the smooth ray `P` of the test
configuration, normalized to energy zero. By `tendsto_twistedJ` this slope is a limit. -/
theorem theorem_1_1_reducedJ_smoothRay :
    (∃ u, D.IsSolution v (fun y => w y * (c₀ + ∑ i, c i * y i)) u) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot) (P : ℝ → D.Pot), 𝒳.IsReduced →
        𝒳.IsRay U → 𝒳.IsNormalizedRay P →
          δ * D.reducedJ P ≤ 𝒳.futaki v fun y => w y * (c₀ + ∑ i, c i * y i) :=
  sorry

end Main

section Limits

variable {D : KahlerTorus E M r} (h : CitedResults D)

include h

/-- **The limits in Theorem 1.1.** The orbit norm `N_T(U)` of a weak geodesic ray is a limit. The extension of `J` to the potentials of finite energy is continuous and has the
given values on smooth potentials. Let `U` be the weak geodesic ray of a test configuration and `P` its smooth ray of
energy zero. For every `a` in the Lie algebra of the torus the slope `lim J(exp(i s a) · U_s) / s` exists and is the
slope of `J` along the same twist of `P`. So the reduced slope of `J` along `U` is the reduced slope along `P`. -/
theorem theorem_1_1_limits :
    (∀ U : ℝ → D.FinPot, D.IsWeakRay U → Tendsto (fun s : ℝ => D.orbitDistFin (U s) / s) atTop (𝓝 (D.normT U))) ∧
    Continuous D.aubinJFin ∧ (∀ u : D.Pot, D.aubinJFin (D.toFin u) = (D.aubinJ u.1 : ℝ)) ∧
      ∀ (𝒳 : Test D) (U : ℝ → D.FinPot) (P : ℝ → D.Pot), 𝒳.IsRay U → 𝒳.IsNormalizedRay P →
        (∀ a : Fin r → ℝ, ∃ L : ℝ,
          Tendsto (fun s : ℝ => (⨅ (y : D.FinPot) (_ : D.IsTranslateFin (s • a) (U s) y), D.aubinJFin y) / (s : EReal))
            atTop (𝓝 (L : EReal)) ∧
          Tendsto (fun s : ℝ => sInf {c | ∃ u : D.Pot, D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop
            (𝓝 L)) ∧
        D.reducedJFin U = (D.reducedJ P : EReal) :=
  sorry

end Limits

section Approximation

variable {D : KahlerTorus E M r} (h : CitedResults D)

include h

/-- **Theorem 4.1, equivariant approximation.** A weak geodesic ray `U` of energy zero with finite ordinary Mabuchi
slope is the limit, in the chordal distance, of weak geodesic rays of test configurations, and the ordinary slopes
converge. The central fibres have simple normal crossing support and can have multiplicities. -/
theorem theorem_4_1_approximation {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) (hfin : radial D.ordinary U ≠ ⊤) :
    ∃ (𝒳 : ℕ → Test D) (W : ℕ → ℝ → D.FinPot), (∀ j, (𝒳 j).IsRay (W j)) ∧
      Tendsto (fun j => chordal (W j) U) atTop (𝓝 0) ∧
      Tendsto (fun j => radial D.ordinary (W j)) atTop (𝓝 (radial D.ordinary U)) :=
  sorry

/-- **Lemma 4.5, measures on vertices.** Let `U` be a weak geodesic ray of energy zero with finite ordinary Mabuchi
slope. It has a non-Archimedean potential `φ` of energy zero with a Monge–Ampère measure `μ` of finite entropy `H`. For every
`m ≥ 1` there are an equivariant model `𝒴`, a composition of blowups along smooth centres, and a probability measure
`ν` on the vertices of its dual complex with entropy at most `H` and with `0 ≤ J(ν, φ) ≤ (H + 1) / m`. The measure `ν`
is `μ` moved to the vertices by barycentric interpolation: `∫ h dν = ∫ B h dμ` for every piecewise linear function `h`, where `B h` interpolates `h`. -/
theorem lemma_4_5_vertices {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) (hfin : radial D.ordinary U ≠ ⊤) :
    ∃ (φ : D.NAFin) (μ : NAMeasure E M) (H : ℝ), D.IsNAOf U φ ∧ φ.energy = 0 ∧ φ.IsMA μ ∧ μ.entropy = H ∧
      ∀ m : ℕ, 1 ≤ m → ∃ (𝒴 : Model D) (w : 𝒴.ι → ℝ) (ν : NAMeasure E M), D.IsBlowupModel 𝒴.toSncModel ∧
        (∀ i, 0 ≤ w i) ∧ (∀ f, ν.toFun f = ∑ i, w i * f.1 (𝒴.toSncModel.vertex i)) ∧
        (∀ f : PLFun E M, ∃ f' : PLFun E M, f'.1 = 𝒴.toSncModel.interpolate f.1 ∧ ν.toFun f = μ.toFun f') ∧
        ν.entropy ≤ H ∧
          0 ≤ D.naJ ν φ ∧ D.naJ ν φ ≤ (((H + 1) / m : ℝ) : EReal) :=
  sorry

/-- **Proposition 5.2, one sequence for all weights.** If a weak geodesic ray `U` of energy zero has finite slope for
one balanced pair `(v, q)` with `v > 0`, then one sequence of test configurations with reduced central fibre and
positive numbers `c j` recovers `U` in the chordal distance and the slopes of all balanced pairs with positive first
weight. -/
theorem proposition_5_2_transfer {v q : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hq : D.IsWeight q)
    (hb : D.Balanced v q) {U : ℝ → D.FinPot} (hU : D.IsWeakRay U) (hfin : radial (D.mabuchiFin v q) U ≠ ⊤) :
    ∃ (c : ℕ → ℝ) (𝒳 : ℕ → Test D) (W : ℕ → ℝ → D.FinPot),
      (∀ j, 0 < c j ∧ (𝒳 j).IsReduced ∧ (𝒳 j).IsRay (W j)) ∧
      Tendsto (fun j => chordal (fun s => W j (c j * s)) U) atTop (𝓝 0) ∧
      ∀ v' q', D.IsPosWeight v' → D.IsWeight q' → D.Balanced v' q' →
        Tendsto (fun j => ((c j * (𝒳 j).futaki v' q' : ℝ) : EReal)) atTop
          (𝓝 (radial (D.mabuchiFin v' q') U)) :=
  sorry

end Approximation

section Corollary

variable {D : KahlerTorus E M r} (h : CitedResults D) (hs : CitedSymmetry D)

include h hs

/-- **Corollary 1.2, extremal metrics.** For `v = w = 1` the criterion decides the existence of an extremal
Kähler metric in the class, invariant or not. -/
theorem corollary_1_2_extremal {c₀ : ℝ} {c : Fin r → ℝ}
    (hb : D.AffineBalanced (fun _ => 1) fun y => c₀ + ∑ i, c i * y i) :
    (∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ IsExtremal (D.form u)) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        δ * D.normT U ≤ 𝒳.futaki (fun _ => 1) fun y => c₀ + ∑ i, c i * y i :=
  sorry

/-- **Corollary 1.2, constant scalar curvature.** There is a Kähler metric of constant scalar curvature in
the class exactly when `F_{1, R}(𝒳, 𝒜) ≥ δ N_T(U)` for some `δ > 0` and all test configurations with reduced
central fibre, where `R` is the average of the scalar curvature. The vanishing of the Futaki character is
not a hypothesis. -/
theorem corollary_1_2_constant :
    (∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ ∃ k : ℝ, ∀ x, scal (D.form u) x = k) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        δ * D.normT U ≤ 𝒳.futaki (fun _ => 1) fun _ => D.scalAverage :=
  sorry

end Corollary

end WeightedYTD
