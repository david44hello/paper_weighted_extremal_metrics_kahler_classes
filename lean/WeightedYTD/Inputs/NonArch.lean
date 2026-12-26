/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.NonArch

/-!
# Published results on non-Archimedean potentials and maximal rays

The sources are Mesquita-Piccione, *A non-Archimedean theory of complex spaces and the cscK problem* (MP),
and Mesquita-Piccione–Witt Nyström, *A transcendental non-Archimedean Calabi–Yau theorem* (MW).
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

namespace Published

open KahlerTorus

variable (E M) in
/-- **Model functions.** This is derived from `CommonRefinement` in `Derived.Model`, it is not a hypothesis of the main
theorem. See MP, Section 3 and Appendix A. A model function depends linearly on the divisor,
has the value `d_i / b_i` at the vertex of `E_i`, and is monotone in the divisor. Two models have a common
refinement. The function `A ∘ p_𝒴` is the model function of `K + 𝒴_{0,red} - 𝒴_0`. It increases under
refinement and lies below the log discrepancy. -/
structure ModelFunctions : Prop where
  add : ∀ (𝒴 : SncModel E M) d d', 𝒴.modelFun (d + d') = 𝒴.modelFun d + 𝒴.modelFun d'
  smul : ∀ (𝒴 : SncModel E M) (c : ℝ) d, 𝒴.modelFun (c • d) = c • 𝒴.modelFun d
  vertex : ∀ (𝒴 : SncModel E M) d i, 𝒴.modelFun d (𝒴.vertex i) = d i / 𝒴.mult i
  mult_pos : ∀ (𝒴 : SncModel E M) i, 0 < 𝒴.mult i
  mono : ∀ (𝒴 : SncModel E M) d d', d ≤ d' → ∀ v, 𝒴.modelFun d v ≤ 𝒴.modelFun d' v
  one : ∀ (𝒴 : SncModel E M) v, 𝒴.modelFun (fun i => 𝒴.mult i) v = 1
  refine : ∀ 𝒴 𝒴' : SncModel E M, ∃ 𝒵 : SncModel E M,
    (∀ d, ∃ d', 𝒵.modelFun d' = 𝒴.modelFun d) ∧ (∀ d, ∃ d', 𝒵.modelFun d' = 𝒴'.modelFun d) ∧
      (∀ v, 𝒴.modelFun 𝒴.logCanonical v ≤ 𝒵.modelFun 𝒵.logCanonical v)
  logCanonical_le : ∀ (𝒴 : SncModel E M) v, 𝒴.modelFun 𝒴.logCanonical v ≤ v.logDisc

/-- **Retraction and convexity.** MW, Lemma 7.1.1 and Theorem 7.1.2: a Kähler potential `h` satisfies
`h ≤ h ∘ p_𝒴`, and it is convex on the faces of the dual complex. So it lies below the function that is
affine on the faces with the same values at the vertices. -/
def LeInterpolate (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : SncModel E M) (f : D.NAKahler) v, f.toFun v ≤ 𝒴.interpolate f.toFun v

/-- **Energy and Monge–Ampère measure.** MW, Section 1.3 and Proposition 2.3.5: every Kähler potential has finite
energy, and its energy is the intersection number. Every potential of finite
energy has a Monge–Ampère measure `μ` and a twisted energy, the energy is concave with
`E(ψ) ≤ E(φ) + ∫ (ψ - φ) dμ`, so `J(μ, φ) = 0`, and `φ` is integrable. The maximum of two Kähler potentials is
continuous and plurisubharmonic, MW, Proposition 3.1.2 with Sections 1.3.2, 1.3.5 and 1.3.6, so it is a decreasing limit
of Kähler potentials, and by compactness of `M^NA` one of them is closer to it than `ε` everywhere. On a smooth model
with simple normal crossings a small perturbation keeps the class relatively Kähler, Sjöström Dyrefelt, proof of
Proposition 3.12. -/
structure EnergyMeasure [T2Space M] (D : KahlerTorus E M r) : Prop where
  of_kahler : ∀ f : D.NAKahler, ∃ ψ : D.NAFin, (∀ v, ψ.toFun v = f.toFun v) ∧ ψ.energy = f.energy
  exists_ma : ∀ φ : D.NAFin, ∃ μ, φ.IsMA μ
  exists_twist : ∀ φ : D.NAFin, ∃ t, φ.IsTwist t
  integrable : ∀ (φ : D.NAFin) μ, φ.IsMA μ → φ.integral μ ≠ ⊥ ∧ φ.integral μ ≠ ⊤
  dualEnergy_eq : ∀ (φ : D.NAFin) μ, φ.IsMA μ →
    D.dualEnergy μ = (φ.energy : EReal) - φ.integral μ
  max : ∀ (f g : D.NAKahler) (ε : ℝ), 0 < ε → ∃ k : D.NAKahler, ∀ v,
    max (f.toFun v) (g.toFun v) ≤ k.toFun v ∧ k.toFun v ≤ max (f.toFun v) (g.toFun v) + ε

/-- **Energy and Monge–Ampère measure with the rule for constants.** This is derived from `EnergyMeasure` in
`Derived.Compat`, it is not a hypothesis of the main theorem. MW, Section 1.3 and Proposition 2.3.5: every potential of finite
energy has a Monge–Ampère measure `μ` and a twisted energy, the energy is concave with
`E(ψ) ≤ E(φ) + ∫ (ψ - φ) dμ`, so `J(μ, φ) = 0`, and `φ` is integrable. -/
structure FiniteEnergy [T2Space M] (D : KahlerTorus E M r) : Prop where
  exists_ma : ∀ φ : D.NAFin, ∃ μ, φ.IsMA μ
  exists_twist : ∀ φ : D.NAFin, ∃ t, φ.IsTwist t
  integrable : ∀ (φ : D.NAFin) μ, φ.IsMA μ → φ.integral μ ≠ ⊥ ∧ φ.integral μ ≠ ⊤
  dualEnergy_eq : ∀ (φ : D.NAFin) μ, φ.IsMA μ →
    D.dualEnergy μ = (φ.energy : EReal) - φ.integral μ
  add_const : ∀ (φ : D.NAFin) (c : ℝ), ∃ ψ : D.NAFin, (∀ v, ψ.toFun v = φ.toFun v + c) ∧
    ψ.energy = φ.energy + c ∧ (∀ μ, φ.IsMA μ → ψ.IsMA μ) ∧ ∀ m, φ.IsMabuchi m → ψ.IsMabuchi m
  max : ∀ φ ψ : D.NAFin, ∃ k : D.NAFin, ∀ v, k.toFun v = max (φ.toFun v) (ψ.toFun v)

/-- `p` is a potential of finite energy as the sources define it, MW, Section 1.3: the infimum of a decreasing net of Kähler
potentials, where the energies of the Kähler potentials above `p` are bounded below. The net is written as a set `K` of Kähler
potentials in which any two members have a member below both. -/
structure IsNetPotential (D : KahlerTorus E M r) (p : DivPoint E M → ℝ) : Prop where
  exists_net : ∃ K : Set D.NAKahler, K.Nonempty ∧
    (∀ f ∈ K, ∀ g ∈ K, ∃ h ∈ K, (∀ v, h.toFun v ≤ f.toFun v) ∧ ∀ v, h.toFun v ≤ g.toFun v) ∧
      ∀ v, IsGLB ((fun f : D.NAKahler => f.toFun v) '' K) (p v)
  bddBelow : BddBelow {e : ℝ | ∃ f : D.NAKahler, (∀ v, p v ≤ f.toFun v) ∧ e = f.energy}

/-- **The non-Archimedean Calabi–Yau theorem.** MW, Theorem B with Propositions 8.3.2 and 2.3.5: a
probability measure `ν` on the vertices of the dual complex of a model is the Monge–Ampère measure of the
envelope `p` of a model function of the same model. The potential `p` is given by a decreasing net, as in the source. That a
decreasing sequence suffices is proved in `Derived.Sequences`. -/
def CalabiYauNet (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : SncModel E M) (w : 𝒴.ι → ℝ) (ν : NAMeasure E M), (∀ i, 0 ≤ w i) →
    (∀ h, ν.toFun h = ∑ i, w i * h.1 (𝒴.vertex i)) →
      ∃ (p : DivPoint E M → ℝ) (d : 𝒴.ι → ℝ), IsNetPotential D p ∧
        ∀ ψ : D.NAFin, ψ.toFun = p → ψ.IsMA ν ∧ D.IsNAEnvelope ψ (𝒴.modelFun d)

/-- **The non-Archimedean Calabi–Yau theorem with a decreasing sequence.** This is derived from `CalabiYauNet` in
`Derived.Sequences`, it is not a hypothesis of the main theorem. -/
def CalabiYauVertices (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : SncModel E M) (w : 𝒴.ι → ℝ) (ν : NAMeasure E M), (∀ i, 0 ≤ w i) →
    (∀ h, ν.toFun h = ∑ i, w i * h.1 (𝒴.vertex i)) →
      ∃ (ψ : D.NAFin) (d : 𝒴.ι → ℝ), ψ.IsMA ν ∧ D.IsNAEnvelope ψ (𝒴.modelFun d)

/-- **Continuity of the inverse Monge–Ampère operator.** MW, Theorem B with Theorem 5.1.2 (1): the measures
`ν_j = MA(ψ_j)` converge strongly to `μ = MA(φ)` when `J(ν_j, φ) → 0`, and then the potentials converge
strongly after normalization of the supremum. MW, Proposition 5.0.1 with Corollary 5.0.6: the twisted
energies converge. -/
def CalabiYauContinuity [T2Space M] (D : KahlerTorus E M r) : Prop :=
  ∀ (φ : D.NAFin) (ψ : ℕ → D.NAFin) (μ : NAMeasure E M) (ν : ℕ → NAMeasure E M), φ.IsMA μ →
    (∀ j, (ψ j).IsMA (ν j)) → (∀ j, (ψ j).sup = φ.sup) →
    Tendsto (fun j => D.naJ (ν j) φ) atTop (𝓝 0) →
      D.NAStrong ψ φ ∧ (∀ h, Tendsto (fun j => (ν j).toFun h) atTop (𝓝 (μ.toFun h))) ∧
        ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ j, (ψ j).IsTwist (t j)) → φ.IsTwist t₀ → Tendsto t atTop (𝓝 t₀)

/-- **Strong convergence and integrals.** MW, Lemma 5.0.5 and its proof: if `ψ_j → φ` strongly, then the
integrals of `max(ψ_j, φ)` against the Monge–Ampère measure of `φ` converge to that of `φ`. -/
def StrongIntegral (D : KahlerTorus E M r) : Prop :=
  ∀ (φ : D.NAFin) (ψ k : ℕ → D.NAFin) (μ : NAMeasure E M), φ.IsMA μ → D.NAStrong ψ φ →
    (∀ j v, (k j).toFun v = max ((ψ j).toFun v) (φ.toFun v)) →
      Tendsto (fun j => (k j).integral μ) atTop (𝓝 (φ.integral μ))

section Rays

variable [T2Space M] [CompactSpace M]

/-- **The slope of the ordinary Mabuchi energy.** This is derived from `FiniteSlopeRays`, `VolumeEstimate`, `ChenTian` and
`EnergyContinuity` in `Derived.Entropy`, it is not a hypothesis of the main theorem. A weak
geodesic ray of energy zero with finite ordinary slope is the maximal ray of its non-Archimedean
potential `φ`. So `E(φ) = 0`, and `M^NA(φ)` is at most the slope. The factor `4πV/n!` passes from the
Mabuchi energy of the sources to `M_{1,R}`. -/
def MaximalRay (D : KahlerTorus E M r) : Prop :=
  ∀ U : ℝ → D.FinPot, D.IsWeakRay U →
    radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U ≠ ⊤ →
      ∃ (φ : D.NAFin) (m : ℝ), D.IsNAOf U φ ∧ φ.energy = 0 ∧ φ.IsMabuchi m ∧
        ((4 * Real.pi * D.vol / (finrank ℂ E).factorial * m : ℝ) : EReal) ≤
          radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U

/-- **The ray of a test configuration.** MP, Section 5.1, and Sjöström Dyrefelt, Section 4: the
non-Archimedean potential of the weak geodesic ray of a test configuration is the model function of its
divisor, shifted to energy zero. -/
def RayOfTest (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsRay U → ∃ φ : D.NAFin, D.IsNAOf U φ ∧ φ.energy = 0 ∧
    ∀ v, φ.toFun v = 𝒳.modelFun 𝒳.div v -
      ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow 𝒳.Ω fun _ => 1

/-- **The distance of two rays.** This is derived in `Derived.Rays` from the maximal ray of the maximum `k` of the two
potentials, it is not a hypothesis of the main theorem. The point `W s` is the maximum of `U s` and `U' s`. It lies below the
maximal ray, so its energy is at most `s E(k)`, and the distance of ordered potentials is the difference of their energies. -/
def OrderedRays (D : KahlerTorus E M r) : Prop :=
  ∀ (U U' : ℝ → D.FinPot) (φ φ' k : D.NAFin), D.IsWeakRay U → D.IsWeakRay U' → D.IsNAOf U φ →
    D.IsNAOf U' φ' → φ.energy = 0 → φ'.energy = 0 →
    (∀ v, k.toFun v = max (φ.toFun v) (φ'.toFun v)) →
      ∃ W : ℝ → D.FinPot, ∀ s, 0 ≤ s → dist (W s) (U s) ≤ s * k.energy ∧
        dist (W s) (U' s) ≤ s * k.energy

end Rays

end Published

end WeightedYTD
