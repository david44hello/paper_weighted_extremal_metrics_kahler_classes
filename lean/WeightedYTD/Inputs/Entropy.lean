/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Rays
public import WeightedYTD.Inputs.NonArch

/-!
# Maximal rays, the Chen–Tian formula and the entropy

Published results from which `Derived.Entropy` proves the lower bound of the slope of the ordinary Mabuchi energy by
the non-Archimedean Mabuchi functional. The operator `dd^c` is `(i/π) ∂∂bar`. In this normalization the entropy has the
factor `1/2` in the Mabuchi energy. Mesquita-Piccione prints the bound for the entropy without this factor
(Proposition 6.2.2), which is weaker. So the bound is proved here, from the slope formula of the same source.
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

namespace KahlerTorus

variable (D : KahlerTorus E M r)

/-- The integral `V⁻¹ ∫ h ω_u^n` of a function against the Monge–Ampère measure of a smooth potential. -/
def mean (h : M → ℝ) (u : D.Pot) : ℝ := D.vol⁻¹ * intPow (D.form u.1) h

/-- The twisted energy of a smooth potential: the primitive with value `0` at `0` and first variation
`f ↦ V⁻¹ n ∫ f η ∧ ω_u^{n-1}`, integrated along the straight path, for `η = -Ric(ω)/(2π)`. -/
def twistEnergy (u : D.Pot) : ℝ :=
  ∫ t in (0 : ℝ)..1, D.vol⁻¹ *
    deriv (fun e : ℝ => intPow (D.form (t • u.1) + e • (-(2 * Real.pi)⁻¹ • D.kahler.ricciForm)) u.1) 0

end KahlerTorus

namespace Published

open KahlerTorus

/-- **Rays of finite slope and the slope formula.** Mesquita-Piccione, *A non-Archimedean theory of complex spaces and
the cscK problem*. Theorem 5.1.4 and Proposition 6.3.1: a weak geodesic ray `U` with finite slope of the ordinary Mabuchi
energy is the maximal ray of its non-Archimedean potential `φ`, which has finite energy. Theorem 5.3.4: along a maximal
ray the mixed energies have the non-Archimedean ones as slopes. So the energy of `φ` is the slope of the energy along the
ray (p. 50), here zero. `model` is the pairing with a smooth ray that is compatible with a vertical divisor. It gives the
integral of the model function against the Monge–Ampère measure of `φ`. `twist` is the twisted energy (p. 50). The numbers
`l s` are the values at `U s` of the continuous extensions of the energies from smooth potentials.

Two remarks. The potential `g` need not be invariant under the circle: its average over the circle is an invariant
potential of the same divisor, the difference of the two is bounded near the central fibre, and a bounded function has no
slope. The condition of finite slope does not depend on the coefficient of the entropy: the energy vanishes along the ray
and the twisted energy has a finite slope along every weak geodesic ray (Li, *Geodesic rays and stability in the cscK
problem*, Lemma 2.35). -/
structure SlopeFormula (D : KahlerTorus E M r) (U : ℝ → D.FinPot) (φ : D.NAFin) : Prop where
  isNAOf : D.IsNAOf U φ
  energy : φ.energy = 0
  model : ∀ μ : NAMeasure E M, φ.IsMA μ →
    ∀ (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g : 𝒴.Y → ℝ),
      𝒴.IsPotential 0 θ g d → ∀ l : ℝ → ℝ,
        (∀ s, 0 < s → Tendsto (D.mean fun x => g (𝒴.point x (Real.exp s : ℂ))) (comap D.toFin (𝓝 (U s)))
          (𝓝 (l s))) →
        Tendsto (fun s => l s / s) atTop
          (𝓝 (μ.toFun ⟨𝒴.modelFun d, Submodule.subset_span ⟨𝒴, d, rfl⟩⟩))
  twist : ∀ t : ℝ, φ.IsTwist t → ∀ l : ℝ → ℝ,
    (∀ s, 0 < s → Tendsto D.twistEnergy (comap D.toFin (𝓝 (U s))) (𝓝 (l s))) → Tendsto (fun s => l s / s) atTop (𝓝 t)

/-- Every weak geodesic ray of energy zero with finite ordinary slope has a non-Archimedean potential `p` with the slope
formula, see `SlopeFormula`. The potential is given by a decreasing net, as in the source. That a decreasing sequence suffices is
proved in `Derived.Sequences`. -/
def FiniteSlopeRaysNet (D : KahlerTorus E M r) : Prop :=
  ∀ U : ℝ → D.FinPot, D.IsWeakRay U →
    radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U ≠ ⊤ →
      ∃ p : DivPoint E M → ℝ, IsNetPotential D p ∧ ∀ φ : D.NAFin, φ.toFun = p → SlopeFormula D U φ

/-- The same with a decreasing sequence. This is derived from `FiniteSlopeRaysNet` in `Derived.Sequences`, it is not a
hypothesis of the main theorem. -/
def FiniteSlopeRays (D : KahlerTorus E M r) : Prop :=
  ∀ U : ℝ → D.FinPot, D.IsWeakRay U →
    radial (D.mabuchiFin (fun _ => 1) fun _ => D.scalAverage) U ≠ ⊤ → ∃ φ : D.NAFin, SlopeFormula D U φ

/-- **The volume of a degenerating family.** Boucksom–Jonsson, *Tropical and non-Archimedean limits of degenerating
families of volume forms*, Theorem A, for the relative logarithmic canonical bundle, and Boucksom–Hisamoto–Jonsson,
*Uniform K-stability and asymptotics of energy functionals in Kähler geometry*, Lemma 3.11 with (3.3): if `g` is a
potential of the divisor `K_{𝒴 / M × ℙ¹} + 𝒴_{0,red} - 𝒴_0`, then the volume of `e^{2 g} ω^n` on the fibre over
`τ = e^{-s}` grows at most like a power of `s`. -/
def VolumeEstimate (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : SncModel E M) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (g : 𝒴.Y → ℝ), 𝒴.IsPotential 0 θ g 𝒴.logCanonical →
    ∃ (C : ℝ) (N : ℕ), ∀ᶠ s : ℝ in atTop,
      intPow D.ω₀ (fun x => Real.exp (2 * g (𝒴.point x (Real.exp s : ℂ)))) ≤ C * s ^ N

/-- **The Chen–Tian formula.** Apostolov–Jubert–Lahdili, *Weighted K-stability and coercivity*, (50) with weight
`v = 1`: the ordinary Mabuchi energy of a smooth potential is the sum of the entropy, a multiple of the energy and the
twisted energy. The function `f` is `log (ω_u^n / ω^n)`. -/
def ChenTian (D : KahlerTorus E M r) : Prop :=
  ∀ u : D.Pot, ∃ f : M → ℝ, Continuous f ∧
    (∀ h : M → ℝ, Continuous h → D.mean h u = D.vol⁻¹ * intPow D.ω₀ fun x => Real.exp (f x) * h x) ∧
    D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) u.1 =
      4 * Real.pi * D.vol / (finrank ℂ E).factorial *
        (D.mean f u / 2 + D.scalAverage / (4 * Real.pi) * D.energy u.1 + D.twistEnergy u)

/-- **Continuity of the energies.** Darvas, *Geometric pluripotential theory on Kähler manifolds*,
Theorem 3.46 (ii): convergence for `d_1` implies weak convergence of the Monge–Ampère measures.
Apostolov–Jubert–Lahdili, Lemma 6.12 with weight one: the twisted energy extends continuously to `𝓔^{1,T}`. Lemma 6.10
with weight one: so does the functional `J`. -/
structure EnergyContinuity (D : KahlerTorus E M r) : Prop where
  mean : ∀ h : M → ℝ, Continuous h → ∀ x : D.FinPot, ∃ l : ℝ, Tendsto (D.mean h) (comap D.toFin (𝓝 x)) (𝓝 l)
  twist : ∀ x : D.FinPot, ∃ l : ℝ, Tendsto D.twistEnergy (comap D.toFin (𝓝 x)) (𝓝 l)
  functionalJ : ∀ x : D.FinPot, ∃ l : ℝ, Tendsto (fun u : D.Pot => D.aubinJ u.1) (comap D.toFin (𝓝 x)) (𝓝 l)

end Published

end WeightedYTD
