/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Multiplier

/-!
# Potentials with minimal singularities and the special Fujita approximation

The source is Trusiani, *On the transcendental Yau–Tian–Donaldson conjecture*, Sections 2 to 5. The ideals
there are the multiplier ideals of the largest non-positive potential of a closed form, and the limits hold
for log resolutions of these ideals by blowups along smooth centres. Nothing is said about the action of the
torus.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

section Minimal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {W : Type*}
  [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W]

/-- The function `u` is `θ`-plurisubharmonic: it is upper semicontinuous with values in `[-∞, ∞)`, finite on
a dense set, and near each point `G + u` satisfies the submean inequality on small circles in complex lines
of a chart, where `dd^c G = θ`. The mean of an upper semicontinuous function is the infimum of the means of
the continuous functions above it. -/
def IsThetaPsh (θ : SmoothTwoForm 𝓘(ℝ, F) W) (u : W → EReal) : Prop :=
  (∀ p, u p ≠ ⊤) ∧ UpperSemicontinuous u ∧ Dense {p | u p ≠ ⊥} ∧
    ∀ p, ∃ (G : SmoothFun F W) (ρ : ℝ), 0 < ρ ∧
      (∀ᶠ q in 𝓝 p, ∀ a b : F, θ.eval₂ q a b = (ddc G).eval₂ q a b) ∧
      ∀ w ∈ Metric.ball (chartAt F p p) ρ, ∀ c : F, ‖c‖ < ρ → ∀ φ : ℝ → ℝ, Continuous φ →
        (∀ t : ℝ, (G ((chartAt F p).symm (w + Complex.exp (Complex.I * t) • c)) : EReal) +
          u ((chartAt F p).symm (w + Complex.exp (Complex.I * t) • c)) ≤ φ t) →
        (G ((chartAt F p).symm w) : EReal) + u ((chartAt F p).symm w) ≤
          (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, φ t : ℝ) : EReal)

/-- The largest non-positive `θ`-plurisubharmonic function `V_θ`. -/
def minimalPotential (θ : SmoothTwoForm 𝓘(ℝ, F) W) (p : W) : EReal :=
  sSup {a | ∃ u : W → EReal, IsThetaPsh θ u ∧ (∀ q, u q ≤ 0) ∧ a = u p}

/-- The integral of `|f|² e^{-2 k V}` over a set in the chart at `p`. -/
def weightIntegral (V : W → EReal) (k : ℕ) (p : W) (f : W → ℂ) (N : Set F) : ENNReal :=
  letI : MeasurableSpace F := borel _
  haveI : BorelSpace F := ⟨rfl⟩
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  haveI : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  ∫⁻ w in N, ENNReal.ofReal (‖f ((chartAt F p).symm w)‖ ^ 2) *
    EReal.exp (-((2 * k : ℝ) : EReal) * V ((chartAt F p).symm w)) ∂(Module.finBasis ℝ F).addHaar

/-- The ideal `I` is the multiplier ideal `𝒥(k V_θ)`. -/
def IsMinimalIdeal (θ : SmoothTwoForm 𝓘(ℝ, F) W) (k : ℕ) (I : HolIdeal F W) : Prop :=
  ∀ p f, I.Mem p f ↔ IsHolomorphicNear (F := F) f p ∧
    ∃ N ∈ 𝓝 (chartAt F p p), weightIntegral (minimalPotential θ) k p f N < ⊤

/-- The non-Kähler locus of the class of a closed form `Θ`: the points near which no Kähler current in the class
has a bounded potential. By Demailly's regularization theorem this is the intersection of the singular sets of
the Kähler currents with analytic singularities, as in Boucksom, *Divisorial Zariski decompositions on compact
complex manifolds*, Definition 3.16. -/
def nonKahlerLocus (θ : SmoothTwoForm 𝓘(ℝ, F) W) : Set W :=
  {p | ¬∃ (κ : SmoothTwoForm 𝓘(ℝ, F) W) (u : W → EReal) (B : ℝ), κ.IsKahlerForm F ∧ IsThetaPsh (θ - κ) u ∧
    ∀ᶠ q in 𝓝 p, (B : EReal) ≤ u q}

end Minimal

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- The pullback of the ideal `I` under the refinement is the ideal of the vertical divisor
`∑ G_i E_i`. -/
def Refinement.IsPrincipal {𝒵 𝒴 : SncModel E M} (p : Refinement 𝒵 𝒴) (I : HolIdeal (E × ℂ) 𝒴.Y)
    (G : 𝒵.ι → ℕ) : Prop :=
  ∀ z, (∀ f, I.Mem (p.map z) f → ∃ a, IsHolomorphicNear (F := E × ℂ) a z ∧
      ∀ᶠ q in 𝓝 z, f (p.map q) = a q * 𝒵.monomial G z q) ∧
    ∃ f a, I.Mem (p.map z) f ∧ IsHolomorphicNear (F := E × ℂ) a z ∧ a z ≠ 0 ∧
      ∀ᶠ q in 𝓝 z, f (p.map q) = a q * 𝒵.monomial G z q

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The class `α + ∑ d_i E_i` contains a Kähler form. -/
def IsKahlerClass (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (d : 𝒴.ι → ℝ) : Prop :=
  ∃ Ω g, Ω.IsKahlerForm (E × ℂ) ∧ 𝒴.IsPotential ω₀ Ω g d

/-- The coefficients of the relative canonical divisor `K_{𝒴 / M × ℙ¹}`. -/
def relCanonical (i : 𝒴.ι) : ℝ := 𝒴.mult i * ((𝒴.vertex i).logDisc + 1) - 1

end SncModel

/-- The coefficients on `𝒵` of the pullback of a divisor `∑ d_i E_i` on `𝒴`. -/
def pullDiv (𝒵 𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (i : 𝒵.ι) : ℝ :=
  𝒵.mult i * 𝒴.modelFun d (𝒵.vertex i)

namespace Published

variable [T2Space M] [CompactSpace M]

/-- **Principalization of an ideal on a model.** Bierstone–Milman, *Functoriality in resolution of
singularities*, Theorem 1.3, with the central fibre as ordered boundary, and Temkin, *Functorial
desingularization over ℚ: boundaries and the embedded case*, Theorem 1.1.13 (i) and (iii), for the action of a
smooth group on complex analytic spaces: an ideal that is trivial off the central fibre and preserved by the
complex torus and by `ℂ^*` becomes the ideal of a vertical divisor on a model to which the actions lift, and this
model is obtained by blowups along smooth centres. The acting group is connected, so it fixes every component of the
central fibre. -/
def PrincipalizationOn (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : Model D) (I : HolIdeal (E × ℂ) 𝒴.Y), (∀ y, ¬𝒴.Central y → I.Mem y 1) →
    (∀ z s, I.Preserved (𝒴.lift z s)) →
      ∃ (𝒵 : Model D) (p : Refinement 𝒵.toSncModel 𝒴.toSncModel) (G : 𝒵.ι → ℕ),
        p.IsBlowups ∧ p.IsPrincipal I G

/-- **The special Fujita approximation.** Trusiani, Theorem B and Section 4, Steps 1 to 3, with Lemmas 3.4 and
3.5, and Mesquita-Piccione–Witt Nyström, Propositions 9.1.2 and 9.1.5, for the positive products. Let the
class `α + D` on a model, with `D ≥ 𝒴_0`, be the sum of a Kähler class and an effective divisor `∑ e_i E_i`
whose support is the non-Kähler locus, and let `N` be a positive integer such that `N e` is integral. The
theorem is applied to `N` times the class, and the result is divided by `N`. As in Step 3 of the proof, which
takes any log resolution, let `𝒵_k → 𝒴` be compositions of blowups along smooth centres on which the multiplier
ideals `𝒥(k V_{N Θ})` are principal. The source resolves this ideal times the ideal of a vertical divisor, which stays
principal on every such resolution. Then there are Kähler classes `α + ∑ c_i E_i` below the pullback of `α + D`. Their energies converge to the energy of the envelope
`ψ`, their intersection numbers with fixed classes converge to those of `ψ`, and the intersection numbers with
the relative canonical divisors of `𝒵_k` over the model converge to `0`. -/
def SpecialFujita (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) (e : 𝒴.ι → ℚ) (N : ℕ) (Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y)
    (g : 𝒴.Y → ℝ) (ψ : D.NAFin) (ν : NAMeasure E M) (t : ℝ), 𝒴.IsPotential D.ω₀ Θ g d →
    (∀ i, (𝒴.mult i : ℝ) ≤ d i) → (∀ i, 0 ≤ e i) → 1 ≤ N → (∀ i, ∃ m : ℕ, (N : ℚ) * e i = m) →
    𝒴.IsKahlerClass D.ω₀ (fun i => d i - e i) → (∀ i, 0 < e i → 𝒴.comp i ⊆ nonKahlerLocus Θ) →
    D.IsNAEnvelope ψ (𝒴.modelFun d) → ψ.IsMA ν → ψ.IsTwist t →
      ∃ I : ℕ → HolIdeal (E × ℂ) 𝒴.Y, (∀ k, IsMinimalIdeal ((N : ℝ) • Θ) (k + 1) (I k) ∧
          ∀ y, ¬𝒴.Central y → (I k).Mem y 1) ∧
        ∀ (𝒵 : ℕ → SncModel E M) (p : ∀ k, Refinement (𝒵 k) 𝒴) (G : ∀ k, (𝒵 k).ι → ℕ),
          (∀ k, (p k).IsBlowups ∧ (p k).IsPrincipal (I k) (G k)) →
          ∃ (k₀ : ℕ) (c : ∀ k, (𝒵 (k₀ + k)).ι → ℝ), (∀ k, (𝒵 (k₀ + k)).IsKahlerClass D.ω₀ (c k) ∧
              ∀ v, (𝒵 (k₀ + k)).modelFun (c k) v ≤ 𝒴.modelFun d v) ∧
            ∀ (Ω : ∀ k, SmoothTwoForm 𝓘(ℝ, E × ℂ) (𝒵 (k₀ + k)).Y) (pot : ∀ k, (𝒵 (k₀ + k)).Y → ℝ)
              (hΩ : ∀ k, (Ω k).IsKahlerForm (E × ℂ))
              (hpot : ∀ k, (𝒵 (k₀ + k)).IsPotential D.ω₀ (Ω k) (pot k) (c k)),
              let f : ℕ → D.NAKahler := fun k =>
                ⟨𝒵 (k₀ + k), Ω k, hΩ k, pot k, c k, hpot k, 0⟩
              Tendsto (fun k => (f k).energy) atTop (𝓝 ψ.energy) ∧
              Tendsto (fun k => (f k).twist) atTop (𝓝 t) ∧
              (∀ h : PLFun E M, (∃ d', h.1 = 𝒴.modelFun d') →
                Tendsto (fun k => (f k).integralMA h.1) atTop (𝓝 (ν.toFun h))) ∧
              Tendsto (fun k => (f k).integralMA fun v => v.logDisc + 1 - (v.mult : ℝ)⁻¹ -
                𝒴.modelFun 𝒴.relCanonical v) atTop (𝓝 0)

end Published

end WeightedYTD
