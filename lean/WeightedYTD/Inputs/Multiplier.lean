/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Paper.Equivariance
public import WeightedYTD.Defs.Blowup
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Coherent ideals and multiplier ideals

An ideal sheaf on a complex manifold is given by its germs. The multiplier ideal of an invariant ray on
`M × ℂ` is defined by local integrability at the points over `τ = 0`. The published results are the
coherence and the valuative estimate for multiplier ideals, the closedness of coherent ideals under
uniform limits, and the functorial principalization of ideals.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-- A coherent ideal sheaf on a complex manifold, given by the condition that the germ of a holomorphic
function at a point belongs to the ideal. -/
structure HolIdeal (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (W : Type*)
    [TopologicalSpace W] [ChartedSpace F W] where
  /-- The germ of `f` at `p` lies in the ideal. -/
  Mem : W → (W → ℂ) → Prop
  holomorphic : ∀ {p f}, Mem p f → IsHolomorphicNear (F := F) f p
  zero : ∀ p, Mem p 0
  congr : ∀ {p f g}, Mem p f → f =ᶠ[𝓝 p] g → Mem p g
  add : ∀ {p f g}, Mem p f → Mem p g → Mem p (f + g)
  mul : ∀ {p f a}, IsHolomorphicNear (F := F) a p → Mem p f → Mem p (a * f)
  isOpen : ∀ {p f}, Mem p f → ∀ᶠ q in 𝓝 p, Mem q f
  coherent : ∀ p, ∃ (k : ℕ) (g : Fin k → W → ℂ), (∀ j, Mem p (g j)) ∧ ∀ᶠ q in 𝓝 p, ∀ f, Mem q f →
    ∃ a : Fin k → W → ℂ, (∀ j, IsHolomorphicNear (F := F) (a j) q) ∧ f =ᶠ[𝓝 q] ∑ j, a j * g j

/-- The ideal is preserved by the map `g`. -/
def HolIdeal.Preserved {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Type*}
    [TopologicalSpace W] [ChartedSpace F W] (I : HolIdeal F W) (g : W → W) : Prop :=
  ∀ p f, I.Mem (g p) f → I.Mem p (f ∘ g)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- The ideal is the unit ideal away from `τ = 0`. -/
def HolIdeal.IsVertical (I : HolIdeal (E × ℂ) (ProdLine M)) : Prop :=
  ∀ p : ProdLine M, p.2 ≠ 0 → I.Mem p 1

/-- The value `-v(I)` of an ideal `I` on `M × ℂ` at a divisorial point: the largest growth of `log |f|`
against `s = -log |τ|` at the general point of the component, for `f` in the ideal. Here `log 0 = -∞`. -/
def DivPoint.idealValue (v : DivPoint E M) (I : HolIdeal (E × ℂ) (ProdLine M)) : EReal :=
  ⨆ q ∈ v.Z.regularPart v.i, ⨆ (f : ProdLine M → ℂ) (_ : I.Mem (v.Z.toM q, coordZero (v.Z.base q)) f),
    limsup (fun y => open scoped Classical in
      if f (v.Z.toM y, coordZero (v.Z.base y)) = 0 then (⊥ : EReal) else
        ((Real.log ‖f (v.Z.toM y, coordZero (v.Z.base y))‖ /
          Real.log ‖coordInfty (v.Z.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬v.Z.Central y}] q)

/-- The integral of `|f|² e^{-2 k u}` over a set in a product chart at `(x, 0)`, where the function `u` on
`M × ℂ^*` is evaluated at `(x, -log |τ|)`. -/
def multiplierIntegral (u : ℝ → M → EReal) (k : ℕ) (x : M) (f : ProdLine M → ℂ) (N : Set (E × ℂ)) :
    ENNReal :=
  letI : MeasurableSpace (E × ℂ) := borel _
  haveI : BorelSpace (E × ℂ) := ⟨rfl⟩
  letI : NormedSpace ℝ (E × ℂ) := NormedSpace.restrictScalars ℝ ℂ (E × ℂ)
  haveI : FiniteDimensional ℝ (E × ℂ) := FiniteDimensional.complexToReal (E × ℂ)
  ∫⁻ w in N, ENNReal.ofReal (‖f ((chartAt E x).symm w.1, w.2)‖ ^ 2) *
    EReal.exp (-((2 * k : ℝ) : EReal) * u (-Real.log ‖w.2‖) ((chartAt E x).symm w.1))
      ∂(Module.finBasis ℝ (E × ℂ)).addHaar

/-- The ideal `I` is the multiplier ideal `𝒥(k 𝒰)` near `τ = 0`, and the unit ideal elsewhere. -/
def IsMultiplierIdeal (u : ℝ → M → EReal) (k : ℕ) (I : HolIdeal (E × ℂ) (ProdLine M)) : Prop :=
  ∀ p f, I.Mem p f ↔ IsHolomorphicNear (F := E × ℂ) f p ∧ (p.2 = 0 →
    ∃ N ∈ 𝓝 ((chartAt E p.1 p.1, 0) : E × ℂ), multiplierIntegral u k p.1 f N < ⊤)

namespace Published

variable [T2Space M] [CompactSpace M]

/-- **Multiplier ideals of a ray.** Nadel's coherence theorem, the vanishing of the Lelong numbers of
potentials of finite energy (Darvas–Di Nezza–Lu, *On the singularity type of full mass currents*,
Theorem 1.1) with Skoda's theorem, and the valuative estimate of Berman–Boucksom–Jonsson, *A variational
approach to the Yau–Tian–Donaldson conjecture*, Lemma B.4, recalled in Trusiani's paper, Section 2.7. There
is a constant `C` with `U_s ≤ C s` (Darvas, *The Mabuchi geometry of finite energy classes*, Theorem 5.5),
so that `𝒰 - C s` extends over `τ = 0` as a plurisubharmonic function. The multiplier ideal `I` of
`k (𝒰 - C s)` is coherent, and `φ(v) - C ≤ -v(I)/k ≤ φ(v) - C + (A(v) + 1)/k`. -/
def MultiplierIdeals (D : KahlerTorus E M r) : Prop :=
  ∀ (U : ℝ → D.FinPot) (φ : D.NAFin) (u : ℝ → M → EReal), D.IsWeakRay U →
    (∀ s, 0 < s → D.RepresentsE (U s) (u s)) →
    (∀ v : DivPoint E M, (φ.toFun v : EReal) = v.value fun x l => u (Real.log ‖l‖) x) →
      ∃ C : ℝ, (∀ s, 1 ≤ s → ∀ x, u s x ≤ ((C * s : ℝ) : EReal)) ∧
        ∀ k : ℕ, 1 ≤ k → ∃ I : HolIdeal (E × ℂ) (ProdLine M),
          IsMultiplierIdeal (fun s x => u s x - ((C * s : ℝ) : EReal)) k I ∧
            ∀ v : DivPoint E M, ((k * (φ.toFun v - C) : ℝ) : EReal) ≤ v.idealValue I ∧
              v.idealValue I ≤ ((k * (φ.toFun v - C) + (v.logDisc + 1) : ℝ) : EReal)

/-- **Coherent ideals are closed.** Cartan, see Grauert–Remmert, *Coherent analytic sheaves*, and
Hörmander, *An introduction to complex analysis in several variables*, Theorem 6.3.5: a locally uniform
limit of sections of a coherent ideal is a section. -/
def IdealsClosed (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (W : Type*)
    [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W] : Prop :=
  ∀ (I : HolIdeal F W) (O : Set W) (f : ℕ → W → ℂ) (g : W → ℂ), IsOpen O → (∀ j, ∀ q ∈ O, I.Mem q (f j)) →
    TendstoLocallyUniformlyOn f g atTop O → ∀ q ∈ O, I.Mem q g

/-- **Functorial principalization.** Bierstone–Milman, *Functoriality in resolution of singularities*,
Theorem 1.3, and Kollár, *Lectures on resolution of singularities*, Proposition 3.9.1 for the lift of a
group action: an ideal on `M × ℂ` that is trivial off `τ = 0` and preserved by the complex torus and by
`ℂ^*` becomes the ideal of a vertical divisor `G` on a model with simple normal crossings to which the
actions lift. The model is obtained from the product by blowups along smooth centres. -/
def Principalization [T2Space M] (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (I : HolIdeal (E × ℂ) (ProdLine M)), 𝒳.IsProduct → I.IsVertical →
    (∀ (z : Fin r → ℂ) (s : ℂ), I.Preserved fun p => (D.T.act z p.1, Complex.exp s * p.2)) →
      ∃ (𝒴 : Model D) (p : Refinement 𝒴.toSncModel 𝒳.toSncModel) (G : 𝒴.ι → ℕ), p.IsBlowups ∧
        ∀ v : DivPoint E M,
        v.idealValue I = ((-𝒴.modelFun (fun i => (G i : ℝ)) v : ℝ) : EReal)

end Published

end WeightedYTD
