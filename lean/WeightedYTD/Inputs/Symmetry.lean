/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Published
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Published results on first variations and on the symmetries of extremal metrics

As in `Inputs.Published`, every definition is a proposition that states a theorem of other authors.
None of them is asserted here.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] {r : ℕ}

/-- An extremal Kähler form in the sense of Calabi: the Hamiltonian field `ξ` of the scalar
curvature, `d Scal(β) = -ι_ξ β`, is holomorphic. -/
def IsExtremal (β : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∃ ξ : M → E, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun x => (⟨x, ξ x⟩ : TangentBundle 𝓘(ℂ, E) M)) ∧
    ∀ x (w : E), mvfderiv 𝓘(ℝ, E) (scal β) x w = -β.eval₂ x (ξ x) w

namespace Published

open KahlerTorus

/-- **The first variation of the weighted Mabuchi energy.** Lahdili, *Kähler metrics with constant
weighted scalar curvature and weighted K-stability*, Section 5.1, Definition 5 and (14), and Apostolov–Jubert–Lahdili,
Definition 1.1: the variation `f ↦ ∫ f (q(m_u) - Scal_v(ω_u)) ω_u^{[n]}` is a closed `1`-form on the
space of invariant Kähler potentials. So its primitive along straight paths has this derivative along
every smooth path. The weights are smooth near the moment polytope, which does not depend on the metric (Atiyah,
Guillemin–Sternberg), and this is part of the statement. -/
def FirstVariation (D : KahlerTorus E M r) : Prop :=
  ∀ v q, D.IsPosWeight v → D.IsWeight q → ∀ (u w : D.Pot) (γ : D.SmoothPath u w),
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => D.mabuchi v q (γ.toFun s))
      (intDiv (D.form (γ.toFun t)) fun x => deriv (fun s => γ.toFun s x) t *
        (q (D.mom (γ.toFun t) x) - D.scalPot v (γ.toFun t) x)) (Set.Icc 0 1) t

/-- **The weighted Futaki identity.** The affine moments of `Scal_v(ω_u) - q(m_u)` do not depend on the invariant
Kähler metric in the class. For the scalar curvature this is Apostolov–Jubert–Lahdili, Section 1, and the integral of
a function of the moment map does not depend on the metric by Boucksom–Jonsson–Trusiani, *Weighted extremal Kähler
metrics on resolutions of singularities*, Corollary 3.12. No balance condition is needed. -/
def FutakiIdentity (D : KahlerTorus E M r) : Prop :=
  ∀ v q, D.IsPosWeight v → D.IsWeight q → ∀ (c₀ : ℝ) (c : Fin r → ℝ) (u : D.Pot),
    intDiv (D.form u.1) (fun x =>
        (D.scalPot v u.1 x - q (D.mom u.1 x)) * (c₀ + ∑ i, c i * D.mom u.1 x i)) =
      intDiv D.ω₀ fun x => (D.scalPot v 0 x - q (D.mom 0 x)) * (c₀ + ∑ i, c i * D.mom 0 x i)

/-- **Symmetry of extremal metrics.** Calabi, *Extremal Kähler metrics II*, in the form of
Apostolov–Calderbank–Gauduchon, *Ambitoric geometry II: extremal toric surfaces and Einstein 4-orbifolds*
(arXiv:1302.6979), p. 5: an extremal Kähler metric is invariant under a maximal compact torus of the reduced
automorphism group. -/
def CalabiSymmetry (D : KahlerTorus E M r) : Prop :=
  ∀ u : SmoothFun E M, (D.form u).IsKahlerForm E → IsExtremal (D.form u) →
    ∃ (r' : ℕ) (S : TorusAction E M r'), S.IsReduced ∧ S.IsMaximal ∧ S.Preserves (D.form u)

/-- **Conjugacy of maximal tori.** Any two maximal compact tori of the connected Lie group `Aut_r(M)`
are conjugate, Hochschild, *The structure of Lie groups*, Chapter XV. The element `g` that conjugates them lies in this
connected group, so it is a finite product of exponentials. With the parameters multiplied by `t` they give a smooth
path `H t` from the identity to `g`. -/
def MaximalToriIsotopic (D : KahlerTorus E M r) : Prop :=
  ∀ (r' : ℕ) (S : TorusAction E M r'), S.IsReduced → S.IsMaximal →
    ∃ (g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (H : ℝ × M → M),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ H ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = g x) ∧
        ∀ a, ∃ b, ∀ x, g (D.T.real a x) = S.real b (g x)

/-- **Conjugacy of maximal tori and the Kähler class.** This is derived from `MaximalToriIsotopic` in
`Derived.Conjugate`, it is not a hypothesis of the main theorem. The element `g` preserves the Kähler class, and two
Kähler forms in one class differ by `dd^c` of a function. -/
def MaximalToriConjugate (D : KahlerTorus E M r) : Prop :=
  ∀ (r' : ℕ) (S : TorusAction E M r'), S.IsReduced → S.IsMaximal →
    ∃ g : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M, (∀ a, ∃ b, ∀ x, g (D.T.real a x) = S.real b (g x)) ∧
      ∃ h : SmoothFun E M, ∀ x (y z : E),
        D.ω₀.eval₂ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x z) =
          (D.form h).eval₂ x y z

/-- **The extremal affine function.** Lahdili, *Kähler metrics with constant weighted scalar curvature and weighted
K-stability*, Section 1, example (ii), and Section 3.1: the Hamiltonian field of the scalar curvature of an invariant
extremal metric is invariant under the torus, so it lies in the Lie algebra of the maximal torus, and the scalar
curvature is an affine function of the moment map. The sources are Calabi, *Extremal Kähler metrics II*, and
Futaki–Mabuchi, *Bilinear forms and extremal Kähler vector fields*. -/
def ExtremalAffine (D : KahlerTorus E M r) : Prop :=
  ∀ u : D.Pot, IsExtremal (D.form u.1) →
    ∃ (c₀ : ℝ) (c : Fin r → ℝ), ∀ x, scal (D.form u.1) x = c₀ + ∑ i, c i * D.mom u.1 x i

end Published

end WeightedYTD
