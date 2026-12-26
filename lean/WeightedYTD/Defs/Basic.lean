/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
public import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic

/-!
# Kähler metrics with a torus action, weighted curvature and weighted energies

`M` is a complex manifold modelled on the finite-dimensional complex vector space `E`. A `2`-form
is a smooth real form in the sense of `TauCeti.SmoothTwoForm`. The conventions are those of the
paper: `d^c = i(∂bar - ∂)/(2π)`, the metric of a Kähler form `β` is `β(·, J ·)`, a moment map
satisfies `d m^ξ = -ι_ξ β`, and curvature is Riemannian scalar curvature.
-/

@[expose] public section

noncomputable section

open Module TauCeti Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) in
/-- Smooth real functions on the complex manifold `M`. -/
abbrev SmoothFun : Type _ := C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯

/-- `dd^c u = (i / π) ∂∂bar u`. -/
def ddc (u : SmoothFun E M) : SmoothTwoForm 𝓘(ℝ, E) M := (Real.pi)⁻¹ • realIDelDelBar E u

/-- The form `ω_u = ω + dd^c u`. -/
def addDdc (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (u : SmoothFun E M) : SmoothTwoForm 𝓘(ℝ, E) M :=
  ω₀ + ddc u

/-- The value `d^c u (v) = -du(J v) / (2π)` on a tangent vector at `x`. -/
def dcAt (u : SmoothFun E M) (x : M) (v : E) : ℝ :=
  -(2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E) u x (Complex.I • v : E)

/-- `∫_M f β^n`, where `n` is the complex dimension. -/
def intPow (β : SmoothTwoForm 𝓘(ℝ, E) M) (f : M → ℝ) : ℝ :=
  integralTopForm (complexManifoldOrientation E M) fun x => f x • (β.wedgePow (finrank ℂ E)).val x

/-- `∫_M f β^{[n]}` with the divided power `β^{[n]} = β^n / n!`. -/
def intDiv (β : SmoothTwoForm 𝓘(ℝ, E) M) (f : M → ℝ) : ℝ :=
  ((finrank ℂ E).factorial : ℝ)⁻¹ * intPow β f

variable [T2Space M]

open scoped Classical in
/-- The Riemannian scalar curvature of a Kähler form (`0` by convention if `β` is not Kähler). -/
def scal (β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) : ℝ :=
  if h : β.IsKahlerForm E then h.toContMDiffRiemannianMetric.scalarCurvature x else 0

open scoped Classical in
/-- The nonnegative Laplacian `Δ_β f = -div grad f` of the metric of a Kähler form (`0` by
convention if `β` is not Kähler). -/
def laplacian (β : SmoothTwoForm 𝓘(ℝ, E) M) (f : M → ℝ) (x : M) : ℝ :=
  if h : β.IsKahlerForm E then
    letI : Bundle.RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      ⟨h.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle h.toContMDiffRiemannianMetric
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    0 - TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) f x
  else 0

/-- The weighted scalar curvature
`Scal_v(β) = v(m) Scal(β) + 2 Δ_β (v(m)) + ∑ v_{ij}(m) g_β(ξ_i, ξ_j)`, where `m` is a moment map and
`ξ_i` are the generating fields of a basis. -/
def scalV {r : ℕ} (β : SmoothTwoForm 𝓘(ℝ, E) M) (ξ : Fin r → M → E) (m : M → Fin r → ℝ)
    (v : (Fin r → ℝ) → ℝ) (x : M) : ℝ :=
  v (m x) * scal β x + 2 * laplacian β (fun y => v (m y)) x +
    ∑ i, ∑ j, iteratedFDeriv ℝ 2 v (m x) ![Pi.single i 1, Pi.single j 1] *
      β.eval₂ x (ξ i x) (Complex.I • ξ j x : E)

end Forms

section Torus

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A holomorphic action on `M` of the complex torus `ℂ^r / ℤ^r`, which is the complexification of
the compact torus `ℝ^r / ℤ^r`. The compact torus acts effectively. -/
structure TorusAction (r : ℕ) where
  /-- The action, read on the universal cover `ℂ^r`. -/
  act : (Fin r → ℂ) → M → M
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ z z' x, act (z + z') x = act z (act z' x)
  holomorphic : ContMDiff (𝓘(ℂ, Fin r → ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ∞
    fun p : (Fin r → ℂ) × M => act p.1 p.2
  periodic : ∀ (k : Fin r → ℤ) (x : M), act (fun i => (k i : ℂ)) x = x
  effective : ∀ a : Fin r → ℝ, (∀ x, act (fun i => (a i : ℂ)) x = x) → ∃ k : Fin r → ℤ, ∀ i, a i = k i

variable {E M} {r : ℕ}

namespace TorusAction

/-- The action of an element of the compact torus. -/
def real (T : TorusAction E M r) (a : Fin r → ℝ) (x : M) : M := T.act (fun i => (a i : ℂ)) x

/-- The action of `exp(i ξ)` for `ξ` in the Lie algebra of the compact torus. -/
def imag (T : TorusAction E M r) (a : Fin r → ℝ) (x : M) : M :=
  T.act (fun i => Complex.I * (a i : ℂ)) x

/-- The vector field on `M` that generates the action of the `i`-th circle. -/
def field (T : TorusAction E M r) (i : Fin r) (x : M) : E :=
  (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a : ℝ => T.real (Pi.single i a) x) 0 (1 : ℝ) : E)

/-- The compact torus lies in the reduced automorphism group, the identity component of the group
of automorphisms that act trivially on the Albanese torus: every holomorphic `1`-form vanishes on
the generating fields. A holomorphic `1`-form is given by its real part `η`. It is holomorphic
exactly when `η` and `η ∘ J` are closed. -/
def IsReduced (T : TorusAction E M r) : Prop :=
  ∀ η η' : SmoothForm 𝓘(ℝ, E) M ℝ 1, η.IsClosed → η'.IsClosed →
    (∀ x (w : E), η'.val x ![w] = η.val x ![(Complex.I • w : E)]) →
    ∀ i x, η.val x ![T.field i x] = 0

/-- The compact torus is maximal among the compact tori in the reduced automorphism group. -/
def IsMaximal (T : TorusAction E M r) : Prop :=
  ∀ (r' : ℕ) (S : TorusAction E M r'), S.IsReduced →
    (∀ a, ∃ b, ∀ x, T.real a x = S.real b x) → ∀ b, ∃ a, ∀ x, S.real b x = T.real a x

/-- A form is invariant under the compact torus. -/
def Preserves (T : TorusAction E M r) (β : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∀ a x (u w : E), β.eval₂ (T.real a x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.real a) x u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.real a) x w) = β.eval₂ x u w

/-- `m` is a moment map of the compact torus for the form `β`: `d m^i = -β(ξ_i, ·)`. -/
def IsMoment (T : TorusAction E M r) (β : SmoothTwoForm 𝓘(ℝ, E) M) (m : Fin r → SmoothFun E M) :
    Prop :=
  ∀ i x (w : E), mvfderiv 𝓘(ℝ, E) (m i) x w = -β.eval₂ x (T.field i x) w

end TorusAction

variable (E M) in
/-- The fixed data of the paper on a compact connected complex manifold of positive dimension: a Kähler
form `ω`, a maximal compact torus of reduced automorphisms that preserves `ω`, and a moment map of `ω`.
The choice of the moment map fixes the moment polytope. -/
structure KahlerTorus (r : ℕ) where
  compact : CompactSpace M
  connected : ConnectedSpace M
  dim_pos : 0 < finrank ℂ E
  /-- The reference Kähler form, a representative of the Kähler class `α`. -/
  ω₀ : SmoothTwoForm 𝓘(ℝ, E) M
  kahler : ω₀.IsKahlerForm E
  /-- The torus action together with its complexification. -/
  T : TorusAction E M r
  reduced : T.IsReduced
  maximal : T.IsMaximal
  preserves : T.Preserves ω₀
  /-- The components of the moment map of `ω`. -/
  m : Fin r → SmoothFun E M
  moment : T.IsMoment ω₀ m

end Torus

section Potentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ}

namespace KahlerTorus

variable (D : KahlerTorus E M r)

/-- The moment polytope. -/
def polytope : Set (Fin r → ℝ) := Set.range fun x i => D.m i x

/-- A weight: a function that is smooth on a neighbourhood of the moment polytope. -/
def IsWeight (v : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ O : Set (Fin r → ℝ), IsOpen O ∧ D.polytope ⊆ O ∧ ContDiffOn ℝ ∞ v O

/-- A weight that is positive on the moment polytope. -/
def IsPosWeight (v : (Fin r → ℝ) → ℝ) : Prop := D.IsWeight v ∧ ∀ y ∈ D.polytope, 0 < v y

/-- The space `H^T` of smooth invariant Kähler potentials of `ω`. -/
@[ext]
structure Pot where
  /-- The underlying smooth function. -/
  val : SmoothFun E M
  kahler : (addDdc D.ω₀ val).IsKahlerForm E
  invariant : ∀ a x, val (D.T.real a x) = val x

/-- The Kähler form `ω_u` of a smooth function `u`. -/
def form (u : SmoothFun E M) : SmoothTwoForm 𝓘(ℝ, E) M := addDdc D.ω₀ u

/-- The moment map of `ω_u`, with components `m^i + d^c u (ξ_i)`. -/
def mom (u : SmoothFun E M) (x : M) (i : Fin r) : ℝ := D.m i x + dcAt u x (D.T.field i x)

/-- The volume `V = ∫ ω^n`. -/
def vol : ℝ := intPow D.ω₀ fun _ => 1

/-- The Monge–Ampère energy `E`, the primitive with `E(0) = 0` and
`δE_u(f) = V⁻¹ ∫ f ω_u^n`, integrated along the straight path from `0` to `u`. -/
def energy (u : SmoothFun E M) : ℝ :=
  ∫ t in (0 : ℝ)..1, D.vol⁻¹ * intPow (D.form (t • u)) u

/-- The Aubin functional `J(u) = V⁻¹ ∫ u ω^n - E(u)`. -/
def aubinJ (u : SmoothFun E M) : ℝ := D.vol⁻¹ * intPow D.ω₀ u - D.energy u

variable [T2Space M]

/-- The weighted scalar curvature of `ω_u`. -/
def scalPot (v : (Fin r → ℝ) → ℝ) (u : SmoothFun E M) : M → ℝ :=
  scalV (D.form u) D.T.field (D.mom u) v

/-- The weighted Mabuchi energy, the primitive with value `0` at `0` and
`δM_u(f) = ∫ f (q(m_u) - Scal_v(ω_u)) ω_u^{[n]}`, integrated along the straight path. -/
def mabuchi (v q : (Fin r → ℝ) → ℝ) (u : SmoothFun E M) : ℝ :=
  ∫ t in (0 : ℝ)..1, intDiv (D.form (t • u)) fun x =>
    u x * (q (D.mom (t • u) x) - D.scalPot v (t • u) x)

/-- The pair `(v, q)` is balanced: `∫ (Scal_v(ω) - q(m)) ω^{[n]} = 0`. -/
def Balanced (v q : (Fin r → ℝ) → ℝ) : Prop :=
  intDiv D.ω₀ (fun x => D.scalPot v 0 x - q (D.mom 0 x)) = 0

/-- All affine moment equations: `∫ (Scal_v(ω) - q(m)) a(m) ω^{[n]} = 0` for every affine `a`. -/
def AffineBalanced (v q : (Fin r → ℝ) → ℝ) : Prop :=
  ∀ (c₀ : ℝ) (c : Fin r → ℝ), intDiv D.ω₀ (fun x =>
    (D.scalPot v 0 x - q (D.mom 0 x)) * (c₀ + ∑ i, c i * D.mom 0 x i)) = 0

/-- `u` is the potential of a metric with `Scal_v(ω_u) = q(m_u)`. -/
def IsSolution (v q : (Fin r → ℝ) → ℝ) (u : D.Pot) : Prop :=
  ∀ x, D.scalPot v u.1 x = q (D.mom u.1 x)

/-- The average `4π n c₁(X) · α^{n-1} / V` of the scalar curvature. -/
def scalAverage : ℝ := D.vol⁻¹ * intPow D.ω₀ (scal D.ω₀)

end KahlerTorus

end Potentials

end WeightedYTD
