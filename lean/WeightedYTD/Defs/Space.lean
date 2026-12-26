/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Metric
public import WeightedYTD.Defs.Cylinder

/-!
# Finite-energy potentials, weak geodesics and the coercivity threshold

`D.FinPot` is the metric completion `𝓔^{1,T}` of the invariant Kähler potentials for `d_1`. A weak
geodesic between smooth potentials is the upper envelope of the smooth subgeodesics below the two
endpoints. A weak geodesic between general points is a limit of such geodesics.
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

/-- The completion `𝓔^{1,T}` of the space of invariant Kähler potentials for `d_1`. -/
abbrev FinPot : Type _ := UniformSpace.Completion D.Pot

/-- The point of `𝓔^{1,T}` given by a smooth potential. -/
def toFin (u : D.Pot) : D.FinPot := (u : UniformSpace.Completion D.Pot)

/-- The continuous extension of the Monge–Ampère energy `E` to `𝓔^{1,T}`. -/
def energyFin : D.FinPot → ℝ := UniformSpace.Completion.extension fun u : D.Pot => D.energy u.1

/-- The lower semicontinuous relaxation on `𝓔^{1,T}` of a function on smooth potentials. If the
function is lower semicontinuous for `d_1`, this is its largest lower semicontinuous extension. -/
def lscExt (F : D.Pot → ℝ) (x : D.FinPot) : EReal :=
  liminf (fun u : D.Pot => (F u : EReal)) (comap D.toFin (𝓝 x))

/-- The weighted Mabuchi energy on `𝓔^{1,T}`. -/
def mabuchiFin (v q : (Fin r → ℝ) → ℝ) : D.FinPot → EReal := D.lscExt fun u => D.mabuchi v q u.1

/-- `u` is the potential of energy zero of the form `g^* ω_w` for `g = exp(i a)`. -/
def IsTranslate (a : Fin r → ℝ) (w u : D.Pot) : Prop :=
  D.energy u.1 = 0 ∧ ∀ x (y z : E), (D.form u.1).eval₂ x y z =
    (D.form w.1).eval₂ (D.T.imag a x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag a) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag a) x z)

/-- The distance `d_G` to the orbit of `0` under the complex torus `G`. The compact torus fixes
every invariant potential, so the orbit is given by the elements `exp(i a)`. -/
def orbitDistFin (x : D.FinPot) : ℝ :=
  sInf {d | ∃ (a : Fin r → ℝ) (o u : D.Pot), o.1 = 0 ∧ D.IsTranslate a o u ∧ d = dist (D.toFin u) x}

/-- The coercivity threshold `σ_G(F)` on the slice `E = 0`. -/
def sigma (F : D.FinPot → EReal) : EReal :=
  sSup {l : EReal | ∃ lam C : ℝ, l = lam ∧
    ∀ x, D.energyFin x = 0 → ((lam * D.orbitDistFin x - C : ℝ) : EReal) ≤ F x}

/-- A family `φ_t` of functions on `M` that is a smooth subgeodesic for `0 ≤ t ≤ 1`: the function
`Φ(z, x) = φ_{Re z}(x)` on `ℂ × M` is smooth, and `ω + dd^c Φ` is semipositive over the strip. -/
def IsSmoothSubgeodesic (φ : ℝ → M → ℝ) : Prop :=
  ∃ Φ : SmoothFun (ℂ × E) (Cylinder M), (∀ p : Cylinder M, Φ p = φ p.1.re p.2) ∧
    ∀ p : Cylinder M, p.1.re ∈ Set.Icc (0 : ℝ) 1 → ∀ y : ℂ × E,
      0 ≤ (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc Φ).eval₂ p y
        (Complex.I • y : ℂ × E)

/-- The weak geodesic between two smooth potentials at time `t`, the upper envelope of the smooth
subgeodesics that lie below the two potentials at the ends. -/
def envelope (u w : D.Pot) (t : ℝ) (x : M) : ℝ :=
  sSup {c | ∃ φ : ℝ → M → ℝ, D.IsSmoothSubgeodesic φ ∧ (∀ y, φ 0 y ≤ u.1 y) ∧ (∀ y, φ 1 y ≤ w.1 y) ∧
    c = φ t x}

/-- The point `x` of `𝓔^{1,T}` is the real function `f`: smooth potentials decrease to `f` pointwise
and converge to `x`. This is used for the bounded potentials on a weak geodesic with smooth ends. -/
def Represents (x : D.FinPot) (f : M → ℝ) : Prop :=
  ∃ u : ℕ → D.Pot, (∀ y, Antitone fun j => (u j).1 y) ∧
    (∀ y, Tendsto (fun j => (u j).1 y) atTop (𝓝 (f y))) ∧
    Tendsto (fun j => D.toFin (u j)) atTop (𝓝 x)

/-- A weak geodesic segment in `𝓔^{1,T}`, a limit of weak geodesics between smooth potentials. -/
def IsWeakSegment (γ : ℝ → D.FinPot) : Prop :=
  ∃ (u w : ℕ → D.Pot) (σ : ℕ → ℝ → D.FinPot),
    (∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, D.Represents (σ j t) (D.envelope (u j) (w j) t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun j => σ j t) atTop (𝓝 (γ t))

/-- A weak geodesic ray from `0` on the slice `E = 0`. -/
def IsWeakRay (U : ℝ → D.FinPot) : Prop :=
  (∃ o : D.Pot, o.1 = 0 ∧ U 0 = D.toFin o) ∧ (∀ s, 0 ≤ s → D.energyFin (U s) = 0) ∧
    ∀ S : ℝ, 0 < S → D.IsWeakSegment fun t => U (t * S)

/-- The orbit norm `N_T(U) = lim d_G(U_s) / s`. -/
def normT (U : ℝ → D.FinPot) : ℝ := limsup (fun s : ℝ => D.orbitDistFin (U s) / s) atTop

end KahlerTorus

end WeightedYTD
