/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Symmetry

/-!
# Published results on the energies along the smooth ray of a test configuration

`Published.SjostromDyrefelt` is the slope formula for the ordinary Mabuchi energy with its explicit
value. `Published.LahdiliPush` is the formula for `dd^c` of the weighted Mabuchi energy on the base, in
the sense of currents on `ℙ¹ ∖ {0}`. It is the last formula in Lahdili's argument before the passage from
the base to the variable `s = -log |τ|`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

/-- `∫ θ ∧ β^{n-1}` on a complex manifold of dimension `n`, read off from the polynomial
`t ↦ ∫ (β + t θ)^n`. For closed forms on a compact manifold this is the intersection number of the
classes. -/
def intMixed (β θ : SmoothTwoForm 𝓘(ℝ, E) M) : ℝ :=
  (finrank ℂ E : ℝ)⁻¹ * deriv (fun t : ℝ => intPow (β + t • θ) fun _ => 1) 0

variable {D : KahlerTorus E M r}

/-- The closed real form `θ` represents the class of the vertical divisor `∑ d_i E_i`: there is a
function `g` with `θ = dd^c g` away from the central fibre, and `g + ∑ d_i log |z_i|` is smooth near each
point of the central fibre. -/
def SncModel.IsDivisorForm (𝒴 : SncModel E M) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y) (d : 𝒴.ι → ℝ) : Prop :=
  ∃ g : 𝒴.Y → ℝ,
    (∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G ∧
      ∀ a b : E × ℂ, θ.eval₂ y a b = (ddc G).eval₂ y a b) ∧
    ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
      ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p

namespace Test

variable (𝒳 : Test D)

/-- The complex linear form `dτ` on the tangent space of the total space, where `τ` is the coordinate of
the base. -/
def baseDeriv (y : 𝒳.Y) : E × ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun p => coordZero (𝒳.base p)) y

/-- The trace with respect to `Ω` of the pullback of the round form
`σ = 4 (1 + |τ|²)⁻² (i/2) dτ ∧ dτbar` of area `4π`. This is `(n + 1) Ω^n ∧ p^* σ / Ω^{n+1}`, and it is
`4 (1 + |τ|²)⁻²` times the square of the norm of the complex linear form `dτ`. -/
def baseTrace (y : 𝒳.Y) : ℝ :=
  4 / (1 + ‖coordZero (𝒳.base y)‖ ^ 2) ^ 2 *
    sSup {a : ℝ | ∃ w : E × ℂ, 𝒳.Ω.eval₂ y w (Complex.I • w : E × ℂ) ≤ 1 ∧
      a = ‖𝒳.baseDeriv y w‖ ^ 2}

/-- The family `P` of invariant potentials is the smooth ray, before the energy is normalized. It is
defined for all real `s`. -/
def IsSmoothRay (P : ℝ → D.Pot) : Prop := ∀ s x, (P s).1 x = 𝒳.ray s x

variable [T2Space M]

/-- The modified Mabuchi energy
`(2π)⁻¹ M_{v,q}(P_s) - ∫ log(tr_Ω p^* σ) v(m) ω_{P_s}^{[n]}` along the smooth ray. The factor `(2π)⁻¹`
passes to the real potentials `P / (2π)` of the sources. -/
def modifiedMabuchi (v q : (Fin r → ℝ) → ℝ) (P : ℝ → D.Pot) (s : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * D.mabuchi v q (P s).1 -
    intDiv (D.form (P s).1) fun x =>
      Real.log (𝒳.baseTrace (𝒳.point x (Real.exp s : ℂ))) * v (D.mom (P s).1 x)

/-- The value `M^NA(𝒳, 𝒜)` in the units of `M_{1, R}`, namely
`4π/n! ((K_{Y/ℙ¹} + Y_{0,red} - Y_0) · 𝒜^n + R/(4π(n+1)) 𝒜^{n+1})`. The form `θ` represents the divisor
`Y_{0,red} - Y_0`. The canonical class is represented by `-Ric(Ω)/(2π)`, whose integral against `Ω^n` is
`-n!/(4π) ∫ Scal(Ω) Ω^{[n+1]}`, and `K_{ℙ¹}` has degree `-2`. -/
def mabuchiNA (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒳.Y) : ℝ :=
  -intDiv 𝒳.Ω (scal 𝒳.Ω) + 8 * Real.pi * intDiv D.ω₀ (fun _ => 1) +
    4 * Real.pi * ((finrank ℂ E).factorial : ℝ)⁻¹ * intMixed 𝒳.Ω θ +
    D.scalAverage * intDiv 𝒳.Ω fun _ => 1

end Test

/-- The energy `E_q` of a weight `q`, the primitive with value `0` at `0` and `δE_u(f) = ∫ f q(m_u) ω_u^{[n]}`,
integrated along the straight path, Lahdili's formula (15). -/
def KahlerTorus.weightEnergy (D : KahlerTorus E M r) (q : (Fin r → ℝ) → ℝ) (u : SmoothFun E M) : ℝ :=
  ∫ t in (0 : ℝ)..1, intDiv (D.form (t • u)) fun x => u x * q (D.mom (t • u) x)

namespace Published

variable [T2Space M]

/-- **The slope of the ordinary Mabuchi energy.** Sjöström Dyrefelt, *K-semistability of cscK manifolds
with transcendental cohomology class*, Theorem C with Lemma 4.6: a smooth dominating Kähler test
configuration with simple normal crossing central fibre of arbitrary multiplicities has a weak geodesic ray
at bounded distance from its smooth ray, and the energy has slope `M^NA(𝒳, 𝒜)` along this ray and along the
smooth ray, before the energy is normalized. In Lean the weak ray has energy zero. This subtracts the affine energy, which
changes neither the geodesic nor the Mabuchi energy, and the distance to the normalized smooth ray stays bounded. The
extended Mabuchi energy is the one of Apostolov–Jubert–Lahdili, Theorem 6.1. The coordinate of the base is used as in the
paper, Section 2.1. -/
def TheoremC [CompactSpace M] (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒳.Y),
    𝒳.IsDivisorForm θ (fun i => 1 - (𝒳.mult i : ℝ)) →
    (∃ U : ℝ → D.FinPot, 𝒳.IsRay U ∧
      Tendsto (fun s : ℝ => D.mabuchiFin (fun _ => 1) (fun _ => D.scalAverage) (U s) / (s : EReal))
        atTop (𝓝 (𝒳.mabuchiNA θ : EReal))) ∧
    ∀ P : ℝ → D.Pot, 𝒳.IsSmoothRay P →
      Tendsto (fun s : ℝ => D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (P s).1 / s) atTop
        (𝓝 (𝒳.mabuchiNA θ))

/-- Theorem C for every ray that satisfies `IsRay` and for the smooth ray of energy zero. This is derived
from `TheoremC` in `Proofs.Compatible`, it is not a hypothesis of the main theorem. -/
def SjostromDyrefelt [CompactSpace M] (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒳.Y),
    𝒳.IsDivisorForm θ (fun i => 1 - (𝒳.mult i : ℝ)) →
    (∀ U : ℝ → D.FinPot, 𝒳.IsRay U →
      Tendsto (fun s : ℝ => D.mabuchiFin (fun _ => 1) (fun _ => D.scalAverage) (U s) / (s : EReal))
        atTop (𝓝 (𝒳.mabuchiNA θ : EReal))) ∧
    ∀ P : ℝ → D.Pot, 𝒳.IsNormalizedRay P →
      Tendsto (fun s : ℝ => D.mabuchi (fun _ => 1) (fun _ => D.scalAverage) (P s).1 / s) atTop
        (𝓝 (𝒳.mabuchiNA θ))

/-- **The energy of a weight on the base of a test configuration.** Lahdili, *Kähler metrics with constant weighted
scalar curvature and weighted K-stability*, Lemma 9 with (15) and (33): `dd^c E_q = p_* (q(m) Ω^{[n+1]})` on `ℂ^*` in
the sense of currents, for the energy `E_q` of a smooth weight `q` of any sign, in complex dimension at least two. -/
def LahdiliEnergy (D : KahlerTorus E M r) : Prop :=
  2 ≤ finrank ℂ E →
  ∀ (𝒳 : Test D) (q : (Fin r → ℝ) → ℝ), 𝒳.IsReduced → D.IsWeight q →
    ∀ P : ℝ → D.Pot, 𝒳.IsSmoothRay P → ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F → 0 ∉ tsupport F →
      ∫ l : ℂ, (2 * Real.pi)⁻¹ * D.weightEnergy q (P (Real.log ‖l‖)).1 *
          (iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]) =
        intDiv 𝒳.Ω (fun y => (open scoped Classical in
            if 𝒳.Central y then 0 else F (coordInfty (𝒳.base y))) * q fun i => 𝒳.mom i y)

/-- **The curvature part of the weighted energy on the base of a test configuration.** Lahdili, *Kähler metrics with
constant weighted scalar curvature and weighted K-stability*, Theorem 5 with weight `w = 0`, (38) and the display after
(41), on `ℂ^*` and in complex dimension at least two. The form is explained at `LahdiliPush` below. -/
def LahdiliCurvature (D : KahlerTorus E M r) : Prop :=
  2 ≤ finrank ℂ E →
  ∀ (𝒳 : Test D) (v : (Fin r → ℝ) → ℝ), 𝒳.IsReduced → D.IsPosWeight v →
    ∀ P : ℝ → D.Pot, 𝒳.IsSmoothRay P → ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F → 0 ∉ tsupport F →
      ∫ l : ℂ, 𝒳.modifiedMabuchi v (fun _ => 0) P (Real.log ‖l‖) *
          (iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]) =
        intDiv 𝒳.Ω (fun y => (open scoped Classical in
            if 𝒳.Central y then 0 else F (coordInfty (𝒳.base y))) *
          (-scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y + laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y)) +
        2 * intDiv D.ω₀ (fun x => v fun i => D.m i x) * ∫ l : ℂ, F l * (4 / (1 + ‖l‖ ^ 2) ^ 2)

/-- **The weighted energy on the base of a test configuration, off the special fibres.** The sum of `LahdiliCurvature`
and `LahdiliEnergy`. This is derived in `Derived.LahdiliSum`, it is not a hypothesis of the main theorem. -/
def LahdiliPunctured (D : KahlerTorus E M r) : Prop :=
  2 ≤ finrank ℂ E →
  ∀ (𝒳 : Test D) (v q : (Fin r → ℝ) → ℝ), 𝒳.IsReduced → D.IsPosWeight v → D.IsWeight q →
    ∀ P : ℝ → D.Pot, 𝒳.IsSmoothRay P → ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F → 0 ∉ tsupport F →
      ∫ l : ℂ, 𝒳.modifiedMabuchi v q P (Real.log ‖l‖) *
          (iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]) =
        intDiv 𝒳.Ω (fun y => (open scoped Classical in
            if 𝒳.Central y then 0 else F (coordInfty (𝒳.base y))) *
          (q (fun i => 𝒳.mom i y) - scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y +
            laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y)) +
        2 * intDiv D.ω₀ (fun x => v fun i => D.m i x) * ∫ l : ℂ, F l * (4 / (1 + ‖l‖ ^ 2) ^ 2)

/-- **The weighted energy on the base of a test configuration.** This is derived from `LahdiliPunctured` and for curves
in `Derived.PushInfinity`, it is not a hypothesis of the main theorem. Lahdili, *Kähler metrics with constant
weighted scalar curvature and weighted K-stability*, Theorem 5 and Lemmas 8, 9, 10 and 11, formulas (33),
(38) and (41), with the signs of the display after (41), for a reduced central fibre. On `ℙ¹ ∖ {0}` one has
`dd^c A = p_* (q(m) Ω^{[n+1]} - 2 v(m) (Ric(Ω) - p^* σ) ∧ Ω^{[n]} - 2 ⟨dv(m), m_Ric⟩ Ω^{[n+1]})`
in the sense of currents, where `dd^c = 2 i ∂∂bar` and `σ` is the round form with `Ric(σ) = σ`.
Here the right side is written with `m_Ric = Δ m / 2` (Lemma 5), so that the second and the last term
are `-(Scal_v(Ω) - Δ(v(m))) Ω^{[n+1]}`, and with `p_* (v(m) Ω^{[n]}) = ∫ v(m_ω) ω^{[n]}` (Lemma 7). The
test function `F` lives in the coordinate `l = 1/τ`, where `dd^c F` is the Laplacian of `F` times the
Lebesgue measure. The slope in Theorem 7 there is printed without the factor `2π` from the angle, so
only this earlier formula is used. -/
def LahdiliPush (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (v q : (Fin r → ℝ) → ℝ), 𝒳.IsReduced → D.IsPosWeight v → D.IsWeight q →
    ∀ P : ℝ → D.Pot, 𝒳.IsSmoothRay P → ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∫ l : ℂ, 𝒳.modifiedMabuchi v q P (Real.log ‖l‖) *
          (iteratedFDeriv ℝ 2 F l ![1, 1] + iteratedFDeriv ℝ 2 F l ![Complex.I, Complex.I]) =
        intDiv 𝒳.Ω (fun y => (open scoped Classical in
            if 𝒳.Central y then 0 else F (coordInfty (𝒳.base y))) *
          (q (fun i => 𝒳.mom i y) - scalV 𝒳.Ω 𝒳.field (fun p i => 𝒳.mom i p) v y +
            laplacian 𝒳.Ω (fun p => v fun i => 𝒳.mom i p) y)) +
        2 * intDiv D.ω₀ (fun x => v fun i => D.m i x) * ∫ l : ℂ, F l * (4 / (1 + ‖l‖ ^ 2) ^ 2)

end Published

end WeightedYTD
