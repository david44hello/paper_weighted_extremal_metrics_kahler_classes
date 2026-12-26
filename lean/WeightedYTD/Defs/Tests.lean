/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Space
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Smooth equivariant dominating Kähler test configurations

The total space `Y` is a compact complex manifold modelled on `E × ℂ` with holomorphic maps to `M`
and to the projective line `ℂ ∪ {∞}`. Away from the fibre over `0` it is the product, written in the
coordinate `λ = 1/τ`, where `τ` is the coordinate of the base.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

/-- The coordinate `τ` on the projective line, with the value `0` at `∞`. -/
def coordZero : OnePoint ℂ → ℂ
  | .infty => 0
  | .some z => z

/-- The coordinate `1/τ` on the projective line, with the value `0` at `∞` and at `0`. -/
def coordInfty : OnePoint ℂ → ℂ
  | .infty => 0
  | .some z => z⁻¹

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

variable (E M) in
/-- A smooth compactified `ℂ^*`-equivariant Kähler model of `M × ℙ¹` that dominates the product and is the
product away from the fibre over `0`. The central fibre has simple normal crossing support with
components `comp i` of multiplicity `mult i`. -/
structure SncModel where
  /-- The total space. -/
  Y : Type u
  [top : TopologicalSpace Y]
  [charted : ChartedSpace (E × ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, E × ℂ) ∞ Y]
  [t2 : T2Space Y]
  [compact : CompactSpace Y]
  /-- The total space is a Kähler manifold. -/
  exists_kahler : ∃ β : SmoothTwoForm 𝓘(ℝ, E × ℂ) Y, β.IsKahlerForm (E × ℂ)
  /-- The projection to `M`. -/
  toM : Y → M
  /-- The projection to the projective line. -/
  base : Y → OnePoint ℂ
  toM_holomorphic : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ toM
  base_continuous : Continuous base
  base_holomorphic : ContMDiffOn 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun y => coordZero (base y))
    {y | base y ≠ OnePoint.infty}
  /-- The point over `(x, 1/λ)`, for `λ = 0` over `(x, ∞)`. -/
  point : M → ℂ → Y
  point_holomorphic : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, E × ℂ) ∞ fun p : M × ℂ => point p.1 p.2
  toM_point : ∀ x l, toM (point x l) = x
  base_point : ∀ x l, base (point x l) = if l = 0 then OnePoint.infty else ((l⁻¹ : ℂ) : OnePoint ℂ)
  point_eq : ∀ y, base y ≠ ((0 : ℂ) : OnePoint ℂ) → point (toM y) (coordInfty (base y)) = y
  /-- The lift of `e^s ∈ ℂ^*`, which acts on the base by `τ ↦ e^s τ`. -/
  scale : ℂ → Y → Y
  scale_holomorphic : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞
    fun p : ℂ × Y => scale p.1 p.2
  scale_point : ∀ s x l, scale s (point x l) = point x (Complex.exp (-s) * l)
  /-- The index set of the components of the central fibre. -/
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  /-- The components of the central fibre. -/
  comp : ι → Set Y
  /-- Their multiplicities. -/
  mult : ι → ℕ
  comp_connected : ∀ i, IsConnected (comp i)
  comp_subset : ∀ i, ∀ y ∈ comp i, base y = ((0 : ℂ) : OnePoint ℂ)
  /-- Near a point of the central fibre: linear functionals of a holomorphic chart that cut out the
  components through the point. -/
  eqn : Y → ι → (E × ℂ) →L[ℂ] ℂ
  /-- The holomorphic chart near a point of the central fibre. -/
  chart : Y → OpenPartialHomeomorph Y (E × ℂ)
  chart_mem : ∀ y, chart y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ∞ Y ∧ y ∈ (chart y).source
  independent : ∀ y, base y = ((0 : ℂ) : OnePoint ℂ) →
    LinearIndependent ℂ fun i : {i | y ∈ comp i} => eqn y i
  mem_comp_iff : ∀ y, base y = ((0 : ℂ) : OnePoint ℂ) → ∀ i, ∀ p ∈ (chart y).source,
    (p ∈ comp i ↔ y ∈ comp i ∧ eqn y i (chart y p - chart y y) = 0)
  fibre_eq : ∀ y, base y = ((0 : ℂ) : OnePoint ℂ) → ∀ p ∈ (chart y).source, base p ≠ OnePoint.infty ∧
    coordZero (base p) =
      ∏ i, open scoped Classical in if y ∈ comp i then eqn y i (chart y p - chart y y) ^ mult i else 1

namespace SncModel

attribute [instance] SncModel.top SncModel.charted SncModel.manifold SncModel.t2 SncModel.compact
  SncModel.fin SncModel.dec

variable (𝒴 : SncModel E M)

/-- The central fibre is reduced. -/
def IsReduced : Prop := ∀ i, 𝒴.mult i = 1

/-- The point lies in the central fibre. -/
def Central (y : 𝒴.Y) : Prop := 𝒴.base y = ((0 : ℂ) : OnePoint ℂ)

/-- The logarithm `∑ d_i log |z_i|` of a vertical real divisor `∑ d_i E_i` in the chart at a point
`y` of the central fibre. -/
def logDiv (d : 𝒴.ι → ℝ) (y p : 𝒴.Y) : ℝ :=
  ∑ i, open scoped Classical in
    if y ∈ 𝒴.comp i then d i * Real.log ‖𝒴.eqn y i (𝒴.chart y p - 𝒴.chart y y)‖ else 0

theorem toM_contMDiff_real : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) ∞ 𝒴.toM := by
  simpa only [modelWithCornersSelf_restrictScalars] using 𝒴.toM_holomorphic.restrictScalars ℝ

/-- `g` is a potential of the closed real `2`-form `Θ` relative to the closed form `ω₀` on `M` and the
vertical divisor `∑ d_i E_i`: away from the central fibre `Θ = toM^* ω₀ + dd^c g`, and near a point of the
central fibre `g + ∑ d_i log |z_i|` is smooth. So the class of `Θ` is the class of `toM^* ω₀` plus the
class of the divisor. -/
structure IsPotential (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (Θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y)
    (g : 𝒴.Y → ℝ) (d : 𝒴.ι → ℝ) : Prop where
  off_centre : ∀ y, ¬𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y, g =ᶠ[𝓝 y] G ∧
    ∀ a b : E × ℂ, Θ.eval₂ y a b =
      (SmoothForm.mpullback 𝒴.toM 𝒴.toM_contMDiff_real ω₀ + ddc G).eval₂ y a b
  near_centre : ∀ y, 𝒴.Central y → ∃ G : SmoothFun (E × ℂ) 𝒴.Y,
    ∀ᶠ p in 𝓝 y, ¬𝒴.Central p → g p = G p - 𝒴.logDiv d y p

end SncModel

/-- A smooth compactified model of `M × ℙ¹` as before to which the complex torus lifts. -/
structure Model (D : KahlerTorus E M r) extends SncModel E M where
  /-- The lift of the complex torus. -/
  torus : (Fin r → ℂ) → Y → Y
  torus_holomorphic : ContMDiff (𝓘(ℂ, Fin r → ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞
    fun p : (Fin r → ℂ) × Y => torus p.1 p.2
  torus_point : ∀ z x l, torus z (point x l) = point (D.T.act z x) l

namespace Model

variable {D : KahlerTorus E M r} (𝒴 : Model D)

/-- The lift of `(z, e^s)` from the complex torus times `ℂ^*`. -/
def lift (z : Fin r → ℂ) (s : ℂ) (y : 𝒴.Y) : 𝒴.Y := 𝒴.torus z (𝒴.scale s y)

theorem lift_holomorphic :
    ContMDiff ((𝓘(ℂ, Fin r → ℂ).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞
      fun p : ((Fin r → ℂ) × ℂ) × 𝒴.Y => 𝒴.lift p.1.1 p.1.2 p.2 :=
  𝒴.torus_holomorphic.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
    (𝒴.scale_holomorphic.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))

theorem lift_point (z : Fin r → ℂ) (s : ℂ) (x : M) (l : ℂ) :
    𝒴.lift z s (𝒴.point x l) = 𝒴.point (D.T.act z x) (Complex.exp (-s) * l) := by
  rw [lift, 𝒴.scale_point, 𝒴.torus_point]

/-- The field on the total space that generates the lift of the `i`-th circle of the torus. -/
def field (i : Fin r) (y : 𝒴.Y) : E × ℂ :=
  (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℂ) (fun a : ℝ => 𝒴.lift (Pi.single i (a : ℂ)) 0 y) 0 (1 : ℝ) : E × ℂ)

end Model

/-- A test configuration: a model with an invariant Kähler form `Ω` whose class restricts to `α` on
the general fibre and differs from the pullback of `α` by a vertical real divisor. The moment map
of `Ω` is normalized on the general fibre. -/
structure Test (D : KahlerTorus E M r) extends Model D where
  /-- The invariant Kähler form on the total space. -/
  Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) Y
  kahler : Ω.IsKahlerForm (E × ℂ)
  invariant : ∀ (a : Fin r → ℝ) (b : ℝ) (y : Y) (p q : E × ℂ),
    Ω.eval₂ (toModel.lift (fun i => a i) (Complex.I * b) y)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (toModel.lift (fun i => a i) (Complex.I * b)) y p)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (toModel.lift (fun i => a i) (Complex.I * b)) y q) =
        Ω.eval₂ y p q
  /-- The potential of `Ω` relative to the reference form on `M`. -/
  pot : Y → ℝ
  /-- The vertical real divisor. -/
  div : ι → ℝ
  isPotential : toSncModel.IsPotential D.ω₀ Ω pot div
  /-- The components of the moment map of `Ω`. -/
  mom : Fin r → SmoothFun (E × ℂ) Y
  moment : ∀ i y (p : E × ℂ), mvfderiv 𝓘(ℝ, E × ℂ) (mom i) y p = -Ω.eval₂ y (toModel.field i y) p
  mom_normalized : ∀ i y, ¬toModel.Central y → ∀ G : SmoothFun (E × ℂ) Y, pot =ᶠ[𝓝 y] G →
    mom i y = D.m i (toM y) + dcAt G y (toModel.field i y)

namespace Test

variable {D : KahlerTorus E M r} (𝒳 : Test D)

/-- The restriction of the potential to the fibre over `τ = e^{-s}`, the smooth ray `P_s`. -/
def ray (s : ℝ) (x : M) : ℝ := 𝒳.pot (𝒳.point x (Real.exp s : ℂ))

variable [T2Space M]

/-- The invariant
`F_{v,q}(𝒳, 𝒜) = -∫ (Scal_v(Ω) - q(m_Ω)) Ω^{[n+1]} + 8π ∫ v(m_ω) ω^{[n]}` of a test
configuration. -/
def futaki (v q : (Fin r → ℝ) → ℝ) : ℝ :=
  -intDiv 𝒳.Ω (fun y => scalV 𝒳.Ω 𝒳.field (fun y i => 𝒳.mom i y) v y - q fun i => 𝒳.mom i y) +
    8 * Real.pi * intDiv D.ω₀ fun x => v fun i => D.m i x

variable [CompactSpace M]

/-- `P` is the smooth ray of the test configuration, normalized to energy zero. -/
def IsNormalizedRay (P : ℝ → D.Pot) : Prop :=
  ∀ s, 0 ≤ s → D.energy (P s).1 = 0 ∧ ∃ c : ℝ, ∀ x, (P s).1 x = 𝒳.ray s x - c

/-- `U` is the weak geodesic ray from `0` of the test configuration: it has energy zero and stays
at bounded distance from the smooth ray. -/
def IsRay (U : ℝ → D.FinPot) : Prop :=
  D.IsWeakRay U ∧ ∃ (P : ℝ → D.Pot) (K : ℝ), 𝒳.IsNormalizedRay P ∧
    ∀ s, 0 ≤ s → dist (U s) (D.toFin (P s)) ≤ K

end Test

/-- The infimum over the real torus twists of the asymptotic slope of the Aubin functional `J` along
a smooth ray. -/
def KahlerTorus.reducedJ [T2Space M] [CompactSpace M] (D : KahlerTorus E M r) (P : ℝ → D.Pot) : ℝ :=
  ⨅ a : Fin r → ℝ, limsup (fun s : ℝ => sInf {c | ∃ u : D.Pot,
    D.IsTranslate (s • a) (P s) u ∧ c = D.aubinJ u.1} / s) atTop

end WeightedYTD
