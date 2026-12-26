/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Published
public import WeightedYTD.Inputs.Geodesics
public import WeightedYTD.Inputs.Symmetry
public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Inputs.Triangulation
public import WeightedYTD.Inputs.Toroidal
public import WeightedYTD.Inputs.NonArch
public import WeightedYTD.Inputs.Twist
public import WeightedYTD.Inputs.Entropy
public import WeightedYTD.Inputs.Rays
public import WeightedYTD.Inputs.Multiplier
public import WeightedYTD.Inputs.Fujita
public import WeightedYTD.Inputs.NonKahler

/-!
# The cited results that are used

`CitedResults` lists published theorems of other authors in the units of the paper, for the class and the torus at hand or, where
the proof needs it, for all models and classes. Some entries combine several printed results. `CitedSymmetry` lists the results
that only Corollary 1.2 uses. All entries are hypotheses of the main theorems and are not proved here.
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

/-- The cited results that the main theorem uses for the class and the torus of `D`: published theorems of other authors.
Each field is stated and attributed at its definition. -/
structure CitedResults (D : KahlerTorus E M r) : Prop where
  /-- The metric geometry of `𝓔^{1,T}` and its geodesics. -/
  geodesics : FiniteEnergyGeodesics D
  /-- `J` is comparable with the distance. -/
  functionalJ : DarvasRubinstein D
  /-- The weighted Mabuchi energy on `𝓔^{1,T}`. -/
  mabuchi : ApostolovJubertLahdili D
  /-- The first variation of the weighted Mabuchi energy. -/
  firstVariation : FirstVariation D
  /-- The weighted Futaki identity. -/
  futaki : FutakiIdentity D
  /-- Existence is equivalent to coercivity. -/
  existence : JubertPan D
  /-- The slope of the ordinary Mabuchi energy. -/
  ordinarySlope : TheoremC D
  /-- The energy of a weight on the base of a test configuration. -/
  weightEnergyPush : LahdiliEnergy D
  /-- The curvature part of the weighted energy on the base of a test configuration. -/
  curvaturePush : LahdiliCurvature D
  /-- Unimodular triangulations of dilated simplices. -/
  triangulation : UnimodularTriangulation
  /-- Toroidal blowups. -/
  toroidalBlowups : ToroidalBlowups D
  /-- The number `M^NA` under base change. -/
  baseChange : BaseChangeNA D
  /-- Two models have a common refinement. -/
  commonRefinement : CommonRefinement E M
  /-- Convexity of potentials on dual complexes. -/
  leInterpolate : LeInterpolate D
  /-- Energy and Monge–Ampère measures on `M^NA`. -/
  energyMeasure : EnergyMeasure D
  /-- The non-Archimedean Calabi–Yau theorem. -/
  calabiYau : CalabiYauNet D
  /-- Continuity of its solution. -/
  calabiYauInverse : CalabiYauInverse D
  /-- The estimate for the twisted energy of Kähler potentials. -/
  twistEstimate : TwistEstimate D
  /-- Continuity along decreasing sequences. -/
  decreasingContinuity : DecreasingContinuity D
  /-- Strong convergence and integrals. -/
  strongIntegral : StrongIntegral D
  /-- Rays of finite slope have a non-Archimedean potential with the slope formula for mixed energies. -/
  finiteSlopeRays : FiniteSlopeRaysNet D
  /-- The volume of a degenerating family. -/
  volumeEstimate : VolumeEstimate D
  /-- The Chen–Tian formula. -/
  chenTian : ChenTian D
  /-- Continuity of the energies for the distance. -/
  energyContinuity : EnergyContinuity D
  /-- The ray of a test configuration before the energy is normalized. -/
  boundedRay : BoundedRay D
  /-- Maximal rays. -/
  maximalRays : MaximalRays D
  /-- The distance of ordered potentials. -/
  orderedDistance : OrderedDistance D
  /-- The bound for the supremum. -/
  supBound : SupBound D
  /-- Multiplier ideals of a ray with a given bound. -/
  coherentMultiplierIdeals : CoherentMultiplierIdeals D
  /-- Coherent ideals are closed. -/
  idealsClosed : IdealsClosed (E × ℂ) (ProdLine M)
  /-- Functorial principalization on a model. -/
  principalizationOn : PrincipalizationOn D
  /-- Regularization with multiplier ideals. -/
  regularization : Regularization E M
  /-- The Kähler current that is singular exactly on the non-Kähler locus. -/
  analyticCurrent : AnalyticCurrent E M
  /-- The non-Kähler locus under a modification. -/
  analyticLocusPullback : AnalyticLocusPullback E M
  /-- Classes with bounded potentials are nef. -/
  boundedNef : BoundedNef E M
  /-- The exceptional divisor of a composition of blowups. -/
  exceptionalDivisor : ExceptionalDivisor E M
  /-- The Monge–Ampère measure of an envelope. -/
  envelopeMass : EnvelopeMass D
  /-- The special Fujita approximation. -/
  specialFujita : SpecialFujita D

/-- The published results on the symmetry of extremal metrics that the corollary uses in addition. -/
structure CitedSymmetry (D : KahlerTorus E M r) : Prop where
  /-- Extremal metrics are invariant under a maximal torus. -/
  calabi : CalabiSymmetry D
  /-- Maximal tori are conjugate. -/
  conjugate : MaximalToriIsotopic D
  /-- The scalar curvature of an extremal metric is affine in the moment map. -/
  affine : ExtremalAffine D

end WeightedYTD
