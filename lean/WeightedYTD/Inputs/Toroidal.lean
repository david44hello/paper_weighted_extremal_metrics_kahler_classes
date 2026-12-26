/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Reduction
public import WeightedYTD.Inputs.Triangulation

/-!
# The toroidal blowup of a base change

Toroidal modifications: when the exponents of a monomial ideal subdivide the cones of the toroidal space that belongs
to the base change `τ = ζ^d` into regular cones with generators of height one, then the normalized blowup of the ideal
on the normalized fibre product is smooth, and its central fibre is reduced with simple normal crossings. The lattice
of the cone at a point is the group of the loops that lift to closed loops of the covering. The normalized blowup is
given by its universal property. Relative ampleness of `-F`, where `F` is the divisor of the pulled-back ideal, is
stated by its definition: finitely many sections of a multiple separate the tangent vectors in the kernel of the
differential. That a unimodular subdivision of the orthant has the required property is proved in
`Derived.ToroidalLattice` and `Derived.ToroidalFan`, and the form of `Published.SemistableReduction` is derived in
`Derived.SemistableModel`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

variable (E M) in
/-- A smooth compactified Kähler model of `M × ℙ¹` that dominates the product and is the product away from the
fibre over `0`, with simple normal crossing support of the central fibre. This is `SncModel` without the action
of `ℂ^*`. -/
structure SncSpace where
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

namespace SncSpace

attribute [instance] SncSpace.top SncSpace.charted SncSpace.manifold SncSpace.t2 SncSpace.compact SncSpace.fin
  SncSpace.dec

variable (Z : SncSpace E M)

/-- The point lies in the central fibre. -/
def Central (y : Z.Y) : Prop := Z.base y = ((0 : ℂ) : OnePoint ℂ)

/-- The local equation `z_i` of the component `E_i` near the central point `y`, and `1` if `y` is not on `E_i`. -/
def localEqn (y : Z.Y) (i : Z.ι) (p : Z.Y) : ℂ :=
  open scoped Classical in if y ∈ Z.comp i then Z.eqn y i (Z.chart y p - Z.chart y y) else 1

/-- The monomial `∏ z_i ^ (a i)` near the central point `y`. -/
def monomial (a : Z.ι → ℕ) (y p : Z.Y) : ℂ := ∏ i, Z.localEqn y i p ^ a i

/-- The model with a given lift of the action of `ℂ^*`. -/
def toModel (σ : ℂ → Z.Y → Z.Y)
    (h1 : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E × ℂ)) 𝓘(ℂ, E × ℂ) ∞ fun p : ℂ × Z.Y => σ p.1 p.2)
    (h2 : ∀ s x l, σ s (Z.point x l) = Z.point x (Complex.exp (-s) * l)) : SncModel E M :=
  { Z with scale := σ, scale_holomorphic := h1, scale_point := h2 }

end SncSpace

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The loop `γ` in the chart at `y`, off the central fibre, turns `z i` times around each component `E_i` through
`y`. -/
structure IsWindingLoop (y : 𝒴.Y) (z : 𝒴.ι → ℤ) (γ : ℝ → 𝒴.Y) : Prop where
  continuous : Continuous γ
  closed : γ 1 = γ 0
  mem_source : ∀ t, γ t ∈ (𝒴.chart y).source
  not_central : ∀ t, ¬𝒴.Central (γ t)
  turn : ∀ i, y ∈ 𝒴.comp i → ∀ t : ℝ,
    𝒴.localEqn y i (γ t) = Complex.exp (2 * Real.pi * Complex.I * z i * t) * 𝒴.localEqn y i (γ 0)

/-- The lattice at the central point `y` of the covering `ζ^d = τ` of the space without its central fibre: the
winding vectors of the loops near `y` that lift to closed loops. This is the fundamental group of a component of the
covering near `y`, as a subgroup of the fundamental group `ℤ^I` of the complement of the components through `y`. -/
def coverLattice (d : ℕ) (y : 𝒴.Y) : Set (𝒴.ι → ℤ) :=
  {z | (∀ i, y ∉ 𝒴.comp i → z i = 0) ∧ ∃ (γ : ℝ → 𝒴.Y) (ζ : ℝ → ℂ), 𝒴.IsWindingLoop y z γ ∧ Continuous ζ ∧
    ζ 1 = ζ 0 ∧ ∀ t, 𝒴.base (γ t) = ((ζ t ^ d : ℂ) : OnePoint ℂ)}

/-- The part of the cone of the stratum of `y` on which the exponent `a j` has the least pairing. -/
def faceCone {m : ℕ} (a : Fin m → 𝒴.ι → ℕ) (y : 𝒴.Y) (j : Fin m) : Set (𝒴.ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, y ∉ 𝒴.comp i → x i = 0) ∧
    ∀ j', ∑ i, (a j i : ℝ) * x i ≤ ∑ i, (a j' i : ℝ) * x i}

/-- The domains of linearity of the function `x ↦ min_j ∑ a_j x` subdivide the cone of every stratum into regular
cones for the lattice of the covering `ζ^d = τ`: each cone is generated by linearly independent vectors `u k` that
generate the lattice in their span, and the map to the cone of the base sends each `u k` to the generator, that is
`∑ b_i (u k)_i = d`. -/
structure IsRegularSubdivision (d : ℕ) {m : ℕ} (a : Fin m → 𝒴.ι → ℕ) : Prop where
  one_le : 1 ≤ m
  regular : ∀ y, 𝒴.Central y → ∀ j, ∃ (n : ℕ) (u : Fin n → 𝒴.ι → ℕ),
    LinearIndependent ℝ (fun (k : Fin n) (i : 𝒴.ι) => (u k i : ℝ)) ∧
    𝒴.faceCone a y j = {x | ∃ t : Fin n → ℝ, (∀ k, 0 ≤ t k) ∧ ∀ i, x i = ∑ k, t k * u k i} ∧
    (∀ k, (fun i => (u k i : ℤ)) ∈ 𝒴.coverLattice d y) ∧
    (∀ z ∈ 𝒴.coverLattice d y,
      (fun i => (z i : ℝ)) ∈ Submodule.span ℝ (Set.range fun (k : Fin n) (i : 𝒴.ι) => (u k i : ℝ)) →
        z ∈ Submodule.span ℤ (Set.range fun (k : Fin n) (i : 𝒴.ι) => (u k i : ℤ))) ∧
    ∀ k, ∑ i, 𝒴.mult i * u k i = d

end SncModel

variable {D : KahlerTorus E M r}

/-- The manifold `Z` with the map `f` is the normalized blowup of the ideal generated by the monomials with the
exponents `a j` on the normalization of the base change `τ = ζ^d` of `𝒳`: the pulled-back ideal is principal,
and a holomorphic map from a manifold to `𝒳` with a compatible function `ζ` and with this property lifts, if the points off
the central fibre are dense. At infinity `ζ` is only asked to be continuous, its reciprocal is holomorphic by the theorem
of Radó. -/
structure IsNormalizedBlowup (𝒳 : Test D) (d : ℕ) {J : Type} (a : J → 𝒳.ι → ℕ) (Z : SncSpace E M)
    (f : Z.Y → 𝒳.Y) : Prop where
  holomorphic : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ f
  point : ∀ x l, f (Z.point x l) = 𝒳.point x (l ^ d)
  principal : ∀ z, Z.Central z → IsPrincipalAt (F := E × ℂ) 𝒳.toSncModel a f z
  universal : ∀ {F W : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ∞ W] (h : W → 𝒳.Y)
    (ζ : W → OnePoint ℂ), ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E × ℂ) ∞ h → Continuous ζ →
    (∀ w, ζ w ≠ OnePoint.infty →
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (fun p => coordZero (ζ p)) w ∧
        𝒳.base (h w) = ((coordZero (ζ w) ^ d : ℂ) : OnePoint ℂ)) →
    (∀ w, ζ w = OnePoint.infty → 𝒳.base (h w) = OnePoint.infty) →
    Dense {w | ¬𝒳.Central (h w)} →
    (∀ w, 𝒳.Central (h w) → IsPrincipalAt (F := F) 𝒳.toSncModel a h w) →
      ∃ H : W → Z.Y, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E × ℂ) ∞ H ∧ (∀ w, f (H w) = h w) ∧
        ∀ w, Z.base (H w) = ζ w

/-- The line bundle of the divisor `-∑ e_k E_k` on `Z` is relatively ample for the map `f`: for some `N ≥ 1`
there are, over a neighbourhood of each point below, finitely many sections of the `N`-th power without common
zeros whose ratios separate the tangent vectors in the kernel of `df`. For a proper map this is the usual
definition, because the map to the projective space over the base is then finite. A section is a holomorphic function `s = u ∏ z_k ^ (N e_k)`. -/
def IsRelativelyAmple (Z 𝒴 : SncModel E M) (f : Z.Y → 𝒴.Y) (e : Z.ι → ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ y : 𝒴.Y, ∃ U ∈ 𝓝 y, ∃ (m : ℕ) (s : Fin m → Z.Y → ℂ), ∀ z, f z ∈ U →
    ∃ (j₀ : Fin m) (u : Fin m → Z.Y → ℂ), (∀ j, IsHolomorphicNear (F := E × ℂ) (u j) z) ∧ u j₀ z ≠ 0 ∧
      (∀ j, ∀ᶠ p in 𝓝 z, s j p = u j p * Z.monomial (fun k => N * e k) z p) ∧
      ∀ w : E × ℂ, w ≠ 0 → (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) f z w : E × ℂ) = 0 →
        ∃ j, (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun p => u j p / u j₀ p) z w : ℂ) ≠ 0

/-- Relative ampleness as in `IsRelativelyAmple` for a space without the action of `ℂ^*`. -/
def SncSpace.IsRelativelyAmple (Z : SncSpace E M) (𝒴 : SncModel E M) (f : Z.Y → 𝒴.Y) (e : Z.ι → ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ y : 𝒴.Y, ∃ U ∈ 𝓝 y, ∃ (m : ℕ) (s : Fin m → Z.Y → ℂ), ∀ z, f z ∈ U →
    ∃ (j₀ : Fin m) (u : Fin m → Z.Y → ℂ), (∀ j, IsHolomorphicNear (F := E × ℂ) (u j) z) ∧ u j₀ z ≠ 0 ∧
      (∀ j, ∀ᶠ p in 𝓝 z, s j p = u j p * Z.monomial (fun k => N * e k) z p) ∧
      ∀ w : E × ℂ, w ≠ 0 → (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) f z w : E × ℂ) = 0 →
        ∃ j, (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) (fun p => u j p / u j₀ p) z w : ℂ) ≠ 0

/-- The normalized blowup of the ideal of the monomials with the exponents `a j` on the normalization of the base
change of degree `d` of a test configuration, when it is smooth with reduced central fibre. -/
structure ToroidalBlowup (𝒳 : Test D) (d : ℕ) {m : ℕ} (a : Fin m → 𝒳.ι → ℕ) where
  /-- The new space. -/
  Z : SncSpace E M
  reduced : ∀ i, Z.mult i = 1
  /-- The map to the old total space over `τ = ζ^d`. -/
  f : Z.Y → 𝒳.Y
  isBlowup : IsNormalizedBlowup 𝒳 d a Z f
  /-- The orders of the pulled-back components `E_i` along the components of the new central fibre. -/
  ord : 𝒳.ι → Z.ι → ℕ
  f_monomial : ∀ z, Z.Central z → ∀ i, ∃ u : Z.Y → ℂ, IsHolomorphicNear (F := E × ℂ) u z ∧ u z ≠ 0 ∧
    ∀ᶠ p in 𝓝 z, 𝒳.localEqn (f z) i (f p) = u p * Z.monomial (ord i) z p
  /-- The divisor `F` of the pulled-back ideal: the least order of a generator. -/
  relatively_ample : Z.IsRelativelyAmple 𝒳.toSncModel f fun k => sInf (Set.range fun j => ∑ i, a j i * ord i k)

namespace ToroidalBlowup

variable {𝒳 : Test D} {d m : ℕ} {a : Fin m → 𝒳.ι → ℕ} (S : ToroidalBlowup 𝒳 d a)

/-- The coefficients of the divisor `F` of the pulled-back ideal. -/
def e (k : S.Z.ι) : ℕ := sInf (Set.range fun j => ∑ i, a j i * S.ord i k)

theorem f_contMDiff_real : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ S.f := by
  simpa only [modelWithCornersSelf_restrictScalars] using S.isBlowup.holomorphic.restrictScalars ℝ

end ToroidalBlowup

namespace Published

variable [T2Space M]

/-- **Toroidal modifications.** Enokizono–Hashizume, *Semistable reduction for complex analytic spaces*: the
normalization of the base change is toroidal, and the lattice of its cone at a point is the fundamental group of the
covering near this point, Proposition 2.25 with its proof. A subdivision of the cones belongs to a toroidal
modification, Lemma 2.14. The divisor of a function that is good for the subdivision is relatively ample, proof of
Lemma 2.18. The modification is semistable when the cones are regular and the generators have height one, Lemma 2.21.
The subdivision into the domains of linearity of the function `min_j ∑ a_j x` belongs to the normalized blowup of the
ideal of the monomials with the exponents `a j`: Cobo Pablos–González Pérez, *Arithmetic motivic Poincaré series of
toric varieties*, Notation 3.2 and the text before Definition 3.3, also over toric varieties that are not normal, and
Molcho–Pandharipande–Schmitt, *The Hodge bundle, the universal 0-section, and the log Chow ring of the moduli space of
curves*, Section 4.5, "Log blow-ups". The normalization of an algebraic variety is also its analytic normalization,
Kuhlmann, *Die Normalisierung komplexer Räume*, Satz 4. The universal property of the normalized blowup: Pham–Teissier,
*Lipschitz fractions of a complex analytic algebra and Zariski saturation*, Section 0.1 and Proposition 0.3. The new
space is a Kähler manifold, because the map to the compact Kähler space below is projective: Fujiki, *Closedness of the
Douady spaces of compact Kähler spaces*, Lemma 4.4. Near a point the normalized blowup of the
ideal on a branch has the charts of the toric subdivision: Illusie–Kato–Nakayama, *Quasi-unipotent logarithmic
Riemann–Hilbert correspondences*, Definition 6.1.1, for the saturated blowup of the analytic toric model, and
Cox–Little–Schenck, *Toric varieties*, Proposition 1.3.8, with Kuhlmann for the normalization. No component of the new
central fibre meets itself: Enokizono–Hashizume, Lemma 2.31 (2) to (4), over a disc for the normalized base change, and
the proof of Lemma 2.14 for the subdivision. One power of the line bundle is relatively ample over the compact space
below, Definition 2.1 there. The statement combines these results, no single source states it as a whole. Nothing is said about the actions of `ℂ^*` and of the torus, these are lifted in
`Derived.Scale` and `Proofs.TorusLift`. -/
def ToroidalBlowups (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (d m : ℕ) (a : Fin m → 𝒳.ι → ℕ), 1 ≤ d → 𝒳.toSncModel.IsRegularSubdivision d a →
    Nonempty (ToroidalBlowup 𝒳 d a)

/-- **Toroidal modifications for a unimodular subdivision of the orthant.** This is derived from `ToroidalBlowups` in
`Derived.ToroidalFan`, it is not a hypothesis of the main theorem. -/
def ToroidalReduction (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (d m : ℕ) (a : Fin m → 𝒳.ι → ℕ), 1 ≤ d → IsUnimodularFan 𝒳.mult d a →
    Nonempty (ToroidalBlowup 𝒳 d a)

/-- **The number `M^NA` under base change.** Sjöström Dyrefelt, Lemma 3.16 and the computation for the
semistable model after it: `M^NA` is multiplied by the degree of the base change. Here `K_Z` is represented by
`-Ric(Ω')/(2π)` for any Kähler form `Ω'` on `Z`, and the class on `Z` is the pullback of the class of `Ω`. -/
def BaseChangeNA (D : KahlerTorus E M r) : Prop :=
  ∀ (𝒳 : Test D) (d m : ℕ) (a : Fin m → 𝒳.ι → ℕ) (S : ToroidalBlowup 𝒳 d a), 1 ≤ d →
    ∀ (θ : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒳.Y),
    𝒳.IsDivisorForm θ (fun i => 1 - (𝒳.mult i : ℝ)) →
      ∀ (Ω' : SmoothTwoForm 𝓘(ℝ, E × ℂ) S.Z.Y) (hΩ' : Ω'.IsKahlerForm (E × ℂ)),
        4 * Real.pi * ((finrank ℂ E).factorial : ℝ)⁻¹ *
            intMixed (SmoothForm.mpullback S.f S.f_contMDiff_real 𝒳.Ω)
              (-(2 * Real.pi)⁻¹ • hΩ'.ricciForm) +
          8 * Real.pi * intDiv D.ω₀ (fun _ => 1) +
          D.scalAverage * intDiv (SmoothForm.mpullback S.f S.f_contMDiff_real 𝒳.Ω) (fun _ => 1) =
        d * 𝒳.mabuchiNA θ

end Published

end WeightedYTD
