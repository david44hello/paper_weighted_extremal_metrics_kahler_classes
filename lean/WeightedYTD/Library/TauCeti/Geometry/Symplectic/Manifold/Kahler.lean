/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.Kahler of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.TwoForm

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti.ComplexManifold
end TauCeti.ComplexManifold

/-!
# The Kähler condition on the real carrier

A smooth real two-form `ω` on a manifold is **Kähler** for a smooth almost complex structure `J`
when `ω` is closed, `ω` is compatible with `J` (invariant under `J` and positive on complex lines,
`TauCeti.SmoothTwoForm.Compatible`), and the Nijenhuis tensor of `J` vanishes. On a manifold
without boundary (`BoundarylessManifold I M`), the Newlander–Nirenberg theorem says that the last
condition makes `J` come from a complex atlas; the first two then say that the Hermitian metric
`g(u, v) = ω(u, J v)` of that complex structure has a closed fundamental form `ω`. The predicate
itself does not assume boundarylessness, and without it there need be no complex atlas: the
closed half-plane with its standard form and complex structure satisfies all three conditions,
but a boundary point has no neighbourhood homeomorphic to an open subset of `ℂ`. The predicate
is stated on the real carrier `SmoothTwoForm I M` with `TauCeti.SmoothForm.IsClosed`,
`TauCeti.SmoothTwoForm.Compatible` and `TauCeti.SmoothAlmostComplexStructure.nijenhuis`.

## Main declarations

* `TauCeti.SmoothTwoForm.IsKahler`: the Kähler condition on a two-form and an almost complex
  structure.
* `TauCeti.SmoothTwoForm.isKahler_iff`: it is the conjunction of the three conditions.
* `TauCeti.SmoothTwoForm.IsKahler.isSymplectic`: a Kähler form is symplectic.
* `TauCeti.SmoothTwoForm.isKahler_ofComplexManifold_iff`: on a complex manifold, a two-form is
  Kähler for the almost complex structure of the manifold exactly when it is closed and
  compatible, since that structure is integrable.
* `TauCeti.SmoothTwoForm.IsKahler.pullback`: Kähler pairs pull back along diffeomorphisms, possibly
  between manifolds with different models.
* `TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`: the pullback of a Kähler form
  along a holomorphic immersion of complex manifolds, in particular its restriction to a complex
  submanifold, is Kähler.
* `TauCeti.SymplecticForm.isKahler_constSmooth_iff`: a constant pair on a vector space is Kähler
  exactly when the underlying linear pair is compatible.
* `TauCeti.isKahler_constSmooth_stdSymplecticForm_product`: the flat Kähler structure
  `(ω₀, J₀)` on `W × W`, in particular on `ℝ²ⁿ = ℂⁿ`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Section 2.2.
-/

public section

open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- The **Kähler condition** on the real carrier: a closed real two-form compatible with a smooth
almost complex structure (invariant and positive on complex lines) whose Nijenhuis tensor
vanishes. When `M` has no boundary (`BoundarylessManifold I M`), the Newlander–Nirenberg theorem
makes `J` the almost complex structure of a complex manifold, on which the condition says that
`g(u, v) = ω(u, J v)` is a Kähler metric. Boundarylessness is not part of the predicate: on the
closed half-plane the standard form and complex structure satisfy all three conditions, but a
boundary point has no neighbourhood homeomorphic to an open subset of `ℂ`. -/
structure IsKahler (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop where
  /-- A Kähler form is closed. -/
  isClosed : form.IsClosed
  /-- A Kähler form is compatible with the almost complex structure. -/
  compatible : form.Compatible J
  /-- The almost complex structure of a Kähler pair is integrable: its Nijenhuis tensor vanishes. -/
  nijenhuis_eq_zero : J.nijenhuis = 0

/-- The Kähler condition is the conjunction of closedness, compatibility, and vanishing of the
Nijenhuis tensor. -/
theorem isKahler_iff :
    form.IsKahler J ↔ form.IsClosed ∧ form.Compatible J ∧ J.nijenhuis = 0 :=
  ⟨fun h ↦ ⟨h.isClosed, h.compatible, h.nijenhuis_eq_zero⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A Kähler form is fiberwise nondegenerate. -/
theorem IsKahler.isNondegenerate (h : form.IsKahler J) : form.IsNondegenerate :=
  h.compatible.isNondegenerate

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {σ : SmoothTwoForm I' N} {K : SmoothAlmostComplexStructure I' N}

end SmoothTwoForm

namespace SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M}

/-- On a complex manifold, whose almost complex structure is integrable, a real two-form is Kähler
exactly when it is closed and compatible with multiplication by `i`. -/
theorem isKahler_ofComplexManifold_iff :
    form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M) ↔
      form.IsClosed ∧ form.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
  rw [isKahler_iff, SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold, and_iff_left rfl]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {u : M' → M}

end SmoothTwoForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

end TauCeti

end
