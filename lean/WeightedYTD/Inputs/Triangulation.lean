/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# Unimodular triangulations of dilated simplices

The theorem of Knudsen, Mumford and Waterman for the simplex `{x ≥ 0, ∑ b_i x_i = d}`, and the condition on the
exponents of a monomial ideal that follows from it.
-/

@[expose] public section

open Finset

namespace WeightedYTD

/-- The monomials with the exponents `a j` subdivide the orthant into unimodular cones: the cone on which `a j`
has the least pairing is spanned by vectors `v k` with `∑ b_i (v k)_i = d` that generate the lattice of the
integral points `z` for which `d` divides `∑ b_i z_i`. -/
def IsUnimodularFan {ι : Type} [Fintype ι] (b : ι → ℕ) (d : ℕ) {m : ℕ} (a : Fin m → ι → ℕ) : Prop :=
  1 ≤ m ∧ ∀ j, ∃ v : ι → ι → ℕ, (∀ k, ∑ i, b i * v k i = d) ∧
    (∀ z : ι → ℤ, (d : ℤ) ∣ ∑ i, (b i : ℤ) * z i →
      z ∈ Submodule.span ℤ (Set.range fun k i => (v k i : ℤ))) ∧
    ∀ x : ι → ℝ, ((∀ i, 0 ≤ x i) ∧ ∀ j', ∑ i, (a j i : ℝ) * x i ≤ ∑ i, (a j' i : ℝ) * x i) ↔
      ∃ t : ι → ℝ, (∀ k, 0 ≤ t k) ∧ ∀ i, x i = ∑ k, t k * v k i

/-- **The theorem of Knudsen, Mumford and Waterman.** Haase–Paffenholz–Piechnik–Santos, *Existence of unimodular
triangulations — positive results*, Theorem 4.5: some dilation of a lattice polytope has a regular unimodular
triangulation. A subdivision is regular if its cells are the domains of linearity of a piecewise linear function
that is convex, here concave, after a change of sign. The theorem is applied to the simplex
`{x ≥ 0, ∑ b_i x_i = d₀}` with integral vertices, in the lattice of the integral points of its hyperplane. The
function is the least of the linear functions `ℓ j`, and the `j`-th cell has the vertices `v k`, whose differences
generate the integral vectors with `∑ b_i z_i = 0`. -/
def UnimodularTriangulation : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (b : ι → ℕ) (d₀ : ℕ), (∀ i, 0 < b i) → 1 ≤ d₀ → (∀ i, b i ∣ d₀) →
    ∃ (c m : ℕ) (ℓ : Fin m → ι → ℝ), 1 ≤ c ∧ 1 ≤ m ∧ ∀ j, ∃ v : ι → ι → ℕ,
      (∀ k, ∑ i, b i * v k i = c * d₀) ∧
      (∀ z : ι → ℤ, ∑ i, (b i : ℤ) * z i = 0 →
        z ∈ Submodule.span ℤ {w | ∃ k k', w = fun i => (v k i : ℤ) - v k' i}) ∧
      {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, (b i : ℝ) * x i = c * d₀ ∧
          ∀ j', ∑ i, ℓ j i * x i ≤ ∑ i, ℓ j' i * x i} =
        convexHull ℝ (Set.range fun k i => (v k i : ℝ))

end WeightedYTD
