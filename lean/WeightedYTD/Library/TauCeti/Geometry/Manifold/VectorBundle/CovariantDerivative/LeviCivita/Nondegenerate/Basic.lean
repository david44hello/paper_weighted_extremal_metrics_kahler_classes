/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Levi-Civita connections of nondegenerate metrics

Let `g` be a field of symmetric nondegenerate bilinear forms of class `C^k` on the tangent bundle
of `M`, as bundled by `TauCeti.Manifold.ContMDiffNondegenerateMetric`; no positivity is assumed, so
this covers pseudo-Riemannian metrics of every signature. This file states what it means for a
covariant derivative `∇` on `TM` to be compatible with `g`,

`X (g (Y, Z)) = g (∇_X Y, Z) + g (Y, ∇_X Z)`,

and to be a Levi-Civita connection of `g`, that is, torsion free and compatible with `g`.

The Koszul formula

`2 g (∇_X Y, Z) = X g(Y, Z) + Y g(Z, X) - Z g(X, Y) + g([X, Y], Z) - g([X, Z], Y) - g([Y, Z], X)`

holds for every torsion-free covariant derivative compatible with `g`, and conversely characterizes
them. Since `g` is nondegenerate, a tangent vector is determined by its pairings with differentiable
vector fields, so the Koszul formula determines `∇_X Y` for every `Y` differentiable at the base
point: a torsion-free connection compatible with a nondegenerate metric is unique on differentiable
vector fields. This is the uniqueness half of the fundamental theorem of pseudo-Riemannian
geometry.

In the first part of the file, the Koszul formula, its characterization of torsion-free compatible
connections and the uniqueness theorem hold at every regularity `k` of `g` and on manifolds
modelled on any real normed space; only the tensoriality lemmas for the Koszul expression need
`k ≠ 0` and a complete model. Torsion-freeness is then the Lie-bracket condition
`CovariantDerivative.IsTorsionFree`, `∇_X Y - ∇_Y X = [X, Y]`, since Mathlib's torsion tensor
assumes a finite-dimensional model, and nondegeneracy is injectivity of `g` into the continuous
dual: no continuous inverse is needed, so uniqueness also holds for weak metrics on Banach
manifolds, for which existence of a compatible torsion-free connection does not follow from
nondegeneracy alone. The second part
specializes to smooth metrics on finite-dimensional manifolds, where a Levi-Civita connection is
a compatible connection whose torsion tensor vanishes.

For the metric of a Riemannian bundle instance, these notions agree with Mathlib's
`CovariantDerivative.IsMetricCompatible` and `CovariantDerivative.IsLeviCivitaConnection`, and
Mathlib's `CovariantDerivative.leviCivitaConnection` is a Levi-Civita connection of
the nondegenerate metric obtained from the bundled Riemannian metric.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul`: the Koszul expression of `g`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible`: compatibility of a covariant
  derivative on `TM` with `g`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.two_apply_eq_koszul` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_and_isTorsionFree_iff`: the
  Koszul formula for a torsion-free connection compatible with a metric of any regularity on a
  manifold modelled on any normed space, and its characterization of such connections.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique`: two torsion-free
  connections compatible with a metric of any regularity, strong or weak, agree on vector fields
  differentiable at the base point.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero`
  characterizes compatibility with `g` as the vanishing of the covariant derivative `∇g` of `g`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection`: a torsion-free covariant
  derivative compatible with `g`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.two_apply_eq_koszul` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff`: the Koszul formula,
  and its characterization of the Levi-Civita connections of a smooth metric on a
  finite-dimensional manifold.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.uniqueness` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.difference_eq_zero`:
  uniqueness of the Levi-Civita connection of `g` on differentiable vector fields.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner`:
  for a metric given by a Riemannian bundle instance, the comparison with
  `CovariantDerivative.IsLeviCivitaConnection`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3, Thm. 11.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Thm. 5.10.
* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.3: the Koszul formula on Banach manifolds and the representability
  condition for weak metrics.
* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`: the
  `injective_inner_mdifferentiableAt_vectorField`, `IsLeviCivitaConnection.apply_eq_extend`, and
  `IsLeviCivitaConnection.uniqueness` arguments adapted here, with the inner product replaced by
  `g` and positivity by nondegeneracy.
* `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic`: the
  positive-definite Koszul development generalized here to `g`.
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

section AnyRegularity

variable {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-! ### Nondegeneracy along differentiable vector fields -/

/-! ### The Koszul expression -/

/-! ### Tensoriality of the Koszul expression -/

/-! ### Compatibility with the metric -/

/-- A covariant derivative `∇` on the tangent bundle is compatible with the nondegenerate metric
`g` when `v (g(Y, Z)) = g(∇_v Y, Z) + g(Y, ∇_v Z)` for every tangent vector `v` at `x` and all
vector fields `Y`, `Z` differentiable at `x`. -/
def IsMetricCompatible (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ ⦃x : M⦄ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v = g x (cov Y x v) (Z x) + g x (Y x) (cov Z x v)

variable {g}

/-- The product rule satisfied by a covariant derivative compatible with a nondegenerate metric. -/
theorem IsMetricCompatible.mvfderiv_eq (h : g.IsMetricCompatible cov) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v = g x (cov Y x v) (Z x) + g x (Y x) (cov Z x v) :=
  h hY hZ v

/-- Compatibility with a nondegenerate metric may be tested along differentiable vector fields
`X` rather than along arbitrary tangent vectors. -/
theorem isMetricCompatible_iff :
    g.IsMetricCompatible cov ↔ ∀ ⦃x : M⦄ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
        g x (cov Y x (X x)) (Z x) + g x (Y x) (cov Z x (X x)) := by
  refine ⟨fun h _ X _ _ _ hY hZ ↦ h.mvfderiv_eq hY hZ (X _), fun h x Y Z hY hZ v ↦ ?_⟩
  simpa only [extend_apply_self] using h (mdifferentiableAt_extend I E v) hY hZ

/-- For a metric whose pairing is the inner product of a Riemannian bundle instance,
compatibility with the metric is Mathlib's `CovariantDerivative.IsMetricCompatible`. -/
theorem isMetricCompatible_iff_of_apply_eq_inner [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), g x v w = inner ℝ v w) :
    g.IsMetricCompatible cov ↔ cov.IsMetricCompatible (M := M) (V := TangentSpace I) := by
  simp only [isMetricCompatible_iff, CovariantDerivative.isMetricCompatible_iff, hg]

/-! ### The Koszul formula and uniqueness at every regularity -/

end AnyRegularity

section Smooth

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-! ### Levi-Civita connections -/

variable [FiniteDimensional ℝ E]

variable (g) in
/-- A covariant derivative on the tangent bundle is a **Levi-Civita connection** of the
nondegenerate metric `g` when it is torsion free and compatible with `g`. -/
structure IsLeviCivitaConnection (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    Prop where
  /-- A Levi-Civita connection is compatible with the metric. -/
  isMetricCompatible : g.IsMetricCompatible cov
  /-- A Levi-Civita connection is torsion free. -/
  torsion : cov.torsion = 0

/-! ### The positive-definite specialization -/

/-- For a metric whose pairing is the inner product of a Riemannian bundle instance, its
Levi-Civita connections are those of Mathlib's `CovariantDerivative.IsLeviCivitaConnection`. -/
theorem isLeviCivitaConnection_iff_of_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), g x v w = inner ℝ v w) :
    g.IsLeviCivitaConnection cov ↔ cov.IsLeviCivitaConnection :=
  ⟨fun h ↦ ⟨(isMetricCompatible_iff_of_apply_eq_inner hg).mp h.isMetricCompatible, h.torsion⟩,
    fun h ↦ ⟨(isMetricCompatible_iff_of_apply_eq_inner hg).mpr h.isMetricCompatible, h.torsion⟩⟩

variable (I M) in
/-- Mathlib's Levi-Civita connection of a smooth Riemannian manifold is a Levi-Civita connection of
its metric, viewed as a nondegenerate metric. -/
theorem isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (ofRiemannianBundle I M).IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection I M) :=
  (isLeviCivitaConnection_iff_of_apply_eq_inner (ofRiemannianBundle_apply I M)).mpr
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)

end Smooth

end TauCeti.Manifold.ContMDiffNondegenerateMetric
