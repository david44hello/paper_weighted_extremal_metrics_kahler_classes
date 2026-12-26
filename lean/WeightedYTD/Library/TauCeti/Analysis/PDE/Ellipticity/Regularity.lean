/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Ellipticity.Regularity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Topology.MetricSpace.Holder
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.Gradient
public import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Holder
import WeightedYTD.Library.TauCeti.Topology.MetricSpace.Holder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smoothness, Hölder, and Lipschitz regularity of elliptic coefficient fields

This file transfers regularity between the entries of a matrix coefficient field
`a : X → Matrix n n ℝ` and the attached continuous bilinear forms
`x ↦ TauCeti.PDE.matrixBilinearForm (a x)`, and records smoothness and support properties of
conormal pairings `y ↦ matrixBilinearForm (a y) η (∇ ψ y)`.

## Main declarations

* `TauCeti.PDE.contDiff_matrixBilinearForm_gradient`, `ContDiffOn.matrixBilinearForm_gradient`,
  `TauCeti.PDE.contDiffOn_matrixBilinearForm_apply`,
  `TauCeti.PDE.contDiff_matrixBilinearForm_apply`, and
  `TauCeti.PDE.tsupport_matrixBilinearForm_gradient_subset`: smoothness and support of pairings
  and conormal components of gradients.
* `TauCeti.PDE.holderOnWith_matrixBilinearForm_of_forall` and
  `TauCeti.PDE.exists_holderOnWith_matrixBilinearForm_of_contDiffOn`: Hölder entries give Hölder
  bilinear forms, and `C¹` entries give bilinear forms that are Hölder on compact sets.
* `TauCeti.PDE.holderOnWith_apply_apply_of_matrixBilinearForm`: conversely, the entries of a
  coefficient field with Hölder bilinear forms are Hölder with the same constant.
* `HolderOnWith.matrixBilinearForm_const_smul`: scaling the coefficient field by `c` scales the
  Hölder constant of its bilinear forms by `‖c‖`.
* `TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le`: entries with derivatives
  bounded by `B` on a convex set give a bilinear form that is Lipschitz there, with constant
  `∑ᵢⱼ B`.
* `TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_of_contDiffOn_of_norm_iteratedFDeriv_one_le`:
  the same for `C¹` entries, with the bound stated for `iteratedFDeriv ℝ 1`.
* `TauCeti.PDE.lipschitzWith_matrixBilinearForm_of_forall`,
  `TauCeti.PDE.locallyLipschitzOn_matrixBilinearForm_of_forall`, and
  `TauCeti.PDE.locallyLipschitzOn_matrixBilinearForm_of_contDiffOn`: Lipschitz and `C¹` entries
  give (locally) Lipschitz bilinear forms.
* `TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_apply_apply` and
  `TauCeti.PDE.lipschitzOnWith_apply_apply_of_matrixBilinearForm`: the pairings `⟪p, a(x) q⟫`
  and entries `a(x)ᵢⱼ` of a coefficient field with Lipschitz bilinear forms are Lipschitz.
* `TauCeti.PDE.UniformlyEllipticOn.norm_iteratedFDeriv_apply_apply_le_max`: the entries of a
  uniformly elliptic coefficient field with Lipschitz bilinear forms, and their first derivatives,
  are bounded, so a bound on their higher derivatives bounds the derivatives of every order.
* `TauCeti.PDE.lipschitzOnWith_inv_matrixBilinearForm_self`: for a uniformly elliptic coefficient
  field with Lipschitz bilinear forms, the reciprocal of `a(x)(w, w)` is Lipschitz.
-/

public section

namespace TauCeti

namespace PDE

open Matrix Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal

variable {n : Type*} [Fintype n]

/-- **Hölder entries give a Hölder bilinear form.** If every entry of a coefficient field `a` is
`α`-Hölder on `s` with constant `L i j`, then `x ↦ (η, ξ ↦ ηᵀ a(x) ξ)` is `α`-Hölder on `s` in the
operator norm, with constant `∑ᵢⱼ L i j`. -/
theorem holderOnWith_matrixBilinearForm_of_forall {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {α : ℝ≥0} {L : n → n → ℝ≥0}
    (ha : ∀ i j, HolderOnWith (L i j) α (fun x => a x i j) s) :
    HolderOnWith (∑ i, ∑ j, L i j) α (fun x => matrixBilinearForm (a x)) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm, ← matrixBilinearForm_sub]
  refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply, ← Real.dist_eq]
  exact (ha i j).dist_le hx hy

/-- The entries `x ↦ a(x)ᵢⱼ` of a coefficient field that is `α`-Hölder on `s` with constant `K` as
a bilinear form are `α`-Hölder on `s` with constant `K`. -/
theorem holderOnWith_apply_apply_of_matrixBilinearForm {X : Type*} [PseudoEMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {K α : ℝ≥0}
    (hK : HolderOnWith K α (fun x => matrixBilinearForm (a x)) s) (i j : n) :
    HolderOnWith K α (fun x => a x i j) s := by
  classical
  -- The entry is the form evaluated at the unit vectors `eᵢ` and `eⱼ`.
  have he : ∀ k : n, ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := fun k => by simp
  simpa only [matrixBilinearForm_apply, PiLp.ofLp_single, mulVec_single_one, single_one_dotProduct,
    col_apply] using (hK.clm_apply_of_norm_le_one (he i)).clm_apply_of_norm_le_one (he j)

/-- **Lipschitz entries give a Lipschitz bilinear form.** If every entry of a coefficient field `a`
is Lipschitz with constant `L i j`, then `x ↦ (η, ξ ↦ ηᵀ a(x) ξ)` is Lipschitz in the operator
norm, with constant `∑ᵢⱼ L i j`. -/
theorem lipschitzWith_matrixBilinearForm_of_forall {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix n n ℝ} {L : n → n → ℝ≥0}
    (ha : ∀ i j, LipschitzWith (L i j) fun x => a x i j) :
    LipschitzWith (∑ i, ∑ j, L i j) fun x => matrixBilinearForm (a x) :=
  holderWith_one.1 <| holderOnWith_univ.1 <| holderOnWith_matrixBilinearForm_of_forall fun i j =>
    holderOnWith_univ.2 ((ha i j).holderWith)

/-- **Locally Lipschitz entries give a locally Lipschitz bilinear form.** If every entry of a
coefficient field `a` is locally Lipschitz on a set `s`, then `x ↦ (η, ξ ↦ ηᵀ a(x) ξ)` is locally
Lipschitz on `s` in the operator norm. -/
theorem locallyLipschitzOn_matrixBilinearForm_of_forall {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} (ha : ∀ i j, LocallyLipschitzOn s fun x => a x i j) :
    LocallyLipschitzOn s fun x => matrixBilinearForm (a x) := by
  intro x hx
  -- Near `x` each entry is Lipschitz, and the operator norm is at most the sum of the entries.
  choose K t ht hKt using fun i j => ha i j hx
  refine ⟨∑ i, ∑ j, K i j, ⋂ i, ⋂ j, t i j,
    Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 (ht i), ?_⟩
  exact holderOnWith_one.1 (holderOnWith_matrixBilinearForm_of_forall fun i j =>
    ((hKt i j).mono (iInter_subset_of_subset i (iInter_subset _ j))).holderOnWith)

/-- The entries `x ↦ a(x)ᵢⱼ` of a coefficient field that is `K`-Lipschitz on `s` as a bilinear
form are `K`-Lipschitz on `s`. -/
theorem lipschitzOnWith_apply_apply_of_matrixBilinearForm {X : Type*} [PseudoEMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {K : ℝ≥0}
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s) (i j : n) :
    LipschitzOnWith K (fun x => a x i j) s :=
  holderOnWith_one.1 (holderOnWith_apply_apply_of_matrixBilinearForm (holderOnWith_one.2 hK) i j)

/-- The conormal component of a gradient, for a possibly variable coefficient field, is
supported where the function is. -/
theorem tsupport_matrixBilinearForm_gradient_subset {a : EuclideanSpace ℝ n → Matrix n n ℝ}
    (ψ : EuclideanSpace ℝ n → ℝ) (η : EuclideanSpace ℝ n) :
    tsupport (fun y => matrixBilinearForm (a y) η (∇ ψ y)) ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by_contra fun hxψ => hx (by
    simp [gradient_of_notMem_tsupport hxψ])) (isClosed_tsupport ψ)

end PDE

end TauCeti
