/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DeRham.Wedge of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import Mathlib.LinearAlgebra.Isomorphisms
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The wedge product on de Rham cohomology

By the Leibniz rule `d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • φ ∧ dψ`, the wedge of two closed smooth
real-valued forms is closed, and the wedge of an exact form with a closed form, in either order,
is exact. Hence the wedge descends to a bilinear map
`H^k_dR(M) → H^l_dR(M) → H^(k+l)_dR(M)` on de Rham cohomology, characterized by
`[φ] ∧ [ψ] = [φ ∧ ψ]` on classes of closed forms.

The wedge of two forms is supported in the support of each factor, so it is compactly supported
as soon as either factor is. The same Leibniz argument then shows that the wedge of a closed form
with a compactly supported closed form is compactly supported and closed, and is the exterior
derivative of a compactly supported form as soon as either factor is exact (compactly supported
exact, for the second factor). Hence the wedge also descends to a bilinear map
`H^k_dR(M) → H^l_c(M) → H^(k+l)_c(M)` into compactly supported de Rham cohomology. Followed by
integration, this gives the Poincaré pairing.

The construction applies to manifolds of class `C²` with corners and does not require finite
dimensionality, separation, or completeness of the model space.

## Main declarations

* `TauCeti.SmoothForm.wedge_mem_closedForms`: the wedge of closed forms is closed.
* `TauCeti.SmoothForm.wedge_mpullback_fst_snd_mem_closedForms`: in particular so is the wedge of
  closed forms pulled back from the two factors of a product.
* `TauCeti.SmoothForm.wedgePow_mem_closedForms`: so is every wedge power of a closed form.
* `TauCeti.SmoothForm.wedgePow_sub_wedgePow_mem_exactForms`: wedge powers of cohomologous closed
  forms are cohomologous.
* `TauCeti.SmoothForm.wedge_mem_exactForms_of_left_mem`,
  `TauCeti.SmoothForm.wedge_mem_exactForms_of_right_mem`: the wedge of an exact form with a
  closed form, in either order, is exact.
* `TauCeti.deRhamCohomology.wedge`: the wedge product on de Rham cohomology.
* `TauCeti.deRhamCohomology.wedge_mk`: its value on classes of closed forms.
* `TauCeti.SmoothForm.wedge_mem_compactlySupportedForms`,
  `TauCeti.SmoothForm.wedge_mem_compactlySupportedForms_of_left_mem`: the wedge with a compactly
  supported form, in either order, is compactly supported.
* `TauCeti.SmoothForm.wedge_mem_compactlySupportedClosedForms`,
  `TauCeti.SmoothForm.wedge_mem_exactCompactlySupportedForms_of_left_mem`,
  `TauCeti.SmoothForm.wedge_mem_exactCompactlySupportedForms_of_right_mem`: the compactly
  supported analogues.
* `TauCeti.compactlySupportedDeRhamCohomology.wedge`: the wedge of a de Rham class with a
  compactly supported class, with its value on classes
  `TauCeti.compactlySupportedDeRhamCohomology.wedge_mk`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {k l : ℕ}

namespace SmoothForm

/-- A smooth form which, up to the identification of degrees `n = m + 1`, is the exterior
derivative of a smooth `m`-form `β` has every degree-indexed property that `dβ` has. -/
private theorem of_apply_eq_mextDeriv {n m : ℕ} (h : n = m + 1) {φ : SmoothForm I M ℝ n}
    (β : SmoothForm I M ℝ m)
    (hφ : ∀ x (v : Fin (m + 1) → TangentSpace I x), φ.val x (v ∘ Fin.cast h) = mextDeriv β.val x v)
    (P : (n : ℕ) → SmoothForm I M ℝ n → Prop) (hβ : P (m + 1) (mextDerivₗ I m β)) : P n φ := by
  subst h
  suffices hφβ : φ = mextDerivₗ I m β from hφβ ▸ hβ
  refine Subtype.ext (funext fun x ↦ ?_)
  ext v
  simpa [Fin.cast_eq_self] using hφ x v

/-- A smooth form is exact when, up to the identification of degrees `n = m + 1`, it is the
exterior derivative of a smooth `m`-form. -/
private theorem mem_exactForms_of_apply_eq {n m : ℕ} (h : n = m + 1) {φ : SmoothForm I M ℝ n}
    (β : SmoothForm I M ℝ m)
    (hφ : ∀ x (v : Fin (m + 1) → TangentSpace I x), φ.val x (v ∘ Fin.cast h) = mextDeriv β.val x v)
        :
    φ ∈ exactForms I M n :=
  of_apply_eq_mextDeriv h β hφ (fun n φ ↦ φ ∈ exactForms I M n)
    (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ β)

/-- The Leibniz rule with a closed left factor: `d (φ ∧ β) = (-1) ^ k • φ ∧ dβ`.

The right-hand side is a `(k + (l + 1))`-form while the left-hand side is a `(k + l + 1)`-form,
so its argument is reindexed along the associativity equality `k + (l + 1) = k + l + 1`, as in
`mextDeriv_wedge`. -/
private theorem mextDeriv_wedge_of_left_closed {φ : SmoothForm I M ℝ k}
    (hφ : mextDeriv φ.val = 0) (β : SmoothForm I M ℝ l) (x : M)
    (v : Fin (k + l + 1) → TangentSpace I x) :
    mextDeriv (RoughForm.wedge φ.val β.val) x v =
      (-1 : ℝ) ^ k • RoughForm.wedge φ.val (mextDeriv β.val) x
        (v ∘ Fin.cast (Nat.add_assoc k l 1).symm) := by
  have h := mextDeriv_wedge_apply φ β x v
  rw [hφ] at h
  simpa using h

/-- The wedge of two closed smooth forms is closed. -/
theorem wedge_mem_closedForms {φ : SmoothForm I M ℝ k} {ψ : SmoothForm I M ℝ l}
    (hφ : φ ∈ closedForms I M k) (hψ : ψ ∈ closedForms I M l) :
    wedge φ ψ ∈ closedForms I M (k + l) := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero] at hφ hψ ⊢
  rw [mextDerivₗ_wedge, hφ, hψ]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- Every wedge power of a closed smooth form is closed. -/
theorem wedgePow_mem_closedForms {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    ∀ m, φ.wedgePow m ∈ closedForms I M (k * m)
  | 0 => by
    -- The empty power is the constant function `1`, whose differential vanishes.
    rw [mem_closedForms, wedgePow_zero]
    funext x
    simp
  | m + 1 => by
    rw [wedgePow_succ]
    exact wedge_mem_closedForms (wedgePow_mem_closedForms hφ m) hφ

/-- The wedge of an exact smooth form with a closed smooth form is exact. -/
theorem wedge_mem_exactForms_of_left_mem {φ : SmoothForm I M ℝ k} {ψ : SmoothForm I M ℝ l}
    (hφ : φ ∈ exactForms I M k) (hψ : ψ ∈ closedForms I M l) :
    wedge φ ψ ∈ exactForms I M (k + l) := by
  cases k with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ, LinearMap.map_zero₂]
    exact zero_mem _
  | succ k =>
    rw [exactForms_succ, LinearMap.mem_range] at hφ
    obtain ⟨α, rfl⟩ := hφ
    rw [mem_closedForms] at hψ
    -- `d (α ∧ ψ) = dα ∧ ψ` because `ψ` is closed.
    refine mem_exactForms_of_apply_eq (by omega) (wedge α ψ) fun x v ↦ ?_
    have h := mextDeriv_wedge_apply α ψ x v
    rw [hψ] at h
    simpa [mextDerivₗ_apply] using h.symm

/-- The wedge of a closed smooth form with an exact smooth form is exact. -/
theorem wedge_mem_exactForms_of_right_mem {φ : SmoothForm I M ℝ k} {ψ : SmoothForm I M ℝ l}
    (hφ : φ ∈ closedForms I M k) (hψ : ψ ∈ exactForms I M l) :
    wedge φ ψ ∈ exactForms I M (k + l) := by
  cases l with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hψ
    rw [hψ, map_zero]
    exact zero_mem _
  | succ l =>
    rw [exactForms_succ, LinearMap.mem_range] at hψ
    obtain ⟨β, rfl⟩ := hψ
    rw [mem_closedForms] at hφ
    -- `d ((-1) ^ k • φ ∧ β) = φ ∧ dβ` because `φ` is closed.
    refine mem_exactForms_of_apply_eq rfl ((-1 : ℝ) ^ k • wedge φ β) fun x v ↦ ?_
    simp [mextDeriv_wedge_of_left_closed hφ, ← mul_assoc, ← mul_pow]

end SmoothForm

end TauCeti
