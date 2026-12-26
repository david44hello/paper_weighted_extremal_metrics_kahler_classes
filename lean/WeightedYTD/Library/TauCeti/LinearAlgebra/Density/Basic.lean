/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Density.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Basic.Real.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

namespace TauCeti
end TauCeti

/-!
# Densities on real vector spaces

A `Density V m` is a real-valued function on `m`-tuples transforming by the absolute
value of the determinant of an ambient linear endomorphism. In geometric applications,
`m` is the dimension of `V`: these are signed top-dimensional densities, with no chosen
orientation. They form a real vector space under pointwise operations.

Evaluation on a basis is a linear equivalence with ℝ. Its inverse sends a scalar `c`
to `v ↦ |b.det v| * c`. The evaluation and change-of-basis formulas include dimension
zero. In particular, a density vanishes on dependent tuples in positive dimension,
and a density is determined by its value on any one basis. This is the linear fibre
used for orientation-free integration and density-valued test sections.

Densities are transported along linear equivalences by `TauCeti.Density.map`, the analogue of
`Orientation.map`; along an automorphism `f` the transport is scaling by `|det f|⁻¹`
(`TauCeti.Density.map_eq_abs_det_inv_smul`). A density of degree `m` is read in an equal degree
`m'` by Mathlib's `LinearEquiv.cast` (`TauCeti.Density.cast_apply`).

The construction adapts Li Xuanji’s implementation in Tau Ceti PR #22145.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16,
  Densities.
-/

public section

namespace TauCeti

/-- A top-dimensional density, expressed on `m`-tuples by the absolute determinant
transformation law. The top-dimensional case has `m = Module.finrank ℝ V`. Values may
be negative; positivity is not part of the carrier. -/
structure Density (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) where
  /-- Evaluation on a tuple of vectors. -/
  toFun : (Fin m → V) → ℝ
  /-- Transformation under an ambient linear endomorphism. -/
  map_comp : ∀ (T : V →ₗ[ℝ] V) (v : Fin m → V),
    toFun (T ∘ v) = |LinearMap.det T| * toFun v

namespace Density

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

instance : FunLike (Density V m) (Fin m → V) ℝ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
theorem ext {μ ν : Density V m} (h : ∀ v, μ v = ν v) : μ = ν :=
  DFunLike.ext _ _ h

/-- The density transformation law in function-coercion notation. -/
theorem comp_apply (μ : Density V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = |LinearMap.det T| * μ v := μ.map_comp T v

instance : Zero (Density V m) := ⟨⟨0, by simp⟩⟩

instance : Add (Density V m) := ⟨fun μ ν ↦
  ⟨μ + ν, fun T v ↦ by simp only [Pi.add_apply, comp_apply]; ring⟩⟩

instance : Neg (Density V m) := ⟨fun μ ↦
  ⟨-μ, fun T v ↦ by simp [comp_apply]⟩⟩

instance : Sub (Density V m) := ⟨fun μ ν ↦
  ⟨μ - ν, fun T v ↦ by simp only [Pi.sub_apply, comp_apply]; ring⟩⟩

instance {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ] : SMul R (Density V m) :=
  ⟨fun c μ ↦ ⟨c • μ, fun T v ↦ by simp [comp_apply, mul_smul_comm]⟩⟩

@[simp]
theorem zero_apply (v : Fin m → V) : (0 : Density V m) v = 0 := rfl

@[simp]
theorem smul_apply {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ]
    (c : R) (μ : Density V m) (v : Fin m → V) : (c • μ) v = c • μ v := rfl

instance : AddCommGroup (Density V m) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (Density V m) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- A density evaluated on an arbitrary tuple is its value on a basis multiplied by
the absolute determinant of that tuple. -/
theorem apply_eq_abs_det_mul (μ : Density V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = |b.det v| * μ b := by
  have hv : (b.constr ℝ v : V → V) ∘ b = v := by ext i; simp
  have hd : LinearMap.det (b.constr ℝ v) = b.det v := by
    simpa [hv, b.det_self] using (b.det_comp (b.constr ℝ v) b).symm
  calc
    μ v = μ ((b.constr ℝ v : V → V) ∘ b) := congrArg μ hv.symm
    _ = |b.det v| * μ b := by rw [comp_apply, hd]

/-- A density is zero exactly when its value on a basis is zero. -/
@[simp]
theorem apply_basis_eq_zero_iff (μ : Density V m) (b : Module.Basis (Fin m) ℝ V) :
    μ b = 0 ↔ μ = 0 :=
  ⟨fun h ↦ by
    ext v
    simp [Density.apply_eq_abs_det_mul μ b v, h], fun h ↦ by simp [h]⟩

end Density

end TauCeti

namespace Module.Basis

open TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Agreement on one basis determines a density. -/
theorem density_ext (b : Module.Basis (Fin m) ℝ V) {μ ν : Density V m}
    (h : μ b = ν b) : μ = ν := by
  ext v
  simp only [Density.apply_eq_abs_det_mul _ b v, h]

/-- Construct a density with prescribed value `c` on a basis `b`. -/
noncomputable def density (b : Module.Basis (Fin m) ℝ V) (c : ℝ) : Density V m where
  toFun v := |b.det v| * c
  map_comp T v := by simp [abs_mul, mul_assoc]

@[simp]
theorem density_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) (v : Fin m → V) :
    density b c v = |b.det v| * c := (rfl)

end Module.Basis

