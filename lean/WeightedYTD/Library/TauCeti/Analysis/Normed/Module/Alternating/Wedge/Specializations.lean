/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Alternating.Wedge
public import Mathlib.Analysis.Normed.Operator.Mul

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Scalar and algebra-valued wedge products

The ordinary wedge of real-valued forms and the wedge of forms valued in a normed real algebra
are the multiplication specializations of the paired wedge. They use its determinant
normalization: the wedge of two one-forms evaluates as a two-term determinant. The scalar
product is graded commutative, while the algebra-valued product is graded commutative when
the algebra is commutative.

The convention follows John M. Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 14. The underlying paired construction is `ContinuousAlternatingMap.pairedWedge`.
-/

public section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l m : ℕ}

namespace ContinuousAlternatingMap

/-- The real-valued wedge product, normalized so that the wedge of two covectors is their
two-term determinant. -/
noncomputable def wedge (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    E [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ

/-- The real wedge is the paired wedge for multiplication. -/
theorem wedge_def (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge φ ψ =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ :=
  wedge.eq_def φ ψ

/-- The wedge of two real one-forms evaluates as a determinant. -/
@[simp]
theorem wedge_apply_one_one (φ ψ : E [⋀^Fin 1]→L[ℝ] ℝ) (v w : E) :
    wedge φ ψ ![v, w] = φ ![v] * ψ ![w] - φ ![w] * ψ ![v] := by
  simpa only [wedge, ContinuousLinearMap.mul_apply'] using
    (pairedWedge_apply_one_one (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ v w)

/-- The real wedge is graded commutative. -/
theorem wedge_comm (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    (v : Fin (k + l) → E) :
    wedge φ ψ v = (-1 : ℝ) ^ (k * l) •
      wedge ψ φ (v ∘ Fin.cast (Nat.add_comm l k)) := by
  exact pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (fun a b : ℝ => mul_comm a b) φ ψ v

/-- The real wedge is associative, up to the canonical reassociation of its degree. -/
theorem wedge_assoc (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    (χ : E [⋀^Fin m]→L[ℝ] ℝ) (v : Fin (k + l + m) → E) :
    wedge (wedge φ ψ) χ v =
      wedge φ (wedge ψ χ) (v ∘ Fin.cast (Nat.add_assoc k l m).symm) :=
  pairedWedge_mul_assoc φ ψ χ v

end ContinuousAlternatingMap
