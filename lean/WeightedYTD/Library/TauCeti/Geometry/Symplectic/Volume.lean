/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Volume of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import WeightedYTD.Library.TauCeti.Geometry.Symplectic.ContinuousAlternatingMap
import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Darboux.Basis
import WeightedYTD.Library.TauCeti.LinearAlgebra.Alternating.TopDegree
import WeightedYTD.Library.TauCeti.LinearAlgebra.Basis.Fin
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Basic
import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.TopDegree

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The top power of a linear two-form

A real two-form `ω` on a vector space `E` of dimension `2 n` is nondegenerate exactly when its top
wedge power `ωⁿ` is nonzero (`ContinuousAlternatingMap.wedgePow_ne_zero_iff`). Nondegeneracy is
stated elementwise: the only vector `v` with `ω(v, w) = 0` for every `w` is zero.

If `ω` is nondegenerate, a Darboux basis `(q₁, p₁, …, qₙ, pₙ)` exists and `ωⁿ` takes the value
`n!` on it. Conversely, if `ι_v ω = 0` for a nonzero vector `v`, then the power rule
`ι_v (ωⁿ) = n (ι_v ω ∧ ωⁿ⁻¹)` gives `ι_v (ωⁿ) = 0`, and a top-degree form with a nonzero vector in
its kernel vanishes.

This is the linear volume criterion for symplectic forms. It is the pointwise statement behind
the nonvanishing of the symplectic volume form `σⁿ / n!` of a nondegenerate two-form on a
manifold, and the step from the symplectic to the contact volume criterion.

The normalized top power `ωⁿ / n!` is multiplicative on direct sums
(`ContinuousAlternatingMap.wedgePow_fst_add_snd_apply_append`). Let `ω₁` and `ω₂` be two-forms on
real vector spaces `V` and `W`, of any dimension, and let `ω = pr₁^* ω₁ + pr₂^* ω₂` on `V × W`. On
the family `(u₁, 0), …, (u₂ₙ, 0), (0, w₁), …, (0, w₂ₘ)` the form `ω^(n + m) / (n + m)!` takes
the value `(ω₁ⁿ / n!)(u) · (ω₂ᵐ / m!)(w)`. If `u` or `w` is linearly dependent, both sides vanish;
otherwise the forms restrict to the spans of `u` and `w`, of dimensions `2 n` and `2 m`. There, if
one of the forms is degenerate, both sides vanish. Otherwise a Darboux basis of `ω` is the
concatenation of Darboux bases of `ω₁` and `ω₂`, on which all three normalized powers take the
value `1`, and both sides transform by the same determinant under the block-diagonal change of
basis to `u` and `w`. This is the pointwise statement behind
the multiplicativity of the Liouville measure on products of symplectic manifolds.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.1 and Chapter 3 (the volume form `ωⁿ / n!`).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Chapter 1.
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FiniteDimensional ℝ E]
  {n : ℕ}

/-- **The volume criterion for linear symplectic forms.** On a real vector space of dimension
`2 n`, a two-form `ω` is nondegenerate, in the sense that the only vector `v` with `ω(v, w) = 0`
for every `w` is zero, exactly when its top wedge power `ωⁿ` is nonzero. -/
theorem wedgePow_ne_zero_iff (hn : finrank ℝ E = 2 * n) (ω : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ω.wedgePow n ≠ 0 ↔ ∀ v, (∀ w, ω ![v, w] = 0) → v = 0 := by
  constructor
  · intro h v hv
    by_contra hv₀
    cases n with
    | zero =>
      have : Subsingleton E := finrank_zero_iff.1 hn
      exact hv₀ (Subsingleton.elim v 0)
    | succ m =>
      -- `v` is a nonzero vector in the kernel of the top-degree form `ω ^ (m + 1)`.
      refine h (toAlternatingMap_injective ?_)
      refine AlternatingMap.eq_zero_of_curryLeft_eq_zero (n := 2 * m + 1) hn _ hv₀ ?_
      ext w
      rw [AlternatingMap.curryLeft_apply_apply, coe_toAlternatingMap,
        ← curryLeftTopological_apply_apply, curryLeftTopological_wedgePow_succ_eq_zero ω m hv,
        FunLike.coe_zero, Pi.zero_apply, _root_.zero_apply]
  · intro h
    -- A Darboux basis for the symplectic form `ω`, on which `ω ^ n` takes the value `n!`.
    set ωs := TauCeti.SymplecticForm.ofContinuousAlternatingMap ω h
    obtain ⟨b, hb⟩ := ωs.exists_isDarbouxBasis_of_finrank_eq (hn.trans (Nat.mul_comm 2 n))
    have hval := wedgePow_apply_finProdFinEquiv ω b
      (fun i j ↦ by simpa [ωs] using hb.apply_fst_fst i j)
      (fun i j ↦ by simpa [ωs] using hb.apply_fst_snd i j)
    rw [← map_basis_ne_zero_iff _ (b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))),
      Basis.coe_reindex_finProdFinEquiv, hval]
    exact Nat.cast_ne_zero.2 n.factorial_ne_zero

end ContinuousAlternatingMap
