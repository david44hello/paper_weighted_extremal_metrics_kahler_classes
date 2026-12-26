/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Complex.Determinant of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.InnerProductSpace.TwoDim

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Real determinants of complex and real-linear maps

The real determinant of a real-linear endomorphism of the complex plane is the two-by-two
determinant of its values at `1` and `I` in the basis `(1,I)`.

The real determinant of a complex-linear endomorphism of a complex module is the squared modulus
of its complex determinant (`LinearMap.det_restrictScalars_eq_normSq`). In particular it is
nonnegative, and positive for complex-linear automorphisms; this is why complex-linear maps
preserve real orientations. On a finite-dimensional complex vector space it is positive exactly
for the injective complex-linear endomorphisms
(`LinearMap.det_restrictScalars_pos_iff_injective`).

Two complex numbers `ω₁`, `ω₂` are linearly independent over `ℝ` exactly when their real
determinant, the oriented area `Im (conj ω₁ ω₂)` of the parallelogram they span, is nonzero
(`TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero`). Passing to the real combinations
`a ω₁ + b ω₂`, `c ω₁ + d ω₂` multiplies this oriented area by the determinant `a d - b c`
(`TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add`), so a change of basis with nonzero
determinant keeps the pair independent
(`TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add_ne_zero`). Oriented areas also give the
coordinates of any `x` in the frame `u, v` (`TauCeti.im_mul_conj_mul`).

For a real-linear map `L : E → ℂ` on a complex module, the oriented area
`Im (conj (L ξ) L (I • ξ))` is the real determinant of `w ↦ L (w • ξ)`, the restriction of `L` to
the complex line through `ξ`. If `L` is onto and its kernel is not a complex subspace, this area
is negative for some `ξ` (`TauCeti.exists_im_conj_mul_apply_I_smul_neg`).

## Provenance

`TauCeti.im_mul_conj_mul` is adapted from `New.riemannForm_periods_mul_eq_sub` (file
`src/Lib/CM/Sigma/Basic.lean`) in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There it is stated for the Riemann form of a period
pair; here it is the underlying identity for arbitrary `u, v, x ∈ ℂ`.

`TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero` specialises Mathlib's basis-determinant
criterion `Module.Basis.is_basis_iff_det` to `Complex.basisOneI`, identifying that determinant with
Mathlib's oriented area `Complex.areaForm`.
-/

public section

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- The real determinant of a complex-linear endomorphism is the squared modulus of its complex
determinant. -/
theorem det_restrictScalars_eq_normSq (f : E →ₗ[ℂ] E) :
    (f.restrictScalars ℝ).det = Complex.normSq f.det := by
  rw [det_restrictScalars, Algebra.norm_complex_apply]

end LinearMap


