/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Matrix.Adjugate.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Matrix adjugation

This file records dimension-independent consequences of the standard matrix adjugate identities.

The adjugate identity `adj A * A = det A • 1` also acts on vectors with entries in a module: if a
family `v` of elements of an `R`-module satisfies the linear relations `∑ⱼ A i j • v j = 0`, then
`det A` kills every `v k` (`Matrix.det_smul_eq_zero_of_sum_smul_eq_zero`). This is the
determinant trick behind the Cayley–Hamilton and Nakayama arguments for finitely generated modules.

It also identifies the adjugate of a matrix `A` with a right inverse `B` as `det A • B`
(`Matrix.adjugate_eq_det_smul_of_mul_eq_one`); for a unitary matrix, `B` is the conjugate
transpose. Consequently the adjugate commutes with conjugation by an invertible matrix:
`adj (P * A * Q) = P * adj A * Q` when `P * Q = 1` (`Matrix.adjugate_mul_mul_of_mul_eq_one`).

Taking determinants shows that if `A * B = c • M` for a left-regular scalar `c` and a matrix `M`
with left-regular determinant, then `det A` and `det B` are left-regular
(`Matrix.isLeftRegular_det_left_of_mul_eq_smul`, `Matrix.isLeftRegular_det_right_of_mul_eq_smul`).
For `M = 1` (`Matrix.isLeftRegular_det_left_of_mul_eq_smul_one`,
`Matrix.isLeftRegular_det_right_of_mul_eq_smul_one`), `A` and `B` are then regular
(`Matrix.isRegular_left_of_mul_eq_smul_one`, `Matrix.isRegular_right_of_mul_eq_smul_one`).
In particular, such scalar quasi-inverses commute: `A * B = c • 1 ↔ B * A = c • 1`
(`Matrix.mul_eq_smul_one_comm`). For `c = 1` this is `mul_eq_one_comm`; for general `c` it compares
a form with its `c`-scaled dual, whose Gram matrix is `c` times the inverse Gram matrix. Such
inverses up to `c` are transported by congruence: if `B₁ = Pᵀ * B₂ * P` where `P` has a right
inverse `P'`, and `B₁ * D₁ = B₂ * D₂ = c • 1`, then `D₁ = P' * D₂ * P'ᵀ`
(`Matrix.mul_mul_transpose_eq_of_mul_eq_smul_one`), and they transport along ring homomorphisms
(`Matrix.map_mul_eq_smul_one`, `Matrix.map_mul_eq_smul_one_iff`).

Cramer's rule expresses the determinant of `A` with one row replaced by `x` as the dot product of
the corresponding column of `adj A` with `x` (`Matrix.det_updateRow_eq_dotProduct_adjugate`).
Summing over the replaced row, or over the replaced column, gives in both cases
`trace (adj A * B)` (`Matrix.sum_det_updateRow_eq_trace_adjugate_mul` and
`Matrix.sum_det_updateCol_eq_trace_adjugate_mul`): Jacobi's formula for the derivative of `det` at
`A` in the direction `B`, read row by row or column by column. Replacing a single column of the
identity matrix by `a` has determinant `a i` (`Matrix.det_one_updateCol`); combined with
multiplicativity of the determinant, a column relation `W *ᵥ a = c • v` yields
`W.det * a i = c * (W.updateCol i v).det`
(`Matrix.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul`).

For a matrix indexed by `Fin (n + 1)`, the corner entry of the adjugate is the leading principal
minor of order `n` (`Matrix.adjugate_last_last_eq_det_submatrix_castSucc`). Over any finite index
type, a diagonal entry `adj A i i` is the principal minor of `A` away from `i`
(`Matrix.adjugate_apply_self_eq_det_submatrix`). When the rows of `A` other than row `j` sum to
`0`, column `j` of the adjugate is constant
(`Matrix.adjugate_apply_eq_adjugate_apply_self_of_sum_eq_zero`); this is how the adjugate of a
Laplacian is computed from its principal minors.

Transporting the determinant trick along a ring homomorphism `ψ : S →+* T` shows that if `ψ` kills
every entry of `M *ᵥ s` and maps some coordinate `s ν` into `nonZeroDivisors T`, then `ψ M.det = 0`
(`RingHom.map_det_eq_zero_of_map_mulVec_eq_zero`).

When `Q.det` is a non-zero-divisor, `Q * L = X` has a solution `L : Matrix d n R` if and only if
`Q.det` divides every entry of `Q.adjugate * X`
(`Matrix.exists_mul_eq_iff_forall_det_dvd_adjugate_mul`), equivalently if and only if every left
relation `l ᵥ* Q = Q.det • g` forces `Q.det` to divide `l ⬝ᵥ X.col j`
(`Matrix.exists_mul_eq_iff_forall_vecMul_eq_smul_dvd`).

For an `A`-algebra homomorphism `O : S →ₐ[A] B`, if `U * U' = e • 1` and
`U * O y` semiconjugates a matrix `P : Matrix ι ι A` to `Q`, then `O.mapMatrix` sends
`U * y * P * adj y * U'` to `(O.mapMatrix y).det • e • Q`
(`AlgHom.mapMatrix_mul_adjugate_mul_eq_smul`).

## Provenance

- `RingHom.map_det_eq_zero_of_map_mulVec_eq_zero` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean`, generalized to arbitrary non-zero-divisor
  coordinates.
- `Matrix.exists_mul_eq_iff_forall_det_dvd_adjugate_mul` and
  `Matrix.exists_mul_eq_iff_forall_vecMul_eq_smul_dvd` are adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`exists_mul_eq_of_mul_eq_smul`).
- `AlgHom.mapMatrix_mul_adjugate_mul_eq_smul` is adapted and generalized from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Limit/TraceLimit.lean`
  (`New.Period.map_mulVec_apply_eq_smul_of_isHodgeFrame`).
- `Matrix.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The adjugate of a square matrix with a right inverse `B` is its determinant times `B`. -/
theorem adjugate_eq_det_smul_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (h : A * B = 1) : A.adjugate = A.det • B := by
  rw [← Matrix.mul_one A.adjugate, ← h, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul]

/-- **Jacobi's formula, by rows.** Replacing the `i`-th row of `A` by the `i`-th row of `B` and
summing the determinants over `i` gives `trace (adj A * B)`, the derivative of `det` at `A` in the
direction `B`. -/
theorem sum_det_updateRow_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) : ∑ i, (A.updateRow i (B i)).det = (adjugate A * B).trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, trace,
    diag_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_comm

end Matrix


