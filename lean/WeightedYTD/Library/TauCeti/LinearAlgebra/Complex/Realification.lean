/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.Complex.Realification of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AlgebraTower

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Interleaved realification of complex families

The index equivalences order pairs of coordinates as consecutive real and imaginary parts.
The real family underlying a complex family places each vector immediately before its multiple
by `I`. These pairs span the restriction of scalars of the original complex span.
-/

public section

namespace TauCeti

/-- The index equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(i, k)` to `2 * i + k`. It orders
the real basis `b.complexToReal` as `(b₀, I • b₀, b₁, I • b₁, …)`. -/
def complexRealIndexEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- The interleaved index is the product index cast along commutativity of multiplication. -/
theorem complexRealIndexEquiv_apply (n : ℕ) (i : Fin n) (k : Fin 2) :
    complexRealIndexEquiv n (i, k) = Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (i, k)) := (rfl)

/-- The position of `(i, k)` under `complexRealIndexEquiv` is `2 * i + k`. -/
@[simp]
theorem complexRealIndexEquiv_apply_val (n : ℕ) (i : Fin n) (k : Fin 2) :
    (complexRealIndexEquiv n (i, k) : ℕ) = 2 * i + k := by
  simp [complexRealIndexEquiv, Nat.add_comm]

/-- Casting along an equality of real dimensions commutes with `complexRealIndexEquiv`. -/
@[simp]
theorem cast_complexRealIndexEquiv {m n : ℕ} (h : 2 * m = 2 * n) (i : Fin m) (k : Fin 2) :
    Fin.cast h (complexRealIndexEquiv m (i, k)) =
      complexRealIndexEquiv n (Fin.cast (by omega) i, k) :=
  Fin.ext (by simp)

end TauCeti
