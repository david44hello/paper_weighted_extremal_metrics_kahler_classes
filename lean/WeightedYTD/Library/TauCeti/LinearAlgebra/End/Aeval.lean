/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.LinearAlgebra.End.Aeval of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Polynomials in intertwined endomorphisms

A (semi)linear map `f` intertwining two endomorphisms `g` and `g₂` intertwines every polynomial
in them: polynomial evaluation at `g₂` after `f` agrees with `f` after evaluation at `g`, with the
coefficients transported along the ring homomorphism of `f`. This extends Mathlib's
`Module.End.commute_pow_left_of_commute` from powers to polynomials. The linear case, where no
transport of coefficients is needed, is `Module.End.aeval_comp_of_comp_eq`.

Consequently a linear map intertwining two endomorphisms with coprime minimal polynomials is zero
(`Module.End.eq_zero_of_comp_eq_of_isCoprime_minpoly`): the minimal polynomial of the source
endomorphism kills it, while evaluated at the target endomorphism it is invertible.

The kernel of `p(f)` is invariant under `f`, and evaluating a polynomial at the restriction of `f`
to an invariant submodule restricts its value at `f` (`Module.End.coe_aeval_restrict_apply`). If
`(A * B)(f) = 0` with `u * A + v * B = 1`, the idempotent `(v * B)(f)` has range the kernel of
`A(f)` (`Module.End.range_aeval_mul_eq_ker_aeval`), and the kernels of `A(f)` and `B(f)` are
complementary (`Module.End.isCompl_ker_aeval_of_isCoprime`). If `(A * B)(f) = 0` and `P` is
coprime to `B`, the kernel of `P(f)` lies in that of `A(f)`
(`Module.End.ker_aeval_le_ker_aeval_of_isCoprime`). For a family of pairwise coprime polynomials,
the kernels of their values at `f` are independent (`Module.End.iSupIndep_ker_aeval`), and over a
finite set of indices they span the kernel of the value of the product
(`Module.End.iSup_ker_aeval_eq_ker_aeval_prod`).

Polynomial identities in an endomorphism are local on `Spec R`: a polynomial kills `f` once its
image kills the base change of `f` to the localization at every maximal ideal
(`Module.End.aeval_eq_zero_of_forall_baseChange_localization`). More generally, any family of
semilinear maps with trivial common kernel intertwining endomorphisms and coefficient actions
reflects polynomial annihilation (`Polynomial.eval₂_eq_zero_of_trivial_common_kernel`).
-/

public section

open Polynomial
open scoped Function

namespace Module.End

section Semiring

/-- If a semilinear map `ψ : M →ₛₗ[σ] M'` intertwines endomorphisms `α` and `β` and intertwines
coefficient ring homomorphisms `c` and `c'` along `φ : R →+* R'`, then `ψ` intertwines
`Polynomial.eval₂ c α Q` and `Polynomial.eval₂ c' β (Q.map φ)`. -/
theorem _root_.LinearMap.comp_eval₂_eq_eval₂_map_comp {A A' M M' R R' : Type*}
    [Semiring A] [Semiring A'] [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A' M']
    [Semiring R] [Semiring R'] {σ : A →+* A'} (ψ : M →ₛₗ[σ] M')
    {α : End A M} {β : End A' M'} (h : ψ.comp α = β.comp ψ) {φ : R →+* R'}
    {c : R →+* End A M} {c' : R' →+* End A' M'} (hc : ∀ r : R, ψ.comp (c r) = (c' (φ r)).comp ψ)
    (Q : R[X]) :
    ψ.comp (Polynomial.eval₂ c α Q) = (Polynomial.eval₂ c' β (Q.map φ)).comp ψ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq, LinearMap.comp_add, LinearMap.add_comp]
  | monomial n r =>
    calc
      ψ.comp (Polynomial.eval₂ c α (Polynomial.monomial n r))
        = (ψ.comp (c r)).comp (α ^ n) := by
            simp [Polynomial.eval₂_monomial, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      _ = (c' (φ r)).comp (ψ.comp (α ^ n)) := by rw [hc r, LinearMap.comp_assoc]
      _ = (c' (φ r)).comp ((β ^ n).comp ψ) := by
            rw [(commute_pow_left_of_commute h.symm n).symm]
      _ = (Polynomial.eval₂ c' β ((Polynomial.monomial n r).map φ)).comp ψ := by
            simp [Polynomial.eval₂_monomial, Module.End.mul_eq_comp, LinearMap.comp_assoc]

end Semiring

section CommSemiring

variable {R M M₂ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂]

/-- A semilinear map intertwining two endomorphisms intertwines every polynomial in them, with
coefficients transported along the ring homomorphism. -/
theorem aeval_map_comp_of_comp_eq {R₂ : Type*} [CommSemiring R₂] [Module R₂ M₂] {σ : R →+* R₂}
    {f : M →ₛₗ[σ] M₂} {g : End R M} {g₂ : End R₂ M₂} (h : g₂.comp f = f.comp g) (p : R[X]) :
    (aeval g₂ (p.map σ)).comp f = f.comp (aeval g p) := by
  simpa only [Polynomial.aeval_def] using
    (LinearMap.comp_eval₂_eq_eval₂_map_comp f h.symm (φ := σ)
      (c := algebraMap R (End R M)) (c' := algebraMap R₂ (End R₂ M₂))
      (fun r ↦ by ext x; simp [Algebra.algebraMap_eq_smul_one]) p).symm

/-- A linear map intertwining two endomorphisms intertwines every polynomial in them. -/
theorem aeval_comp_of_comp_eq [Module R M₂] {f : M →ₗ[R] M₂} {g : End R M} {g₂ : End R M₂}
    (h : g₂.comp f = f.comp g) (p : R[X]) : (aeval g₂ p).comp f = f.comp (aeval g p) := by
  simpa using aeval_map_comp_of_comp_eq h p

end CommSemiring

end Module.End
