/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Ellipticity.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import WeightedYTD.Library.TauCeti.Analysis.Matrix.EuclideanLin

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Uniform ellipticity for divergence-form PDE coefficients

This file records the explicit-constant uniform ellipticity predicate for divergence-form
operators. For a coefficient field `a : X → Matrix n n ℝ` on a domain `Ω : Set X`, the predicate
`UniformlyEllipticOn Ω a λ Λ` means

`λ ‖ξ‖² ≤ ξᵀ a(x) ξ` and `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖`

for every `x ∈ Ω` and all vectors `η`, `ξ`, together with the quantitative side conditions
`0 < λ` and `λ ≤ Λ`. The lower bound is the coercivity hypothesis; the bilinear upper bound
controls nonsymmetric coefficient fields for weak-form boundedness.

This is the coefficient hypothesis of the energy bilinear form and Lax--Milgram arguments:
constants are parameters, not hidden existential data. The pointwise bilinear-form API
`TauCeti.PDE.matrixBilinearForm` lives in `TauCeti.Analysis.PDE.Ellipticity.BilinearForm`, and
smoothness, Hölder, and Lipschitz regularity of coefficient fields live in
`TauCeti.Analysis.PDE.Ellipticity.Regularity`.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn`: uniform lower and upper ellipticity bounds on a set.
* `TauCeti.PDE.ellipticCLMSet`: the operators on Euclidean space elliptic with given constants,
  a closed convex set (`TauCeti.PDE.convex_ellipticCLMSet`, `TauCeti.PDE.isClosed_ellipticCLMSet`)
  with membership `TauCeti.PDE.mem_ellipticCLMSet_iff`, monotone in the constants
  (`TauCeti.PDE.ellipticCLMSet_mono`); `TauCeti.PDE.le_of_mem_ellipticCLMSet`:
  its members have `λ ≤ Λ`; `TauCeti.PDE.toEuclideanCLM_mem_ellipticCLMSet_iff` and
  `TauCeti.PDE.uniformlyEllipticOn_of_forall_toEuclideanCLM_mem` relate it to uniform ellipticity.
* `TauCeti.PDE.UniformlyEllipticOn.mono_constants`: weakening constants preserves the predicate.
* `TauCeti.PDE.UniformlyEllipticOn.inv_smul_of_le_mul`: dividing the coefficient field by `λ`
  normalizes the ellipticity constants to `1` and `Λ / λ`.
* `TauCeti.PDE.UniformlyEllipticOn.mono_set`: restriction to a smaller domain preserves the
  predicate.
* `TauCeti.PDE.UniformlyEllipticOn.congr`: replace a coefficient field by one that agrees
  on the domain.
* `TauCeti.PDE.UniformlyEllipticOn.comp`: precomposition with a map into the domain preserves
  the predicate.
* `TauCeti.PDE.UniformlyEllipticOn.isCoercive_matrixBilinearForm`: pointwise coercivity of
  the bilinear form attached to a uniformly elliptic coefficient field.
* `TauCeti.PDE.UniformlyEllipticOn.opNorm_matrixBilinearForm_le`: pointwise operator-norm
  boundedness of the bilinear form attached to a uniformly elliptic coefficient field.
* `TauCeti.PDE.UniformlyEllipticOn.isBounded_image_matrixBilinearForm`: these bilinear forms
  are bounded uniformly over the domain.
* `TauCeti.PDE.UniformlyEllipticOn.le_sum_sum_inner_mul_inner_smul`: the coefficient
  `⟪e, a e⟫` of a purely directional second derivative `∂_e ∂_e u` is at least `λ ‖e‖²`.
* `TauCeti.PDE.UniformlyEllipticOn.pow_card_le_det`: a symmetric uniformly elliptic coefficient
  matrix has determinant at least `λⁿ`.
* `TauCeti.PDE.norm_inv_matrixBilinearForm_self_le`: the reciprocal of `a(x)(w, w)` is bounded
  by `(λ ‖w‖²)⁻¹`.
* `TauCeti.PDE.UniformlyEllipticOn.transpose` and
  `TauCeti.PDE.UniformlyEllipticOn.coefficientSymmetricPart`: transposing or replacing a
  coefficient field by its symmetric part preserves uniform ellipticity with the same
  constants.
* `TauCeti.PDE.UniformlyEllipticOn.add_nonneg`: adding a nonnegative bounded
  coefficient field preserves the lower ellipticity constant and adds upper constants.
* `TauCeti.PDE.UniformlyEllipticOn.add_bounded`: adding a bounded coefficient
  perturbation preserves uniform ellipticity with lower constant `λ - μ` when the
  perturbation size `μ` is smaller than `λ`.
* `TauCeti.PDE.uniformlyEllipticOn_const_one`: the identity matrix is uniformly elliptic.
* `TauCeti.PDE.uniformlyEllipticOn_const`: a constant matrix with a lower quadratic bound is
  uniformly elliptic.
* `TauCeti.PDE.UniformlyEllipticOn.const_of_mem`: a constant field uniformly elliptic on a
  nonempty set is uniformly elliptic on every set.
* `TauCeti.PDE.uniformlyEllipticOn_smul_one`: scalar, isotropic coefficient fields are
  uniformly elliptic when their scalar coefficient lies between the ellipticity constants.
* `TauCeti.PDE.UniformlyEllipticOn.smul_add_one_sub_smul`: interpolating a uniformly elliptic
  field on `Ω` with one on the whole space through a cutoff supported in `Ω` gives a uniformly
  elliptic field on the whole space.

The vectors `η`, `ξ` lie in `EuclideanSpace ℝ n`, the space of gradients of functions on
`ℝⁿ`; this type is reducibly a finite `L²` product, so Mathlib's matrix-vector API applies
directly.
-/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {X n : Type*} [Fintype n] [DecidableEq n]

/-- Uniform ellipticity and boundedness with explicit constants on a domain.

The predicate says that for every `x ∈ Ω`, the matrix `a x` has quadratic form bounded below
by `λ‖ξ‖²` and bilinear form bounded above by `Λ‖η‖‖ξ‖`, uniformly in `x`, `η`, and `ξ`.
The side conditions `0 < λ` and `λ ≤ Λ` are part of the predicate so later energy estimates can
recover them directly. -/
def UniformlyEllipticOn (Ω : Set X) (a : X → Matrix n n ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    ∀ ⦃x⦄, x ∈ Ω →
      (∀ ξ : EuclideanSpace ℝ n,
        lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
        ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖

/-- Characteristic restatement of uniform ellipticity and boundedness on a domain. -/
lemma uniformlyEllipticOn_iff :
    UniformlyEllipticOn Ω a lam Lam ↔
      0 < lam ∧ lam ≤ Lam ∧
        ∀ ⦃x⦄, x ∈ Ω →
          (∀ ξ : EuclideanSpace ℝ n,
            lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
            ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ :=
  Iff.rfl

section EllipticOperators

open scoped InnerProductSpace

/-- The operators on `EuclideanSpace ℝ n` which are elliptic with constant `λ` and bounded by
`Λ`: `λ ‖ξ‖² ≤ ⟪ξ, M ξ⟫` and `|⟪η, M ξ⟫| ≤ Λ ‖η‖ ‖ξ‖` for all `η`, `ξ`. -/
def ellipticCLMSet (lam Lam : ℝ) :
    Set (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
  {M | (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, M ξ⟫_ℝ) ∧ ∀ η ξ, |⟪η, M ξ⟫_ℝ| ≤ Lam * ‖η‖ * ‖ξ‖}

omit [DecidableEq n] in
/-- An operator is elliptic with constant `λ` and bounded by `Λ` exactly when
`λ ‖ξ‖² ≤ ⟪ξ, M ξ⟫` and `|⟪η, M ξ⟫| ≤ Λ ‖η‖ ‖ξ‖` for all `η`, `ξ`. -/
theorem mem_ellipticCLMSet_iff {lam Lam : ℝ} {M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n} :
    M ∈ ellipticCLMSet lam Lam ↔
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, M ξ⟫_ℝ) ∧ ∀ η ξ, |⟪η, M ξ⟫_ℝ| ≤ Lam * ‖η‖ * ‖ξ‖ :=
  Iff.rfl

omit [DecidableEq n] in
/-- The elliptic operators with constants `λ, Λ` form a closed set. -/
theorem isClosed_ellipticCLMSet (lam Lam : ℝ) :
    IsClosed (ellipticCLMSet (n := n) lam Lam) := by
  have hc : ∀ η ξ : EuclideanSpace ℝ n, Continuous fun M :
      EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n => ⟪η, M ξ⟫_ℝ := fun η ξ =>
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  simp only [ellipticCLMSet, Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter (isClosed_iInter fun ξ => isClosed_le continuous_const (hc ξ ξ))
    (isClosed_iInter fun η => isClosed_iInter fun ξ =>
      isClosed_le (continuous_abs.comp (hc η ξ)) continuous_const)

/-- The operator of a matrix is elliptic with constant `λ` and bounded by `Λ` exactly when the
matrix satisfies the pointwise conditions of `TauCeti.PDE.UniformlyEllipticOn`. -/
@[simp]
theorem toEuclideanCLM_mem_ellipticCLMSet_iff {lam Lam : ℝ} (A : Matrix n n ℝ) :
    toEuclideanCLM (𝕜 := ℝ) A ∈ ellipticCLMSet lam Lam ↔
      (∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) ∧
        ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  simp only [mem_ellipticCLMSet_iff, inner_toEuclideanCLM, toQuadraticForm'_apply]

/-- A coefficient field whose operators are elliptic with constants `0 < λ ≤ Λ` at every point of
`s` is uniformly elliptic on `s`. -/
theorem uniformlyEllipticOn_of_forall_toEuclideanCLM_mem {s : Set X} {a : X → Matrix n n ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (h : ∀ x ∈ s, toEuclideanCLM (𝕜 := ℝ) (a x) ∈ ellipticCLMSet lam Lam) :
    UniformlyEllipticOn s a lam Lam :=
  uniformlyEllipticOn_iff.2
    ⟨hlam, hle, fun x hx => (toEuclideanCLM_mem_ellipticCLMSet_iff _).1 (h x hx)⟩

end EllipticOperators

namespace UniformlyEllipticOn

variable {Ω Ω' : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam lam' Lam' : ℝ}

/-- The lower ellipticity constant is positive. -/
@[grind →]
lemma pos (h : UniformlyEllipticOn Ω a lam Lam) : 0 < lam :=
  h.1

/-- The lower ellipticity constant is no larger than the upper constant. -/
@[grind →]
lemma le (h : UniformlyEllipticOn Ω a lam Lam) : lam ≤ Lam :=
  h.2.1

/-- The upper ellipticity constant is nonnegative. -/
lemma upper_nonneg (h : UniformlyEllipticOn Ω a lam Lam) : 0 ≤ Lam :=
  h.pos.le.trans h.le

/-- The lower quadratic-form bound supplied by uniform ellipticity. -/
@[grind =>]
lemma lower_bound (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (ξ : EuclideanSpace ℝ n) :
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
  (h.2.2 hx).1 ξ

/-- The bilinear upper bound supplied by uniform ellipticity. -/
@[grind =>]
lemma upper_bound (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ :=
  (h.2.2 hx).2 η ξ

/-- Restricting the domain preserves uniform ellipticity with the same constants. -/
lemma mono_set (h : UniformlyEllipticOn Ω a lam Lam) (hΩ : Ω' ⊆ Ω) :
    UniformlyEllipticOn Ω' a lam Lam :=
  ⟨h.pos, h.le, fun {_} hx => h.2.2 (hΩ hx)⟩

/-- A constructor when the side conditions and pointwise quadratic-form bounds are already
available separately. -/
lemma of_bounds (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hbounds : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ n,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hupper : ∀ ⦃x⦄, x ∈ Ω → ∀ η ξ : EuclideanSpace ℝ n,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    UniformlyEllipticOn Ω a lam Lam :=
  ⟨hlam, hlamLam, fun {_} hx => ⟨hbounds hx, hupper hx⟩⟩

/-- Uniform ellipticity depends only on the coefficient values on the domain. -/
lemma congr (h : UniformlyEllipticOn Ω a lam Lam) (hab : Set.EqOn b a Ω) :
    UniformlyEllipticOn Ω b lam Lam := by
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · rw [hab hx]
    exact h.lower_bound hx ξ
  · rw [hab hx]
    exact h.upper_bound hx η ξ

/-- At every point of the domain, uniform ellipticity bounds the operator norm of the
attached matrix bilinear form by the upper ellipticity constant. -/
@[grind =>]
lemma opNorm_matrixBilinearForm_le (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) :
    ‖matrixBilinearForm (a x)‖ ≤ Lam :=
  matrixBilinearForm_opNorm_le_of_upper_bound (a x) h.upper_nonneg (h.upper_bound hx)

/-- At every point of the domain, every entry of the coefficient matrix is bounded in absolute
value by the upper ellipticity constant. -/
lemma abs_apply_le (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) (i j : n) :
    |a x i j| ≤ Lam := by
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    h.upper_bound hx (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end UniformlyEllipticOn

variable {Ω : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam : ℝ}

/-- An isotropic scalar coefficient field is uniformly elliptic when its scalar coefficient
lies between the lower and upper constants.

This packages the common model `a(x) = c(x) I`: if `λ ≤ c x ≤ Λ` on `Ω`, then `c x • 1`
satisfies the lower quadratic bound and the bilinear upper bound with constants `λ` and `Λ`. -/
lemma uniformlyEllipticOn_smul_one (Ω : Set X) (c : X → ℝ) {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hbound : ∀ ⦃x⦄, x ∈ Ω → lam ≤ c x ∧ c x ≤ Lam) :
    UniformlyEllipticOn Ω (fun x => c x • (1 : Matrix n n ℝ)) lam Lam := by
  refine UniformlyEllipticOn.of_bounds hlam hlamLam (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · simp only [toQuadraticForm'_smul_one]
    exact mul_le_mul_of_nonneg_right (hbound hx).1 (sq_nonneg ‖ξ‖)
  · have hcx_nonneg : 0 ≤ c x := hlam.le.trans (hbound hx).1
    have hcx_abs : |c x| ≤ Lam := by simpa [abs_of_nonneg hcx_nonneg] using (hbound hx).2
    exact abs_dotProduct_smul_one_mulVec_le_of_abs_le hcx_abs η ξ

/-- A constant isotropic coefficient field is uniformly elliptic for any explicit constants
`λ ≤ c ≤ Λ` with `0 < λ`. -/
lemma uniformlyEllipticOn_const_smul_one (Ω : Set X) {c lam Lam : ℝ} (hlam : 0 < lam)
    (hlamc : lam ≤ c) (hcLam : c ≤ Lam) :
    UniformlyEllipticOn Ω (fun _ => c • (1 : Matrix n n ℝ)) lam Lam :=
  uniformlyEllipticOn_smul_one Ω (fun _ => c) hlam (hlamc.trans hcLam)
    (fun {_} _ => ⟨hlamc, hcLam⟩)

/-- **Interpolating two uniformly elliptic fields.** Let `a` be uniformly elliptic on `Ω` and `b`
on the whole space, with the same constants `λ, Λ`, and let `χ` take values in `[0, 1]` and vanish
off `Ω`. Then `χ a + (1 - χ) b` is uniformly elliptic on the whole space with the same constants.

It agrees with `a` where `χ = 1`, so this extends a coefficient field given on `Ω` to the whole
space without changing it near a compact subset of `Ω`. -/
lemma UniformlyEllipticOn.smul_add_one_sub_smul (ha : UniformlyEllipticOn Ω a lam Lam)
    (hb : UniformlyEllipticOn Set.univ b lam Lam) {χ : X → ℝ} (hχ : ∀ x, χ x ∈ Set.Icc 0 1)
    (hχΩ : ∀ x ∉ Ω, χ x = 0) :
    UniformlyEllipticOn Set.univ (fun x => χ x • a x + (1 - χ x) • b x) lam Lam := by
  refine UniformlyEllipticOn.of_bounds ha.pos ha.le (fun {x} _ ξ => ?_) (fun {x} _ η ξ => ?_)
  · -- Off `Ω` the weight `χ x` vanishes, so the bound for `a` is only needed on `Ω`.
    have hA : χ x * (lam * ‖ξ‖ ^ 2) ≤ χ x * (a x).toQuadraticForm' ξ := by
      by_cases hx : x ∈ Ω
      · exact mul_le_mul_of_nonneg_left (ha.lower_bound hx ξ) (hχ x).1
      · simp [hχΩ x hx]
    have hB := mul_le_mul_of_nonneg_left (hb.lower_bound (Set.mem_univ x) ξ)
      (sub_nonneg.2 (hχ x).2)
    rw [toQuadraticForm'_add, _root_.add_apply, toQuadraticForm'_smul,
      toQuadraticForm'_smul]
    simp only [_root_.smul_apply, smul_eq_mul]
    linarith
  · have hA : χ x * |η ⬝ᵥ (a x *ᵥ ξ)| ≤ χ x * (Lam * ‖η‖ * ‖ξ‖) := by
      by_cases hx : x ∈ Ω
      · exact mul_le_mul_of_nonneg_left (ha.upper_bound hx η ξ) (hχ x).1
      · simp [hχΩ x hx]
    have hB := mul_le_mul_of_nonneg_left (hb.upper_bound (Set.mem_univ x) η ξ)
      (sub_nonneg.2 (hχ x).2)
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    calc |χ x * (η ⬝ᵥ (a x *ᵥ ξ)) + (1 - χ x) * (η ⬝ᵥ (b x *ᵥ ξ))|
        ≤ χ x * |η ⬝ᵥ (a x *ᵥ ξ)| + (1 - χ x) * |η ⬝ᵥ (b x *ᵥ ξ)| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ x).1, abs_of_nonneg (sub_nonneg.2 (hχ x).2)]
      _ ≤ Lam * ‖η‖ * ‖ξ‖ := by linarith

end PDE

end TauCeti
