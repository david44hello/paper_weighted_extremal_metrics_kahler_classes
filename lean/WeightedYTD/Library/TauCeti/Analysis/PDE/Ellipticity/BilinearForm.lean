/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Ellipticity.BilinearForm of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fintype.Sort
import Mathlib.Topology.Algebra.Module.Equiv.Prod

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The matrix bilinear form on Euclidean space

This file attaches to each real square matrix `A : Matrix n n ℝ` the continuous bilinear form
`TauCeti.PDE.matrixBilinearForm A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ` given by
`(η, ξ) ↦ ηᵀ A ξ`, and collects its algebraic, topological, operator-norm, orthonormal-basis, and
pointwise quadratic-form / coercivity inequalities.

The uniform ellipticity predicate `TauCeti.PDE.UniformlyEllipticOn` built on top of this API lives
in `TauCeti.Analysis.PDE.Ellipticity.Basic`.

## Main declarations

* `TauCeti.PDE.matrixBilinearForm`: the bounded bilinear form `η, ξ ↦ ηᵀ A ξ` attached to
  a coefficient matrix.
* `TauCeti.PDE.norm_matrixBilinearForm_transpose`: transposing the coefficient matrix does not
  change the operator norm of the attached bilinear form.
* `TauCeti.PDE.matrixBilinearFormLinear`: the coefficient matrix-to-bilinear-form map as a
  continuous linear map.
* `TauCeti.PDE.aestronglyMeasurable_norm_matrixBilinearForm_sub`: the deviation
  `x ↦ ‖a(x) - A‖` of a measurable coefficient field from a constant matrix is measurable.
* `TauCeti.PDE.continuousOn_of_continuousOn_matrixBilinearForm` and
  `TauCeti.PDE.continuous_of_continuous_matrixBilinearForm`: a coefficient field whose
  bilinear forms vary continuously is continuous.
* `TauCeti.PDE.matrixBilinearForm_opNorm_le_of_upper_bound`: a pointwise bilinear upper
  bound controls the operator norm of the attached matrix bilinear form.
* `TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs`: the operator norm of the attached bilinear
  form is at most the sum of the absolute values of the entries.
* `TauCeti.PDE.norm_matrixBilinearForm_eq_norm_toEuclideanCLM`: the operator norm of the attached
  bilinear form is the operator norm of the matrix on Euclidean space;
  `TauCeti.PDE.norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub` is its form for differences.
* `TauCeti.PDE.norm_toEuclideanCLM_apply_le`: the operator norm of the attached bilinear form
  bounds the action of the matrix on Euclidean space.
* `TauCeti.PDE.abs_sum_mul_apply_single_mul_apply_single_le`: a bilinear upper bound controls
  the pairing of the matrix with the coordinates of two continuous linear functionals.
* `TauCeti.PDE.sum_inner_mul_matrixBilinearForm`: expansion of the first argument in the
  standard orthonormal basis.
* `TauCeti.PDE.matrixBilinearForm_eq_sum_inner_transpose`: expansion of the second argument,
  `ηᵀ A ξ = ∑ⱼ ⟪η, cⱼ⟫ ξⱼ` with `cⱼ` the columns of `A`.
* `TauCeti.PDE.le_of_mul_norm_sq_le_toQuadraticForm'_le`: two-sided bounds
  `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` force `λ ≤ Λ`.
* `TauCeti.PDE.mul_sq_mul_norm_sq_le_matrixBilinearForm_add`: the pointwise absorption
  estimate used in Caccioppoli inequalities.
* `TauCeti.PDE.opNorm_matrixBilinearForm_smul_one_le`: the bilinear form of `c • 1` has
  operator norm at most any bound for `|c|`.
-/

public section

namespace TauCeti

namespace PDE

open Matrix

/-! ### The matrix bilinear form -/

section BilinearForm

variable {n : Type*} [Fintype n]

/-- The continuous bilinear form attached to a real matrix on Euclidean space.

For a coefficient matrix `A`, this is the pointwise weak-form integrand
`(η, ξ) ↦ ηᵀ A ξ`. It is bundled as a continuous bilinear map so it can feed directly into
Mathlib's bounded-bilinear-form and Lax--Milgram APIs once the corresponding Sobolev spaces
are available. -/
noncomputable def matrixBilinearForm (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap
    ((Matrix.toBilin'Aux A).comp (EuclideanSpace.equiv n ℝ).toLinearEquiv.toLinearMap
      (EuclideanSpace.equiv n ℝ).toLinearEquiv.toLinearMap)

/-- The matrix bilinear form is the dot-product expression `ηᵀ A ξ`. -/
@[simp]
lemma matrixBilinearForm_apply (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A η ξ = η ⬝ᵥ (A *ᵥ ξ) := by
  rw [matrixBilinearForm, LinearMap.toContinuousBilinearMap_apply, LinearMap.BilinForm.comp_apply]
  simp [Matrix.toBilin'Aux, Matrix.toLinearMap₂'Aux, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

/-- Matrix bilinear forms are linear in scalar multiplication of the coefficient matrix. -/
lemma matrixBilinearForm_smul_apply (c : ℝ) (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (c • A) η ξ = c * matrixBilinearForm A η ξ := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, smul_mulVec, dotProduct_smul]
  simp [smul_eq_mul]

/-- Matrix bilinear forms are additive in the coefficient matrix. -/
lemma matrixBilinearForm_add_apply (A B : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (A + B) η ξ = matrixBilinearForm A η ξ + matrixBilinearForm B η ξ := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, matrixBilinearForm_apply,
    add_mulVec, dotProduct_add]

/-- The principal coefficient matrix-to-bilinear-form map as a continuous linear map. -/
noncomputable def matrixBilinearFormLinear :
    Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A =>
        matrixBilinearForm A
      map_add' := by
        intro A B
        ext η ξ
        exact matrixBilinearForm_add_apply A B η ξ
      map_smul' := by
        intro r A
        ext η ξ
        exact matrixBilinearForm_smul_apply r A η ξ }

/-- Applying `matrixBilinearFormLinear` recovers `matrixBilinearForm`. -/
@[simp]
lemma matrixBilinearFormLinear_apply (A : Matrix n n ℝ) :
    matrixBilinearFormLinear (n := n) A = matrixBilinearForm A :=
  by
    ext η ξ
    simp [matrixBilinearFormLinear]

/-- Matrix bilinear forms are subtractive in the coefficient matrix. -/
@[simp]
lemma matrixBilinearForm_sub (A B : Matrix n n ℝ) :
    matrixBilinearForm (A - B) = matrixBilinearForm A - matrixBilinearForm B := by
  simp only [← matrixBilinearFormLinear_apply, map_sub]

/-- Matrix bilinear forms are additive in the coefficient matrix. -/
@[simp]
lemma matrixBilinearForm_add (A B : Matrix n n ℝ) :
    matrixBilinearForm (A + B) = matrixBilinearForm A + matrixBilinearForm B := by
  simp only [← matrixBilinearFormLinear_apply, map_add]

/-- Matrix bilinear forms are homogeneous in the coefficient matrix. -/
@[simp]
lemma matrixBilinearForm_smul (c : ℝ) (A : Matrix n n ℝ) :
    matrixBilinearForm (c • A) = c • matrixBilinearForm A := by
  simp only [← matrixBilinearFormLinear_apply, map_smul]

/-- The zero coefficient matrix has the zero bilinear form. -/
@[simp]
lemma matrixBilinearForm_zero : matrixBilinearForm (0 : Matrix n n ℝ) = 0 := by
  simp only [← matrixBilinearFormLinear_apply, map_zero]

/-- The principal coefficient-to-bilinear-form map is continuous. -/
lemma continuous_matrixBilinearForm :
    Continuous (fun A : Matrix n n ℝ => matrixBilinearForm A) :=
  (matrixBilinearFormLinear (n := n)).continuous.congr fun A =>
    matrixBilinearFormLinear_apply A

section Continuity

variable {X : Type*} [TopologicalSpace X]

/-- A coefficient field is continuous on a set as soon as its matrix bilinear forms vary
continuously there: the entry `aⁱʲ(x)` is the value of `matrixBilinearForm (a x)` on the `i`-th
and `j`-th standard basis vectors. -/
lemma continuousOn_of_continuousOn_matrixBilinearForm {s : Set X} {a : X → Matrix n n ℝ}
    (ha : ContinuousOn (fun x => matrixBilinearForm (a x)) s) : ContinuousOn a s := by
  classical
  have hM : Continuous fun B : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ =>
      Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    continuous_matrix fun i j =>
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ)))).continuous
  refine (hM.comp_continuousOn ha).congr fun x _ => ?_
  ext i j
  simp

/-- A coefficient field is continuous as soon as its matrix bilinear forms vary continuously. -/
lemma continuous_of_continuous_matrixBilinearForm {a : X → Matrix n n ℝ}
    (ha : Continuous fun x => matrixBilinearForm (a x)) : Continuous a :=
  continuousOn_univ.1 (continuousOn_of_continuousOn_matrixBilinearForm ha.continuousOn)

end Continuity

/-- A pointwise bilinear upper bound gives the corresponding norm estimate for the bundled
continuous bilinear form. -/
lemma norm_matrixBilinearForm_le_of_upper_bound (A : Matrix n n ℝ) {Lam : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (η ξ : EuclideanSpace ℝ n) :
    ‖matrixBilinearForm A η ξ‖ ≤ Lam * ‖η‖ * ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using hA η ξ

/-- A pointwise bilinear upper bound controls the operator norm of the bundled matrix
bilinear form.

This is the matrix-coefficient specialization of Mathlib's
`ContinuousLinearMap.opNorm_le_bound₂`. -/
lemma matrixBilinearForm_opNorm_le_of_upper_bound (A : Matrix n n ℝ) {Lam : ℝ}
    (hLam_nonneg : 0 ≤ Lam) (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖matrixBilinearForm A‖ ≤ Lam := by
  refine (matrixBilinearForm A).opNorm_le_bound₂ hLam_nonneg ?_
  intro η ξ
  exact norm_matrixBilinearForm_le_of_upper_bound A hA η ξ

/-- The operator norm of a matrix bilinear form is at most the sum of the absolute values of the
entries of the matrix. -/
lemma norm_matrixBilinearForm_le_sum_abs (A : Matrix n n ℝ) :
    ‖matrixBilinearForm A‖ ≤ ∑ i, ∑ j, |A i j| := by
  refine matrixBilinearForm_opNorm_le_of_upper_bound A (by positivity) fun η ξ => ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  -- `|ηᵢ Aᵢⱼ ξⱼ| ≤ |Aᵢⱼ| ‖η‖ ‖ξ‖`, since each coordinate is bounded by the Euclidean norm.
  have hη : |η i| ≤ ‖η‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le η i
  have hξ : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  rw [abs_mul, abs_mul, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hη hξ (abs_nonneg _) (norm_nonneg _))
    (abs_nonneg _)

/-- A pointwise bilinear upper bound gives a radius-restricted estimate for the bundled
matrix bilinear form. -/
lemma matrixBilinearForm_apply_norm_le_of_upper_bound {A : Matrix n n ℝ} {Lam R S : ℝ}
    (hLam_nonneg : 0 ≤ Lam) (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    {η ξ : EuclideanSpace ℝ n} (hη : ‖η‖ ≤ R) (hξ : ‖ξ‖ ≤ S) :
    ‖matrixBilinearForm A η ξ‖ ≤ Lam * R * S :=
  (matrixBilinearForm A).le_of_opNorm₂_le_of_le
    (matrixBilinearForm_opNorm_le_of_upper_bound A hLam_nonneg hA) hη hξ

section OrthonormalBasis

open scoped InnerProductSpace

/-- A matrix bilinear form evaluated at the `i`-th standard basis vector in its first argument
is the contraction of the `i`-th row with the second argument. -/
theorem matrixBilinearForm_basisFun_left {A : Matrix n n ℝ} (i : n)
    (ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A (EuclideanSpace.basisFun n ℝ i) ξ =
      ∑ j, A i j * ⟪ξ, EuclideanSpace.basisFun n ℝ j⟫_ℝ := by
  classical
  simp only [EuclideanSpace.inner_basisFun_real]
  simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]

/-- Expanding the first argument of a matrix bilinear form in an orthonormal basis. -/
theorem sum_inner_mul_matrixBilinearForm {A : Matrix n n ℝ} (ξ η : EuclideanSpace ℝ n) :
    ∑ i, ⟪ξ, EuclideanSpace.basisFun n ℝ i⟫_ℝ *
        matrixBilinearForm A (EuclideanSpace.basisFun n ℝ i) η = matrixBilinearForm A ξ η := by
  conv_rhs => rw [← (EuclideanSpace.basisFun n ℝ).sum_repr' ξ]
  simp [map_sum, map_smul]

end OrthonormalBasis

end BilinearForm

/-! ### Matrix quadratic forms and pointwise coercivity -/

section QuadraticForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The identity matrix has quadratic form `‖ξ‖²`. -/
@[simp]
lemma toQuadraticForm'_one (ξ : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, one_mulVec]
  simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq ξ).symm

/-- The scalar identity matrix has quadratic form `c ‖ξ‖²`. -/
lemma toQuadraticForm'_smul_one (c : ℝ) (ξ : EuclideanSpace ℝ n) :
    (c • (1 : Matrix n n ℝ)).toQuadraticForm' ξ = c * ‖ξ‖ ^ 2 := by
  rw [toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul, toQuadraticForm'_one]

/-- The quadratic part of the matrix bilinear form is the matrix quadratic form. -/
lemma matrixBilinearForm_self (A : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A ξ ξ = A.toQuadraticForm' ξ := by
  rw [matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]

/-- A scalar multiple of the identity has operator integrand bounded by any upper bound for
the absolute value of the scalar. -/
lemma abs_dotProduct_smul_one_mulVec_le_of_abs_le {c Lam : ℝ} (hc : |c| ≤ Lam)
    (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul]
  simp only [smul_eq_mul, abs_mul]
  calc
    |c| * |η ⬝ᵥ ξ| ≤ |c| * (‖η‖ * ‖ξ‖) := by
      gcongr
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm η ξ
    _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
      have hnorm : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc hnorm

/-- The bilinear form of a scalar multiple of the identity has operator norm at most any upper
bound for the absolute value of the scalar. -/
lemma opNorm_matrixBilinearForm_smul_one_le {c Lam : ℝ} (hc : |c| ≤ Lam) :
    ‖matrixBilinearForm (c • (1 : Matrix n n ℝ))‖ ≤ Lam :=
  matrixBilinearForm_opNorm_le_of_upper_bound _ ((abs_nonneg c).trans hc)
    (abs_dotProduct_smul_one_mulVec_le_of_abs_le hc)

end QuadraticForm

end PDE

end TauCeti

namespace ContinuousOn

variable {n : Type*} [Fintype n]
variable {X : Type*} [TopologicalSpace X]

/-- A continuous principal coefficient field on a set gives a continuous field of principal
bilinear forms on that set. -/
lemma matrixBilinearForm {s : Set X} {a : X → Matrix n n ℝ} (ha : ContinuousOn a s) :
    ContinuousOn (fun x => TauCeti.PDE.matrixBilinearForm (a x)) s :=
  TauCeti.PDE.continuous_matrixBilinearForm.comp_continuousOn ha

end ContinuousOn

