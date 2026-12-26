/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.VectorField

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The operators `∂` and `∂bar` on an almost complex manifold

Let `J` be a smooth almost complex structure on a manifold `M` and let `F` be a complex normed
space. On a complex-valued smooth form `φ` of type `(p,q)`, the operators `∂` and `∂bar` of `J` are
the components of type `(p+1,q)` and `(p,q+1)` of the exterior derivative `dφ`; on an arbitrary
smooth form they are defined by additivity over its type decomposition. They are complex-linear,
raise the bidegree by `(1,0)` and `(0,1)`, are exchanged by complex conjugation of the
coefficients, and commute with pullback along smooth pseudoholomorphic maps.

On an almost complex manifold `d` has two further components, of bidegrees `(2,-1)` and
`(-1,2)`, so `d ≠ ∂ + ∂bar` in general and `∂`, `∂bar` need not square to zero. On functions
`d = ∂ + ∂bar` always holds, and the squares of `∂` and `∂bar` on functions are given by the
Nijenhuis tensor `N_J = TauCeti.SmoothAlmostComplexStructure.nijenhuis`:
`∂bar ∂bar f(v, w) = -∂f(N_J(v, w)) / 4` and `∂∂f(v, w) = -∂bar f(N_J(v, w)) / 4`. These are the
evaluations of the components `∂bar ∂bar f` and `∂∂f` of `d²f = 0`, by the formulas of
`TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis` for the components of bidegree `(-1,2)`
and `(2,-1)` of `d` on one-forms. The component of type `(1,1)` of `d²f = 0` gives
`∂ ∂bar f + ∂bar ∂f = 0` on every almost complex manifold. Wherever `d = ∂ + ∂bar` on the forms of
two consecutive degrees, the components of `d² = 0` give `∂² = 0`, `∂bar² = 0` and
`∂ ∂bar + ∂bar ∂ = 0`. When `N_J = 0`, the components of bidegrees `(2,-1)` and `(-1,2)` of `d`
vanish in every degree, so `d = ∂ + ∂bar`, `∂² = 0`, `∂bar² = 0` and `∂ ∂bar + ∂bar ∂ = 0` on all
smooth forms.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.del`, `TauCeti.SmoothAlmostComplexStructure.delBar`: the
  operators `∂` and `∂bar` on complex-valued smooth forms.
* `TauCeti.SmoothForm.IsOfType.del_eq`, `TauCeti.SmoothForm.IsOfType.delBar_eq`: on a form of type
  `(p,q)`, they are the type-`(p+1,q)` and type-`(p,q+1)` components of `d`.
* `TauCeti.SmoothForm.IsOfType.mextDerivₗ_eq_add_del_add_delBar_add`: the four bidegrees of `d`.
* `TauCeti.SmoothAlmostComplexStructure.del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar`,
  `TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar`:
  wherever `d = ∂ + ∂bar`, `∂² = 0`, `∂bar² = 0` and `∂ ∂bar + ∂bar ∂ = 0`.
* `TauCeti.SmoothAlmostComplexStructure.delBar_delBar_apply`,
  `TauCeti.SmoothAlmostComplexStructure.del_del_apply`: the squares of `∂bar` and `∂` on functions
  through the Nijenhuis tensor.
* `TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del`: `∂ ∂bar f + ∂bar ∂f = 0`.
* `TauCeti.SmoothAlmostComplexStructure.del_apply_apply_eq_delFunction`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_apply_apply_eq_dbarFunction`: on functions, `∂`
  and `∂bar` are the operators `TauCeti.SmoothAlmostComplexStructure.delFunction` and
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction` on the underlying function.
* `TauCeti.SmoothAlmostComplexStructure.del_apply_apply`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_apply_apply`: on functions,
  `∂f(v) = (df(v) - i df(J v)) / 2` and `∂bar f(v) = (df(v) + i df(J v)) / 2`.
* `TauCeti.SmoothAlmostComplexStructure.delBar_apply_eq_zero_iff`,
  `TauCeti.SmoothAlmostComplexStructure.del_apply_eq_zero_iff`: `∂bar f` (respectively `∂f`)
  vanishes at a point exactly when `df ∘ J = i df` (respectively `-i df`).
* `TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero`:
  `d = ∂ + ∂bar` when `N_J = 0`.
* `TauCeti.SmoothAlmostComplexStructure.del_del_eq_zero_of_nijenhuis_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_delBar_eq_zero_of_nijenhuis_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del_of_nijenhuis_eq_zero`:
  `∂² = 0`, `∂bar² = 0` and `∂ ∂bar + ∂bar ∂ = 0` when `N_J = 0`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
-/

public section

noncomputable section

open scoped Manifold ContDiff ComplexConjugate

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

namespace TauCeti

/-! ### The operators `∂` and `∂bar` -/

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- The operator `∂` of an almost complex structure `J` on complex-valued smooth `k`-forms. On a
form of type `(p,q)` it is the type-`(p+1,q)` component of the exterior derivative, and it is
additive over the type decomposition. -/
def del : SmoothForm I M F k →ₗ[ℂ] SmoothForm I M F (k + 1) where
  toFun φ := ∑ pq ∈ Finset.antidiagonal k,
    J.typeProjection (pq.1 + 1) pq.2 (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ))
  map_add' φ ψ := by simp [Finset.sum_add_distrib]
  map_smul' c φ := by simp [Finset.smul_sum]

/-- The operator `∂bar` of an almost complex structure `J` on complex-valued smooth `k`-forms. On a
form of type `(p,q)` it is the type-`(p,q+1)` component of the exterior derivative, and it is
additive over the type decomposition. -/
def delBar : SmoothForm I M F k →ₗ[ℂ] SmoothForm I M F (k + 1) where
  toFun φ := ∑ pq ∈ Finset.antidiagonal k,
    J.typeProjection pq.1 (pq.2 + 1) (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ))
  map_add' φ ψ := by simp [Finset.sum_add_distrib]
  map_smul' c φ := by simp [Finset.smul_sum]

/-- `∂φ` is the sum over all types `(p,q)` of the type-`(p+1,q)` component of the exterior
derivative of the type-`(p,q)` component of `φ`. -/
theorem del_apply (φ : SmoothForm I M F k) :
    J.del φ = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection (pq.1 + 1) pq.2 (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) :=
  (rfl)

/-- `∂bar φ` is the sum over all types `(p,q)` of the type-`(p,q+1)` component of the exterior
derivative of the type-`(p,q)` component of `φ`. -/
theorem delBar_apply (φ : SmoothForm I M F k) :
    J.delBar φ = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection pq.1 (pq.2 + 1) (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) :=
  (rfl)

end SmoothAlmostComplexStructure

namespace SmoothForm

open SmoothAlmostComplexStructure

variable {J : SmoothAlmostComplexStructure I M} {φ : SmoothForm I M F k} {p q : ℕ}

/-- On a smooth form of type `(p,q)`, `∂` is the type-`(p+1,q)` component of the exterior
derivative. -/
theorem IsOfType.del_eq (h : φ.IsOfType J p q) :
    J.del φ = J.typeProjection (p + 1) q (mextDerivₗ I k φ) := by
  rw [del_apply]
  exact h.sum_typeProjection_eq (fun pq ψ ↦ J.typeProjection (pq.1 + 1) pq.2 (mextDerivₗ I k ψ))
    fun _ ↦ by simp

/-- On a smooth form of type `(p,q)`, `∂bar` is the type-`(p,q+1)` component of the exterior
derivative. -/
theorem IsOfType.delBar_eq (h : φ.IsOfType J p q) :
    J.delBar φ = J.typeProjection p (q + 1) (mextDerivₗ I k φ) := by
  rw [delBar_apply]
  exact h.sum_typeProjection_eq (fun pq ψ ↦ J.typeProjection pq.1 (pq.2 + 1) (mextDerivₗ I k ψ))
    fun _ ↦ by simp

/-- `∂` maps smooth forms of type `(p,q)` to smooth forms of type `(p+1,q)`. -/
theorem IsOfType.del (h : φ.IsOfType J p q) : (J.del φ).IsOfType J (p + 1) q := by
  rw [h.del_eq]
  exact J.isOfType_typeProjection (by rw [← h.add_eq]; ring) _

/-- `∂bar` maps smooth forms of type `(p,q)` to smooth forms of type `(p,q+1)`. -/
theorem IsOfType.delBar (h : φ.IsOfType J p q) : (J.delBar φ).IsOfType J p (q + 1) := by
  rw [h.delBar_eq]
  exact J.isOfType_typeProjection (by rw [← h.add_eq]; ring) _

/-- **The four bidegrees of `d`.** The exterior derivative of a smooth form of type `(p,q)` is the
sum of its components of types `(p+2,q-1)` and `(p-1,q+2)` and of `∂φ` and `∂bar φ`. -/
theorem IsOfType.mextDerivₗ_eq_add_del_add_delBar_add (h : φ.IsOfType J p q) :
    mextDerivₗ I k φ =
      J.typeProjection (p + 2) (q - 1) (mextDerivₗ I k φ) + J.del φ + J.delBar φ +
        J.typeProjection (p - 1) (q + 2) (mextDerivₗ I k φ) := by
  rw [h.del_eq, h.delBar_eq]
  exact h.mextDerivₗ_eq_typeProjection_add

end SmoothForm

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-! ### Type components of `∂` and `∂bar` -/

/-! ### Coefficient maps and pullback -/

section MapCoeff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {L : F →L[ℝ] G}

/-- A conjugate-linear coefficient map, such as complex conjugation, turns `∂` into `∂bar`. -/
theorem mapCoeff_del_of_map_smul_conj (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v)
    (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.del φ) = J.delBar (SmoothForm.mapCoeff L φ) := by
  simp only [del_apply, delBar_apply, map_sum, J.mapCoeff_typeProjection_of_map_smul_conj hL,
    ← SmoothForm.mextDerivₗ_mapCoeff]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun pq ↦
    J.typeProjection pq.1 (pq.2 + 1)
      (mextDerivₗ I k (J.typeProjection pq.1 pq.2 (SmoothForm.mapCoeff L φ))))

/-- A conjugate-linear coefficient map, such as complex conjugation, turns `∂bar` into `∂`. -/
theorem mapCoeff_delBar_of_map_smul_conj (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v)
    (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.delBar φ) = J.del (SmoothForm.mapCoeff L φ) := by
  simp only [del_apply, delBar_apply, map_sum, J.mapCoeff_typeProjection_of_map_smul_conj hL,
    ← SmoothForm.mextDerivₗ_mapCoeff]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun pq ↦
    J.typeProjection (pq.1 + 1) pq.2
      (mextDerivₗ I k (J.typeProjection pq.1 pq.2 (SmoothForm.mapCoeff L φ))))

end MapCoeff

/-! ### Squares when `d = ∂ + ∂bar` -/

section DelAddDelBar

variable {J}
  (hd : ∀ φ : SmoothForm I M F k, mextDerivₗ I k φ = J.del φ + J.delBar φ)
  (hd' : ∀ φ : SmoothForm I M F (k + 1), mextDerivₗ I (k + 1) φ = J.del φ + J.delBar φ)
include hd hd'

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then on a `k`-form `φ` of type `(p,q)`
the components of `d²φ = 0` of the types `(p+2,q)`, `(p+1,q+1)` and `(p,q+2)` are `∂∂φ`,
`∂ ∂bar φ + ∂bar ∂φ` and `∂bar ∂bar φ`, so these vanish. -/
private theorem del_del_and_delBar_delBar_of_isOfType {φ : SmoothForm I M F k} {p q : ℕ}
    (hφ : φ.IsOfType J p q) :
    J.del (J.del φ) = 0 ∧ J.del (J.delBar φ) + J.delBar (J.del φ) = 0 ∧
      J.delBar (J.delBar φ) = 0 := by
  have h : J.del (J.del φ) + J.delBar (J.del φ) + (J.del (J.delBar φ) + J.delBar (J.delBar φ)) =
      0 := by
    rw [← hd', ← hd', ← map_add, ← hd, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ,
      LinearMap.zero_apply]
  have h₂₀ := congrArg (J.typeProjection (p + 1 + 1) q) h
  have h₀₂ := congrArg (J.typeProjection p (q + 1 + 1)) h
  simp only [map_add, map_zero, hφ.del.del.typeProjection_self,
    hφ.delBar.delBar.typeProjection_self,
    hφ.del.delBar.typeProjection_of_ne (p' := p + 1 + 1) (q' := q) (by grind),
    hφ.delBar.del.typeProjection_of_ne (p' := p + 1 + 1) (q' := q) (by grind),
    hφ.delBar.delBar.typeProjection_of_ne (p' := p + 1 + 1) (q' := q) (by grind),
    hφ.del.del.typeProjection_of_ne (p' := p) (q' := q + 1 + 1) (by grind),
    hφ.del.delBar.typeProjection_of_ne (p' := p) (q' := q + 1 + 1) (by grind),
    hφ.delBar.del.typeProjection_of_ne (p' := p) (q' := q + 1 + 1) (by grind),
    add_zero, zero_add] at h₂₀ h₀₂
  refine ⟨h₂₀, ?_, h₀₂⟩
  rw [h₂₀, h₀₂, zero_add, add_zero] at h
  exact (add_comm _ _).trans h

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then `∂∂φ = 0` for every `k`-form `φ`. -/
theorem del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.del (J.del φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType (f := J.del ∘ₗ J.del)
    (fun _ _ _ _ hψ ↦ (del_del_and_delBar_delBar_of_isOfType hd hd' hψ).1) φ

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then `∂bar ∂bar φ = 0` for every
`k`-form `φ`. -/
theorem delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.delBar (J.delBar φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType (f := J.delBar ∘ₗ J.delBar)
    (fun _ _ _ _ hψ ↦ (del_del_and_delBar_delBar_of_isOfType hd hd' hψ).2.2) φ

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then `∂ ∂bar φ + ∂bar ∂φ = 0` for every
`k`-form `φ`. -/
theorem del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.del (J.delBar φ) + J.delBar (J.del φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType (f := J.del ∘ₗ J.delBar + J.delBar ∘ₗ J.del)
    (fun _ _ _ _ hψ ↦ (del_del_and_delBar_delBar_of_isOfType hd hd' hψ).2.1) φ

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then
`∂bar ∂φ = -∂ ∂bar φ`. -/
theorem delBar_del_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.delBar (J.del φ) = -J.del (J.delBar φ) :=
  eq_neg_of_add_eq_zero_right
    (del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar hd hd' φ)

end DelAddDelBar

/-! ### Functions -/

/-- On functions, `d = ∂ + ∂bar`. -/
theorem del_add_delBar_eq_mextDerivₗ (f : SmoothForm I M F 0) :
    J.del f + J.delBar f = mextDerivₗ I 0 f := by
  have hf := SmoothForm.isOfType_zero_zero f J
  rw [hf.del_eq, hf.delBar_eq]
  exact J.typeProjection_one_zero_add_zero_one _

/-- On functions, `∂` of the `0`-form `f` is the operator `∂` on the function `y ↦ f y`:
`∂f(v) = (J.delFunction f)(v)`. -/
theorem del_apply_apply_eq_delFunction (f : SmoothForm I M F 0) (x : M) (v : TangentSpace I x) :
    (J.del f).val x ![v] = J.delFunction (fun y ↦ f.val y 0) x v := by
  rw [(SmoothForm.isOfType_zero_zero f J).del_eq, delFunction_apply, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [coe_typeProjection, zero_add, ContinuousLinearMap.typeProjection_one_zero,
    LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    _root_.smul_apply, _root_.sub_apply]
  rw [ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one, mextDerivₗ_zero_apply,
    mextDerivₗ_zero_apply]

/-- On functions, `∂bar` of the `0`-form `f` is the operator `∂bar` on the function `y ↦ f y`:
`∂bar f(v) = (J.dbarFunction f)(v)`. -/
theorem delBar_apply_apply_eq_dbarFunction (f : SmoothForm I M F 0) (x : M)
    (v : TangentSpace I x) :
    (J.delBar f).val x ![v] = J.dbarFunction (fun y ↦ f.val y 0) x v := by
  rw [(SmoothForm.isOfType_zero_zero f J).delBar_eq, dbarFunction_apply, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [coe_typeProjection, zero_add, ContinuousLinearMap.typeProjection_zero_one,
    LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    _root_.smul_apply, _root_.add_apply]
  rw [ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one, mextDerivₗ_zero_apply,
    mextDerivₗ_zero_apply]

/-- **`∂` on functions.** For a smooth function `f`, `∂f(v) = (df(v) - i df(J v)) / 2`. -/
theorem del_apply_apply (f : SmoothForm I M F 0) (x : M) (v : TangentSpace I x) :
    (J.del f).val x ![v] = (2 : ℂ)⁻¹ • (mvfderiv I (fun y ↦ f.val y 0) x v -
      Complex.I • mvfderiv I (fun y ↦ f.val y 0) x (J x v)) := by
  rw [del_apply_apply_eq_delFunction, delFunction_apply, ← Complex.coe_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

/-- **`∂bar` on functions.** For a smooth function `f`, `∂bar f(v) = (df(v) + i df(J v)) / 2`. -/
theorem delBar_apply_apply (f : SmoothForm I M F 0) (x : M) (v : TangentSpace I x) :
    (J.delBar f).val x ![v] = (2 : ℂ)⁻¹ • (mvfderiv I (fun y ↦ f.val y 0) x v +
      Complex.I • mvfderiv I (fun y ↦ f.val y 0) x (J x v)) := by
  rw [delBar_apply_apply_eq_dbarFunction, dbarFunction_apply, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]

variable [FiniteDimensional ℝ E]

/-! ### Vanishing Nijenhuis tensor -/

end SmoothAlmostComplexStructure

end TauCeti
