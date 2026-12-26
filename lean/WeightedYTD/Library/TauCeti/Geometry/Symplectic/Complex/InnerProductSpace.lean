/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Complex.InnerProductSpace of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Complex.Module.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The complex inner product of an orthogonal complex structure

An orthogonal almost complex structure `J` on a real inner product space gives a complex
inner product `⟨v,w⟩ = ⟪v,w⟫_ℝ + i ⟪J v,w⟫_ℝ` on `J.complexModule`.
The construction preserves the original norm and real scalar action. It is a named choice of
structure rather than a global instance, since it depends on `J`.

`TauCeti.AlmostComplexStructure.norm_apply` supplies norm preservation from preservation of the
real inner product, and `TauCeti.AlmostComplexStructure.inner_apply_apply_of_norm_apply` the
converse; `TauCeti.AlmostComplexStructure.inner_apply_left_eq_neg_swap` the antisymmetry
`⟪J v, w⟫ = -⟪J w, v⟫`, and `TauCeti.AlmostComplexStructure.inner_apply_self` and
`TauCeti.AlmostComplexStructure.inner_self_apply` the orthogonality `⟪J v, v⟫ = ⟪v, J v⟫ = 0`.
Hence `p` and `J p` are orthogonal of equal norm, and Cauchy–Schwarz for the complex inner product
bounds the components of any vector along them
(`TauCeti.AlmostComplexStructure.inner_sq_add_inner_sq_le`). Consequently, by
`TauCeti.AlmostComplexStructure.norm_re_smul_add_im_smul`, the parametrization
`z ↦ Re z • n + Im z • J n` of the complex line of a unit vector `n` is isometric.
A map commuting with `J` and preserving the form `⟪J ·, ·⟫` is likewise an isometry
(`TauCeti.AlmostComplexStructure.norm_map_of_commute`).

Moving `J` across the trace of a bilinear form `β` over an orthonormal basis `f` changes its sign,
`∑ᵢ β(J fᵢ, fᵢ) = -∑ᵢ β(fᵢ, J fᵢ)` (`TauCeti.AlmostComplexStructure.sum_apply_apply_left_eq_neg`).

In finite dimension, a linear map `S` preserving the form `⟪J u, v⟫` satisfies `S J S† = J`
(`TauCeti.AlmostComplexStructure.apply_apply_adjoint_apply`).

Conversely, on a complex normed space whose norm comes from a real inner product, such as
`Re ⟪·, ·⟫_ℂ` on a complex inner product space, multiplication by `i` preserves that inner product
(`TauCeti.AlmostComplexStructure.real_inner_ofComplexModule_ofComplexModule`).

Conversely, on a complex inner product space the imaginary part `Im ⟪·, ·⟫` of the inner product,
when it is given as a symplectic form, is compatible with multiplication by `i`
(`TauCeti.SymplecticForm.compatible_ofComplexModule_of_forall_eq_im_inner`): its associated metric
`Im ⟪v, i w⟫` is the real inner product `Re ⟪v, w⟫`
(`TauCeti.SymplecticForm.apply_ofComplexModule_eq_inner`).

This is the usual Hermitian metric associated with an orthogonal complex structure; see
H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §5.
-/

public section

namespace TauCeti.AlmostComplexStructure

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthogonal almost complex structure preserves norms. -/
@[simp]
theorem norm_apply {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (v : V) : ‖J v‖ = ‖v‖ :=
  (J.toLinearMap.isometryOfInner hJ).norm_map v

/-- An almost complex structure preserving norms preserves the real inner product. This is the
converse of `TauCeti.AlmostComplexStructure.norm_apply`. -/
theorem inner_apply_apply_of_norm_apply {J : AlmostComplexStructure V}
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ :=
  (LinearMap.norm_map_iff_inner_map_map J.toLinearMap).mp hJ v w

/-- The complex inner product induced by an orthogonal complex structure, using the original
norm on `V` and the scalar action `J.complexModule`. Its real part is the original inner product.
-/
@[implicit_reducible]
noncomputable def complexInnerProductSpace (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) : InnerProductSpace ℂ V := by
  letI := J.complexModule
  let c : InnerProductSpace.Core ℂ V := by
    have hinner (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ := inner_apply_apply_of_norm_apply hJ v w
    have hswap (v w : V) : ⟪J v, w⟫ = -⟪v, J w⟫ :=
      J.bilinForm_apply_left_eq_neg_apply_right (g := innerₗ V) hinner v w
    refine
      { inner := fun v w ↦ ⟨⟪v, w⟫, ⟪J v, w⟫⟩
        conj_inner_symm := ?_
        re_inner_nonneg := fun v ↦ real_inner_self_nonneg
        add_left := ?_
        smul_left := ?_
        definite := ?_ }
    · intro v w
      apply Complex.ext
      · exact real_inner_comm _ _
      · simp only [Complex.conj_im]
        rw [hswap, neg_neg, real_inner_comm]
    · intro v w x
      apply Complex.ext <;> simp [inner_add_left, map_add]
    · intro v w z
      rw [J.complexModule_smul_def]
      apply Complex.ext <;>
        simp [inner_add_left, inner_smul_left, map_add, map_smul, hswap]; ring
    · intro v hv
      exact inner_self_eq_zero.mp (congrArg Complex.re hv)
  have hnorm (v : V) : Real.sqrt ⟪v, v⟫ = ‖v‖ :=
    (norm_eq_sqrt_real_inner v).symm
  -- Use the core norm only to establish scalar compatibility; the resulting structure below
  -- keeps the original normed additive group, hence also its topology and real scalar action.
  have hsmul (z : ℂ) (v : V) :
      Real.sqrt ⟪z • v, z • v⟫ = ‖z‖ * Real.sqrt ⟪v, v⟫ := by
    let := c.toNormedAddCommGroup
    let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
    exact norm_smul z v
  letI : NormedSpace ℂ V :=
    { norm_smul_le := fun z v ↦ by simpa only [hnorm] using (hsmul z v).le }
  exact
    { inner := c.inner
      conj_inner_symm := c.conj_inner_symm
      add_left := c.add_left
      smul_left := c.smul_left
      norm_sq_eq_re_inner := fun v ↦ norm_sq_eq_re_inner (𝕜 := ℝ) v }

/-- The Hermitian structure extends the caller's original real scalar action. -/
lemma complexInnerProductSpace_isScalarTower (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    letI := J.complexInnerProductSpace hJ
    IsScalarTower ℝ ℂ V := by
  let := J.complexInnerProductSpace hJ
  exact J.complexModule_isScalarTower

/-- The scalar action inherited from the Hermitian structure is the action defined by `J`. -/
lemma complexInnerProductSpace_smul_def (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (z : ℂ) (v : V) :
    letI := J.complexInnerProductSpace hJ
    z • v = z.re • v + z.im • J v := by
  let := J.complexInnerProductSpace hJ
  exact J.complexModule_smul_def z v

/-- The Hermitian metric has real part the original metric and imaginary part `⟪J v,w⟫_ℝ`.
-/
@[simp]
lemma complexInnerProductSpace_inner (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (v w : V) :
    letI := J.complexInnerProductSpace hJ
    inner ℂ v w = (inner ℝ v w : ℂ) + Complex.I * (inner ℝ (J v) w : ℂ) := by
  let := J.complexInnerProductSpace hJ
  apply Complex.ext <;> simp <;> rfl

end TauCeti.AlmostComplexStructure

