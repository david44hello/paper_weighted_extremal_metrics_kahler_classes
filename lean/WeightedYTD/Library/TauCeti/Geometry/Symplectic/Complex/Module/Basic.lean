/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Complex.Module.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.AlmostComplex
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Module
public import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Realification
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
import WeightedYTD.Library.TauCeti.LinearAlgebra.Complex.Orientation

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Almost complex structures as complex module structures

A pointwise almost complex structure `J` on a real module `V` (a real-linear endomorphism with
`J ∘ J = -1`, from `TauCeti.AlmostComplexStructure`) is the same data as a complex vector space
structure on `V` extending the real one: scalar multiplication by `a + b·i` is `a • v + b • J v`,
and conversely multiplication by `i` recovers `J`. This file makes that classical correspondence
(McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, Section 2.1) precise.

The forward direction `AlmostComplexStructure.complexModule` turns `J` into a `Module ℂ V`; it is
deliberately a `def`, not an instance, because the complex structure depends on the chosen `J` and
is not canonical. The backward direction `AlmostComplexStructure.ofComplexModule` reads an almost
complex structure off any complex module structure compatible with the real scalars. The round-trip
lemmas say that `ofComplexModule` applied to `complexModule J` returns `J`, and that the module
structure induced from `ofComplexModule` recovers the original complex module structure.

## Main declarations

* `TauCeti.AlmostComplexStructure.complexModule`: the `Module ℂ V` with
  `(a + b·i) • v = a • v + b • J v`.
* `TauCeti.AlmostComplexStructure.complexModule_smul_def`: the defining scalar action.
* `TauCeti.AlmostComplexStructure.complexModule_I_smul`: `i • v = J v` in the induced module.
* `TauCeti.AlmostComplexStructure.complexModule_ofReal_smul`: the induced action restricts to the
  original real action.
* `TauCeti.AlmostComplexStructure.complexModule_isScalarTower`: `ℝ`, `ℂ`, `V` form a scalar tower.
* `TauCeti.AlmostComplexStructure.complexModule_continuousConstSMul`: for a continuous `J` on a
  topological module, multiplication by each complex scalar is continuous.
* `TauCeti.AlmostComplexStructure.ofRestrictScalars`: the canonical almost complex structure
  on a complex module with scalars restricted to the reals, using `RestrictScalars.realModule`.
* `TauCeti.AlmostComplexStructure.ofComplexModule`: the almost complex structure `v ↦ i • v` on a
  complex module.
* `TauCeti.AlmostComplexStructure.ofComplexModule_complexModule`: the round trip recovers `J`.
* `TauCeti.AlmostComplexStructure.complexModule_ofComplexModule`: the opposite round trip
  recovers the original complex module structure.
* `TauCeti.AlmostComplexStructure.exists_basis_apply_one_eq`: in finite dimension, `J` has an
  adapted real basis `(v₁, J v₁, …, vₙ, J vₙ)`, the real basis underlying a basis of the induced
  complex vector space.
* `TauCeti.AlmostComplexStructure.span_image_fst_lt_mem_invtSubmodule`: for an adapted basis, the
  span of the first `i` adapted pairs is `J`-invariant.
* `TauCeti.AlmostComplexStructure.complexRealFrame`: the real frame `(u₀, J u₀, u₁, J u₁, …)` of a
  family `u`, the real family underlying `u` in the induced complex vector space.
-/

public section

namespace TauCeti

namespace AlmostComplexStructure

variable {V : Type*}

section ToComplex

variable [AddCommGroup V] [Module ℝ V]

/-- The complex vector space structure on a real module `V` induced by an almost complex
structure `J`: the scalar `a + b·i` acts as `a • v + b • J v`.

This is a `def` rather than an instance because the complex structure is not canonical: it depends
on the chosen `J`. It uses `Complex.liftAux` to extend the real scalars through the endomorphism
algebra. Restricted to the real scalars it is the original `Module ℝ V`
(`complexModule_isScalarTower`, `complexModule_ofReal_smul`). -/
@[implicit_reducible]
def complexModule (J : AlmostComplexStructure V) : Module ℂ V :=
  Module.compHom V (Complex.liftAux J.toLinearMap (by
    simpa only [Module.End.mul_eq_comp, Module.End.one_eq_id] using J.square_neg)).toRingHom

/-- The defining formula for the complex action induced by an almost complex structure. -/
@[simp]
lemma complexModule_smul_def (J : AlmostComplexStructure V) (z : ℂ) (v : V) :
    letI := J.complexModule
    z • v = z.re • v + z.im • J v := by
  let := J.complexModule
  rw [MulAction.compHom_smul_def, Module.End.smul_def]
  exact congrArg (fun f : Module.End ℝ V => f v) (Complex.liftAux_apply J.toLinearMap _ z)

/-- The induced complex action restricts along `ℝ → ℂ` to the original real action. -/
lemma complexModule_ofReal_smul (J : AlmostComplexStructure V) (r : ℝ) (v : V) :
    letI := J.complexModule
    (r : ℂ) • v = r • v := by
  let := J.complexModule
  simp

/-- `ℝ`, `ℂ`, and `V` form a scalar tower for the induced complex structure: the real scalars act
the same whether through `ℝ` or through `ℂ`. -/
lemma complexModule_isScalarTower (J : AlmostComplexStructure V) :
    letI := J.complexModule
    IsScalarTower ℝ ℂ V := by
  let := J.complexModule
  exact IsScalarTower.of_algebraMap_smul fun r v => by
    simpa only [Complex.coe_algebraMap] using J.complexModule_ofReal_smul r v

end ToComplex

section Basis

variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- For a `J`-adapted basis `b`, the span of the first `i` adapted pairs `(b (j, 0), J b (j, 0))`
is `J`-invariant. -/
theorem span_image_fst_lt_mem_invtSubmodule (J : AlmostComplexStructure V) {n : ℕ}
    {b : Module.Basis (Fin n × Fin 2) ℝ V} (hb : ∀ i, b (i, 1) = J (b (i, 0))) (i : Fin n) :
    Submodule.span ℝ (b '' {r | r.1 < i}) ∈ Module.End.invtSubmodule J.toLinearMap := by
  rw [Module.End.mem_invtSubmodule, Submodule.span_le]
  rintro _ ⟨⟨j, a⟩, hj, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have hbS (a : Fin 2) : b (j, a) ∈ Submodule.span ℝ (b '' {r | r.1 < i}) :=
    Submodule.subset_span ⟨(j, a), hj, rfl⟩
  fin_cases a
  · exact hb j ▸ hbS 1
  · have : J.toLinearMap (b (j, 1)) = -b (j, 0) := by
      rw [hb]
      exact J.apply_apply _
    simpa [this] using hbS 0

end Basis

/-! ### Complex frames -/

end AlmostComplexStructure

end TauCeti


