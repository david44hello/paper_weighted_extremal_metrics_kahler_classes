/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.Norm
public import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Lp.One

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# `L∞` as a normed algebra and a C⋆-algebra

For a normed ring `R`, the space `L∞(μ, R) = Lp R ∞ μ` of essentially bounded classes is a normed
ring under pointwise multiplication, on an arbitrary measure space. The product is Mathlib's
Hölder product `f • g` at the exponents `∞, ∞, ∞`, and the unit is the class of the constant
function one. It is commutative when `R` is, a normed algebra over `𝕜` when `R` is, and a star
ring with the pointwise involution when `R` is a normed star ring. When `R` is a C⋆-ring, so is
`L∞(μ, R)`: the essential supremum of `‖f‖ ^ 2` is the square of the essential supremum of `‖f‖`.

Consequently `L∞(μ, A)` is a (commutative) C⋆-algebra whenever `A` is. In particular
`Lp ℂ ∞ μ` is a commutative C⋆-algebra, so Mathlib's Gelfand duality
`gelfandStarTransform (Lp ℂ ∞ μ)` identifies it isometrically, as a C⋆-algebra, with the
continuous functions on its character space. When `μ ≠ 0`, `L∞(μ, R)` is nontrivial if `R` is,
and its unit has norm one if that of `R` does. Over a Dirac measure `Measure.dirac x₀`, every
element of `Lp 𝕜 ∞ (Measure.dirac x₀)` is a scalar in the image of `algebraMap`. Over counting
measure on a finite measurable-singleton space `α`, `MeasureTheory.Lp.countStarAlgEquiv`
identifies `α → R` with `Lp R ∞ Measure.count`.

The unit indicator of any measurable set `s`, represented in `L∞(μ, R)` by
`TauCeti.linftyIndicator μ R s hs`, is an idempotent (and a star projection when `R` is a normed
star ring), with multiplication corresponding to intersection of sets. Over a normed ring `R`
without zero divisors, these measurable-set indicators exhaust all idempotents of `Lp R ∞ μ`.

The file also records how `ofRealLI`, `reCLM`, and `imCLM` interact with `L∞` multiplication and
scalars, defines the pointwise square root `MeasureTheory.Lp.sqrtLp` on `Lp ℝ ∞ μ` to characterize
nonnegative classes as squares (`MeasureTheory.Lp.nonneg_iff_exists_mul_self`), and defines the
finite square function `MeasureTheory.Lp.squareFunction` of a tuple in `Lp E ∞ μ`.

The instances follow Mathlib's corresponding instances on the space `lp B ∞` of bounded families
(`lp.inftyNormedRing`, `lp.inftyNormedAlgebra`, `lp.inftyStarRing`, `lp.inftyCStarRing`), with
almost everywhere equalities in place of pointwise ones.

## Main declarations

* `MeasureTheory.Lp.smul_eq_mul`: the product is the Hölder product at exponents `∞, ∞, ∞`.
* `MeasureTheory.Lp.coeFn_mul`: the product is pointwise almost everywhere.
* `MeasureTheory.Lp.sum_mul_eq_of_ae_eq`: an almost everywhere identity `∑ₖ aₖ aⱼ = aⱼ` of
  representatives gives the same identity in `Lp R ∞ μ`.
* `MeasureTheory.Lp.smul_star_ae_eq_mul_star`: the Hölder product `g • star g` of a class
  almost everywhere equal to `f` is almost everywhere `f * star f`.
* `MeasureTheory.Lp.coeFn_algebraMap`: scalars act as almost everywhere constant classes.
* `MeasureTheory.Lp.exists_eq_algebraMap_dirac`: over a Dirac measure, every element of `L∞` is
  a scalar in the image of `algebraMap`.
* `MeasureTheory.Lp.countStarAlgEquiv`: over counting measure on a finite measurable-singleton
  space, `α → R` is star-isomorphic to `Lp R ∞ Measure.count`.
* `TauCeti.linftyIndicator_mul_linftyIndicator`, `TauCeti.isStarProjection_linftyIndicator`:
  algebraic and star properties of measurable-set indicators in `L∞`.
* `MeasureTheory.Lp.exists_measurableSet_eq_linftyIndicator_of_isIdempotentElem`: over a normed
  ring without zero divisors, every idempotent in `Lp R ∞ μ` is the unit indicator of a measurable
  set.
* `MeasureTheory.Lp.lpSMul_mul_assoc` and `MeasureTheory.Lp.mul_lpSMul_comm`: heterogeneous `L∞`
  scalar multiplication associates and commutes with multiplication in `Lp R ∞ μ`.
* The instances `NormedRing`, `NormedCommRing`, `NormedAlgebra`, `StarRing`, `CStarRing`,
  `CStarAlgebra` and `CommCStarAlgebra` on `Lp R ∞ μ`.
* `MeasureTheory.Lp.reCLM_mul`, `MeasureTheory.Lp.imCLM_mul`, `MeasureTheory.Lp.normLp_mul_self_eq`:
  real/imaginary parts and squared pointwise norm of products in `Lp 𝕜 ∞ μ`.
* `MeasureTheory.MemLp.sqrt_top`, `MeasureTheory.Lp.sqrtLp`,
  `MeasureTheory.Lp.nonneg_iff_exists_mul_self`: pointwise square roots and square characterization
  of nonnegative classes in `Lp ℝ ∞ μ`.
* `MeasureTheory.Lp.squareFunction`: bundled finite square function in `Lp ℝ ∞ μ`.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α R 𝕜 : Type*} {m : MeasurableSpace α} {μ : Measure α}

section NormedRing

variable [NormedRing R]

/-- Pointwise multiplication on `L∞(μ, R)`, given by the Hölder product at exponents
`∞, ∞, ∞`. -/
instance inftyMul : Mul (Lp R ∞ μ) where
  mul f g := f • g

theorem coeFn_mul (f g : Lp R ∞ μ) : ⇑(f * g) =ᵐ[μ] ⇑f * ⇑g :=
  coeFn_lpSMul f g

instance inftyRing : Ring (Lp R ∞ μ) where
  mul_assoc f g h := by
    ext
    filter_upwards [coeFn_mul (f * g) h, coeFn_mul f g, coeFn_mul f (g * h), coeFn_mul g h]
      with x h₁ h₂ h₃ h₄
    simp [h₁, h₂, h₃, h₄, mul_assoc]
  one_mul f := by
    ext
    filter_upwards [coeFn_mul 1 f, coeFn_one (E := R) (μ := μ)] with x h₁ h₂
    simp [h₁, h₂]
  mul_one f := by
    ext
    filter_upwards [coeFn_mul f 1, coeFn_one (E := R) (μ := μ)] with x h₁ h₂
    simp [h₁, h₂]
  left_distrib := Lp.add_smul
  right_distrib := Lp.smul_add
  zero_mul := Lp.zero_smul R ∞
  mul_zero := Lp.smul_zero R ∞

instance inftyNormedRing : NormedRing (Lp R ∞ μ) where
  dist_eq := dist_eq_norm
  norm_mul_le := Lp.norm_smul_le

end NormedRing

instance inftyNormedCommRing [NormedCommRing R] : NormedCommRing (Lp R ∞ μ) where
  mul_comm f g := by
    ext
    filter_upwards [coeFn_mul f g, coeFn_mul g f] with x h₁ h₂
    simp [h₁, h₂, mul_comm]

end MeasureTheory.Lp
