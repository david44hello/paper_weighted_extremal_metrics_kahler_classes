/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.ImplicitFunction.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.InverseFunctionTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smoothness of the complemented-kernel implicit function theorem

Let `f : E → F` be a map between Banach spaces which is strictly differentiable at `a` with
surjective derivative `f'` whose kernel is complemented. Mathlib's
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented` straightens `f` near `a`: it is
the homeomorphism `x ↦ (f x, P (x - a))` onto a neighbourhood of `(f a, 0)` in `F × ker f'`, where
`P` is the continuous projection onto `ker f'` chosen by the complementation hypothesis, and its
inverse restricted to the slice `{f a} × ker f'` is the implicit function of `f`.

Mathlib records the strict differentiability of that homeomorphism and of its inverse. This file
adds the `C^n` statements, obtained from Mathlib's smooth inverse theorem for an
`OpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`, and the value of the inverse
homeomorphism at `(f a, 0)`.

Smoothness of the inverse at a point of the target needs the derivative of the coordinate map to
be invertible there. At the base point that is the hypothesis of the theorem; away from it, it is
supplied by `TauCeti.Analysis.Calculus.InverseFunctionTheorem`, on the open neighbourhood
`HasStrictFDerivAt.implicitCoordSource` of the base point that the inverse function theorem itself
produced. So the implicit function is `C^n` on a whole neighbourhood of the origin of the slice,
not only at the origin: enough to compare two implicit-function charts smoothly, which is what a
manifold structure on a level set asks for.

Mathlib's `ImplicitFunctionData.contDiffAt_implicitFunction` is a `C^n` implicit function theorem
for the same data. It does not cover the complemented-kernel results below: it is stated over
`[RCLike 𝕜]` and assumes `n ≠ 0`,
whereas the results below hold over an arbitrary `[NontriviallyNormedField K]` — the generality in
which the underlying homeomorphism, and its consumer `TauCeti.levelSetChart`, are stated — and for
every `n : ℕ∞ω`. For product domains over `RCLike` scalars, this file strengthens Mathlib's
pointwise conclusion to smoothness on one open neighbourhood.

The implicit-function chart `Φ x = (f x, P (x - a))` also shows that a function `g` is locally a
function of `f` as soon as its derivative vanishes on the kernel of the derivative of `f`. Read
through `Φ`, such a `g` has zero derivative along each slice `{y} × ker f'`, so it is constant on
the convex pieces of those slices. Near `a` it is therefore `h ∘ f` with `h y = g (Φ⁻¹ (y, 0))`,
and `h` is as smooth as `f` and `g`.

## Main results

* `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`: a `C^n` equation on an open set with
  invertible partial derivative has an implicit function which is `C^n` on one open neighbourhood.
* `ContDiffOn.exists_isOpen_contDiffOn_implicitParameter`: the case of a scalar unknown, solving
  `ℓ (H (λ, u)) = 0` for `λ` when `ℓ` is one on the derivative of `H` in the `λ` direction.
* `ContDiffAt.exists_contDiffAt_zero_continuation`: a zero of `f (p₀, ·)` with invertible
  derivative continues to a family of zeros of `f (p, ·)`, `C^n` at `p₀` and locally unique.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_symm_self`: the inverse
  homeomorphism sends `(f a, 0)` back to the base point `a`.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented`: the
  complemented-kernel implicit-function homeomorphism is as smooth as the equation, at every point
  where the equation is.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm`: so is its
  inverse, at the image `(f a, 0)` of the base point.
* `HasStrictFDerivAt.eventually_implicitFunctionOfComplemented_eq`: near `0`, Mathlib's two
  spellings of the implicit function agree.
* `ContinuousLinearMap.implicitCoordEquiv`: the derivative `x ↦ (f' x, P x)` of the coordinate
  map, as a continuous linear equivalence; its inverse is the inclusion on `{0} × ker f'`
  (`ContinuousLinearMap.implicitCoordEquiv_symm_apply_zero_mk`).
* `ContinuousLinearMap.exists_isInvertible_prod_ker_of_surjective`: over `ℝ` or `ℂ`, for an onto
  operator `f` with finite-dimensional kernel there is a continuous linear map `q` to its kernel
  making the pair `(f, q)` invertible.
* `ContinuousLinearMap.linearCoord`: for a surjective linear map `A` between finite-dimensional
  real spaces, the coordinates `x ↦ (A x, P x)` with `P` a projection onto `ker A`
  (`ContinuousLinearMap.linearCoord_apply_fst`, `ContinuousLinearMap.linearCoord_coe`),
  and the linear section `ContinuousLinearMap.linearSection` of `A`, `y ↦ L⁻¹ (y, 0)`
  (`ContinuousLinearMap.apply_linearSection`, `ContinuousLinearMap.linearCoord_linearSection`).
  Every `x` is `s (A x) + P x` (`ContinuousLinearMap.linearSection_add_linearCoord_snd`).
* `HasStrictFDerivAt.implicitCoordSource`: an open neighbourhood of the base point on which the
  derivative of the coordinate map stays invertible.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_congr` and
  `HasStrictFDerivAt.implicitCoordSource_congr`: both constructions depend only on the equation
  and the base point.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem`: the
  inverse homeomorphism is `C^n` at every point of the target coming from that neighbourhood.
* `HasStrictFDerivAt.surjective_of_mem_implicitCoordSource`: the derivative of the equation stays
  surjective on that neighbourhood.
* `HasStrictFDerivAt.exists_isSliceChart_preimage_zero`: near a point where a `C^n` map has
  surjective derivative with complemented kernel, a `C^n` ambient chart flattens its zero set onto
  that kernel.
* `ContDiffAt.exists_eventuallyEq_comp_of_ker_fderiv_le`: near such a point, a `C^n` function
  whose derivative vanishes on the kernel of the derivative of `f` is `h ∘ f` for a function `h`
  which is `C^n` at `f a`.
* `ContDiffOn.exists_openPartialHomeomorph_eqOn_fderiv_comp`: the local normal form of a
  submersion. Near such a point a `C^n` map is its derivative composed with a `C^n` diffeomorphism
  `Θ x = L⁻¹ (f x, P (x - a))`, where `L = ContinuousLinearMap.implicitCoordEquiv`, so in suitable
  source coordinates a submersion is a surjective linear map.
* `ContDiffOn.exists_straightening_of_surjective_fderiv`: in finite dimensions, a `C¹` map with
  surjective derivative at `x₀` is `Dθ(x₀) ∘ Ψ` for a `C¹` map `Ψ` whose derivative is invertible
  near `x₀`.
* `ContDiffOn.exists_openPartialHomeomorph_apply_eq_of_linearIndependent`: in finite dimensions,
  a `C^m` map to `ℝ^S`, `m ≥ 1`, whose derivative components are linearly independent has its
  components among the coordinates of a `C^m` chart with values in `ℝⁿ`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace ContinuousLinearMap

variable {K E F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]

/-- The derivative at the base point of the implicit-function coordinate map
`x ↦ (f x, P (x - a))`, as a continuous linear equivalence `E ≃L[K] F × ker f'`: it is
`x ↦ (f' x, P x)`, where `P` is the projection onto `ker f'` chosen by the complementation
hypothesis. -/
noncomputable def implicitCoordEquiv (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : E ≃L[K] F × f'.ker :=
  f'.equivProdOfSurjectiveOfIsCompl (Classical.choose hker) hf'
    (LinearMap.range_eq_of_proj (Classical.choose_spec hker))
    (LinearMap.isCompl_of_proj (Classical.choose_spec hker))

@[simp]
theorem coe_implicitCoordEquiv (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) :
    (f'.implicitCoordEquiv hf' hker : E →L[K] F × f'.ker) = f'.prod (Classical.choose hker) :=
  ContinuousLinearMap.ext fun x ↦ by
    simp [implicitCoordEquiv, ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply]

end ContinuousLinearMap

/-! ### Functions constant along the level sets of a submersion -/

end
