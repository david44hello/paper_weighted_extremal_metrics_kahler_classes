/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Pullback of rough bundle-valued differential forms

Pullback precomposes each alternating map with the manifold derivative. Its value fiber
at `x` is the original fiber at `f x`, so it works without a trivialization of the value
bundle. Both within-set and unrestricted pullbacks are total; their chain rules carry
the differentiability and unique-derivative hypotheses of Mathlib's `mfderivWithin`.
For a trivial value bundle, `mpullbackWithin` and `mpullback` retain the fixed coefficient
space. On model spaces they agree with precomposition by the Fréchet derivative.
Pullback at `x` only depends on the germ of `f` at `x`, within-set pullback at `x` only on the
value at `x` and the germ within the set, and when the derivative of `f` at `x`
is surjective it determines the form at `f x`. Pullback along a constant map sends every form
of positive degree to zero (`TauCeti.mpullback_const`). On a normed space, the pullback along a
translate `w ↦ u (w + c)` is the pullback along `u` at the translated point
(`TauCeti.mpullback_comp_add_right`), and on the plane `ℝ × ℝ` exchanging the coordinates changes
the sign of a two-form on the standard frame (`TauCeti.mpullback_comp_prod_swap_apply`).

This construction follows Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 14. The proofs reuse Mathlib's manifold chain rule and alternating-map composition.
-/

public section

noncomputable section

namespace TauCeti

open Set Filter
open scoped Manifold Topology

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace M''] [ChartedSpace H'' M''] {I'' : ModelWithCorners ℝ E'' H''}
  {k : ℕ}

section Definitions

variable {V : M' → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)]

/-- Pullback using the derivative within `s`; the value bundle is pulled back along `f`. -/
def bundleMpullbackWithin (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (s : Set M) (ω : RoughBundleForm I' M' V k) :
    RoughBundleForm I M (fun x ↦ V (f x)) k :=
  fun x ↦ (ω (f x)).compContinuousLinearMap (mfderivWithin I I' f s x)

/-- Evaluation of within-set pullback on tangent vectors. -/
@[simp]
theorem bundleMpullbackWithin_apply (f : M → M') (s : Set M)
    (ω : RoughBundleForm I' M' V k) (x : M) (v : Fin k → TangentSpace I x) :
    bundleMpullbackWithin I I' f s ω x v =
      ω (f x) (fun i ↦ mfderivWithin I I' f s x (v i)) := (rfl)

/-- Pullback of a rough form, with values in the pulled-back value bundle. -/
def bundleMpullback (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (ω : RoughBundleForm I' M' V k) :
    RoughBundleForm I M (fun x ↦ V (f x)) k :=
  fun x ↦ (ω (f x)).compContinuousLinearMap (mfderiv I I' f x)

/-- Evaluation of pullback on tangent vectors. -/
@[simp]
theorem bundleMpullback_apply (f : M → M') (ω : RoughBundleForm I' M' V k)
    (x : M) (v : Fin k → TangentSpace I x) :
    bundleMpullback I I' f ω x v = ω (f x) (fun i ↦ mfderiv I I' f x (v i)) := (rfl)

/-- The within-set construction on the whole manifold is ordinary pullback. -/
@[simp]
theorem bundleMpullbackWithin_univ (f : M → M') (ω : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f univ ω = bundleMpullback I I' f ω := by
  ext x v
  simp

/-- Within-set pullback preserves the zero form. -/
@[simp]
theorem bundleMpullbackWithin_zero (f : M → M') (s : Set M) :
    bundleMpullbackWithin I I' f s (0 : RoughBundleForm I' M' V k) = 0 := by
  ext x v
  simp

/-- Within-set pullback distributes over addition. -/
@[simp]
theorem bundleMpullbackWithin_add [∀ y, ContinuousAdd (V y)] (f : M → M') (s : Set M)
    (ω η : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f s (ω + η) =
      bundleMpullbackWithin I I' f s ω + bundleMpullbackWithin I I' f s η := by
  ext x v
  simp

/-- Pullback distributes over addition. -/
@[simp]
theorem bundleMpullback_add [∀ y, ContinuousAdd (V y)] (f : M → M')
    (ω η : RoughBundleForm I' M' V k) :
    bundleMpullback I I' f (ω + η) = bundleMpullback I I' f ω + bundleMpullback I I' f η := by
  simpa only [bundleMpullbackWithin_univ] using
    (bundleMpullbackWithin_add (I := I) (I' := I') f univ ω η)

/-- Within-set pullback commutes with scalar multiplication of the values, by any scalars
acting continuously on the fibres and commuting with the real action. -/
@[simp]
theorem bundleMpullbackWithin_smul {S : Type*} [Monoid S] [∀ y, DistribMulAction S (V y)]
    [∀ y, ContinuousConstSMul S (V y)] [∀ y, SMulCommClass ℝ S (V y)]
    (f : M → M') (s : Set M) (c : S) (ω : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f s (c • ω) = c • bundleMpullbackWithin I I' f s ω := by
  ext x v
  simp

/-- Pullback commutes with scalar multiplication of the values, by any scalars acting
continuously on the fibres and commuting with the real action. -/
@[simp]
theorem bundleMpullback_smul {S : Type*} [Monoid S] [∀ y, DistribMulAction S (V y)]
    [∀ y, ContinuousConstSMul S (V y)] [∀ y, SMulCommClass ℝ S (V y)]
    (f : M → M') (c : S) (ω : RoughBundleForm I' M' V k) :
    bundleMpullback I I' f (c • ω) = c • bundleMpullback I I' f ω := by
  simpa only [bundleMpullbackWithin_univ] using
    (bundleMpullbackWithin_smul (I := I) (I' := I') f univ c ω)

end Definitions

section Identity

variable {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)]

/-- Pullback by the identity fixes a rough form. -/
@[simp]
theorem bundleMpullback_id (ω : RoughBundleForm I M V k) : bundleMpullback I I id ω = ω := by
  ext x v
  simp [mfderiv_id]

end Identity

section Composition

variable {V : M'' → Type*} [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)]
  [∀ z, TopologicalSpace (V z)]

/-- The chain rule for bundle-valued pullback at one point. -/
theorem bundleMpullback_comp_at {f : M → M'} {g : M' → M''} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I'' g (f x))
    (ω : RoughBundleForm I'' M'' V k) :
    bundleMpullback I I'' (g ∘ f) ω x =
      bundleMpullback I I' f (bundleMpullback I' I'' g ω) x := by
  ext v
  simp [mfderiv_comp x hg hf]

/-- Pullback reverses composition of differentiable maps. -/
theorem bundleMpullback_comp {f : M → M'} {g : M' → M''}
    (hf : MDifferentiable I I' f) (hg : MDifferentiable I' I'' g)
    (ω : RoughBundleForm I'' M'' V k) :
    bundleMpullback I I'' (g ∘ f) ω =
      bundleMpullback I I' f (bundleMpullback I' I'' g ω) :=
  funext fun x ↦ bundleMpullback_comp_at (hf x) (hg (f x)) ω

end Composition

section FixedCoefficients

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousConstSMul ℝ F]

/-- Pullback of a fixed-coefficient form using the derivative within `s`, as a linear map. -/
def mpullbackWithin (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (s : Set M) : RoughForm I' M' F k →ₗ[ℝ] RoughForm I M F k where
  toFun ω := bundleMpullbackWithin I I' f s ω
  map_add' := bundleMpullbackWithin_add f s
  map_smul' := bundleMpullbackWithin_smul f s

/-- Evaluation of fixed-coefficient within-set pullback on tangent vectors. -/
@[simp]
theorem mpullbackWithin_apply (f : M → M') (s : Set M) (ω : RoughForm I' M' F k)
    (x : M) (v : Fin k → TangentSpace I x) :
    mpullbackWithin I I' f s ω x v =
      ω (f x) (fun i ↦ mfderivWithin I I' f s x (v i)) :=
  bundleMpullbackWithin_apply f s ω x v

/-- Pullback of a fixed-coefficient rough form along the manifold derivative, as a linear map. -/
def mpullback (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') : RoughForm I' M' F k →ₗ[ℝ] RoughForm I M F k where
  toFun ω := bundleMpullback I I' f ω
  map_add' := bundleMpullback_add f
  map_smul' := bundleMpullback_smul f

/-- Evaluation of fixed-coefficient pullback on tangent vectors. -/
@[simp]
theorem mpullback_apply (f : M → M') (ω : RoughForm I' M' F k)
    (x : M) (v : Fin k → TangentSpace I x) :
    mpullback I I' f ω x v = ω (f x) (fun i ↦ mfderiv I I' f x (v i)) :=
  bundleMpullback_apply f ω x v

/-- Evaluation of the pullback of a one-form on a tangent vector. -/
theorem mpullback_apply_one (f : M → M') (ω : RoughForm I' M' F 1) (x : M)
    (v : TangentSpace I x) :
    mpullback I I' f ω x ![v] = ω (f x) ![mfderiv I I' f x v] := by
  rw [mpullback_apply]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Pullback within the whole manifold is ordinary pullback. -/
@[simp]
theorem mpullbackWithin_univ (f : M → M') (ω : RoughForm I' M' F k) :
    mpullbackWithin I I' f univ ω = mpullback I I' f ω :=
  bundleMpullbackWithin_univ f ω

/-- Maps that agree near `x` within `s`, and at `x`, pull a form back within `s` to the same value
at `x`. -/
theorem _root_.Filter.EventuallyEq.mpullbackWithin_eq {f g : M → M'} {s : Set M} {x : M}
    (h : f =ᶠ[𝓝[s] x] g) (hx : f x = g x) (ω : RoughForm I' M' F k) :
    mpullbackWithin I I' f s ω x = mpullbackWithin I I' g s ω x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullbackWithin_apply, mpullbackWithin_apply, h.mfderivWithin_eq hx]
  -- `tangentSpaceCast` is the identity of the model space, so only the base point differs.
  change ω (f x) (fun i ↦ mfderivWithin I I' g s x (v i)) =
    ω (g x) (fun i ↦ mfderivWithin I I' g s x (v i))
  rw [hx]

/-- Maps that agree near `x` pull a form back to the same value at `x`. -/
theorem _root_.Filter.EventuallyEq.mpullback_eq {f g : M → M'} {x : M} (h : f =ᶠ[𝓝 x] g)
    (ω : RoughForm I' M' F k) : mpullback I I' f ω x = mpullback I I' g ω x := by
  rw [← mpullbackWithin_univ, ← mpullbackWithin_univ]
  exact (h.filter_mono nhdsWithin_le_nhds).mpullbackWithin_eq h.eq_of_nhds ω

/-- A pullback vanishes at every point where the form vanishes at the image point. -/
theorem mpullback_apply_eq_zero {f : M → M'} {ω : RoughForm I' M' F k} {x : M}
    (h : ω (f x) = 0) : mpullback I I' f ω x = 0 := by
  ext v
  simp [mpullback_apply, h]

/-- Pullback respects scalar multiplication of the coefficients, by any scalars acting
continuously on the coefficient space and commuting with the real action. -/
@[simp]
theorem mpullback_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [ContinuousConstSMul S F] [SMulCommClass ℝ S F] (f : M → M') (c : S)
    (ω : RoughForm I' M' F k) : mpullback I I' f (c • ω) = c • mpullback I I' f ω :=
  bundleMpullback_smul f c ω

/-- Pullback of a form multiplied pointwise by a scalar function multiplies the pullback by the
composite function, for any scalars acting continuously on the coefficient space and commuting
with the real action. -/
@[simp]
theorem mpullback_fun_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [ContinuousConstSMul S F] [SMulCommClass ℝ S F] (f : M → M') (c : M' → S)
    (ω : RoughForm I' M' F k) :
    mpullback I I' f (fun y ↦ c y • ω y) = fun x ↦ c (f x) • mpullback I I' f ω x := by
  funext x
  ext v
  simp only [mpullback_apply, smul_apply]

/-- Pullback by the identity fixes forms. -/
@[simp]
theorem mpullback_id (ω : RoughForm I M F k) : mpullback I I id ω = ω :=
  bundleMpullback_id ω

/-- The chain rule for fixed-coefficient forms at a point. -/
theorem mpullback_comp_at {f : M → M'} {g : M' → M''} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I'' g (f x))
    (ω : RoughForm I'' M'' F k) :
    mpullback I I'' (g ∘ f) ω x = mpullback I I' f (mpullback I' I'' g ω) x :=
  bundleMpullback_comp_at hf hg ω

/-- Pullback reverses composition of differentiable maps. -/
theorem mpullback_comp {f : M → M'} {g : M' → M''}
    (hf : MDifferentiable I I' f) (hg : MDifferentiable I' I'' g)
    (ω : RoughForm I'' M'' F k) :
    mpullback I I'' (g ∘ f) ω = mpullback I I' f (mpullback I' I'' g ω) :=
  bundleMpullback_comp hf hg ω

/-- The slice at `c` of the pullback of a form `θ` along a differentiable map `Φ : M × M' → M''` is
the pullback of `θ` along the map `Φ (·, c)`. -/
theorem mpullback_slice_mpullback {Φ : M × M' → M''} (hΦ : MDifferentiable (I.prod I') I'' Φ)
    (θ : RoughForm I'' M'' F k) (c : M') :
    mpullback I (I.prod I') (fun x ↦ (x, c)) (mpullback (I.prod I') I'' Φ θ) =
      mpullback I I'' (fun x ↦ Φ (x, c)) θ :=
  -- `fun x ↦ Φ (x, c)` is `Φ ∘ fun x ↦ (x, c)` by definition of composition.
  (mpullback_comp (mdifferentiable_id.prodMk mdifferentiable_const) hΦ θ).symm

end FixedCoefficients

end TauCeti
