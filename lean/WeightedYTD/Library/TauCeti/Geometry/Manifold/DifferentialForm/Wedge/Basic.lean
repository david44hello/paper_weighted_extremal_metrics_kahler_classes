/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Bilinear

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Wedge products of bundle-valued rough differential forms

The paired wedge combines two rough forms with values in topological vector-bundle fibres by
a continuous bilinear pairing on each fibre. Its formula is the signed permutation sum divided
by the two factorials. This construction uses no norm or trivialization on the tangent fibres.
Pullback carries both the forms and their pairing to the source manifold. The output fibres
need only continuity of multiplication by each fixed scalar. A pairing that turns multiplication
by one scalar into multiplication by another, such as a complex-bilinear pairing or a Hermitian
metric, makes the wedge semilinear in the same way.

The normalization follows Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 14.
The algebraic alternatization follows the paired-wedge construction of Yury Kudryashov's
`DeRhamCohomology` project and Mathlib's `MultilinearMap.alternatization`.
-/

public section

noncomputable section

open TensorProduct
open scoped Manifold

namespace TauCeti

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  {V₁ V₂ V₃ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousConstSMul ℝ (V₃ x)]
  {k l : ℕ}

/-- The paired wedge of rough bundle-valued forms, normalized so that one-forms multiply
by the usual two-term alternating product. -/
def bundleWedgeWith (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b))
    (φ : RoughBundleForm I M V₁ k) (ψ : RoughBundleForm I M V₂ l) :
    RoughBundleForm I M V₃ (k + l) :=
  fun x ↦ ContinuousAlternatingMap.pairedWedge (μ x) (hμ x) (φ x) (ψ x)

/-- At each point, the bundle wedge is the paired wedge of the two fibre values. -/
@[simp]
theorem bundleWedgeWith_apply' (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b))
    (φ : RoughBundleForm I M V₁ k) (ψ : RoughBundleForm I M V₂ l) (x : M) :
    bundleWedgeWith μ hμ φ ψ x =
      ContinuousAlternatingMap.pairedWedge (μ x) (hμ x) (φ x) (ψ x) := (rfl)

/-- The fibrewise paired wedge is the signed permutation sum. -/
theorem bundleWedgeWith_apply (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b))
    (φ : RoughBundleForm I M V₁ k) (ψ : RoughBundleForm I M V₂ l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    bundleWedgeWith μ hμ φ ψ x v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          μ x (φ x (fun i ↦ v (σ (Fin.castAdd l i))))
            (ψ x (fun j ↦ v (σ (Fin.natAdd k j)))) := by
  simpa only [bundleWedgeWith] using
    (ContinuousAlternatingMap.pairedWedge_apply (μ x) (hμ x) (φ x) (ψ x) v)

/-- On two one-forms, the fibrewise wedge is the usual alternating product. -/
theorem bundleWedgeWith_apply_one_one
    (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b))
    (φ : RoughBundleForm I M V₁ 1) (ψ : RoughBundleForm I M V₂ 1)
    (x : M) (v w : TangentSpace I x) :
    bundleWedgeWith μ hμ φ ψ x ![v, w] =
      μ x (φ x ![v]) (ψ x ![w]) - μ x (φ x ![w]) (ψ x ![v]) := by
  simpa only [bundleWedgeWith] using
    (ContinuousAlternatingMap.pairedWedge_apply_one_one (μ := μ x) (hμ x) (φ x) (ψ x) v w)

/-- Swapping the factors of a fibrewise paired wedge flips the pairing and contributes the graded
sign. This applies to arbitrary value bundles, with no norm on the tangent fibres or values. -/
theorem bundleWedgeWith_flip
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousConstSMul ℝ (V₂ x)]
    (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b))
    (φ : RoughBundleForm I M V₁ k) (ψ : RoughBundleForm I M V₂ l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    bundleWedgeWith μ hμ φ ψ x v =
      (-1 : ℝ) ^ (k * l) •
        bundleWedgeWith
          (fun y ↦ (μ y).toLinearMap.pairingFlip (hμ y))
          (fun y ↦ (μ y).toLinearMap.continuous_uncurry_pairingFlip (hμ y))
          ψ φ x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simpa only [bundleWedgeWith] using
    ContinuousAlternatingMap.pairedWedge_flip (μ x) (hμ x) (φ x) (ψ x) v

/-- If each fibrewise pairing turns multiplication by `c` in its second argument into
multiplication by `d`, then so does the fibrewise paired wedge in its second form. -/
theorem bundleWedgeWith_smul_right_of_map_smul {S S' : Type*} [Monoid S]
    [∀ x, DistribMulAction S (V₂ x)] [∀ x, ContinuousConstSMul S (V₂ x)]
    [∀ x, SMulCommClass ℝ S (V₂ x)] [Monoid S'] [∀ x, DistribMulAction S' (V₃ x)]
    [∀ x, ContinuousConstSMul S' (V₃ x)] [∀ x, SMulCommClass ℝ S' (V₃ x)]
    (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b)) {c : S} {d : S'}
    (hcd : ∀ x a b, μ x a (c • b) = d • μ x a b)
    (φ : RoughBundleForm I M V₁ k) (ψ : RoughBundleForm I M V₂ l) :
    bundleWedgeWith μ hμ φ (c • ψ) = d • bundleWedgeWith μ hμ φ ψ := by
  funext x
  exact ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul (μ x) (hμ x) (hcd x)
    (φ x) (ψ x)

/-- The fibrewise paired wedge vanishes when its first form is zero. -/
@[simp]
theorem bundleWedgeWith_zero_left (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b))
    (ψ : RoughBundleForm I M V₂ l) :
    bundleWedgeWith μ hμ (0 : RoughBundleForm I M V₁ k) ψ = 0 := by
  funext x
  exact ContinuousAlternatingMap.pairedWedge_zero_left (μ x) (hμ x) (ψ x)

/-- The fibrewise paired wedge vanishes when its second form is zero. -/
@[simp]
theorem bundleWedgeWith_zero_right (μ : (x : M) → V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x)
    (hμ : ∀ x, Continuous (Function.uncurry fun a b ↦ μ x a b))
    (φ : RoughBundleForm I M V₁ k) :
    bundleWedgeWith μ hμ φ (0 : RoughBundleForm I M V₂ l) = 0 := by
  funext x
  exact ContinuousAlternatingMap.pairedWedge_zero_right (μ x) (hμ x) (φ x)

end TauCeti

namespace TauCeti

variable {E H M E' H' M' F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [SeminormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ}

namespace RoughForm

/-- The paired wedge of fixed-coefficient rough forms. It is the trivial-value-bundle
specialization of `bundleWedgeWith`. -/
def wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) : RoughForm I M F₃ (k + l) :=
  bundleWedgeWith (fun _ ↦ μ) (fun _ ↦ μ.continuous₂) φ ψ

/-- A fixed-coefficient wedge evaluates through the pointwise paired wedge. -/
theorem wedgeWith_apply' (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) (x : M) :
    φ.wedgeWith μ ψ x = ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (φ x) (ψ x) :=
  by simp only [wedgeWith, bundleWedgeWith]

/-- Evaluation of the fixed-coefficient paired wedge. -/
theorem wedgeWith_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    φ.wedgeWith μ ψ x v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          μ (φ x (fun i ↦ v (σ (Fin.castAdd l i))))
            (ψ x (fun j ↦ v (σ (Fin.natAdd k j)))) :=
  bundleWedgeWith_apply _ _ φ ψ x v

/-- If the pairing turns multiplication by `c` in its second argument into multiplication by
`d`, then so does the paired rough-form wedge in its second form. For a complex-bilinear pairing
of complex coefficient spaces this is complex-linearity in the second form. -/
theorem wedgeWith_smul_right_of_map_smul {S S' : Type*} [Monoid S] [DistribMulAction S F₂]
    [ContinuousConstSMul S F₂] [SMulCommClass ℝ S F₂] [Monoid S'] [DistribMulAction S' F₃]
    [ContinuousConstSMul S' F₃] [SMulCommClass ℝ S' F₃] (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    {c : S} {d : S'} (hcd : ∀ a b, μ a (c • b) = d • μ a b)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) :
    φ.wedgeWith μ (c • ψ) = d • φ.wedgeWith μ ψ := by
  simpa only [wedgeWith] using
    (bundleWedgeWith_smul_right_of_map_smul (fun _ ↦ μ) (fun _ ↦ μ.continuous₂) (fun _ ↦ hcd) φ ψ)

/-- The paired rough-form wedge vanishes when its first form is zero. -/
@[simp]
theorem wedgeWith_zero_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (ψ : RoughForm I M F₂ l) :
    (0 : RoughForm I M F₁ k).wedgeWith μ ψ = 0 := by
  simpa only [wedgeWith] using
    (bundleWedgeWith_zero_left (fun _ ↦ μ) (fun _ ↦ μ.continuous₂) ψ)

/-- The paired rough-form wedge vanishes when its second form is zero. -/
@[simp]
theorem wedgeWith_zero_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) :
    φ.wedgeWith μ (0 : RoughForm I M F₂ l) = 0 := by
  simpa only [wedgeWith] using
    (bundleWedgeWith_zero_right (fun _ ↦ μ) (fun _ ↦ μ.continuous₂) φ)

/-- Swapping the factors of a paired rough-form wedge flips the pairing and contributes the
graded sign. The argument reindexing is the canonical cast between the two degree sums. -/
theorem wedgeWith_flip (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    φ.wedgeWith μ ψ x v =
      (-1 : ℝ) ^ (k * l) •
        ψ.wedgeWith μ.flip φ x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  have hμ : Continuous (Function.uncurry fun a b ↦ μ a b) := μ.continuous₂
  simpa only [wedgeWith, bundleWedgeWith, ContinuousLinearMap.pairingFlip_eq_flip,
    Function.uncurry_apply_pair] using
    bundleWedgeWith_flip (μ := fun _ ↦ μ) (hμ := fun _ ↦ hμ) φ ψ x v

/-- A symmetric fibrewise pairing gives the graded-commutativity identity for rough forms. -/
theorem wedgeWith_comm (μ : F₁ →L[ℝ] F₁ →L[ℝ] F₃)
    (hμ : ∀ a b, μ a b = μ b a) (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₁ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    φ.wedgeWith μ ψ x v =
      (-1 : ℝ) ^ (k * l) • ψ.wedgeWith μ φ x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  have hflip : μ.flip = μ := by
    ext a b
    exact hμ b a
  rw [wedgeWith_flip, hflip]

/-- The real wedge of rough forms uses multiplication as its fibrewise pairing. -/
def wedge (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) :
    RoughForm I M ℝ (k + l) :=
  φ.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) ψ

/-- The real-valued wedge specializes the paired wedge to multiplication. -/
theorem wedge_def (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) :
    φ.wedge ψ = φ.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) ψ := (rfl)

/-- Evaluation of the real-valued rough-form wedge in every degree. -/
theorem wedge_apply (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    φ.wedge ψ x v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          (φ x (fun i ↦ v (σ (Fin.castAdd l i))) *
            ψ x (fun j ↦ v (σ (Fin.natAdd k j)))) := by
  simpa [wedge, ContinuousLinearMap.mul_apply'] using
    (wedgeWith_apply (ContinuousLinearMap.mul ℝ ℝ) φ ψ x v)

/-- The wedge of real-valued one-forms has the determinant normalization. -/
@[simp]
theorem wedge_apply_one_one (φ : RoughForm I M ℝ 1) (ψ : RoughForm I M ℝ 1)
    (x : M) (v w : TangentSpace I x) :
    φ.wedge ψ x ![v, w] =
      φ x ![v] * ψ x ![w] - φ x ![w] * ψ x ![v] := by
  simpa only [wedge, wedgeWith, ContinuousLinearMap.mul_apply'] using
    (bundleWedgeWith_apply_one_one (μ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
      (fun _ ↦ (ContinuousLinearMap.mul ℝ ℝ).continuous₂) φ ψ x v w)

/-- The wedge of the `0`-form of a function `f` with an `l`-form `φ` is the pointwise product
`f • φ`, read in degree `0 + l`. -/
theorem ofFunction_wedge_apply (f : M → ℝ) (φ : RoughForm I M ℝ l) (x : M)
    (v : Fin (0 + l) → TangentSpace I x) :
    (ofFunction I f).wedge φ x v = f x * φ x (fun i ↦ v (Fin.cast (zero_add l).symm i)) := by
  -- Each permutation of the `0 + l` slots acts on `φ` by its sign, so every summand of the
  -- alternation equals the unpermuted value and the sum cancels the factor `l!`.
  have hterm : ∀ σ : Equiv.Perm (Fin (0 + l)),
      Equiv.Perm.sign σ • (f x * φ x fun j ↦ v (σ (Fin.natAdd 0 j))) =
        f x * φ x (fun i ↦ v (Fin.cast (zero_add l).symm i)) := by
    intro σ
    have h := (φ x).map_perm (fun i ↦ v (Fin.cast (zero_add l).symm i))
      (((finCongr (zero_add l)).symm.trans σ).trans (finCongr (zero_add l)))
    rw [Equiv.Perm.sign_symm_trans_trans] at h
    have hv : ((fun i ↦ v (Fin.cast (zero_add l).symm i)) ∘
        ((((finCongr (zero_add l)).symm.trans σ).trans (finCongr (zero_add l))) :
          Fin l → Fin l)) = fun j ↦ v (σ (Fin.natAdd 0 j)) := by
      funext j
      simp [Fin.natAdd_zero]
    simp only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] at h
    rw [h, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul]
  rw [wedge_apply]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ofFunction_apply]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  simp [Finset.sum_const, Fintype.card_perm]
  field_simp

/-- The real wedge vanishes when its first form is zero. -/
@[simp]
theorem wedge_zero_left (ψ : RoughForm I M ℝ l) :
    (0 : RoughForm I M ℝ k).wedge ψ = 0 :=
  wedgeWith_zero_left (ContinuousLinearMap.mul ℝ ℝ) ψ

/-- The real wedge vanishes when its second form is zero. -/
@[simp]
theorem wedge_zero_right (φ : RoughForm I M ℝ k) :
    φ.wedge (0 : RoughForm I M ℝ l) = 0 :=
  wedgeWith_zero_right (ContinuousLinearMap.mul ℝ ℝ) φ

/-- Real-valued rough forms commute with the usual graded sign. -/
theorem wedge_comm (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    φ.wedge ψ x v = (-1 : ℝ) ^ (k * l) • ψ.wedge φ x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simpa only [wedge] using wedgeWith_comm (ContinuousLinearMap.mul ℝ ℝ)
    (fun a b ↦ mul_comm a b) φ ψ x v

/-- The wedge square of a real-valued rough form of odd degree vanishes. -/
theorem wedge_self_of_odd (hk : Odd k) (α : RoughForm I M ℝ k) : α.wedge α = 0 := by
  funext x
  exact ContinuousAlternatingMap.pairedWedge_self_eq_zero_of_odd
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ mul_comm hk (α x)

end RoughForm

/-- On a trivial value bundle, the bundle wedge is the fixed-coefficient rough-form wedge. -/
theorem bundleWedgeWith_trivial {F₁ F₂ F₃ : Type*}
    [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [SeminormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) :
    bundleWedgeWith (fun _ ↦ μ) (fun _ ↦ μ.continuous₂) φ ψ =
      RoughForm.wedgeWith μ φ ψ := by
  simp only [RoughForm.wedgeWith]

end TauCeti
