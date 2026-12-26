-- The original file has no notice of its own. Its library is released under Apache 2.0 license as described in the file LICENSE.
-- Authors: The Formal Papers Authors
-- Shortened copy of the module PaperLib.Geometry.Complex.KahlerPotential of https://github.com/google-deepmind/formal-papers at commit da9b15ab8c97: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.DC
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Kahler
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Volume
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.DegreeZero
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.Wedge
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.LocalAtTarget
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.Rescale
public import WeightedYTD.Library.TauCeti.Topology.FiberBundle.Trivialization

/-!
# Kähler Forms, Smooth Potentials, and Monge–Ampère Volume

Kähler forms, smooth $d d^c$-potentials, and Monge–Ampère volume theory on complex manifolds
modelled without boundary on a complex normed space `E`: bidegree-`(1,1)` characterization of
`J`-invariant real `2`-forms, Kähler cone and biholomorphic pullback properties, bundled real
half-$d^c$ and $i\partial\bar{\partial}$ operators with complexification bridge, exactness and
convexity of smooth Kähler potentials, exactness of wedge-power differences, Stokes Monge–Ampère
volume invariance, symplectic/complex orientation agreement, strict volume positivity, unique
zero-mean potential normalization, and `[Nontrivial]` witnesses on `ℂ`.

## Main declarations

- `TauCeti.SmoothForm.ofFunctionₗ`, `TauCeti.SmoothTwoForm.invariant_iff_isOfType_one_one`,
  `TauCeti.SmoothTwoForm.IsKahlerForm`, `TauCeti.SmoothTwoForm.isKahlerForm_iff`,
  `TauCeti.SmoothTwoForm.IsKahler.smul_of_pos`,
  `TauCeti.SmoothTwoForm.IsKahler.convex_combination`,
  `TauCeti.SmoothTwoForm.IsKahler.mpullback_of_isLocalDiffeomorph`,
  `Diffeomorph.isKahler_mpullback_iff`.
- `TauCeti.realHalfDC`, `TauCeti.realIDelDelBar`, `TauCeti.mapCoeff_ofReal_realIDelDelBar`,
  `TauCeti.SmoothTwoForm.perturbedForm`, `TauCeti.SmoothTwoForm.kahlerPotentials`,
  `TauCeti.SmoothTwoForm.deRhamCohomology_mk_perturbedForm`,
  `TauCeti.SmoothTwoForm.IsKahler.isKahler_perturbedForm_iff`,
  `TauCeti.SmoothTwoForm.convex_kahlerPotentials`.
- `TauCeti.SmoothForm.wedgePow_sub_mem_exactForms`,
  `TauCeti.integralTopForm_perturbedForm_wedgePow_eq`,
  `TauCeti.integralTopForm_perturbedForm_volumeForm_eq`,
  `TauCeti.SmoothTwoForm.Tames.volumeOrientation_eq_complexManifoldOrientation`,
  `TauCeti.SmoothTwoForm.IsKahler.mongeAmpereVolume_pos`,
  `TauCeti.SmoothTwoForm.zeroMeanPotentialShift`,
  `TauCeti.SmoothTwoForm.IsKahler.existsUnique_add_const_integral_eq_zero`,
  `TauCeti.complexPlaneKahlerForm`, `TauCeti.isKahler_complexPlaneKahlerForm`,
  `TauCeti.not_isKahler_neg_complexPlaneKahlerForm`, `TauCeti.complexPlaneNegNormSq`,
  `TauCeti.complexPlaneNegNormSq_notMem_kahlerPotentials`.
-/

public section
noncomputable section
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

namespace TauCeti
namespace SmoothForm

section OfFunctionLinear

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bundled real-linear map sending `f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯` to its smooth `0`-form. -/
def ofFunctionₗ : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] SmoothForm I M F 0 where
  toFun := ofFunction
  map_add' _ _ := by ext x v; simp
  map_smul' _ _ := by ext x v; simp

end OfFunctionLinear
end SmoothForm

namespace SmoothTwoForm
section AlmostComplexAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ σ₁ σ₂ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- A smooth real `2`-form `σ` is `J`-invariant iff its complexification has bidegree `(1, 1)`. -/
theorem invariant_iff_isOfType_one_one (σ : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M) :
    σ.Invariant J ↔ (SmoothForm.mapCoeff Complex.ofRealCLM σ).IsOfType J 1 1 := by
  rw [invariant_iff, SmoothForm.isOfType_iff_forall]
  simp only [Nat.reduceAdd, true_and, ContinuousAlternatingMap.isOfType_iff, Nat.cast_one,
    sub_self, zero_mul, zero_smul, SmoothForm.coe_mapCoeff]
  refine ⟨fun h x ↦ ?_, fun h x v w ↦ ?_⟩
  · ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two,
      FunLike.coe_zero, Pi.zero_apply, RoughForm.mapCoeff_apply,
      RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
    have h1 : σ.eval₂ x (J x (J x (v 0))) (J x (v 1)) = σ.eval₂ x (J x (v 0)) (v 1) :=
      h x (J x (v 0)) (v 1)
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_apply, neg_eq_iff_eq_neg] at h1
    change ((σ.val x ![J x (v 0), v 1] : ℝ) : ℂ) + ((σ.val x ![v 0, J x (v 1)] : ℝ) : ℂ) = 0
    rw [h1]; push_cast; ring
  · have hx := congrArg (fun A : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ ↦ A ![v, J x w]) (h x)
    simp only [ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two,
      FunLike.coe_zero, Pi.zero_apply, RoughForm.mapCoeff_apply,
      Complex.ofRealCLM_apply] at hx
    have hJw : J.toEndomorphism x (J x w) = -w := J.apply_apply x w
    have hJv : J.toEndomorphism x v = J x v := rfl
    have hneg : σ.val x ![v, -w] = -σ.val x ![v, w] := by
      simpa only [SmoothBundleForm.eval₂_apply] using SmoothBundleForm.eval₂_neg_right σ x v w
    rw [hJv, hJw, hneg] at hx
    have hxR : σ.val x ![J x v, J x w] + -σ.val x ![v, w] = 0 := by exact_mod_cast hx
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]; linarith

/-- The sum of two `J`-invariant smooth two-forms is `J`-invariant. -/
theorem Invariant.add (h₁ : σ₁.Invariant J) (h₂ : σ₂.Invariant J) : (σ₁ + σ₂).Invariant J :=
  invariant_iff.mpr fun x v w ↦ by
    rw [SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_add, invariant_iff.mp h₁ x v w,
      invariant_iff.mp h₂ x v w]

/-- The negation of a `J`-invariant smooth two-form is `J`-invariant. -/
theorem Invariant.neg (h : σ.Invariant J) : (-σ).Invariant J :=
  invariant_iff.mpr fun x v w ↦ by
    rw [SmoothBundleForm.eval₂_neg, SmoothBundleForm.eval₂_neg, invariant_iff.mp h x v w]

/-- Convex combinations of smooth two-forms taming `J` tame `J`. -/
theorem Tames.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.Tames J) (h₂ : σ₂.Tames J) : (s • σ₁ + t • σ₂).Tames J := by
  rw [tames_iff] at h₁ h₂ ⊢
  intro x v hv
  rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, smul_eq_mul,
    smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [zero_add] at hst; subst hst; simpa using h₂ x v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos (h₁ x v hv)) (mul_nonneg ht (h₂ x v hv).le)

/-- Convex combinations of `J`-compatible smooth two-forms are `J`-compatible. -/
theorem Compatible.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.Compatible J) (h₂ : σ₂.Compatible J) : (s • σ₁ + t • σ₂).Compatible J :=
  ⟨(h₁.invariant.smul s).add (h₂.invariant.smul t), h₁.tames.convex_combination hs ht hst h₂.tames⟩

end AlmostComplexAlgebra

section KahlerForm

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real `2`-form `σ` on a finite-dimensional complex manifold `M` modelled on `𝓘(ℂ, E)`
is a **Kähler form** when `σ` satisfies `TauCeti.SmoothTwoForm.IsKahler` with respect to
`SmoothAlmostComplexStructure.ofComplexManifold E M`. -/
abbrev IsKahlerForm (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)

variable {E} {σ σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Unfolding characterization of `SmoothTwoForm.IsKahlerForm`. -/
@[simp, grind =] theorem isKahlerForm_iff :
    σ.IsKahlerForm E ↔
      σ.IsClosed ∧ σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  isKahler_ofComplexManifold_iff

/-- Every Kähler form on `M` is invariant under `ofComplexManifold E M`. -/
theorem IsKahler.invariant (hσ : σ.IsKahlerForm E) :
    σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.compatible.invariant

/-- Every Kähler form on `M` tames `ofComplexManifold E M`. -/
theorem IsKahler.tames (hσ : σ.IsKahlerForm E) :
    σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.compatible.tames

/-- Convex combinations of Kähler forms on `M` are Kähler forms. -/
theorem IsKahler.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.IsKahlerForm E) (h₂ : σ₂.IsKahlerForm E) : (s • σ₁ + t • σ₂).IsKahlerForm E :=
  isKahlerForm_iff.mpr ⟨(h₁.isClosed.smul s).add (h₂.isClosed.smul t),
    h₁.compatible.convex_combination hs ht hst h₂.compatible⟩

section Pullback

variable {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {τ : SmoothTwoForm 𝓘(ℝ, E') N}

/-- Pullback along a smooth local biholomorphism preserves Kähler forms. -/
theorem IsKahler.mpullback_of_isLocalDiffeomorph {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hτ : τ.IsKahlerForm E') :
    SmoothTwoForm.IsKahlerForm E
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff τ) := by
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine isKahlerForm_iff.mpr ⟨hτ.isClosed.mpullback f hfR.contMDiff, ⟨?_, ?_⟩⟩
  · rw [invariant_iff]; intro x v w
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hcomm v, hcomm w]
    exact invariant_iff.mp hτ.invariant (f x) _ _
  · rw [tames_iff]; intro x v hv
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v
    have hinj := (hfR.isInvertible_mfderiv (by simp) x).injective
    rw [SmoothForm.eval₂_mpullback, hcomm]
    exact tames_iff.mp hτ.tames (f x) _ fun h0 ↦ hv ((injective_iff_map_eq_zero _).mp hinj v h0)

/-- Pullback along a biholomorphism `Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N` preserves Kähler forms. -/
theorem IsKahler.mpullback_diffeomorph (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (hτ : τ.IsKahlerForm E') :
    SmoothTwoForm.IsKahlerForm E
      (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ) :=
  hτ.mpullback_of_isLocalDiffeomorph Φ.isLocalDiffeomorph

end Pullback
end KahlerForm
end SmoothTwoForm

section RealDDBar

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

/-- The **real half-$d^c$ primitive** operator `φ ↦ (1/2) Re (d^c (ι_ℂ φ₀))` sending a smooth real
function `φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` to a smooth real `1`-form, bundled as an `ℝ`-linear
map. -/
def realHalfDC : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
  (2⁻¹ : ℝ) •
    ((SmoothForm.mapCoeff Complex.reCLM).comp
      (((ofComplexManifold E M).dC.restrictScalars ℝ).comp
        ((SmoothForm.mapCoeff Complex.ofRealCLM).comp SmoothForm.ofFunctionₗ)))

/-- The **real $i\partial\bar{\partial}$-operator** `φ ↦ d (realHalfDC E φ)` sending a smooth real
function `φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` to a smooth real `2`-form, bundled as an `ℝ`-linear
map. -/
def realIDelDelBar : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] SmoothTwoForm 𝓘(ℝ, E) M :=
  (mextDerivₗ 𝓘(ℝ, E) 1).comp (realHalfDC E)

variable {E}

/-- Definitional formula for `TauCeti.realHalfDC`. -/
theorem realHalfDC_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realHalfDC E φ = (2⁻¹ : ℝ) • SmoothForm.mapCoeff Complex.reCLM ((ofComplexManifold E M).dC
      (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))) := by rw [realHalfDC]; rfl

/-- Definitional formula for `TauCeti.realIDelDelBar`. -/
theorem realIDelDelBar_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realIDelDelBar E φ = mextDerivₗ 𝓘(ℝ, E) 1 (realHalfDC E φ) := (rfl)

/-- Underlying rough form of `realIDelDelBar E φ` equals `mextDeriv (realHalfDC E φ).1`. -/
@[simp] theorem coe_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realIDelDelBar E φ).val = mextDeriv (realHalfDC E φ).val := by
  rw [realIDelDelBar_def, mextDerivₗ_apply]

/-- Pointwise evaluation of `realHalfDC`: `(realHalfDC E φ)_x(v) = -(1/2) dφ_x(J_M v)`. -/
@[simp, grind =]
theorem realHalfDC_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (realHalfDC E φ).val x ![v] =
      -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) := by
  let f : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)
  have hf_val : (fun y ↦ f.val y 0) = Complex.ofRealCLM ∘ φ := by funext y; simp [f]
  have hd (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ f.val y 0) x w = (mvfderiv 𝓘(ℝ, E) φ x w : ℂ) := by
    rw [hf_val]
    exact Complex.ofRealCLM.mvfderiv_comp_apply (φ.contMDiff.mdifferentiableAt (by simp)) w
  rw [realHalfDC_def, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    smul_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  change (2⁻¹ : ℝ) • Complex.reCLM (((ofComplexManifold E M).dC f).val x ![v]) = _
  rw [dC_apply]
  simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply,
    smul_apply, sub_apply]
  rw [delBar_apply_apply, del_apply_apply, hd, hd]
  have hcalc : Complex.I • ((2 : ℂ)⁻¹ • ((mvfderiv 𝓘(ℝ, E) φ x v : ℂ) +
      Complex.I • (mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) : ℂ)) -
    (2 : ℂ)⁻¹ • ((mvfderiv 𝓘(ℝ, E) φ x v : ℂ) -
      Complex.I • (mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) : ℂ))) =
    -((mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) : ℝ) : ℂ) := by
    simp only [smul_eq_mul]; ring_nf; simp [Complex.I_sq]
  rw [hcalc, Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re, smul_eq_mul]; ring

/-- Because `d^c` commutes with conjugation, `ι_ℂ (realHalfDC E φ) = (1/2) d^c (ι_ℂ φ₀)`. -/
theorem mapCoeff_ofReal_realHalfDC (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDC E φ) =
      (2⁻¹ : ℝ) • (ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)) := by
  let f : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)
  have hf_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) f = f := by ext x v; simp [f]
  have hdC_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      ((ofComplexManifold E M).dC f) = (ofComplexManifold E M).dC f := by
    rw [mapCoeff_conj_dC, hf_conj]
  rw [realHalfDC_def, map_smul]; congr 1; ext x v
  have hpt := congrArg (fun α : SmoothForm 𝓘(ℝ, E) M ℂ 1 ↦ α.val x v) hdC_conj
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply] at hpt ⊢
  exact Complex.conj_eq_iff_re.mp hpt

/-- Complexification of `realIDelDelBar E φ` as `(1/2) d d^c (ι_ℂ φ₀)`. -/
theorem mapCoeff_ofReal_realIDelDelBar_eq_half_d_dC (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar E φ) =
      (2⁻¹ : ℝ) • mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))) := by
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mapCoeff, mapCoeff_ofReal_realHalfDC,
    SmoothForm.mextDerivₗ_smul]

/-- **Complexification bridge**: `ι_ℂ (realIDelDelBar E φ) = i ∂ ∂bar (ι_ℂ φ₀)`. -/
theorem mapCoeff_ofReal_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar E φ) =
      Complex.I • (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))) := by
  rw [mapCoeff_ofReal_realIDelDelBar_eq_half_d_dC, mextDerivₗ_dC_ofComplexManifold, ← smul_assoc]
  congr 1; rw [Complex.real_smul]; push_cast; ring

/-- For every smooth real function `φ`, `realIDelDelBar E φ` is an exact smooth `2`-form. -/
theorem realIDelDelBar_mem_exactForms (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realIDelDelBar E φ ∈ exactForms 𝓘(ℝ, E) M 2 := by
  rw [exactForms_succ, LinearMap.mem_range]; exact ⟨realHalfDC E φ, rfl⟩

/-- For every smooth real function `φ`, `realIDelDelBar E φ` is `d`-closed. -/
theorem isClosed_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realIDelDelBar E φ).IsClosed := SmoothForm.isClosed_mextDerivₗ (realHalfDC E φ)

/-- For every smooth real function `φ`, `realIDelDelBar E φ` is `J_M`-invariant. -/
theorem invariant_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realIDelDelBar E φ).Invariant (ofComplexManifold E M) := by
  rw [SmoothTwoForm.invariant_iff_isOfType_one_one, mapCoeff_ofReal_realIDelDelBar]
  exact ((SmoothForm.isOfType_zero_zero _ (ofComplexManifold E M)).delBar.del).smul Complex.I

/-- The real half-$d^c$ primitive of any constant real function vanishes. -/
@[simp, grind =] theorem realHalfDC_const (c : ℝ) :
    realHalfDC E (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have hconst : ⇑(ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = fun _ : M ↦ c := (rfl)
  rw [hv, realHalfDC_apply, hconst]; simp [mvfderiv, mfderiv_const]

/-- The real $i\partial\bar{\partial}$-form of any constant real function vanishes. -/
@[simp, grind =] theorem realIDelDelBar_const (c : ℝ) :
    realIDelDelBar E (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  rw [realIDelDelBar_def, realHalfDC_const, map_zero]

end RealDDBar

namespace SmoothTwoForm

section Potentials

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The **perturbed smooth real two-form** `σ_φ = σ + dd^c_ℝ φ` associated to `σ` and `φ`. -/
def perturbedForm (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, E) M := σ + realIDelDelBar E φ

/-- Definitional formula for `SmoothTwoForm.perturbedForm`. -/
theorem perturbedForm_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.perturbedForm φ = σ + realIDelDelBar E φ := (rfl)

/-- Difference `σ.perturbedForm φ - σ` equals `realIDelDelBar E φ`. -/
@[simp]
theorem perturbedForm_sub_self (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.perturbedForm φ - σ = realIDelDelBar E φ := by
  rw [perturbedForm_def]; exact add_sub_cancel_left σ (realIDelDelBar E φ)

/-- Perturbing a `d`-closed two-form by `realIDelDelBar E φ` preserves `d`-closedness. -/
theorem _root_.TauCeti.SmoothForm.IsClosed.perturbedForm {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsClosed) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).IsClosed := hσ.add (isClosed_realIDelDelBar φ)

/-- The difference `σ.perturbedForm φ - σ` is an exact smooth two-form. -/
theorem perturbedForm_sub_mem_exactForms (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.perturbedForm φ - σ ∈ exactForms 𝓘(ℝ, E) M 2 := by
  rw [perturbedForm_sub_self]; exact realIDelDelBar_mem_exactForms φ

end Potentials
end SmoothTwoForm

namespace SmoothForm
section WedgePowExactness

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The first wedge power of a smooth two-form equals the form itself. -/
@[simp, grind =]
theorem wedgePow_one_twoForm [IsManifold I ∞ N] (σ : SmoothTwoForm I N) :
    σ.wedgePow 1 = σ := by
  ext x v; rw [σ.wedgePow_succ 0, coe_wedge]
  have h0 : (σ.wedgePow 0).val = RoughForm.ofFunction I fun _ ↦ (1 : ℝ) := by funext y; ext u; simp
  rw [h0, RoughForm.ofFunction_wedge_apply, one_mul]; rfl

/-- **Exactness of wedge-power differences.** On any smooth manifold `N`, if two `d`-closed smooth
two-forms `σ₁, σ₂ : SmoothTwoForm I N` differ by an exact `2`-form (`σ₂ - σ₁ ∈ exactForms I N 2`),
then for every integer `m ≥ 1`, `σ₂.wedgePow m - σ₁.wedgePow m` is `d`-exact in degree `2 * m`. -/
theorem wedgePow_sub_mem_exactForms [IsManifold I ∞ N] {σ₁ σ₂ : SmoothTwoForm I N}
    (h₁ : σ₁.IsClosed) (h₂ : σ₂.IsClosed) (hexact : σ₂ - σ₁ ∈ exactForms I N 2)
    {m : ℕ} (hm : 1 ≤ m) :
    σ₂.wedgePow m - σ₁.wedgePow m ∈ exactForms I N (2 * m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero =>
    change σ₂.wedgePow 1 - σ₁.wedgePow 1 ∈ exactForms I N 2
    rwa [wedgePow_one_twoForm, wedgePow_one_twoForm]
  | succ d ih =>
    have hprev := ih (Nat.succ_le_succ (Nat.zero_le d))
    have hdecomp : σ₂.wedgePow (d + 1 + 1) - σ₁.wedgePow (d + 1 + 1) =
        wedge (σ₂.wedgePow (d + 1) - σ₁.wedgePow (d + 1)) σ₂ +
          wedge (σ₁.wedgePow (d + 1)) (σ₂ - σ₁) := by
      rw [σ₂.wedgePow_succ (d + 1), σ₁.wedgePow_succ (d + 1), LinearMap.map_sub₂, map_sub]; abel
    rw [hdecomp]
    exact Submodule.add_mem (exactForms I N (2 * (d + 1 + 1)))
      (wedge_mem_exactForms_of_left_mem hprev ((mem_closedForms I σ₂).mpr (σ₂.isClosed_def.mp h₂)))
      (wedge_mem_exactForms_of_right_mem
        (wedgePow_mem_closedForms ((mem_closedForms I σ₁).mpr (σ₁.isClosed_def.mp h₁)) (d + 1))
        hexact)

end WedgePowExactness
end SmoothForm

section StokesInvariance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [T2Space M]

private theorem integralTopForm_eq_zero_of_mem_exactForms_succ {k : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (k + 1))) {α : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)}
    (hα : α ∈ exactForms 𝓘(ℝ, E) M (k + 1)) :
    integralTopForm o α.val = 0 := by
  rw [exactForms_succ, LinearMap.mem_range] at hα; obtain ⟨θ, rfl⟩ := hα; rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (θ.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

/-- On a compact Hausdorff complex manifold, for any `d`-closed smooth real two-form `σ`, any
smooth real function `φ`, and any orientation `o` in top degree `2 * n` (`1 ≤ n`),
`∫_M (σ_φ)^n = ∫_M σ^n`. -/
theorem SmoothForm.IsClosed.integralTopForm_perturbedForm_wedgePow_eq {n : ℕ} (hn1 : 1 ≤ n)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n))) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsClosed) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm o ((σ.perturbedForm φ).wedgePow n).val =
      integralTopForm o (σ.wedgePow n).val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hexact : (σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1) ∈
      exactForms 𝓘(ℝ, E) M ((2 * m + 1) + 1) :=
    SmoothForm.wedgePow_sub_mem_exactForms hσ (hσ.perturbedForm φ)
      (σ.perturbedForm_sub_mem_exactForms φ) (Nat.succ_le_succ (Nat.zero_le m))
  have hdecomp : ((σ.perturbedForm φ).wedgePow (m + 1)).val =
      (σ.wedgePow (m + 1)).val +
        ((σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1)).val := by
    rw [Submodule.coe_sub, add_sub_cancel]
  rw [hdecomp, integralTopForm_add_of_compactSpace o
    ((σ.wedgePow (m + 1)).isSmoothForm.of_le bot_le)
    (((σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1)).isSmoothForm.of_le bot_le),
    integralTopForm_eq_zero_of_mem_exactForms_succ o hexact, add_zero]

/-- **Stokes Monge–Ampère volume invariance (`ω_φ^n`).** On a compact Hausdorff complex manifold
`M` of complex dimension `n ≥ 1`, oriented by its canonical complex orientation, every smooth real
function `φ` satisfies `∫_M (σ_φ)^n = ∫_M σ^n` for any Kähler form `σ`. -/
theorem integralTopForm_perturbedForm_wedgePow_eq {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        ((σ.perturbedForm φ).wedgePow n).val =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).val :=
  hσ.isClosed.integralTopForm_perturbedForm_wedgePow_eq hn1 _ φ

end StokesInvariance

namespace SmoothTwoForm

section OrientationAgreement

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- If `σ` tames `ofComplexManifold E M` on a complex manifold of complex dimension `n`, its
symplectic volume orientation agrees with the canonical complex orientation of `M`. -/
theorem Tames.volumeOrientation_eq_complexManifoldOrientation {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    htame.isNondegenerate.volumeOrientation
        ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) =
      (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)) := by
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  ext x
  rw [IsNondegenerate.orientationAt_volumeOrientation, Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]
  let c : Module.Basis (Fin n) ℂ E := Module.finBasisOfFinrankEq ℂ E hn
  have hlin := (htame.isNondegenerate.tames_iff.mp htame) x
  have hb (i : Fin n) : c.complexToReal (i, 1) =
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x)
        (c.complexToReal (i, 0)) := by simp
  have hnT : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := hnR
  have heq_idx : finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) = complexRealIndexEquiv n := by
    ext ⟨i, k⟩; simp; omega
  refine (hlin.orientation_reindex (b := c.complexToReal) hb hnT (Nat.mul_comm n 2)).symm.trans ?_
  rw [Module.Basis.orientation_reindex, heq_idx]
  exact c.complexOrientation_eq_reindex hn.symm

end OrientationAgreement

section VolumePositivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a nonempty compact complex manifold of complex dimension `n ≥ 1`, any Kähler form `σ` has
strictly positive normalized symplectic volume `∫_M σ^n / n! > 0`. -/
theorem IsKahler.integralTopForm_volumeForm_pos [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) :
    0 < integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (σ.volumeForm n).val := by
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  have : NeZero (2 * n) := ⟨by omega⟩
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have ho : hσ.isNondegenerate.volumeOrientation hnR = o :=
    hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn
  have hpos_basis (x : M) (b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x))
      (hb : b.orientation = o.orientationAt x) : 0 < (σ.volumeForm n).val x b := by
    rw [← ho] at hb
    exact (hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let bE : Module.Basis (Fin (2 * n)) ℝ E := Module.finBasisOfFinrankEq ℝ E hnR
  let b₀ : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x₀) :=
    bE.adjustToOrientation (o.orientationAt x₀)
  have hb₀ : b₀.orientation = o.orientationAt x₀ := bE.orientation_adjustToOrientation _
  exact integralTopForm_pos o ((σ.volumeForm n).isSmoothForm.of_le bot_le)
    (isClosed_tsupport _).isCompact (fun x b hb ↦ (hpos_basis x b hb).le)
    ⟨x₀, b₀, hb₀, hpos_basis x₀ b₀ hb₀⟩

/-- **Monge–Ampère volume positivity.** On a nonempty compact complex manifold `M` of complex
dimension `n ≥ 1`, the total Monge–Ampère volume `V_σ = ∫_M σ^n` of any Kähler form `σ` is
strictly positive. -/
theorem IsKahler.mongeAmpereVolume_pos [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) :
    0 < integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (σ.wedgePow n).val := by
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have heq : (σ.wedgePow n).val = (n.factorial : ℝ) • (σ.volumeForm n).val := by
    funext x
    rw [Pi.smul_apply, volumeForm_apply, SmoothForm.wedgePow_apply, smul_smul,
      mul_inv_cancel₀ hfac.ne', one_smul]
  rw [heq, integralTopForm_smul]
  exact mul_pos hfac (hσ.integralTopForm_volumeForm_pos hn hn1)

end VolumePositivity
end SmoothTwoForm

end TauCeti
end
