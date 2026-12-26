-- The original file has no notice of its own. Its library is released under Apache 2.0 license as described in the file LICENSE.
-- Authors: The Formal Papers Authors
-- Shortened copy of the module PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes of https://github.com/google-deepmind/formal-papers at commit da9b15ab8c97: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.PaperLib.Geometry.Complex.KahlerPotential
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.DegreeZero
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Bidegree Vanishing, Wedge Products of Two-Forms, and $i\partial\bar{\partial}$ Stokes Symmetry

Foundational complex differential-form infrastructure supporting archimedean Monge–Ampère energy
and the Deligne/Bott–Chern multilinear intersection pairing on compact boundaryless complex
manifolds:

1. **Top-degree bidegree vanishing**:
   `ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_left`,
   `ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_right`,
   `TauCeti.SmoothForm.IsOfType.eq_zero_of_finrank_lt_left`, and
   `TauCeti.SmoothForm.IsOfType.eq_zero_of_finrank_lt_right`.
2. **Boundaryless $i\partial\bar{\partial}$ Stokes symmetry**:
   `TauCeti.integralTopForm_funSMul_realIDelDelBar_wedge_eq` and the underlying Leibniz identity
   `TauCeti.funSMul_realHalfDC_mextDeriv`.
3. **Ordered wedge products of smooth real two-forms**:
   `TauCeti.SmoothTwoForm.wedgeProd`, its coordinatewise multilinearity, permutation invariance
   (`TauCeti.SmoothTwoForm.wedgeProd_comp_perm`), closedness, and bidegree-`(k, k)` preservation.

## Main declarations

- `ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_left`,
  `ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_right`,
  `TauCeti.SmoothForm.IsOfType.eq_zero_of_finrank_lt_left`,
  `TauCeti.SmoothForm.IsOfType.eq_zero_of_finrank_lt_right`.
- `TauCeti.integralTopForm_funSMul_realIDelDelBar_wedge_eq`,
  `TauCeti.funSMul_realHalfDC_mextDeriv`, `TauCeti.cast_mem_exactForms`.
- `TauCeti.SmoothTwoForm.wedgeProd`, `TauCeti.SmoothTwoForm.wedgeProd_const`,
  `TauCeti.SmoothTwoForm.wedgeProd_update_add`, `TauCeti.SmoothTwoForm.wedgeProd_update_smul`,
  `TauCeti.SmoothTwoForm.wedgeProd_coord_zero`, `TauCeti.SmoothTwoForm.wedgeProd_comp_perm`,
  `TauCeti.SmoothTwoForm.wedgeProd_cons`, `TauCeti.SmoothTwoForm.wedgeProd_isClosed`,
  `TauCeti.SmoothTwoForm.wedgeProd_isOfType`.
-/

@[expose] public section
noncomputable section

open Finset Function Filter
open scoped Manifold ContDiff ComplexConjugate Topology TauCeti.ComplexManifold

section BidegreeVanishing

private lemma smul_rearrange_aux {F : Type*} [AddCommGroup F] [Module ℂ F]
    (a b : ℂ) (x y : F) (h1 : a + Complex.I = b) (h2 : -1 + Complex.I * a = b * Complex.I) :
    (a • x - y) + Complex.I • (a • y + x) = b • (x + Complex.I • y) := by
  have hL : (a • x - y) + Complex.I • (a • y + x) =
      (a + Complex.I) • x + (-1 + Complex.I * a) • y := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ y, smul_add, smul_smul, ← one_smul ℂ (Complex.I • x),
      smul_smul, one_mul, add_smul, add_smul]
    abel
  rw [hL, h1, h2, ← smul_smul, ← smul_add]

namespace ContinuousAlternatingMap

section InteriorType

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  [ContinuousConstSMul ℝ F]

private lemma interior_alternatingDerivation_apply {k : ℕ} (J : V →L[ℝ] V) (v : V)
    (η : V [⋀^Fin (k + 1)]→L[ℝ] F) :
    curryLeftTopologicalLinear ℂ v (J.alternatingDerivation η) =
      J.alternatingDerivation (curryLeftTopologicalLinear ℂ v η) +
        curryLeftTopologicalLinear ℂ (J v) η := by
  ext w
  simp only [curryLeftTopologicalLinear_apply, curryLeftTopological_apply_apply,
    ContinuousLinearMap.alternatingDerivation_apply, _root_.add_apply,
    Fin.sum_univ_succ, Matrix.vecCons, Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ,
    ← Fin.cons_update]
  exact add_comm _ _

private lemma interior_add_isOfType {k p q : ℕ} {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v)
    {η : V [⋀^Fin (k + 1)]→L[ℝ] F} (hη : η.IsOfType J p (q + 1)) (v : V) :
    (curryLeftTopologicalLinear ℂ v η +
      Complex.I • curryLeftTopologicalLinear ℂ (J v) η).IsOfType J p q := by
  rw [isOfType_iff]
  refine ⟨by have := hη.add_eq; omega, ?_⟩
  have ha : J.alternatingDerivation (curryLeftTopologicalLinear ℂ v η) =
      (((p : ℂ) - (q + 1 : ℕ)) * Complex.I) • curryLeftTopologicalLinear ℂ v η -
        curryLeftTopologicalLinear ℂ (J v) η := by
    have h := interior_alternatingDerivation_apply J v η
    rw [hη.alternatingDerivation_eq, map_smul] at h
    exact eq_sub_of_add_eq h.symm
  have hb : J.alternatingDerivation (curryLeftTopologicalLinear ℂ (J v) η) =
      (((p : ℂ) - (q + 1 : ℕ)) * Complex.I) • curryLeftTopologicalLinear ℂ (J v) η +
        curryLeftTopologicalLinear ℂ v η := by
    have h := interior_alternatingDerivation_apply J (J v) η
    rw [hη.alternatingDerivation_eq, map_smul, hJ v, curryLeftTopologicalLinear_neg,
      LinearMap.neg_apply, ← sub_eq_add_neg] at h
    exact eq_add_of_sub_eq h.symm
  rw [map_add, map_smul, ha, hb]
  exact smul_rearrange_aux _ (((p : ℂ) - q) * Complex.I) _ _
    (by push_cast; ring) (by push_cast; ring_nf; simp [Complex.I_sq])

private lemma interior_add_eq_zero_of_zero_right {k : ℕ} {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v)
    {η : V [⋀^Fin (k + 1)]→L[ℝ] F} (hη : η.IsOfType J (k + 1) 0) (v : V) :
    curryLeftTopologicalLinear ℂ v η + Complex.I • curryLeftTopologicalLinear ℂ (J v) η = 0 := by
  set ψ := curryLeftTopologicalLinear ℂ v η + Complex.I • curryLeftTopologicalLinear ℂ (J v) η
  have ha : J.alternatingDerivation (curryLeftTopologicalLinear ℂ v η) =
      ((k + 1 : ℂ) * Complex.I) • curryLeftTopologicalLinear ℂ v η -
        curryLeftTopologicalLinear ℂ (J v) η := by
    have h := interior_alternatingDerivation_apply J v η
    rw [hη.alternatingDerivation_eq, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one,
      map_smul] at h
    exact eq_sub_of_add_eq h.symm
  have hb : J.alternatingDerivation (curryLeftTopologicalLinear ℂ (J v) η) =
      ((k + 1 : ℂ) * Complex.I) • curryLeftTopologicalLinear ℂ (J v) η +
        curryLeftTopologicalLinear ℂ v η := by
    have h := interior_alternatingDerivation_apply J (J v) η
    rw [hη.alternatingDerivation_eq, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one,
      map_smul, hJ v, curryLeftTopologicalLinear_neg, LinearMap.neg_apply, ← sub_eq_add_neg] at h
    exact eq_add_of_sub_eq h.symm
  have hderiv : J.alternatingDerivation ψ = ((k + 2 : ℂ) * Complex.I) • ψ := by
    dsimp [ψ]
    rw [map_add, map_smul, ha, hb]
    exact smul_rearrange_aux _ ((k + 2 : ℂ) * Complex.I) _ _
      (by ring) (by ring_nf; simp [Complex.I_sq]; norm_num)
  have hproj : ∀ pq ∈ Finset.antidiagonal k, J.typeProjection pq.1 pq.2 ψ = 0 := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    have heq := J.typeProjection_alternatingDerivation hJ (p := a) (q := b) ψ
    rw [hderiv, map_smul] at heq
    have hdiff : ((k + 2 : ℂ) * Complex.I - ((a : ℂ) - b) * Complex.I) •
        J.typeProjection a b ψ = 0 := by
      rw [sub_smul, heq, sub_self]
    refine (smul_eq_zero.mp hdiff).resolve_left ?_
    intro hscalar
    have hmul : ((k + 2 : ℂ) - ((a : ℂ) - b)) * Complex.I = 0 := by
      linear_combination hscalar
    have hre := congrArg Complex.re ((mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero)
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.re_ofNat,
      Complex.zero_re] at hre
    have : (k : ℝ) + 2 - ((a : ℝ) - b) > 0 := by
      have : (a : ℝ) ≤ k := by exact_mod_cast (Nat.le.intro hab)
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith
    linarith
  rw [← J.sum_typeProjection ψ]
  exact Finset.sum_eq_zero hproj

omit [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] [ContinuousConstSMul ℝ F] in
private lemma eq_zero_of_curryLeft_is_complexLinear {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module ℝ U] [IsScalarTower ℝ ℂ U] [TopologicalSpace U] [FiniteDimensional ℂ U]
    {p : ℕ} {η : U [⋀^Fin (p + 1)]→L[ℝ] F}
    (hI : ∀ v : U, η.toAlternatingMap.curryLeft (Complex.I • v) =
      Complex.I • η.toAlternatingMap.curryLeft v)
    (hlt : Module.finrank ℂ U < p + 1) : η = 0 := by
  have hsmul_first : ∀ (c : ℂ) (v : U) (w : Fin p → U),
      η (Matrix.vecCons (c • v) w) = c • η (Matrix.vecCons v w) := by
    intro c v w
    have hv := congrArg (fun A : AlternatingMap ℝ U F (Fin p) ↦ A w) (hI v)
    simp only [AlternatingMap.curryLeft_apply_apply, _root_.smul_apply] at hv
    change η (Matrix.vecCons (Complex.I • v) w) = Complex.I • η (Matrix.vecCons v w) at hv
    rw [← Complex.re_smul_add_im_smul c v, ← Complex.re_smul_add_im_smul c (η (Matrix.vecCons v w)),
      ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
      ContinuousAlternatingMap.vecCons_smul, hv]
  have hsmul_coord : ∀ {dec : DecidableEq (Fin (p + 1))} (i : Fin (p + 1)) (c : ℂ)
      (u : Fin (p + 1) → U) (x : U),
      η (@Function.update _ _ dec u i (c • x)) = c • η (@Function.update _ _ dec u i x) := by
    intro dec i c u x
    have hdec : dec = instDecidableEqFin (p + 1) := Subsingleton.elim _ _
    subst hdec
    let v : Fin p → U := i.removeNth u
    have hupd : ∀ y : U, Function.update u i y = i.insertNth y v := fun y ↦ by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.succAbove_ne, v, Fin.removeNth]
    rw [hupd (c • x), hupd x, η.map_insertNth', η.map_insertNth', hsmul_first, smul_comm]
  let A : AlternatingMap ℂ U F (Fin (p + 1)) :=
    { toFun := η
      map_update_add' := fun u i x y ↦ η.toAlternatingMap.map_update_add u i x y
      map_update_smul' := fun u i c x ↦ hsmul_coord i c u x
      map_eq_zero_of_eq' := fun u i j hu hij ↦ η.toAlternatingMap.map_eq_zero_of_eq u hu hij }
  ext u
  have hdep : ¬ LinearIndependent ℂ u := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact not_le_of_gt hlt hle
  exact A.map_linearDependent u hdep

/-- A continuous real-alternating map of bidegree `(p, q)` on a finite-dimensional complex vector
space `U` vanishes whenever `finrank ℂ U < p`. -/
theorem IsOfType.eq_zero_of_finrank_lt_left {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module ℝ U] [IsScalarTower ℝ ℂ U] [TopologicalSpace U] [ContinuousConstSMul ℂ U]
    [FiniteDimensional ℂ U] {k p q : ℕ} {η : U [⋀^Fin k]→L[ℝ] F}
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ U) p q)
    (hlt : Module.finrank ℂ U < p) : η = 0 := by
  induction q generalizing k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have hk : m + 1 = k := by simpa using hη.add_eq
    subst hk
    have hJ : ∀ v : U, (Complex.I • ContinuousLinearMap.id ℝ U)
        ((Complex.I • ContinuousLinearMap.id ℝ U) v) = -v := fun v ↦ by simp [smul_smul]
    refine eq_zero_of_curryLeft_is_complexLinear (fun v ↦ ?_) hlt
    have h0 := interior_add_eq_zero_of_zero_right hJ hη v
    ext w
    have hw := congrArg (fun T : U [⋀^Fin m]→L[ℝ] F ↦ T w) h0
    simp only [_root_.add_apply, FunLike.coe_zero, Pi.zero_apply,
      curryLeftTopologicalLinear_apply, curryLeftTopological_apply_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply] at hw
    have hmul : Complex.I • (η (Matrix.vecCons v w) +
        Complex.I • η (Matrix.vecCons (Complex.I • v) w)) = 0 := by rw [hw, smul_zero]
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_eq_zero] at hmul
    exact hmul.symm
  | succ q ih =>
    have hk : k = (p + q) + 1 := by have := hη.add_eq; omega
    subst hk
    have hJ : ∀ v : U, (Complex.I • ContinuousLinearMap.id ℝ U)
        ((Complex.I • ContinuousLinearMap.id ℝ U) v) = -v := fun v ↦ by simp [smul_smul]
    have hsum : ∀ v : U, curryLeftTopologicalLinear ℂ v η +
        Complex.I • curryLeftTopologicalLinear ℂ (Complex.I • v) η = 0 := fun v ↦ by
      simpa using ih (interior_add_isOfType hJ hη v)
    have hI : ∀ v : U, η.toAlternatingMap.curryLeft (Complex.I • v) =
        Complex.I • η.toAlternatingMap.curryLeft v := fun v ↦ by
      ext w
      have hw := congrArg (fun T : U [⋀^Fin (p + q)]→L[ℝ] F ↦ T w) (hsum v)
      simp only [_root_.add_apply, _root_.smul_apply,
        FunLike.coe_zero, Pi.zero_apply, curryLeftTopologicalLinear_apply,
        curryLeftTopological_apply_apply] at hw
      have hmul : Complex.I • (η (Matrix.vecCons v w) +
          Complex.I • η (Matrix.vecCons (Complex.I • v) w)) = 0 := by rw [hw, smul_zero]
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_eq_zero] at hmul
      exact hmul.symm
    exact eq_zero_of_curryLeft_is_complexLinear hI (by omega)

/-- A continuous complex-valued real-alternating map of bidegree `(p, q)` on a finite-dimensional
complex vector space `U` vanishes whenever `finrank ℂ U < q`. -/
theorem IsOfType.eq_zero_of_finrank_lt_right {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module ℝ U] [IsScalarTower ℝ ℂ U] [TopologicalSpace U] [ContinuousConstSMul ℂ U]
    [FiniteDimensional ℂ U] {k p q : ℕ} {η : U [⋀^Fin k]→L[ℝ] ℂ}
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ U) p q)
    (hlt : Module.finrank ℂ U < q) : η = 0 := by
  have hconj : ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap η).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ U) q p :=
    hη.compContinuousAlternatingMap_of_map_smul_conj fun c z ↦ by simp
  have hzero := hconj.eq_zero_of_finrank_lt_left hlt
  ext u
  have hu := congrArg (fun T : U [⋀^Fin k]→L[ℝ] ℂ ↦ T u) hzero
  simpa using hu

end InteriorType
end ContinuousAlternatingMap

namespace TauCeti.SmoothForm

section ManifoldBidegreeVanishing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a complex manifold modelled on `E`, any smooth complex `(p, q)`-form vanishes when
`finrank ℂ E < p`. -/
theorem IsOfType.eq_zero_of_finrank_lt_left {k p q : ℕ} {η : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hη : η.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) p q)
    (hlt : Module.finrank ℂ E < p) : η = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have hx := hη.apply x
  rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hx
  exact ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_left (U := E) hx hlt

/-- On a complex manifold modelled on `E`, any smooth complex `(p, q)`-form vanishes when
`finrank ℂ E < q`. -/
theorem IsOfType.eq_zero_of_finrank_lt_right {k p q : ℕ} {η : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hη : η.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) p q)
    (hlt : Module.finrank ℂ E < q) : η = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have hx := hη.apply x
  rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hx
  exact ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_right (U := E) hx hlt

end ManifoldBidegreeVanishing
end TauCeti.SmoothForm

end BidegreeVanishing

namespace TauCeti

section StokesSymmetry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

private lemma mapCoeff_ofReal_wedge {k l : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (β : SmoothForm 𝓘(ℝ, E) M ℝ l) :
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge α β) =
      SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ ℝ)
        (SmoothForm.mapCoeff Complex.ofRealCLM α)
        (SmoothForm.mapCoeff Complex.ofRealCLM β) := by
  rw [SmoothForm.wedge_def, SmoothForm.mapCoeff_wedgeWith_mapCoeff,
    SmoothForm.mapCoeff_wedgeWith_eq_postcomp]
  have hμ : (ContinuousLinearMap.postcomp ℝ Complex.ofRealCLM).comp (ContinuousLinearMap.mul ℝ ℝ) =
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ ℝ).bilinearComp
        Complex.ofRealCLM Complex.ofRealCLM := by
    ext
    simp
  rw [hμ]

private lemma du_wedge_halfDC_sub_complexify (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ (α₂₀ α₀₂ : SmoothForm 𝓘(ℝ, E) M ℂ 2),
      α₂₀.IsOfType (ofComplexManifold E M) 2 0 ∧
      α₀₂.IsOfType (ofComplexManifold E M) 0 2 ∧
      SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v) -
          SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E u)) =
        α₂₀ + α₀₂ := by
  let J := ofComplexManifold E M
  let μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ ℝ
  have hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_left_comm]
  let fu : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)
  let fv : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction v)
  have hdu : SmoothForm.mapCoeff Complex.ofRealCLM
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) = J.del fu + J.delBar fu := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff, ← J.del_add_delBar_eq_mextDerivₗ]
  have hdv : SmoothForm.mapCoeff Complex.ofRealCLM
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) = J.del fv + J.delBar fv := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff, ← J.del_add_delBar_eq_mextDerivₗ]
  have hdCu : SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDC E u) =
      (-(2 : ℂ)⁻¹ * Complex.I) • J.del fu + ((2 : ℂ)⁻¹ * Complex.I) • J.delBar fu := by
    rw [mapCoeff_ofReal_realHalfDC, dC_apply]
    ext x w
    simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Submodule.coe_add,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_apply,
      sub_apply, add_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hdCv : SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDC E v) =
      (-(2 : ℂ)⁻¹ * Complex.I) • J.del fv + ((2 : ℂ)⁻¹ * Complex.I) • J.delBar fv := by
    rw [mapCoeff_ofReal_realHalfDC, dC_apply]
    ext x w
    simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Submodule.coe_add,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_apply,
      sub_apply, add_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hcomm_11 : ∀ (η ξ : SmoothForm 𝓘(ℝ, E) M ℂ 1),
      SmoothForm.wedgeWith μ ξ η = -SmoothForm.wedgeWith μ η ξ := fun η ξ ↦ by
    ext x w
    have hw := SmoothForm.wedgeWith_comm μ (fun a b ↦ mul_comm a b) ξ η x w
    have hcast : w ∘ Fin.cast (Nat.add_comm 1 1) = w := funext fun i ↦ by fin_cases i <;> rfl
    rw [hcast, pow_one, neg_one_smul] at hw
    simpa using hw
  let α₂₀ : SmoothForm 𝓘(ℝ, E) M ℂ 2 :=
    (-Complex.I) • SmoothForm.wedgeWith μ (J.del fu) (J.del fv)
  let α₀₂ : SmoothForm 𝓘(ℝ, E) M ℂ 2 :=
    Complex.I • SmoothForm.wedgeWith μ (J.delBar fu) (J.delBar fv)
  refine ⟨α₂₀, α₀₂, ?_, ?_, ?_⟩
  · exact (((SmoothForm.isOfType_zero_zero fu J).del).wedgeWith hμ₁ hμ₂
      ((SmoothForm.isOfType_zero_zero fv J).del)).smul (-Complex.I)
  · exact (((SmoothForm.isOfType_zero_zero fu J).delBar).wedgeWith hμ₁ hμ₂
      ((SmoothForm.isOfType_zero_zero fv J).delBar)).smul Complex.I
  · rw [map_sub, mapCoeff_ofReal_wedge, mapCoeff_ofReal_wedge, hdu, hdv, hdCu, hdCv]
    simp only [map_add, LinearMap.add_apply,
      SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right]
    change (((-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.del fu) (J.del fv) +
          (-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.delBar fu) (J.del fv)) +
          (((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.del fu) (J.delBar fv) +
            ((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.delBar fu) (J.delBar fv))) -
        (((-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.del fv) (J.del fu) +
          (-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.delBar fv) (J.del fu)) +
          (((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.del fv) (J.delBar fu) +
            ((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith μ (J.delBar fv) (J.delBar fu))) =
      α₂₀ + α₀₂
    rw [hcomm_11 (J.del fu) (J.del fv), hcomm_11 (J.del fu) (J.delBar fv),
      hcomm_11 (J.delBar fu) (J.del fv), hcomm_11 (J.delBar fu) (J.delBar fv)]
    dsimp [α₂₀, α₀₂]
    ext x w
    simp only [Submodule.coe_sub, Submodule.coe_add, SmoothForm.smul_toRoughForm,
      SmoothForm.neg_toRoughForm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      sub_apply, add_apply, smul_apply, _root_.neg_apply, smul_eq_mul]
    ring

private lemma du_wedge_halfDC_sub_wedge_eq_zero [FiniteDimensional ℂ E] {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType (ofComplexManifold E M) m m) :
    SmoothForm.wedge
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v) -
          SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E u)) Θ =
      0 := by
  obtain ⟨α₂₀, α₀₂, h₂₀, h₀₂, hdiff⟩ := du_wedge_halfDC_sub_complexify u v
  let μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ ℝ
  have hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_left_comm]
  set Ω := SmoothForm.wedge
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v) -
        SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E u)) Θ
  have hcplx : SmoothForm.mapCoeff Complex.ofRealCLM Ω = 0 := by
    rw [mapCoeff_ofReal_wedge, hdiff, LinearMap.map_add₂]
    have hz1 : SmoothForm.wedgeWith μ α₂₀ (SmoothForm.mapCoeff Complex.ofRealCLM Θ) = 0 :=
      (h₂₀.wedgeWith hμ₁ hμ₂ hΘ_type).eq_zero_of_finrank_lt_left (by omega)
    have hz2 : SmoothForm.wedgeWith μ α₀₂ (SmoothForm.mapCoeff Complex.ofRealCLM Θ) = 0 :=
      (h₀₂.wedgeWith hμ₁ hμ₂ hΘ_type).eq_zero_of_finrank_lt_right (by omega)
    dsimp [μ] at hz1 hz2
    rw [hz1, hz2, add_zero]
  ext x w
  have hw := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℂ (2 + 2 * m) ↦ η.val x w) hcplx
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero] at hw
  exact Complex.ofReal_eq_zero.mp hw

/-- Leibniz rule `d (u * realHalfDC E v) = du ∧ realHalfDC E v + u * (i ∂ ∂bar v)`. -/
theorem funSMul_realHalfDC_mextDeriv (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    mextDerivₗ 𝓘(ℝ, E) 1 (SmoothForm.funSMulₗ u (realHalfDC E v)) =
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v) +
        SmoothForm.funSMulₗ u (realIDelDelBar E v) := by
  ext x w
  have hw_eta : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
  rw [hw_eta]
  have hu_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x :=
    u.contMDiff.mdifferentiableAt (by simp)
  have hv_diff := (realHalfDC E v).mdifferentiableAt x
  simp only [mextDerivₗ_apply, Submodule.coe_add, SmoothForm.coe_wedge, SmoothForm.coe_funSMulₗ,
    SmoothForm.coe_ofFunction, coe_realIDelDelBar, Pi.add_apply,
    add_apply, smul_apply, smul_eq_mul]
  rw [mextDeriv_fun_smul_apply hu_diff hv_diff (w 0) (w 1),
    RoughForm.wedge_apply_one_one, mextDeriv_ofFunction]
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]

private lemma funSMul_realIDelDelBar_wedge_add_mem_exactForms {k : ℕ}
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {Θ : SmoothForm 𝓘(ℝ, E) M ℝ k} (hΘ : Θ.IsClosed) :
    SmoothForm.wedge
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v)) Θ +
      SmoothForm.wedge (SmoothForm.funSMulₗ u (realIDelDelBar E v)) Θ ∈
        exactForms 𝓘(ℝ, E) M (2 + k) := by
  rw [← LinearMap.map_add₂, ← funSMul_realHalfDC_mextDeriv u v]
  exact SmoothForm.wedge_mem_exactForms_of_left_mem
    (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩)
    ((mem_closedForms 𝓘(ℝ, E) Θ).mpr (Θ.isClosed_def.mp hΘ))

/-- Casting along an equality of form degrees preserves membership in `exactForms`. -/
theorem cast_mem_exactForms {a b : ℕ} (h : a = b) {α : SmoothForm 𝓘(ℝ, E) M ℝ a}
    (hα : α ∈ exactForms 𝓘(ℝ, E) M a) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h α ∈ exactForms 𝓘(ℝ, E) M b := by
  subst h; exact hα

/-- Successor-dimension (`n = m + 1`) form of `integralTopForm_funSMul_realIDelDelBar_wedge_eq`. -/
theorem integralTopForm_funSMul_realIDelDelBar_wedge_eq_succ [FiniteDimensional ℂ E]
    [CompactSpace M] [T2Space M] {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)}
    (hΘ_closed : Θ.IsClosed)
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType
      (ofComplexManifold E M) m m) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge (SmoothForm.funSMulₗ u (realIDelDelBar E v)) Θ)).val =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E u)) Θ)).val := by
  let A₁ : SmoothForm 𝓘(ℝ, E) M ℝ (2 + 2 * m) :=
    SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
      (realHalfDC E v)) Θ
  let A₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 + 2 * m) :=
    SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v))
      (realHalfDC E u)) Θ
  let B₁ : SmoothForm 𝓘(ℝ, E) M ℝ (2 + 2 * m) :=
    SmoothForm.wedge (SmoothForm.funSMulₗ u (realIDelDelBar E v)) Θ
  let B₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 + 2 * m) :=
    SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E u)) Θ
  have hex1 : A₁ + B₁ ∈ exactForms 𝓘(ℝ, E) M (2 + 2 * m) :=
    funSMul_realIDelDelBar_wedge_add_mem_exactForms u v hΘ_closed
  have hex2 : A₂ + B₂ ∈ exactForms 𝓘(ℝ, E) M (2 + 2 * m) :=
    funSMul_realIDelDelBar_wedge_add_mem_exactForms v u hΘ_closed
  have hvan : A₁ - A₂ = 0 := by
    dsimp [A₁, A₂]
    rw [← LinearMap.map_sub₂]
    exact du_wedge_halfDC_sub_wedge_eq_zero hm u v hΘ_type
  have hdiff_exact : B₁ - B₂ ∈ exactForms 𝓘(ℝ, E) M (2 + 2 * m) := by
    have hmem := Submodule.sub_mem _ hex1 hex2
    have halg : (A₁ + B₁) - (A₂ + B₂) = B₁ - B₂ := by
      calc (A₁ + B₁) - (A₂ + B₂) = (A₁ - A₂) + (B₁ - B₂) := by abel
      _ = 0 + (B₁ - B₂) := by rw [hvan]
      _ = B₁ - B₂ := zero_add _
    rwa [halg] at hmem
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  let LB₁ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) := L B₁
  let LB₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) := L B₂
  have hcast_exact : LB₁ - LB₂ ∈ exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
    have hsub : LB₁ - LB₂ = L (B₁ - B₂) := (L.map_sub B₁ B₂).symm
    rw [hsub]
    exact cast_mem_exactForms _ hdiff_exact
  have hint0 := TauCeti.integralTopForm_eq_zero_of_mem_exactForms o hcast_exact
  have hsplit : LB₁.val = LB₂.val + (LB₁ - LB₂).val := by
    rw [Submodule.coe_sub, add_sub_cancel]
  have hsm₂ : IsSmoothForm 𝓘(ℝ, E) 0 LB₂.val := LB₂.isSmoothForm.of_le bot_le
  have hsm_diff : IsSmoothForm 𝓘(ℝ, E) 0 (LB₁ - LB₂).val := (LB₁ - LB₂).isSmoothForm.of_le bot_le
  change integralTopForm o LB₁.val = integralTopForm o LB₂.val
  rw [hsplit, integralTopForm_add_of_compactSpace o hsm₂ hsm_diff, hint0, add_zero]

end StokesSymmetry

namespace SmoothTwoForm

section WedgeProd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Ordered wedge product `τ 0 ∧ τ 1 ∧ ⋯ ∧ τ (k - 1)` of a finite tuple of smooth real `2`-forms,
producing a smooth real `(2 * k)`-form. -/
def wedgeProd : {k : ℕ} → (Fin k → SmoothTwoForm I M) → SmoothForm I M ℝ (2 * k)
  | 0, _ => (0 : SmoothTwoForm I M).wedgePow 0
  | _ + 1, τ => SmoothForm.wedge (wedgeProd (Fin.init τ)) (τ (Fin.last _))

/-- The empty wedge product of `0` smooth two-forms is the constant unit `0`-form. -/
@[simp, grind =]
theorem wedgeProd_zero (τ : Fin 0 → SmoothTwoForm I M) :
    wedgeProd τ = (0 : SmoothTwoForm I M).wedgePow 0 := (rfl)

/-- Recursive step for `wedgeProd`: wedging the prefix `Fin.init τ` with the final entry
`τ (Fin.last k)`. -/
@[simp, grind =]
theorem wedgeProd_succ {k : ℕ} (τ : Fin (k + 1) → SmoothTwoForm I M) :
    wedgeProd τ = SmoothForm.wedge (wedgeProd (Fin.init τ)) (τ (Fin.last k)) := (rfl)

/-- The ordered wedge product of `k` copies of a smooth two-form `σ` equals `σ.wedgePow k`. -/
@[simp]
theorem wedgeProd_const (σ : SmoothTwoForm I M) :
    ∀ k : ℕ, wedgeProd (fun _ : Fin k ↦ σ) = σ.wedgePow k
  | 0 => Subtype.ext (funext fun x ↦ by ext v; simp)
  | k + 1 => by rw [wedgeProd_succ, Fin.init_def, wedgeProd_const σ k, σ.wedgePow_succ]

/-- The ordered wedge product of closed smooth two-forms is closed. -/
theorem wedgeProd_isClosed {k : ℕ} {τ : Fin k → SmoothTwoForm I M}
    (hτ : ∀ i, (τ i).IsClosed) : (wedgeProd τ).IsClosed := by
  rw [(wedgeProd τ).isClosed_def, ← mem_closedForms]
  induction k with
  | zero =>
    exact (mem_closedForms_zero_iff I _).mpr (IsLocallyConstant.of_constant _ fun _ _ ↦ by simp)
  | succ k ih =>
    rw [wedgeProd_succ]
    exact SmoothForm.wedge_mem_closedForms (ih fun i ↦ hτ i.castSucc)
      ((mem_closedForms I _).mpr ((τ (Fin.last k)).isClosed_def.mp (hτ (Fin.last k))))

end WedgeProd

section WedgeProdComplex

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The complexification of a wedge product of `k` `J_M`-invariant real `2`-forms has bidegree
`(k, k)`. -/
theorem wedgeProd_isOfType {k : ℕ} {τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : ∀ i, (τ i).Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    (SmoothForm.mapCoeff Complex.ofRealCLM (wedgeProd τ)).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) k k := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ ℝ
  have hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_left_comm]
  induction k with
  | zero => exact SmoothForm.isOfType_zero_zero _ J
  | succ k ih =>
    rw [wedgeProd_succ, mapCoeff_ofReal_wedge]
    exact (ih fun i ↦ hτ i.castSucc).wedgeWith hμ₁ hμ₂
      ((invariant_iff_isOfType_one_one _ J).mp (hτ (Fin.last k)))

end WedgeProdComplex
end SmoothTwoForm
end TauCeti
end
