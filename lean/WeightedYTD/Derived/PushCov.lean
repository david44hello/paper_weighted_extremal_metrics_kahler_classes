/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushSecond
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Complex.Orientation

/-!
# Tools for the weighted energy on curves: integrals in coordinates

The integral of a top form that is supported in the image of a holomorphic parametrization.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

section Pfaffian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

open ContinuousAlternatingMap in
/-- The square of a two-form on four vectors. Copy of `ContinuousAlternatingMap.wedgePow_two_apply`
in `TauCeti`. -/
theorem pfaffian (om : V [⋀^Fin 2]→L[ℝ] ℝ) (a b c d : V) : wedgePow om 2 ![a, b, c, d] =
    2 * (om ![a, b] * om ![c, d] - om ![a, c] * om ![b, d] + om ![a, d] * om ![b, c]) := by
  have e1 (g : Fin 4 → V) (σ : Equiv.Perm (Fin 4)) :
      om (fun i ↦ g (σ (Fin.castAdd 2 i))) = om ![g (σ 0), g (σ 1)] := by
    congr 1; ext i; fin_cases i <;> rfl
  have e2 (g : Fin 4 → V) (σ : Equiv.Perm (Fin 4)) :
      om (fun i ↦ g (σ (Fin.natAdd 2 i))) = om ![g (σ 2), g (σ 3)] := by
    congr 1; ext i; fin_cases i <;> rfl
  have h₂ {n : ℕ} (e : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 3)) :
      Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := by
    rw [← Fin.succ_one_eq_two, Equiv.Perm.decomposeFin_symm_apply_succ]
  have h₃ {n : ℕ} (e : Equiv.Perm (Fin (n + 3))) (p : Fin (n + 4)) :
      Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ e p 2
  have hw : wedgePow om 2 =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ om om := by
    rw [wedgePow_succ]
    congr 1
    ext v
    simp only [wedgePow_one_apply, Fin.cast_refl, Function.comp_id]
  rw [hw, pairedWedge_apply]
  simp only [e1, e2]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Finset.sum_product, Fin.sum_univ_succ, Equiv.toEmbedding_apply,
    Equiv.Perm.decomposeFin.symm_sign, Fintype.sum_unique]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one, h₂,
    h₃, Equiv.swap_apply_def, Fin.isValue]
  simp only [Nat.factorial_two, Nat.cast_ofNat, mul_inv_rev, ↓reduceIte, Nat.reduceAdd,
    Nat.succ_eq_add_one, Fin.default_eq_zero, Fin.isValue, Equiv.Perm.default_eq,
    Equiv.Perm.sign_one, mul_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one, one_ne_zero,
    Matrix.cons_val_one, Fin.succ_one_eq_two, Fin.reduceEq, Matrix.cons_val, Fin.reduceSucc,
    ContinuousLinearMap.mul_apply', one_smul, mul_neg, Units.neg_smul, neg_neg, smul_eq_mul]
  simp only [apply_vecCons_swap om b a, apply_vecCons_swap om c a, apply_vecCons_swap om d a,
    apply_vecCons_swap om c b, apply_vecCons_swap om d b, apply_vecCons_swap om d c]
  ring

end Pfaffian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

section Basis

/-- The real basis of a complex basis, in the order of the canonical orientation. -/
def rb {n : ℕ} (c : Basis (Fin n) ℂ F) : Basis (Fin (2 * n)) ℝ F :=
  c.complexToReal.reindex (complexRealIndexEquiv n)

theorem rb_orientation [FiniteDimensional ℂ F] (c : Basis (Fin (finrank ℂ F)) ℂ F) :
    (rb c).orientation = complexOrientation F := by
  rw [rb, Basis.orientation_reindex, c.complexOrientation_eq]

theorem rb_apply {n : ℕ} (c : Basis (Fin n) ℂ F) (i : Fin n) :
    rb c (complexRealIndexEquiv n (i, 0)) = c i ∧
      rb c (complexRealIndexEquiv n (i, 1)) = Complex.I • c i := by
  constructor <;> simp [rb, Basis.reindex_apply]

theorem top_one {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {n : ℕ} (hn : n = 1)
    (c : Basis (Fin n) ℂ F) {e : F} (hc : ∀ i, c i = e) (A : V [⋀^Fin 2]→L[ℝ] ℝ) (L : F → V) :
    A.wedgePow n (fun i => L (rb c i)) = A ![L e, L (Complex.I • e)] := by
  subst hn
  rw [ContinuousAlternatingMap.wedgePow_one_apply]
  congr 1
  funext i
  obtain ⟨h0, h1⟩ := rb_apply c 0
  fin_cases i
  · exact congrArg L ((congrArg (rb c) (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))).trans (h0.trans (hc 0)))
  · exact congrArg L ((congrArg (rb c) (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))).trans (h1.trans (by rw [hc 0])))

theorem top_two {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {n : ℕ} (hn : n = 2)
    (c : Basis (Fin n) ℂ F) {u t : F} (hc : ∀ i, c i = if i.val = 0 then u else t)
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) (L : F → V) : A.wedgePow n (fun i => L (rb c i)) =
      2 * (A ![L u, L (Complex.I • u)] * A ![L t, L (Complex.I • t)] -
        A ![L u, L t] * A ![L (Complex.I • u), L (Complex.I • t)] +
          A ![L u, L (Complex.I • t)] * A ![L (Complex.I • u), L t]) := by
  subst hn
  obtain ⟨h0, h1⟩ := rb_apply c 0
  obtain ⟨h2, h3⟩ := rb_apply c 1
  have e0 : c 0 = u := by rw [hc]; simp
  have e1 : c 1 = t := by rw [hc]; simp
  rw [← pfaffian]
  congr 1
  funext i
  fin_cases i
  · exact congrArg L ((congrArg (rb c) (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))).trans (h0.trans e0))
  · exact congrArg L ((congrArg (rb c) (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))).trans (h1.trans (by rw [e0])))
  · exact congrArg L ((congrArg (rb c) (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))).trans (h2.trans e1))
  · exact congrArg L ((congrArg (rb c) (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))).trans (h3.trans (by rw [e1])))

end Basis

variable [FiniteDimensional ℂ F] [MeasurableSpace F] [BorelSpace F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N] [CompactSpace N]

omit [FiniteDimensional ℂ F] [MeasurableSpace F] [BorelSpace F] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
  [CompactSpace N] in
theorem pullback_val {k : ℕ} (Ψ : F → N) (φ : RoughForm 𝓘(ℝ, F) N ℝ k) (z : F)
    (v : Fin k → TangentSpace 𝓘(ℝ, F) z) : mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ φ z v =
      φ (Ψ z) fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ z (v i) := by
  rw [TauCeti.mpullback_apply]

/-- The integral of a top form in the coordinates of a holomorphic parametrization. -/
theorem integral_param (e : OpenPartialHomeomorph F N) {Ψ : F → N} (hfe : Set.EqOn Ψ e e.source)
    (hΨ : ∀ z ∈ e.source, MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) Ψ z)
    (hinj : ∀ z ∈ e.source, ∀ v : F, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ z v : F) = 0 → v = 0)
    (η : SmoothForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F)) {f : N → ℝ} (hf : Continuous f)
    (hs : tsupport f ⊆ e.target) (b : Basis (Fin (2 * finrank ℂ F)) ℝ F)
    (hb : b.orientation = complexOrientation F) :
    integralTopForm (complexManifoldOrientation F N) (fun x => f x • η.val x) =
      ∫ z, e.source.indicator (fun z => f (Ψ z) *
        (η.val (Ψ z) : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ z (b i)) z
          ∂b.addHaar := by
  classical
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have hk : Fintype.card (Fin (2 * finrank ℂ F)) = finrank ℝ F := by
    rw [Fintype.card_fin, finrank_real_of_complex]
  have hΨR : ∀ z ∈ e.source, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ z := fun z hz => by
    simpa only [modelWithCornersSelf_restrictScalars] using (hΨ z hz).restrictScalars ℝ
  let φ : RoughForm 𝓘(ℝ, F) N ℝ (2 * finrank ℂ F) := fun x => f x • η.val x
  have hφs : IsSmoothForm 𝓘(ℝ, F) 0 φ := η.isSmoothForm.fun_smul_of_continuous hf
  have hφi : IntegrableTopForm φ := hφs.integrableTopForm (isClosed_tsupport _).isCompact b
  have hφt : _root_.tsupport (α := F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) φ ⊆ e.target := by
    refine (closure_mono ?_).trans hs
    intro x hx h0
    exact hx (by change f x • η.val x = 0; rw [h0, zero_smul])
  let ψ : RoughForm 𝓘(ℝ, F) F ℝ (2 * finrank ℂ F) := fun z =>
    if z ∈ e.source then mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ φ z else 0
  have hψφ : ∀ z ∈ e.source, ψ z = mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ φ z := fun z hz => ite_eq_left hz
  have hK : IsCompact (e.symm '' _root_.tsupport (α := F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) φ) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn (e.continuousOn_symm.mono hφt)
  have hψ : _root_.tsupport (α := F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) ψ ⊆ e.source := by
    refine (closure_minimal ?_ hK.isClosed).trans ?_
    · intro z hz
      by_cases hzs : z ∈ e.source
      · refine ⟨Ψ z, subset_closure fun h0 => hz ?_, ?_⟩
        · rw [hψφ z hzs]
          refine ContinuousAlternatingMap.ext fun v => ?_
          rw [TauCeti.mpullback_apply]
          exact congrArg (fun A : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ => A _) h0
        · rw [hfe hzs, e.left_inv hzs]
      · exact absurd (ite_eq_right hzs) hz
    · rintro _ ⟨y, hy, rfl⟩
      exact e.map_target (hφt hy)
  have ho : ∀ z ∈ e.source, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := 𝓘(ℝ, F)) (complexOrientation F) hk)
      (complexManifoldOrientation F N) Ψ z := by
    intro z hz
    let L : F →L[ℂ] F := mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) Ψ z
    have hL (v : F) : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ z v : F) = L v :=
      (hΨ z hz).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v
    have hLi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv =>
      hinj z hz v ((hL v).trans hv)
    let Le : F ≃ₗ[ℂ] F := LinearEquiv.ofInjectiveEndo L.toLinearMap hLi
    let Lr : F ≃L[ℝ] F := (Le.restrictScalars ℝ).toContinuousLinearEquiv
    refine (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).2
      ⟨Lr, ContinuousLinearMap.ext fun v => (hL v).symm, ?_⟩
    rw [Manifold.Orientation.orientationAt_model, orientationAt_complexManifoldOrientation_eq_complexOrientation]
    exact Le.map_complexOrientation_self
  have h1 := e.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt hfe ho hφi hφt hψ hψφ
  have hψi := e.integrableTopForm_of_eq_mpullback hfe hΨR rfl hφi hφt hψ hψφ
  rw [← h1, integralTopForm_model_eq_integral_of_integrableTopForm (complexOrientation F) hk hψi b hb]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ e.source
  · rw [Set.indicator_of_mem hz, hψφ z hz]
    exact pullback_val Ψ φ z b
  · rw [Set.indicator_of_notMem hz]
    change (ψ z : F [⋀^Fin (2 * finrank ℂ F)]→L[ℝ] ℝ) b = 0
    rw [show ψ z = 0 from ite_eq_right hz]; rfl

end WeightedYTD.Push
