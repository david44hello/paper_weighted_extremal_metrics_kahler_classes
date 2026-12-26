/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushCov
public import WeightedYTD.Derived.PushPoint

/-!
# Tools for the weighted energy on curves: integration over the total space

The integral over the total space in the coordinates `(z, l)`, and the reduction to integrals over the
curve and the plane.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

section Param

variable (𝒳 : Test D)

/-- The coordinates `(z, l)` on the total space away from the central fibre. -/
def Psi (x₀ : M) (y : E × ℂ) : 𝒳.Y := 𝒳.point ((extChartAt 𝓘(ℝ, E) x₀).symm y.1) y.2

omit [T2Space M] [CompactSpace M] in
theorem Psi_holo (x₀ : M) {y : E × ℂ} (hy : y.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (Psi 𝒳 x₀) y := by
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun y : E × ℂ => (extChartAt 𝓘(ℂ, E) x₀).symm y.1) y :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x₀).mem_nhds hy)).comp y (contDiff_fst.contMDiff y)
  exact (𝒳.point_holomorphic _).comp y (h1.prodMk (contDiff_snd.contMDiff y))

/-- The derivative of the coordinates. -/
def dS (x₀ : M) (y a : E × ℂ) : E × ℂ := mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Psi 𝒳 x₀) y a

omit [T2Space M] [CompactSpace M] in
theorem dS_complex (x₀ : M) {y : E × ℂ} (hy : y.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (a : E × ℂ) :
    dS 𝒳 x₀ y a = mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) y a :=
  ((Psi_holo 𝒳 x₀ hy).mdifferentiableAt (by simp)).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ a

omit [T2Space M] [CompactSpace M] in
theorem dS_smul (x₀ : M) {y : E × ℂ} (hy : y.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (c : ℂ) (a : E × ℂ) :
    dS 𝒳 x₀ y (c • a) = c • dS 𝒳 x₀ y a := by
  rw [dS_complex 𝒳 x₀ hy, dS_complex 𝒳 x₀ hy]
  exact map_smul (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) y) c a

omit [T2Space M] [CompactSpace M] in
theorem dS_real (x₀ : M) {y : E × ℂ} (hy : y.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    MDifferentiableAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Psi 𝒳 x₀) y := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((Psi_holo 𝒳 x₀ hy).mdifferentiableAt (by simp)).restrictScalars ℝ

omit [T2Space M] [CompactSpace M] in
/-- The derivative of the coordinates is injective. -/
theorem dS_inj (x₀ : M) {y : E × ℂ} (hy : y.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) {a : E × ℂ}
    (h : dS 𝒳 x₀ y a = 0) : a = 0 := by
  have hd := (Psi_holo 𝒳 x₀ hy).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm y.1 :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) x₀ _ hy).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x₀).mem_nhds hy)
  rw [dS_complex 𝒳 x₀ hy] at h
  -- the component along the curve
  have h1 := mfderiv_comp_apply (x := y) (𝒳.toM_holomorphic.mdifferentiable (by simp) (Psi 𝒳 x₀ y)) hd a
  have h2 : 𝒳.toM ∘ Psi 𝒳 x₀ = fun y : E × ℂ => (extChartAt 𝓘(ℂ, E) x₀).symm y.1 :=
    funext fun y => 𝒳.toM_point _ _
  have hf : MDifferentiableAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) (Prod.fst : E × ℂ → E) y :=
    (contDiff_fst (n := ∞)).contMDiff.mdifferentiable (by simp) _
  have h3 := mfderiv_comp_apply (x := y) hs hf a
  have h4 : (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) (Prod.fst : E × ℂ → E) y a : E) = a.1 := by
    rw [mfderiv_eq_fderiv, fderiv_fst]; rfl
  have h5 : symmDeriv x₀ y.1 a.1 = 0 := by
    have h6 : symmDeriv x₀ y.1 a.1 =
        mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm y.1 a.1 := by
      unfold symmDeriv
      rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
      rfl
    have h7 : (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) (𝒳.toM ∘ Psi 𝒳 x₀) y a : E) = 0 :=
      h1.trans ((congrArg (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) 𝒳.toM (Psi 𝒳 x₀ y)) h).trans (map_zero _))
    rw [h2] at h7
    rw [h6]
    refine Eq.trans ?_ (h3.symm.trans h7)
    exact (congrArg (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm y.1) h4).symm
  have h8 : a.1 = 0 := by
    by_contra h9; exact symmDeriv_ne_zero x₀ hy h9 h5
  -- the component along the fibre
  have hj : HasFDerivAt (𝕜 := ℂ) (fun l : ℂ => ((y.1, l) : E × ℂ)) (ContinuousLinearMap.inr ℂ E ℂ) y.2 :=
    hasFDerivAt_prodMk_right y.1 y.2
  have hjm : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) (fun l : ℂ => ((y.1, l) : E × ℂ)) y.2 :=
    hj.differentiableAt.mdifferentiableAt
  have h9 := mfderiv_comp_apply (x := y.2) (f := fun l : ℂ => ((y.1, l) : E × ℂ)) (g := Psi 𝒳 x₀) hd hjm (1 : ℂ)
  have h10 := dpoint_ne_zero 𝒳 ((extChartAt 𝓘(ℝ, E) x₀).symm y.1) y.2
  have h11 : (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) (fun l : ℂ => ((y.1, l) : E × ℂ)) y.2 (1 : ℂ) : E × ℂ) = (0, 1) := by
    rw [mfderiv_eq_fderiv, hj.fderiv]; rfl
  have h12 : (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) y ((0, 1) : E × ℂ) : E × ℂ) ≠ 0 := by
    intro h13
    refine h10 (h9.trans ?_)
    exact (congrArg (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) y) h11).trans h13
  have h14 : a = a.2 • ((0, 1) : E × ℂ) := Prod.ext (by simp [h8]) (by simp)
  have h15 : a.2 • (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) y ((0, 1) : E × ℂ) : E × ℂ) = 0 := by
    refine (map_smul (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) y) a.2 ((0, 1) : E × ℂ)).symm.trans ?_
    exact (congrArg (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Psi 𝒳 x₀) y) h14).symm.trans h
  exact Prod.ext h8 ((smul_eq_zero.1 h15).resolve_right h12)

omit [T2Space M] [CompactSpace M] in
theorem base_ne_zero (x : M) (l : ℂ) : 𝒳.base (𝒳.point x l) ≠ ((0 : ℂ) : OnePoint ℂ) :=
  𝒳.not_central_point x l

omit [T2Space M] [CompactSpace M] in
theorem coordInfty_point (x : M) (l : ℂ) : coordInfty (𝒳.base (𝒳.point x l)) = l := by
  rw [𝒳.base_point]
  by_cases hl : l = 0
  · rw [ite_eq_left hl, hl]; rfl
  · rw [ite_eq_right hl]; exact inv_inv l

/-- The coordinates as an open partial homeomorphism. -/
def eS (x₀ : M) : OpenPartialHomeomorph (E × ℂ) 𝒳.Y where
  toFun := Psi 𝒳 x₀
  invFun y := (extChartAt 𝓘(ℝ, E) x₀ (𝒳.toM y), coordInfty (𝒳.base y))
  source := (extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ
  target := {y | 𝒳.toM y ∈ (extChartAt 𝓘(ℝ, E) x₀).source ∧ ¬𝒳.Central y}
  map_source' y hy := ⟨by
    rw [Psi, 𝒳.toM_point]; exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy.1, 𝒳.not_central_point _ _⟩
  map_target' y hy := ⟨(extChartAt 𝓘(ℝ, E) x₀).map_source hy.1, trivial⟩
  left_inv' y hy := by
    refine Prod.ext ?_ ?_
    · change extChartAt 𝓘(ℝ, E) x₀ (𝒳.toM (Psi 𝒳 x₀ y)) = y.1
      rw [Psi, 𝒳.toM_point]; exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hy.1
    · exact coordInfty_point 𝒳 _ _
  right_inv' y hy := by
    change 𝒳.point ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (𝒳.toM y))) (coordInfty (𝒳.base y)) = y
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy.1]
    exact 𝒳.point_eq y hy.2
  open_source := (isOpen_extChartAt_target x₀).prod isOpen_univ
  open_target := ((isOpen_extChartAt_source x₀).preimage 𝒳.toM_holomorphic.continuous).inter
    𝒳.isClosed_central.isOpen_compl
  continuousOn_toFun y hy := (Psi_holo 𝒳 x₀ hy.1).continuousAt.continuousWithinAt
  continuousOn_invFun y hy := by
    have h1 : ContinuousAt (fun y => extChartAt 𝓘(ℝ, E) x₀ (𝒳.toM y)) y :=
      ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) x₀) (continuousAt_extChartAt' hy.1)
        𝒳.toM_holomorphic.continuous.continuousAt
    have h2 : ContinuousAt (fun y => coordInfty (𝒳.base y)) y :=
      ContinuousAt.comp (g := coordInfty) (continuousAt_coordInfty hy.2) 𝒳.base_continuous.continuousAt
    exact (h1.prodMk h2).continuousWithinAt

end Param

section Integrals

variable [MeasurableSpace E] [BorelSpace E]

/-- The complex basis of the curve. -/
def cb (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) : Basis (Fin (finrank ℂ E)) ℂ E :=
  (FiniteDimensional.basisSingleton (Fin 1) h1 e he).reindex (finCongr h1.symm)

omit [MeasurableSpace E] [BorelSpace E] in
theorem cb_apply (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) (i : Fin (finrank ℂ E)) : cb h1 he i = e := by
  rw [cb, Basis.reindex_apply, FiniteDimensional.basisSingleton_apply]

/-- The Lebesgue measure of the curve for the vectors `e` and `ie`. -/
def mE (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) : Measure E := (rb (cb h1 he)).addHaar

/-- The complex basis of the total space. -/
def ct (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) : Basis (Fin (finrank ℂ (E × ℂ))) ℂ (E × ℂ) :=
  (modelBasis h1 he).reindex (finCongr (finrank_total h1).symm)

omit [MeasurableSpace E] [BorelSpace E] in
theorem ct_apply (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) (i : Fin (finrank ℂ (E × ℂ))) :
    ct h1 he i = if i.val = 0 then ((e, 0) : E × ℂ) else (0, 1) := by
  obtain ⟨m0, m1⟩ := modelBasis_eq h1 he
  rw [ct, Basis.reindex_apply]
  have hi := i.2
  have h2 := finrank_total h1
  by_cases h : i.val = 0
  · rw [ite_eq_left h, ← m0]
    congr 1
    exact Fin.ext (by simpa using h)
  · rw [ite_eq_right h, ← m1]
    congr 1
    refine Fin.ext ?_
    have h3 : i.val = 1 := by omega
    simpa using h3

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem rb_val {n : ℕ} (c : Basis (Fin n) ℂ E) (i : Fin (2 * n)) (j : Fin n) (k : Fin 2)
    (h : i.val = 2 * j.val + k.val) : rb c i = if k = 0 then c j else Complex.I • c j := by
  have h2 : i = complexRealIndexEquiv n (j, k) := Fin.ext (by rw [complexRealIndexEquiv_apply_val, h])
  obtain ⟨h3, h4⟩ := rb_apply c j
  rw [h2]
  fin_cases k
  · simpa using h3
  · simpa using h4

/-- The Lebesgue measure of the coordinates is a product. -/
theorem ct_measure (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) :
    (rb (ct h1 he)).addHaar = (mE h1 he).prod volume := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have h2 := finrank_total h1
  let σ : Fin (2 * finrank ℂ E) ⊕ Fin 2 ≃ Fin (2 * finrank ℂ (E × ℂ)) :=
    finSumFinEquiv.trans (finCongr (by rw [h1, h2]))
  have hvol : (Complex.basisOneI : Basis (Fin 2) ℝ ℂ).addHaar = volume := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  have hb : rb (ct h1 he) = ((rb (cb h1 he)).prod Complex.basisOneI).reindex σ := by
    refine Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    have z0 : (0 : ℕ) < finrank ℂ E := by omega
    have t0 : (0 : ℕ) < finrank ℂ (E × ℂ) := by omega
    have t1 : (1 : ℕ) < finrank ℂ (E × ℂ) := by omega
    rcases j with a | k
    · have ha := a.2
      have ha2 : a.val < 2 := by omega
      have hv : (σ (Sum.inl a)).val = a.val := by simp [σ]
      rw [rb_val (ct h1 he) _ ⟨0, t0⟩ ⟨a.val, ha2⟩ (by rw [hv]; simp), ct_apply, ite_eq_left rfl, Basis.prod_apply]
      change _ = ((rb (cb h1 he) a, 0) : E × ℂ)
      rw [rb_val (cb h1 he) a ⟨0, z0⟩ ⟨a.val, ha2⟩ (by simp), cb_apply]
      by_cases h : (⟨a.val, ha2⟩ : Fin 2) = 0
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Prod.smul_mk, smul_zero]
    · have hv : (σ (Sum.inr k)).val = 2 + k.val := by simp [σ, h1]
      rw [rb_val (ct h1 he) _ ⟨1, t1⟩ k (by rw [hv]; rfl), ct_apply, ite_eq_right one_ne_zero, Basis.prod_apply]
      change _ = ((0, Complex.basisOneI k) : E × ℂ)
      rw [Complex.coe_basisOneI]
      fin_cases k
      · simp
      · simp
  rw [hb, Basis.addHaar_reindex, Basis.prod_addHaar, hvol]
  rfl

/-- Integrals over the curve in a chart. -/
theorem curve_int (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) (x₀ : M) {u : M → ℝ} (hu : Continuous u)
    (hs : tsupport u ⊆ (extChartAt 𝓘(ℝ, E) x₀).source) : intDiv D.ω₀ u =
      ∫ z, (extChartAt 𝓘(ℝ, E) x₀).target.indicator
        (fun z => u ((extChartAt 𝓘(ℝ, E) x₀).symm z) * dens D.ω₀ e x₀ z) z ∂(mE h1 he) := by
  let e' : OpenPartialHomeomorph E M := (chartAt E x₀).symm
  have hsrc : e'.source = (extChartAt 𝓘(ℝ, E) x₀).target := by simp [e', extChartAt]
  have htgt : e'.target = (extChartAt 𝓘(ℝ, E) x₀).source := by simp [e', extChartAt]
  have hd : ∀ z ∈ e'.source, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm z :=
    fun z hz => ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) x₀ z
      (hsrc ▸ hz)).mdifferentiableWithinAt (by simp)).mdifferentiableAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x₀).mem_nhds (hsrc ▸ hz))
  have hreal : ∀ z ∈ e'.source, ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z v : E) =
      symmDeriv x₀ z v := fun z hz v => by
    have h := symmDeriv_real x₀ (hsrc ▸ hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) v
    rwa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  have h2 := integral_param e' (Ψ := (extChartAt 𝓘(ℝ, E) x₀).symm) (fun z _ => rfl) hd
    (fun z hz v hv => by
      by_contra h3
      exact symmDeriv_ne_zero x₀ (hsrc ▸ hz) h3 ((hreal z hz v).symm.trans hv))
    (D.ω₀.wedgePow (finrank ℂ E)) hu (htgt ▸ hs) (rb (cb h1 he)) (rb_orientation _)
  have h3 : ((finrank ℂ E).factorial : ℝ)⁻¹ = 1 := by rw [h1]; simp
  rw [intDiv, h3, one_mul, intPow, h2, hsrc]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target
  · simp only [Set.indicator_of_mem hz]
    congr 1
    have hz' : z ∈ e'.source := hsrc ▸ hz
    have h4 := top_one h1 (cb h1 he) (cb_apply h1 he) (D.ω₀.val ((extChartAt 𝓘(ℝ, E) x₀).symm z) : E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun v => (symmDeriv x₀ z v : E))
    rw [dens_eval D.ω₀ e x₀ hz]
    have h5 := SmoothBundleForm.eval₂_apply D.ω₀ ((extChartAt 𝓘(ℝ, E) x₀).symm z) (symmDeriv x₀ z e)
      (Complex.I • symmDeriv x₀ z e : E)
    refine Eq.trans ?_ h5.symm
    rw [map_smul] at h4
    refine Eq.trans ?_ h4
    refine (congrArg (fun A : E [⋀^Fin (2 * finrank ℂ E)]→L[ℝ] ℝ => A _) (SmoothForm.wedgePow_apply D.ω₀ _ _)).trans ?_
    exact congrArg (fun w => ((D.ω₀.val ((extChartAt 𝓘(ℝ, E) x₀).symm z) : E [⋀^Fin 2]→L[ℝ] ℝ).wedgePow
      (finrank ℂ E)) w) (funext fun i => hreal z hz' _)
  · simp only [Set.indicator_of_notMem hz]

/-- The density of the total space in the coordinates `(z, l)`. -/
def dT (𝒳 : Test D) (e : E) (x₀ : M) (y : E × ℂ) : ℝ :=
  dfr 𝒳.Ω (Psi 𝒳 x₀ y) (dS 𝒳 x₀ y (e, 0)) (dS 𝒳 x₀ y (0, 1))

/-- Integrals over the total space in the coordinates `(z, l)`. -/
theorem total_int (𝒳 : Test D) (h1 : finrank ℂ E = 1) {e : E} (he : e ≠ 0) (x₀ : M) {h : 𝒳.Y → ℝ}
    (hh : Continuous h) (hs : tsupport h ⊆ (eS 𝒳 x₀).target) : intDiv 𝒳.Ω h =
      ∫ y, ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ (Set.univ : Set ℂ)).indicator
        (fun y => h (Psi 𝒳 x₀ y) * dT 𝒳 e x₀ y) y ∂((mE h1 he).prod volume) := by
  have h2 := integral_param (eS 𝒳 x₀) (Ψ := Psi 𝒳 x₀) (fun z _ => rfl)
    (fun z hz => (Psi_holo 𝒳 x₀ hz.1).mdifferentiableAt (by simp)) (fun z hz v hv => dS_inj 𝒳 x₀ hz.1 hv)
    (𝒳.Ω.wedgePow (finrank ℂ (E × ℂ))) hh hs (rb (ct h1 he)) (rb_orientation _)
  have h3 : ((finrank ℂ (E × ℂ)).factorial : ℝ)⁻¹ = 1 / 2 := by rw [finrank_total h1]; norm_num
  have hmeas := ct_measure h1 he
  rw [intDiv, h3, intPow, h2, hmeas, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change 1 / 2 * ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ (Set.univ : Set ℂ)).indicator _ y = _
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target ×ˢ (Set.univ : Set ℂ)
  · simp only [Set.indicator_of_mem hy]
    let A : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := 𝒳.Ω.val (Psi 𝒳 x₀ y)
    have hA (u v : E × ℂ) : A ![u, v] = 𝒳.Ω.eval₂ (Psi 𝒳 x₀ y) u v :=
      (SmoothBundleForm.eval₂_apply 𝒳.Ω (Psi 𝒳 x₀ y) u v).symm
    have h4 := top_two (finrank_total h1) (ct h1 he) (ct_apply h1 he) A (fun v => dS 𝒳 x₀ y v)
    have h5 : (𝒳.Ω.wedgePow (finrank ℂ (E × ℂ))).val (Psi 𝒳 x₀ y) (fun i => dS 𝒳 x₀ y (rb (ct h1 he) i)) =
        2 * dT 𝒳 e x₀ y := by
      refine (congrArg (fun A : (E × ℂ) [⋀^Fin (2 * finrank ℂ (E × ℂ))]→L[ℝ] ℝ => A _)
        (SmoothForm.wedgePow_apply 𝒳.Ω _ _)).trans (h4.trans ?_)
      rw [dS_smul 𝒳 x₀ hy.1, dS_smul 𝒳 x₀ hy.1]
      simp only [hA]
      have hI := kahler_I_I 𝒳.kahler (Psi 𝒳 x₀ y) (dS 𝒳 x₀ y (e, 0)) (dS 𝒳 x₀ y (0, 1))
      have hI2 : 𝒳.Ω.eval₂ (Psi 𝒳 x₀ y) (Complex.I • dS 𝒳 x₀ y (e, 0) : E × ℂ) (dS 𝒳 x₀ y (0, 1)) =
          -𝒳.Ω.eval₂ (Psi 𝒳 x₀ y) (dS 𝒳 x₀ y (e, 0)) (Complex.I • dS 𝒳 x₀ y (0, 1) : E × ℂ) := by
        have h6 := kahler_I_I 𝒳.kahler (Psi 𝒳 x₀ y) (Complex.I • dS 𝒳 x₀ y (e, 0) : E × ℂ) (dS 𝒳 x₀ y (0, 1))
        have h7 : (Complex.I • (Complex.I • dS 𝒳 x₀ y (e, 0)) : E × ℂ) = (-1 : ℝ) • dS 𝒳 x₀ y (e, 0) := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul]
        have h8 := SmoothBundleForm.eval₂_smul_left 𝒳.Ω (Psi 𝒳 x₀ y) (-1 : ℝ) (dS 𝒳 x₀ y (e, 0))
          (Complex.I • dS 𝒳 x₀ y (0, 1) : E × ℂ)
        rw [← h6]
        refine (congrArg (fun w : E × ℂ => 𝒳.Ω.eval₂ (Psi 𝒳 x₀ y) w
          (Complex.I • dS 𝒳 x₀ y (0, 1) : E × ℂ)) h7).trans (h8.trans ?_)
        simp
      rw [hI, hI2, dT, dfr]
      ring
    have h9 : h (Psi 𝒳 x₀ y) * (𝒳.Ω.wedgePow (finrank ℂ (E × ℂ))).val (Psi 𝒳 x₀ y)
        (fun i => dS 𝒳 x₀ y (rb (ct h1 he) i)) = h (Psi 𝒳 x₀ y) * (2 * dT 𝒳 e x₀ y) := by rw [h5]
    refine (congrArg (1 / 2 * ·) h9).trans ?_
    ring
  · simp only [Set.indicator_of_notMem hy, mul_zero]

end Integrals

end WeightedYTD.Push
