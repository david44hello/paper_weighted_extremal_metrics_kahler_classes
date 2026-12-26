/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Paper.Equivariance

/-!
# Approximation by measures on vertices

Lemma 4.5: barycentric interpolation moves a measure to the vertices of one model. The entropy
does not increase, and the dual energy gap is at most `(H + 1)/k`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- The constant function is piecewise linear. -/
theorem one_mem_PLFun [Nonempty (SncModel E M)] (hP : ModelFunctions E M) :
    (fun _ => 1) ∈ PLFun E M := by
  obtain ⟨𝒴⟩ := ‹Nonempty (SncModel E M)›
  exact Submodule.subset_span ⟨𝒴, fun i => 𝒴.mult i, funext fun v => (hP.one 𝒴 v).symm⟩

/-- Every piecewise linear function is the model function of one divisor on one model. -/
theorem exists_modelFun_eq [Nonempty (SncModel E M)] (hP : ModelFunctions E M) (f : PLFun E M) :
    ∃ (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ), f.1 = 𝒴.modelFun d := by
  obtain ⟨f, hf⟩ := f
  change ∃ (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ), f = 𝒴.modelFun d
  induction hf using Submodule.span_induction with
  | mem g hg => exact hg
  | zero =>
    obtain ⟨𝒴⟩ := ‹Nonempty (SncModel E M)›
    refine ⟨𝒴, (0 : ℝ) • 0, ?_⟩
    rw [hP.smul, zero_smul]
  | add g g' _ _ hg hg' =>
    obtain ⟨𝒴, d, rfl⟩ := hg
    obtain ⟨𝒴', d', rfl⟩ := hg'
    obtain ⟨𝒵, h1, h2, -⟩ := hP.refine 𝒴 𝒴'
    obtain ⟨e, he⟩ := h1 d
    obtain ⟨e', he'⟩ := h2 d'
    exact ⟨𝒵, e + e', by rw [hP.add, he, he']⟩
  | smul c g _ hg =>
    obtain ⟨𝒴, d, rfl⟩ := hg
    exact ⟨𝒴, c • d, (hP.smul 𝒴 c d).symm⟩

/-- The model functions of one model, as a linear map into the piecewise linear functions. -/
private def modelFunLin (hP : ModelFunctions E M) (𝒴 : SncModel E M) :
    (𝒴.ι → ℝ) →ₗ[ℝ] PLFun E M where
  toFun d := ⟨𝒴.modelFun d, Submodule.subset_span ⟨𝒴, d, rfl⟩⟩
  map_add' d d' := Subtype.ext (hP.add 𝒴 d d')
  map_smul' c d := Subtype.ext (hP.smul 𝒴 c d)

/-- The coefficients of the interpolation, as a linear map. -/
private def vertexCoeff (𝒴 : SncModel E M) : PLFun E M →ₗ[ℝ] (𝒴.ι → ℝ) where
  toFun h i := 𝒴.mult i * h.1 (𝒴.vertex i)
  map_add' h h' := by
    funext i
    change (𝒴.mult i : ℝ) * (h.1 (𝒴.vertex i) + h'.1 (𝒴.vertex i)) = _ + _
    ring
  map_smul' c h := by
    funext i
    change (𝒴.mult i : ℝ) * (c * h.1 (𝒴.vertex i)) = c * _
    ring

/-- Interpolation reproduces the model functions of the same model. -/
private theorem interpolate_modelFun (hP : ModelFunctions E M) (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ) :
    𝒴.interpolate (𝒴.modelFun d) = 𝒴.modelFun d := by
  unfold SncModel.interpolate
  congr 1
  funext i
  have hpos : (0 : ℝ) < 𝒴.mult i := by exact_mod_cast hP.mult_pos 𝒴 i
  rw [hP.vertex]
  field_simp

/-- The measure `ν` on the vertices of `𝒴` with `∫ h dν = ∫ (B_𝒴 h) dμ`. -/
theorem exists_vertexMeasure (hP : ModelFunctions E M) (μ : NAMeasure E M) (𝒴 : SncModel E M) :
    ∃ (w : 𝒴.ι → ℝ) (ν : NAMeasure E M), (∀ i, 0 ≤ w i) ∧
      (∀ h, ν.toFun h = ∑ i, w i * h.1 (𝒴.vertex i)) ∧
      ∀ h : PLFun E M, ∃ h' : PLFun E M, h'.1 = 𝒴.interpolate h.1 ∧ ν.toFun h = μ.toFun h' := by
  classical
  refine ⟨fun i => μ.toFun (modelFunLin hP 𝒴 (Pi.single i (𝒴.mult i : ℝ))),
    { toFun := μ.toFun ∘ₗ modelFunLin hP 𝒴 ∘ₗ vertexCoeff 𝒴
      mono := fun f g hfg => μ.mono _ _ fun v => hP.mono 𝒴 _ _ (fun i => ?_) v
      mass := fun f hf => μ.mass _ fun v => ?_ }, fun i => ?_, fun h => ?_, fun h => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hfg _) (Nat.cast_nonneg _)
  · have h1 : vertexCoeff 𝒴 f = fun i => (𝒴.mult i : ℝ) := by
      funext i
      change (𝒴.mult i : ℝ) * f.1 (𝒴.vertex i) = _
      rw [hf, mul_one]
    change 𝒴.modelFun (vertexCoeff 𝒴 f) v = 1
    rw [h1]
    exact hP.one 𝒴 v
  · have h1 := μ.mono (modelFunLin hP 𝒴 0) (modelFunLin hP 𝒴 (Pi.single i (𝒴.mult i : ℝ)))
      fun v => hP.mono 𝒴 _ _ (Pi.single_nonneg.2 (Nat.cast_nonneg _)) v
    rwa [map_zero, map_zero] at h1
  · have h1 : vertexCoeff 𝒴 h =
        ∑ i, h.1 (𝒴.vertex i) • (Pi.single i (𝒴.mult i : ℝ) : 𝒴.ι → ℝ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [vertexCoeff, mul_comm]
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · simp
    change μ.toFun (modelFunLin hP 𝒴 (vertexCoeff 𝒴 h)) = _
    rw [h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  · exact ⟨modelFunLin hP 𝒴 (vertexCoeff 𝒴 h), rfl, rfl⟩

/-- The key inequality: the model function `d` is bounded in the mean by every potential above `φ`. -/
private theorem modelFun_le_potential (hP : ModelFunctions E M) {φ : D.NAFin} {μ : NAMeasure E M}
    {H : ℝ} (hH : μ.entropy = H) {k : ℕ} (hk : 1 ≤ k) (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ)
    (hd : ∀ v : DivPoint E M, 𝒴.modelFun d v ≤ φ.toFun v + (v.logDisc + 1) / k)
    (f : D.NAKahler) (hf : ∀ v, φ.toFun v ≤ f.toFun v) (hfm : f.toFun ∈ PLFun E M) :
    μ.toFun (modelFunLin hP 𝒴 d) ≤ μ.toFun ⟨f.toFun, hfm⟩ + (H + 1) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨𝒵, h1, h2, -⟩ := hP.refine 𝒴 f.Z
  obtain ⟨e, he⟩ := h1 d
  obtain ⟨e', he'⟩ := h2 f.d
  -- the entropy bounds the integral of the log canonical function of `𝒵`
  have hent : μ.toFun (modelFunLin hP 𝒵 𝒵.logCanonical) ≤ H := by
    have h3 : (μ.toFun (modelFunLin hP 𝒵 𝒵.logCanonical) : EReal) ≤ μ.entropy :=
      le_iSup (fun 𝒴 : SncModel E M => (μ.toFun ⟨𝒴.modelFun 𝒴.logCanonical,
        Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal)) 𝒵
    rw [hH] at h3
    exact_mod_cast h3
  have hmass : μ.toFun (modelFunLin hP 𝒵 fun i => (𝒵.mult i : ℝ)) = 1 := μ.mass _ (hP.one 𝒵)
  -- `f` on the model `𝒵`
  have hfe : (⟨f.toFun, hfm⟩ : PLFun E M) =
      modelFunLin hP 𝒵 (e' - f.c • fun i => (𝒵.mult i : ℝ)) := by
    rw [map_sub, map_smul]
    refine Subtype.ext (funext fun v => ?_)
    change f.Z.modelFun f.d v - f.c = 𝒵.modelFun e' v - f.c * 𝒵.modelFun (fun i => (𝒵.mult i : ℝ)) v
    rw [he', hP.one, mul_one]
  have hde : modelFunLin hP 𝒴 d = modelFunLin hP 𝒵 e := Subtype.ext he.symm
  -- the inequality of the coefficients
  have hcoef : e ≤ (e' - f.c • fun i => (𝒵.mult i : ℝ)) +
      (k : ℝ)⁻¹ • (𝒵.logCanonical + fun i => (𝒵.mult i : ℝ)) := by
    intro i
    have hpos : (0 : ℝ) < 𝒵.mult i := by exact_mod_cast hP.mult_pos 𝒵 i
    have h3 := (hd (𝒵.vertex i)).trans (add_le_add_left (hf (𝒵.vertex i)) _)
    rw [← he, hP.vertex, KahlerTorus.NAKahler.toFun, ← he', hP.vertex, div_le_iff₀ hpos] at h3
    change e i ≤ e' i - f.c * 𝒵.mult i +
      (k : ℝ)⁻¹ * (𝒵.mult i * (𝒵.vertex i).logDisc + 𝒵.mult i)
    refine h3.trans (le_of_eq ?_)
    field_simp
  have h4 := μ.mono (modelFunLin hP 𝒵 e) (modelFunLin hP 𝒵 _) (hP.mono 𝒵 _ _ hcoef)
  rw [map_add, map_add, map_smul, map_smul, map_add, map_add, hmass, ← hfe, ← hde,
    smul_eq_mul] at h4
  refine h4.trans (add_le_add_right ?_ _)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hent 1) (inv_nonneg.2 hk0.le)

/-- **Lemma 4.5.** -/
theorem vertex_lemma (hP : ModelFunctions E M) (hI : LeInterpolate D) {φ : D.NAFin}
    {μ : NAMeasure E M} (hint : φ.integral μ ≠ ⊥ ∧ φ.integral μ ≠ ⊤)
    (hdual : D.dualEnergy μ = (φ.energy : EReal) - φ.integral μ) {H : ℝ} (hH : μ.entropy = H) {k : ℕ}
    (hk : 1 ≤ k) (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ)
    (hd : ∀ v : DivPoint E M, φ.toFun v ≤ 𝒴.modelFun d v ∧
      𝒴.modelFun d v ≤ φ.toFun v + (v.logDisc + 1) / k) :
    ∃ (w : 𝒴.ι → ℝ) (ν : NAMeasure E M), (∀ i, 0 ≤ w i) ∧
      (∀ h, ν.toFun h = ∑ i, w i * h.1 (𝒴.vertex i)) ∧
      (∀ h : PLFun E M, ∃ h' : PLFun E M, h'.1 = 𝒴.interpolate h.1 ∧ ν.toFun h = μ.toFun h') ∧ ν.entropy ≤ H ∧
        0 ≤ D.naJ ν φ ∧ D.naJ ν φ ≤ (((H + 1) / k : ℝ) : EReal) := by
  haveI : Nonempty (SncModel E M) := ⟨𝒴⟩
  have hone := one_mem_PLFun (E := E) (M := M) hP
  obtain ⟨w, ν, hw, hν, hνμ⟩ := exists_vertexMeasure hP μ 𝒴
  -- `ν` and `μ` agree on the model functions of `𝒴`
  have hmodel : ∀ e : 𝒴.ι → ℝ, ν.toFun (modelFunLin hP 𝒴 e) = μ.toFun (modelFunLin hP 𝒴 e) := by
    intro e
    obtain ⟨h', h1, h2⟩ := hνμ (modelFunLin hP 𝒴 e)
    rw [h2]
    congr 1
    exact Subtype.ext (h1.trans (interpolate_modelFun hP 𝒴 e))
  -- the entropy does not increase
  have hent : ν.entropy ≤ H := by
    refine iSup_le fun 𝒵 => ?_
    have h1 : ν.toFun ⟨𝒵.modelFun 𝒵.logCanonical, Submodule.subset_span ⟨𝒵, _, rfl⟩⟩ ≤
        μ.toFun (modelFunLin hP 𝒴 𝒴.logCanonical) := by
      rw [← hmodel, hν, hν]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      have hpos : (0 : ℝ) < 𝒴.mult i := by exact_mod_cast hP.mult_pos 𝒴 i
      have h2 : 𝒴.modelFun 𝒴.logCanonical (𝒴.vertex i) = (𝒴.vertex i).logDisc := by
        rw [hP.vertex, SncModel.logCanonical]
        field_simp
      change 𝒵.modelFun 𝒵.logCanonical (𝒴.vertex i) ≤ 𝒴.modelFun 𝒴.logCanonical (𝒴.vertex i)
      rw [h2]
      exact hP.logCanonical_le 𝒵 _
    refine (EReal.coe_le_coe_iff.2 h1).trans ?_
    rw [← hH]
    exact le_iSup (fun 𝒴 : SncModel E M => (μ.toFun ⟨𝒴.modelFun 𝒴.logCanonical,
      Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal)) 𝒴
  -- the integrals of potentials increase
  have hintle : ∀ ψ : D.NAFin, ψ.integral μ ≤ ψ.integral ν := by
    intro ψ
    refine iInf_mono fun f => iInf_mono fun _ => iInf_mono fun hfm => ?_
    obtain ⟨h', h1, h2⟩ := hνμ ⟨f.toFun, hfm⟩
    rw [h2, EReal.coe_le_coe_iff]
    refine μ.mono _ _ fun v => ?_
    rw [h1]
    exact hI 𝒴 f v
  have hdualle : D.dualEnergy ν ≤ D.dualEnergy μ :=
    iSup_mono fun ψ => EReal.sub_le_sub le_rfl (hintle ψ)
  -- the upper bound of the integral of `φ` against `ν`
  have hupper : φ.integral ν ≤ (μ.toFun (modelFunLin hP 𝒴 d) : EReal) := by
    obtain ⟨f, hanti, hlim⟩ := φ.exists_approximates
    have hge : ∀ j v, φ.toFun v ≤ (f j).toFun v := fun j v => (hanti v).le_of_tendsto (hlim v) j
    have h1 : ∀ j, φ.integral ν ≤ ((∑ i, w i * (f j).toFun (𝒴.vertex i) : ℝ) : EReal) := by
      intro j
      refine (iInf_le _ (f j)).trans ((iInf_le _ (hge j)).trans
        ((iInf_le _ ((f j).toFun_mem hone)).trans (le_of_eq ?_)))
      rw [hν]
    have h2 : Tendsto (fun j => ((∑ i, w i * (f j).toFun (𝒴.vertex i) : ℝ) : EReal)) atTop
        (𝓝 ((∑ i, w i * φ.toFun (𝒴.vertex i) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (tendsto_finsetSum _ fun i _ => (hlim (𝒴.vertex i)).const_mul (w i))
    refine (ge_of_tendsto' h2 h1).trans ?_
    rw [EReal.coe_le_coe_iff, ← hmodel, hν]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd _).1 (hw i)
  -- all numbers are finite
  obtain ⟨a, ha⟩ : ∃ a : ℝ, φ.integral μ = a :=
    ⟨_, (EReal.coe_toReal hint.2 hint.1).symm⟩
  have hkey : μ.toFun (modelFunLin hP 𝒴 d) - (H + 1) / k ≤ a := by
    rw [← EReal.coe_le_coe_iff, ← ha]
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hfm => ?_
    rw [EReal.coe_le_coe_iff, sub_le_iff_le_add]
    exact modelFun_le_potential hP hH hk 𝒴 d (fun v => (hd v).2) f hf hfm
  have hlow : (a : EReal) ≤ φ.integral ν := ha ▸ hintle φ
  obtain ⟨b, hb⟩ : ∃ b : ℝ, φ.integral ν = b :=
    ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow)).symm⟩
  have hdual' : D.dualEnergy ν ≤ ((φ.energy - a : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← ha, ← hdual]
    exact hdualle
  have hdual'' : ((φ.energy - b : ℝ) : EReal) ≤ D.dualEnergy ν := by
    rw [EReal.coe_sub, ← hb]
    exact le_iSup (fun ψ : D.NAFin => ((ψ.energy : EReal) - ψ.integral ν)) φ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, D.dualEnergy ν = c :=
    ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hdual')
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hdual'')).symm⟩
  rw [hc, EReal.coe_le_coe_iff] at hdual' hdual''
  rw [hb, EReal.coe_le_coe_iff] at hupper
  have hJ : D.naJ ν φ = ((c - φ.energy + b : ℝ) : EReal) := by
    rw [KahlerTorus.naJ, hc, hb, EReal.coe_add, EReal.coe_sub]
  refine ⟨w, ν, hw, hν, hνμ, hent, ?_, ?_⟩
  · rw [hJ]
    exact_mod_cast (by linarith : (0 : ℝ) ≤ c - φ.energy + b)
  · rw [hJ, EReal.coe_le_coe_iff]
    linarith

end WeightedYTD
