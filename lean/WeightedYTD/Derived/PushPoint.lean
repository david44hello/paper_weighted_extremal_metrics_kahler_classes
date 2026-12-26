/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushOmega
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Tools for the weighted energy on curves: the fibre at infinity

The map `(x, l) ↦ point x l` is a local biholomorphism also at `l = 0`, because it is injective.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

/-- An injective holomorphic function has a nonzero derivative. -/
theorem deriv_ne_zero_of_inj {g : ℂ → ℂ} {l₀ : ℂ} (hg : AnalyticAt ℂ g l₀) {V : Set ℂ} (hV : V ∈ 𝓝 l₀)
    (hinj : Set.InjOn g V) : deriv g l₀ ≠ 0 := by
  intro h0
  let f : ℂ → ℂ := fun l => g l - g l₀
  have hf : AnalyticAt ℂ f l₀ := hg.sub analyticAt_const
  have hf0 : f l₀ = 0 := sub_self _
  have hfd : HasDerivAt f 0 l₀ := by
    have := hg.differentiableAt.hasDerivAt.sub_const (g l₀)
    rwa [h0] at this
  by_cases htop : analyticOrderAt f l₀ = ⊤
  · have h1 : ∀ᶠ l in 𝓝 l₀, f l = 0 := analyticOrderAt_eq_top.1 htop
    have h2 : ∀ᶠ l in 𝓝[≠] l₀, f l = 0 ∧ l ∈ V ∧ l ≠ l₀ :=
      ((h1.filter_mono nhdsWithin_le_nhds).and ((Filter.eventually_of_mem hV fun _ h => h).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin))
    obtain ⟨l, h3, h4, h5⟩ := h2.exists
    exact h5 (hinj h4 (mem_of_mem_nhds hV) (sub_eq_zero.1 h3))
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨h, hh, hh0, hfe⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h1 := hfe.self_of_nhds
    rw [hf0] at h1
    simp at h1
    exact hh0 h1.symm
  have hk1 : k ≠ 1 := by
    rintro rfl
    have h2 : HasDerivAt (fun l => (l - l₀) ^ 1 • h l) (h l₀) l₀ := by
      have h3 := ((hasDerivAt_id l₀).sub_const l₀).mul hh.differentiableAt.hasDerivAt
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)).congr_deriv ?_
      · simp
      · simp
    have h4 := (h2.congr_of_eventuallyEq hfe).unique hfd
    exact hh0 h4
  have hk2 : 1 < k := by omega
  -- the root of the function
  let r : ℂ → ℂ := fun l => (h l / h l₀) ^ ((k : ℂ)⁻¹)
  have hr0 : r l₀ = 1 := by simp only [r]; rw [div_self hh0, Complex.one_cpow]
  have hra : AnalyticAt ℂ r l₀ := by
    refine (hh.div analyticAt_const hh0).cpow analyticAt_const ?_
    change h l₀ / h l₀ ∈ _
    rw [div_self hh0]; exact Complex.one_mem_slitPlane
  let φ : ℂ → ℂ := fun l => (l - l₀) * r l
  have hφa : AnalyticAt ℂ φ l₀ := (analyticAt_id.sub analyticAt_const).mul hra
  have hφd : HasStrictDerivAt φ 1 l₀ := by
    have h2 := ((hasDerivAt_id l₀).sub_const l₀).mul hra.differentiableAt.hasDerivAt
    have h3 : deriv φ l₀ = 1 := by
      refine h2.deriv.trans ?_
      simp [hr0]
    rw [← h3]; exact hφa.hasStrictDerivAt
  have hφ0 : φ l₀ = 0 := by simp [φ]
  have hpow : ∀ᶠ l in 𝓝 l₀, f l = h l₀ * φ l ^ k := by
    filter_upwards [hfe] with l hl
    rw [hl, smul_eq_mul]
    simp only [φ, r]
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk0]
    field_simp
  have hN : V ∩ {l | f l = h l₀ * φ l ^ k} ∈ 𝓝 l₀ := inter_mem hV hpow
  have him : φ '' (V ∩ {l | f l = h l₀ * φ l ^ k}) ∈ 𝓝 (0 : ℂ) := by
    rw [← hφ0, ← hφd.map_nhds_eq one_ne_zero]; exact image_mem_map hN
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 him
  have hz := Complex.isPrimitiveRoot_exp k hk0
  set zz := Complex.exp (2 * Real.pi * Complex.I / k) with hzd
  have hzn : ‖zz‖ = 1 := hz.norm'_eq_one hk0
  have hb1 : ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hb2 : ((δ / 2 : ℝ) : ℂ) * zz ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, hzn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨l₁, ⟨hl1, he1⟩, hφ1⟩ := hball hb1
  obtain ⟨l₂, ⟨hl2, he2⟩, hφ2⟩ := hball hb2
  have he : f l₁ = f l₂ := by
    rw [he1, he2, hφ1, hφ2, mul_pow, hz.pow_eq_one, mul_one]
  have hl := hinj hl1 hl2 (sub_left_inj.1 he)
  rw [hl, hφ2] at hφ1
  have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hδ).ne'
  have h5 : zz = 1 := mul_left_cancel₀ hne (hφ1.trans (mul_one _).symm)
  exact hz.ne_one hk2 h5

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r} (𝒳 : Test D)

theorem point_inj (x : M) : Function.Injective fun l : ℂ => 𝒳.point x l := by
  intro l l' h
  have h1 := congrArg 𝒳.base h
  simp only [𝒳.base_point] at h1
  by_cases hl : l = 0
  · by_cases hl' : l' = 0
    · rw [hl, hl']
    · rw [ite_eq_left hl, ite_eq_right hl'] at h1
      exact absurd h1.symm (OnePoint.coe_ne_infty _)
  · by_cases hl' : l' = 0
    · rw [ite_eq_right hl, ite_eq_left hl'] at h1
      exact absurd h1 (OnePoint.coe_ne_infty _)
    · rw [ite_eq_right hl, ite_eq_right hl'] at h1
      exact inv_injective (OnePoint.coe_injective h1)

/-- The derivative of `l ↦ point x l` does not vanish. -/
theorem dpoint_ne_zero (x₀ : M) (l₀ : ℂ) :
    (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) (fun l => 𝒳.point x₀ l) l₀ (1 : ℂ) : E × ℂ) ≠ 0 := by
  let c : ℂ → 𝒳.Y := fun l => 𝒳.point x₀ l
  let p := c l₀
  have hcs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ∞ c :=
    𝒳.point_holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
  have hcd := (hcs.mdifferentiable (by simp) l₀).hasMFDerivAt
  set Dc : ℂ →L[ℂ] E × ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) c l₀ with hDc
  let ψ := extChartAt 𝓘(ℂ, E × ℂ) p
  have hDψ : HasFDerivAt (fun l => ψ (c l)) Dc l₀ := by
    have h2 := hcd.2
    rw [writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at h2
    exact h2
  -- the projection to the curve
  have hT := 𝒳.toM_holomorphic.mdifferentiable (by simp) p
  let L : E × ℂ →L[ℂ] E := mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) 𝒳.toM p
  have hLs : Function.Surjective L := by
    have h2 := mfderiv_comp x₀ hT ((𝒳.contMDiff_point l₀).mdifferentiable (by simp) x₀)
    have h3 : 𝒳.toM ∘ (fun x => 𝒳.point x l₀) = id := funext fun x => 𝒳.toM_point x l₀
    rw [h3, mfderiv_id] at h2
    intro v
    exact ⟨mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E × ℂ) (fun x => 𝒳.point x l₀) x₀ v,
      (congrArg (fun A : E →L[ℂ] E => A v) h2).symm⟩
  have hker : finrank ℂ (LinearMap.ker L.toLinearMap) = 1 := by
    have h2 := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.2 hLs, finrank_top, Module.finrank_prod, Module.finrank_self] at h2
    omega
  obtain ⟨⟨k, hk⟩, hk0, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hkn : k ≠ 0 := fun h => hk0 (Subtype.ext h)
  obtain ⟨η, hη⟩ := SeparatingDual.exists_eq_one (R := ℂ) hkn
  let Λ : E × ℂ →L[ℂ] E × ℂ := L.prod η
  have hΛi : Function.Injective Λ := (injective_iff_map_eq_zero Λ).2 fun v hv => by
    have h2 : L v = 0 := congrArg Prod.fst hv
    have h3 : η v = 0 := congrArg Prod.snd hv
    obtain ⟨t, ht⟩ := hspan ⟨v, h2⟩
    have h4 : t • k = v := congrArg Subtype.val ht
    rw [← h4, map_smul, hη, smul_eq_mul, mul_one] at h3
    rw [← h4, h3, zero_smul]
  let Λe : (E × ℂ) ≃L[ℂ] E × ℂ := (LinearEquiv.ofInjectiveEndo Λ.toLinearMap hΛi).toContinuousLinearEquiv
  have hΛe : (Λe : E × ℂ →L[ℂ] E × ℂ) = Λ := ContinuousLinearMap.ext fun v => rfl
  -- the local coordinates
  let hh : E × ℂ → E × ℂ := fun y => (writtenInExtChartAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) p 𝒳.toM y, η y)
  have hTs : ContDiffAt ℂ ∞ (writtenInExtChartAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) p 𝒳.toM) (ψ p) := by
    have h2 := (contMDiffAt_iff.1 (𝒳.toM_holomorphic p)).2
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h2
    exact h2
  have hTd : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) p 𝒳.toM) L (ψ p) := by
    have h2 := hT.hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at h2
    exact h2
  have hstr : HasStrictFDerivAt hh (Λe : E × ℂ →L[ℂ] E × ℂ) (ψ p) := by
    rw [hΛe]
    exact (hTs.hasStrictFDerivAt' hTd (by simp)).prodMk η.hasStrictFDerivAt
  have hinv := hstr.eventually_left_inverse
  -- the coordinate along the fibre
  let g : ℂ → ℂ := fun l => η (ψ (c l))
  have hop : IsOpen (c ⁻¹' ψ.source) := (isOpen_extChartAt_source p).preimage hcs.continuous
  have hmem : l₀ ∈ c ⁻¹' ψ.source := mem_extChartAt_source p
  have hψc : ∀ l ∈ c ⁻¹' ψ.source, DifferentiableAt ℂ (fun l => ψ (c l)) l := fun l hl => by
    have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ ψ (c l) :=
      contMDiffAt_extChartAt' (by
        have h : c l ∈ (extChartAt 𝓘(ℂ, E × ℂ) p).source := hl
        rwa [extChartAt_source] at h)
    have h3 := (h2.comp l (hcs l)).contDiffAt
    exact h3.differentiableAt (by simp)
  have hga : AnalyticAt ℂ g l₀ := by
    have h2 : DifferentiableOn ℂ g (c ⁻¹' ψ.source) := fun l hl =>
      (η.differentiableAt.comp l (hψc l hl)).differentiableWithinAt
    exact h2.analyticAt (hop.mem_nhds hmem)
  have hcont : Tendsto (fun l => ψ (c l)) (𝓝 l₀) (𝓝 (ψ p)) := hDψ.continuousAt
  have hV : (c ⁻¹' ψ.source) ∩ {l | hstr.localInverse hh Λe (ψ p) (hh (ψ (c l))) = ψ (c l)} ∈ 𝓝 l₀ :=
    inter_mem (hop.mem_nhds hmem) (hcont.eventually hinv)
  have hinj : Set.InjOn g ((c ⁻¹' ψ.source) ∩
      {l | hstr.localInverse hh Λe (ψ p) (hh (ψ (c l))) = ψ (c l)}) := by
    rintro l ⟨hl1, hl2⟩ l' ⟨hl1', hl2'⟩ hgl
    have h2 (l : ℂ) (hl : l ∈ c ⁻¹' ψ.source) : hh (ψ (c l)) = (extChartAt 𝓘(ℂ, E) (𝒳.toM p) x₀, g l) := by
      refine Prod.ext ?_ rfl
      change extChartAt 𝓘(ℂ, E) (𝒳.toM p) (𝒳.toM (ψ.symm (ψ (c l)))) = _
      rw [ψ.left_inv hl]
      exact congrArg _ (𝒳.toM_point x₀ l)
    have h3 : ψ (c l) = ψ (c l') := by
      rw [← hl2, ← hl2', h2 l hl1, h2 l' hl1', hgl]
    exact point_inj 𝒳 x₀ (ψ.injOn hl1 hl1' h3)
  have hd := deriv_ne_zero_of_inj hga hV hinj
  have hgd : HasDerivAt g (η (Dc 1)) l₀ := (η.hasFDerivAt.comp l₀ hDψ).hasDerivAt
  rw [hgd.deriv] at hd
  intro h0
  exact hd ((congrArg η h0).trans (map_zero η))

end WeightedYTD.Push
