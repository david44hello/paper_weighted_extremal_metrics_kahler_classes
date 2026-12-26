/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushTwo

/-!
# Tools for the weighted energy on curves: open subsets of a vector space

On an open subset the preferred charts are inclusions, so forms and second derivatives are the ones of
the vector space.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {U : TopologicalSpace.Opens F}

theorem open_symm_val (ζ : U) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) ζ).target) :
    ((extChartAt 𝓘(ℝ, F) ζ).symm z : F) = z := by
  have h1 : ((extChartAt 𝓘(ℝ, F) ζ) ((extChartAt 𝓘(ℝ, F) ζ).symm z)) = z :=
    (extChartAt 𝓘(ℝ, F) ζ).right_inv hz
  conv_rhs => rw [← h1]
  rfl

theorem open_chart_self (ζ : U) : extChartAt 𝓘(ℝ, F) ζ ζ = ζ.val := rfl

/-- The derivative of the inverse of a chart of an open subset is the identity. -/
theorem open_symmDeriv (ζ : U) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) ζ).target) (v : F) :
    symmDeriv ζ z v = v := by
  have hT := isOpen_extChartAt_target (I := 𝓘(ℂ, F)) ζ
  have hd : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) ζ).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, F)) (n := ∞) ζ z hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt (hT.mem_nhds hz)
  have h1 : symmDeriv ζ z = mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) ζ).symm z := by
    unfold symmDeriv
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  have hval : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) (Subtype.val : U → F) ((extChartAt 𝓘(ℂ, F) ζ).symm z) :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _
  have h2 := mfderiv_comp_apply (x := z) hval hd v
  have h3 : ((Subtype.val : U → F) ∘ (extChartAt 𝓘(ℂ, F) ζ).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [hT.mem_nhds hz] with y hy using open_symm_val ζ hy
  rw [h3.mfderiv_eq, mfderiv_id] at h2
  rw [h1]
  have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℂ, F)) ((extChartAt 𝓘(ℂ, F) ζ).symm z)
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (extChartAt 𝓘(ℂ, F) ζ).symm z v)
  exact (h2.trans h4).symm

/-- The value of `i∂∂bar u` on an open subset. -/
theorem open_ddbar (u : SmoothFun F U) (ζ : U) {G : F → ℝ} {O : Set F} (hO : IsOpen O) (hζ : ζ.val ∈ O)
    (hG : ContDiffOn ℝ ∞ G O) (h : ∀ ζ' : U, ζ'.val ∈ O → u ζ' = G ζ'.val) (a b : F) :
    (realIDelDelBar F u).eval₂ ζ a b =
      2⁻¹ * (pd b (pd (Complex.I • a) G) ζ.val - pd a (pd (Complex.I • b) G) ζ.val) := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, F)) ζ
  have hT := isOpen_extChartAt_target (I := 𝓘(ℝ, F)) ζ
  have h1 := realIDelDelBar_inChartAt u ζ hz a b
  rw [RoughForm.inChartAt_extChartAt_self] at h1
  refine (SmoothBundleForm.eval₂_apply (realIDelDelBar F u) ζ a b).trans (Eq.trans h1 ?_)
  have hO2 : IsOpen (O ∩ (extChartAt 𝓘(ℝ, F) ζ).target) := hO.inter hT
  have hz2 : ζ.val ∈ O ∩ (extChartAt 𝓘(ℝ, F) ζ).target := ⟨hζ, hz⟩
  have hc := (contDiffOn_inChart u ζ).mono (Set.inter_subset_right (s := O))
  have he : Set.EqOn (inChart u ζ) G (O ∩ (extChartAt 𝓘(ℝ, F) ζ).target) := fun y hy => by
    have h2 := open_symm_val ζ hy.2
    refine (h _ ?_).trans (congrArg G h2)
    rw [h2]; exact hy.1
  rw [open_chart_self, ← pd_pd hO2 hc hz2, ← pd_pd hO2 hc hz2,
    pd_congr hO2 (pd_congr hO2 he _) _ hz2, pd_congr hO2 (pd_congr hO2 he _) _ hz2]

variable [FiniteDimensional ℂ F]

/-- The determinant in a chart of an open subset. -/
theorem open_hdet (b : Basis (Fin 2) ℂ F) {β : SmoothTwoForm 𝓘(ℝ, F) U} (hβ : β.IsKahlerForm F) (ζ : U)
    {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) ζ).target) :
    hdet b β ζ z = dfr β ((extChartAt 𝓘(ℝ, F) ζ).symm z) (b 0) (b 1) := by
  rw [hdet_two b hβ ζ hz, open_symmDeriv ζ hz, open_symmDeriv ζ hz]

/-- The scalar curvature on an open subset. -/
theorem open_scal (b : Basis (Fin 2) ℂ F) {β : SmoothTwoForm 𝓘(ℝ, F) U} (hβ : β.IsKahlerForm F)
    (ζ : U) (K : SmoothFun F U) (hK : ∀ ζ', K ζ' = Real.log (dfr β ζ' (b 0) (b 1))) :
    scal β ζ = laplacian β K ζ := by
  refine scal_eq_laplacian b hβ ζ K ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, F)) ζ).mem_nhds (mem_extChartAt_source ζ)] with y hy
  rw [hK, open_hdet b hβ ζ ((extChartAt 𝓘(ℝ, F) ζ).map_source hy), (extChartAt 𝓘(ℝ, F) ζ).left_inv hy]

end WeightedYTD.Push
