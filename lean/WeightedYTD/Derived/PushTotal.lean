/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PushOpen

/-!
# Tools for the weighted energy on curves: the total space in coordinates

The map `(z, w) ↦ point (φ⁻¹ z) (exp w)` for a chart `φ` of the curve, its derivative, and the components
of the form of a test configuration in these coordinates.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.Push

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

section Domain

variable (E) in
/-- The coordinate domain. -/
def UU (x₀ : M) : TopologicalSpace.Opens (E × ℂ) :=
  ⟨(extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ, (isOpen_extChartAt_target x₀).prod isOpen_univ⟩

theorem mem_UU {x₀ : M} (ζ : UU E x₀) : ζ.val.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target := ζ.2.1

variable (E) in
/-- The projection to the parameter `s = Re w` and to the chart. -/
def Lc : E × ℂ →L[ℝ] ℝ × E :=
  (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ E ℂ)).prod (ContinuousLinearMap.fst ℝ E ℂ)

theorem Lc_apply (a : E × ℂ) : Lc E a = (a.2.re, a.1) := rfl

theorem Lc_mem {x₀ : M} (ζ : UU E x₀) : Lc E ζ.val ∈ dom E x₀ := mem_dom.2 (mem_UU ζ)

theorem pd_lin {h : ℝ × E → ℝ} {x₀ : M} (hh : ContDiffOn ℝ ∞ h (dom E x₀)) {y : E × ℂ}
    (hy : Lc E y ∈ dom E x₀) (a : E × ℂ) : pd a (fun y => h (Lc E y)) y = pd (Lc E a) h (Lc E y) := by
  have h1 := (smooth_diff (isOpen_dom x₀) hh hy).hasFDerivAt.comp y (Lc E).hasFDerivAt
  exact congrArg (fun L : E × ℂ →L[ℝ] ℝ => L a) h1.fderiv

theorem lin_smooth {h : ℝ × E → ℝ} {x₀ : M} (hh : ContDiffOn ℝ ∞ h (dom E x₀)) :
    ContDiffOn ℝ ∞ (fun y => h (Lc E y)) ((UU E x₀ : TopologicalSpace.Opens (E × ℂ)) : Set (E × ℂ)) :=
  hh.comp (Lc E).contDiff.contDiffOn fun y hy => mem_dom.2 hy.1

theorem pd_pd_lin {h : ℝ × E → ℝ} {x₀ : M} (hh : ContDiffOn ℝ ∞ h (dom E x₀)) (ζ : UU E x₀) (a b : E × ℂ) :
    pd a (pd b fun y => h (Lc E y)) ζ.val = pd (Lc E a) (pd (Lc E b) h) (Lc E ζ.val) := by
  have hy1 : ∀ y ∈ ((UU E x₀ : TopologicalSpace.Opens (E × ℂ)) : Set (E × ℂ)), Lc E y ∈ dom E x₀ :=
    fun y hy => mem_dom.2 hy.1
  rw [pd_congr (UU E x₀).2 (fun y hy => pd_lin hh (hy1 y hy) b) a ζ.2]
  exact pd_lin (smooth_pd (isOpen_dom x₀) hh _) (Lc_mem ζ) a

/-- A function of `(s, z)` as a function on the coordinate domain. -/
def uh {x₀ : M} {h : ℝ × E → ℝ} (hh : ContDiffOn ℝ ∞ h (dom E x₀)) : SmoothFun (E × ℂ) (UU E x₀) :=
  ⟨fun ζ => h (Lc E ζ.val), fun ζ => by
    have h1 : ContMDiffAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : E × ℂ => h (Lc E y)) ζ.val :=
      ((lin_smooth hh).contDiffAt ((UU E x₀).2.mem_nhds ζ.2)).contMDiffAt
    exact h1.comp ζ (contMDiff_subtypeVal ζ)⟩

theorem uh_apply {x₀ : M} {h : ℝ × E → ℝ} (hh : ContDiffOn ℝ ∞ h (dom E x₀)) (ζ : UU E x₀) :
    uh hh ζ = h (Lc E ζ.val) := rfl

theorem pd_zero (h : ℝ × E → ℝ) (y : ℝ × E) : pd 0 h y = 0 := by simp [pd_apply]

/-- The components of `i∂∂bar` of a function of `(s, z)`. -/
theorem uh_ddbar {x₀ : M} {h : ℝ × E → ℝ} (hh : ContDiffOn ℝ ∞ h (dom E x₀)) (ζ : UU E x₀) (e : E) :
    (realIDelDelBar (E × ℂ) (uh hh)).eval₂ ζ ((e, 0) : E × ℂ) (Complex.I • ((e, 0) : E × ℂ)) =
        2⁻¹ * (pd (0, e) (pd (0, e) h) (Lc E ζ.val) +
          pd (0, Complex.I • e) (pd (0, Complex.I • e) h) (Lc E ζ.val)) ∧
      (realIDelDelBar (E × ℂ) (uh hh)).eval₂ ζ ((0, 1) : E × ℂ) (Complex.I • ((0, 1) : E × ℂ)) =
        2⁻¹ * pd (1, 0) (pd (1, 0) h) (Lc E ζ.val) ∧
      (realIDelDelBar (E × ℂ) (uh hh)).eval₂ ζ ((e, 0) : E × ℂ) (Complex.I • ((0, 1) : E × ℂ)) =
        2⁻¹ * pd (1, 0) (pd (0, e) h) (Lc E ζ.val) ∧
      (realIDelDelBar (E × ℂ) (uh hh)).eval₂ ζ ((e, 0) : E × ℂ) ((0, 1) : E × ℂ) =
        2⁻¹ * pd (1, 0) (pd (0, Complex.I • e) h) (Lc E ζ.val) := by
  have key (a b : E × ℂ) := open_ddbar (uh hh) ζ (UU E x₀).2 ζ.2 (lin_smooth hh) (fun _ _ => rfl) a b
  have hII (a : E × ℂ) : Complex.I • Complex.I • a = -a := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hO := isOpen_dom (F := E) x₀
  have hm := Lc_mem ζ
  have hneg (a : ℝ × E) {g : ℝ × E → ℝ} (y : ℝ × E) : pd (-a) g y = -pd a g y := by
    simp [pd_apply]
  have hneg2 (a b : ℝ × E) : pd a (pd (-b) h) (Lc E ζ.val) = -pd a (pd b h) (Lc E ζ.val) := by
    have h1 : pd (-b) h = fun y => (-1 : ℝ) * pd b h y := funext fun y => by rw [hneg]; ring
    rw [h1, pd_const_mul hO (smooth_pd hO hh b) _ _ hm]; ring
  have l1 : Lc E ((e, 0) : E × ℂ) = (0, e) := by simp [Lc_apply]
  have l2 : Lc E (Complex.I • ((e, 0) : E × ℂ)) = (0, Complex.I • e) := by simp [Lc_apply]
  have l3 : Lc E ((0, 1) : E × ℂ) = (1, 0) := by simp [Lc_apply]
  have l4 : Lc E (Complex.I • ((0, 1) : E × ℂ)) = 0 := by simp [Lc_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, hII, pd_pd_lin hh, pd_pd_lin hh, map_neg, l1, l2, hneg2]; ring
  · rw [key, hII, pd_pd_lin hh, pd_pd_lin hh, map_neg, l3, l4, hneg2, pd_zero]; ring
  · rw [key, hII, pd_pd_lin hh, pd_pd_lin hh, map_neg, l1, l2, l3, l4, hneg2, pd_zero, pd_comm hO hh hm]; ring
  · rw [key, pd_pd_lin hh, pd_pd_lin hh, l1, l2, l3, l4]
    have : pd 0 h = fun _ => (0 : ℝ) := funext fun y => pd_zero h y
    rw [this, pd_const]; ring

end Domain

section Map

variable [FiniteDimensional ℂ E] {r : ℕ} {D : KahlerTorus E M r} (𝒳 : Test D)

/-- The coordinates on the total space away from the central fibre and the fibre at infinity. -/
def Phi (x₀ : M) (ζ : UU E x₀) : 𝒳.Y :=
  𝒳.point ((extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1) (Complex.exp ζ.val.2)

theorem Phi_holo (x₀ : M) : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ∞ (Phi 𝒳 x₀) := by
  intro ζ
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (fun y : E × ℂ => (extChartAt 𝓘(ℂ, E) x₀).symm y.1) ζ.val :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x₀).mem_nhds ζ.2.1)).comp ζ.val
        (contDiff_fst.contMDiff ζ.val)
  have h2 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (fun y : E × ℂ => Complex.exp y.2) ζ.val :=
    (Complex.contDiff_exp.comp contDiff_snd).contMDiff ζ.val
  have h3 := (𝒳.point_holomorphic _).comp ζ.val (h1.prodMk h2)
  exact h3.comp ζ (contMDiff_subtypeVal ζ)

theorem Phi_real (x₀ : M) : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ (Phi 𝒳 x₀) :=
  contMDiff_real_of_complex (Phi_holo 𝒳 x₀)

/-- The derivative of the coordinates. -/
def dP (x₀ : M) (ζ : UU E x₀) (a : E × ℂ) : E × ℂ :=
  mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Phi 𝒳 x₀) ζ a

theorem dP_smul_I (x₀ : M) (ζ : UU E x₀) (a : E × ℂ) : dP 𝒳 x₀ ζ (Complex.I • a) = Complex.I • dP 𝒳 x₀ ζ a :=
  mfderiv_smul_I (Phi_holo 𝒳 x₀) ζ a

theorem dP_complex (x₀ : M) (ζ : UU E x₀) (a : E × ℂ) :
    dP 𝒳 x₀ ζ a = mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Phi 𝒳 x₀) ζ a :=
  ((Phi_holo 𝒳 x₀).mdifferentiable (by simp) ζ).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ a

theorem dP_add (x₀ : M) (ζ : UU E x₀) (a b : E × ℂ) : dP 𝒳 x₀ ζ (a + b) = dP 𝒳 x₀ ζ a + dP 𝒳 x₀ ζ b :=
  map_add (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Phi 𝒳 x₀) ζ) a b

theorem dP_smul (x₀ : M) (ζ : UU E x₀) (c : ℂ) (a : E × ℂ) : dP 𝒳 x₀ ζ (c • a) = c • dP 𝒳 x₀ ζ a := by
  rw [dP_complex, dP_complex]
  exact map_smul (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) (Phi 𝒳 x₀) ζ) c a

theorem toM_Phi (x₀ : M) (ζ : UU E x₀) : 𝒳.toM (Phi 𝒳 x₀ ζ) = (extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1 :=
  𝒳.toM_point _ _

theorem Phi_not_central (x₀ : M) (ζ : UU E x₀) : ¬𝒳.Central (Phi 𝒳 x₀ ζ) := 𝒳.not_central_point _ _

/-- The derivative of the projection to the curve. -/
theorem dtoM_dP (x₀ : M) (ζ : UU E x₀) (a : E × ℂ) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) 𝒳.toM (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) : E) = symmDeriv x₀ ζ.val.1 a.1 := by
  have hz := mem_UU ζ
  have h1 := mfderiv_comp_apply (x := ζ) (𝒳.toM_contMDiff_real.mdifferentiable (by simp) _)
    ((Phi_real 𝒳 x₀).mdifferentiable (by simp) ζ) a
  have h2 : 𝒳.toM ∘ Phi 𝒳 x₀ = (fun y : E × ℂ => (extChartAt 𝓘(ℝ, E) x₀).symm y.1) ∘ Subtype.val :=
    funext fun ζ' => toM_Phi 𝒳 x₀ ζ'
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1 :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ _ hz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hf : MDifferentiableAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) (Prod.fst : E × ℂ → E) ζ.val :=
    (contDiff_fst (n := ∞)).contMDiff.mdifferentiable (by simp) _
  have hc : MDifferentiableAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E)
      (fun y : E × ℂ => (extChartAt 𝓘(ℝ, E) x₀).symm y.1) ζ.val := hs.comp ζ.val hf
  have hv : MDifferentiableAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (Subtype.val : UU E x₀ → E × ℂ) ζ :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _
  have h3 := mfderiv_comp_apply (x := ζ) hc hv a
  have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E × ℂ)) ζ a
  have h5 := mfderiv_comp_apply (x := ζ.val) hs hf a
  have h6 : (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) (Prod.fst : E × ℂ → E) ζ.val a : E) = a.1 := by
    rw [mfderiv_eq_fderiv, fderiv_fst]; rfl
  have h7 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1 a.1 : E) =
      symmDeriv x₀ ζ.val.1 a.1 := by
    have h8 := symmDeriv_real x₀ hz a.1
    rwa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h8
  rw [h2] at h1
  refine h1.symm.trans (h3.trans ?_)
  refine (congrArg (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E)
    (fun y : E × ℂ => (extChartAt 𝓘(ℝ, E) x₀).symm y.1) ζ.val) h4).trans ?_
  refine h5.trans ?_
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm ζ.val.1) h6).trans h7

/-- `i∂∂bar` of a function on the total space in coordinates. -/
theorem ddbar_dP (f : SmoothFun (E × ℂ) 𝒳.Y) (x₀ : M) (ζ : UU E x₀) (a b : E × ℂ) :
    (realIDelDelBar (E × ℂ) f).eval₂ (Phi 𝒳 x₀ ζ) (dP 𝒳 x₀ ζ a) (dP 𝒳 x₀ ζ b) =
      (realIDelDelBar (E × ℂ) (f.comp ⟨Phi 𝒳 x₀, Phi_real 𝒳 x₀⟩)).eval₂ ζ a b := by
  rw [← realIDelDelBar_comp (Phi_holo 𝒳 x₀) (Phi_real 𝒳 x₀) f]
  exact (SmoothForm.eval₂_mpullback _ (Phi_real 𝒳 x₀) (realIDelDelBar (E × ℂ) f) ζ a b).symm

end Map

end WeightedYTD.Push
