/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Symmetry
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DeRham.DegreeZero
import WeightedYTD.Library.PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-!
# Conjugate tori and the Kähler class

An automorphism that is joined to the identity by a smooth path preserves the Kähler class, by the homotopy formula.
On a compact Kähler manifold an exact real form of type `(1, 1)` is `dd^c` of a function.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {r : ℕ}

/-- **The `dd^c` lemma.** On a compact connected Kähler manifold an exact real form of type `(1, 1)` is `dd^c h`. -/
theorem exists_ddc_eq_of_mem_exactForms [CompactSpace M] [ConnectedSpace M] {κ β : SmoothTwoForm 𝓘(ℝ, E) M}
    (hκ : κ.IsKahlerForm E) (hβ : β ∈ exactForms 𝓘(ℝ, E) M 2)
    (hJ : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) : ∃ h : SmoothFun E M, β = ddc h := by
  obtain ⟨v, hv⟩ := exists_realIDelDelBar_eq_of_mem_exactForms hκ hβ hJ
  refine ⟨Real.pi • v, ?_⟩
  rw [ddc, map_smul, smul_smul, inv_mul_cancel₀ Real.pi_ne_zero, one_smul]
  exact hv

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The homotopy formula: a smooth path of maps from the identity to `f` changes a closed form by an exact form. -/
private theorem mpullback_sub_mem_exactForms {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    {H : ℝ × M → M} (hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ H) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, H (1, x) = f x) {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsClosed) :
    SmoothForm.mpullback f hf β - β ∈ exactForms 𝓘(ℝ, E) M 2 := by
  let S : M × Set.Icc (0 : ℝ) 1 → M := fun p => H ((p.2 : ℝ), p.1)
  have hS : ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ S :=
    hH.comp ((contMDiff_subtype_coe_Icc.comp contMDiff_snd).prodMk contMDiff_fst)
  have hS0 : (fun x => S (x, 0)) = id := funext h0
  have hS1 : (fun x => S (x, 1)) = f := funext h1
  have : IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hsm : IsSmoothForm 𝓘(ℝ, E) ∞
      (homotopyOperator (mpullback (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) S β.val)) :=
    (β.isSmoothForm.mpullback (hS.of_le (by simp))).homotopyOperator
  rw [exactForms_succ]
  refine ⟨⟨_, hsm.mem_smoothBundleForms⟩, Subtype.ext ?_⟩
  have h := mextDeriv_homotopyOperator_mpullback (hS.of_le (by simp)) (β.isSmoothForm.of_le (by simp))
    ((SmoothForm.isClosed_def β).mp hβ)
  rw [hS0, hS1, mpullback_id] at h
  refine (mextDerivₗ_apply 𝓘(ℝ, E) 1 _).trans (h.trans ?_)
  change _ = (SmoothForm.mpullback f hf β).val - β.val
  rw [SmoothForm.coe_mpullback]

variable {D : KahlerTorus E M r}

/-- Conjugate maximal tori, with the change of the Kähler form as `dd^c` of a function. -/
theorem maximalToriConjugate (h : Published.MaximalToriIsotopic D) : Published.MaximalToriConjugate D := by
  intro r' S hS hS'
  haveI := D.compact
  haveI := D.connected
  obtain ⟨g, H, hH, h0, h1, hg⟩ := h r' S hS hS'
  have hgC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g := g.contMDiff
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g := by simpa using hgC.restrictScalars ℝ
  have hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold E M) g :=
    isPseudoholomorphic_ofComplexManifold_iff.2 (hgC.mdifferentiable (by simp))
  have hinv : D.ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := D.kahler.compatible.invariant
  obtain ⟨φ, hφ⟩ := exists_ddc_eq_of_mem_exactForms D.kahler
    (mpullback_sub_mem_exactForms hgR hH h0 h1 D.kahler.isClosed)
    (by rw [sub_eq_add_neg]; exact (hinv.mpullback hgR hJ).add hinv.neg)
  refine ⟨g, hg, φ, fun x y z => ?_⟩
  have hform : D.form φ = SmoothForm.mpullback g hgR D.ω₀ := by
    rw [KahlerTorus.form, addDdc, ← hφ, add_sub_cancel]
  rw [hform]
  exact (SmoothForm.eval₂_mpullback g hgR D.ω₀ x y z).symm

end WeightedYTD
