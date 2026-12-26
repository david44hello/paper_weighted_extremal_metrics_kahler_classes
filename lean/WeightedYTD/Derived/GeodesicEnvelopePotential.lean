/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.IsoForms
import Mathlib.Geometry.Manifold.BumpFunction
import WeightedYTD.Library.TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Chart
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import WeightedYTD.Derived.GeodesicEnvelopeDbar

/-!
# Local potentials of a Kähler form

A closed real form of type `(1, 1)` is `dd^c G` near a given point. The Poincaré lemma gives a real primitive `ℓ`, and
the `∂bar`-equation for the `(0, 1)`-part of `ℓ` gives functions `a` and `b` with `ℓ = da - db ∘ J`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

namespace GeoEnvelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A real covector field `ℓ` with `dℓ` of type `(1, 1)` is `da - db ∘ J` near a given point. -/
private theorem exists_re_im {ℓ : E → E →L[ℝ] ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (z₀ : E)
    (hinv : ∀ᶠ z in 𝓝 z₀, ∀ v w : E,
      fderiv ℝ ℓ z (Complex.I • v) (Complex.I • w) - fderiv ℝ ℓ z (Complex.I • w) (Complex.I • v) =
        fderiv ℝ ℓ z v w - fderiv ℝ ℓ z w v) :
    ∃ a b : E → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      ∀ᶠ z in 𝓝 z₀, ∀ v : E, ℓ z v = fderiv ℝ a z v - fderiv ℝ b z (Complex.I • v) := by
  let e : (Fin (finrank ℂ E) → ℂ) ≃L[ℂ] E := (finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  let eR : (Fin (finrank ℂ E) → ℂ) →L[ℝ] E := (e : (Fin (finrank ℂ E) → ℂ) →L[ℂ] E).restrictScalars ℝ
  let eS : E →L[ℝ] (Fin (finrank ℂ E) → ℂ) :=
    (e.symm : E →L[ℂ] (Fin (finrank ℂ E) → ℂ)).restrictScalars ℝ
  have hsingle : ∀ j, (Pi.single j Complex.I : Fin (finrank ℂ E) → ℂ) = Complex.I • Pi.single j 1 :=
    fun j => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have heI : ∀ x, eR (Complex.I • x) = Complex.I • eR x := fun x => e.map_smul Complex.I x
  let B : Fin (finrank ℂ E) → (Fin (finrank ℂ E) → ℂ) → ℂ := fun j x =>
    (ℓ (eR x) (eR (Pi.single j 1)) : ℂ) + Complex.I * (ℓ (eR x) (eR (Pi.single j Complex.I)) : ℂ)
  have hℓe : ∀ v : E, ContDiff ℝ ∞ fun x => (ℓ (eR x) v : ℂ) := fun v =>
    Complex.ofRealCLM.contDiff.comp ((hℓ.comp eR.contDiff).clm_apply contDiff_const)
  have hB : ∀ j, ContDiff ℝ ∞ (B j) := fun j => (hℓe _).add (contDiff_const.mul (hℓe _))
  have hℓd : ∀ (v : E) (x u : Fin (finrank ℂ E) → ℂ),
      HasFDerivAt (fun x => (ℓ (eR x) v : ℂ)) (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.apply ℝ ℝ v).comp ((fderiv ℝ ℓ (eR x)).comp eR))) x := fun v x u =>
    Complex.ofRealCLM.hasFDerivAt.comp x ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hℓ.differentiable (by simp) (eR x)).hasFDerivAt.comp x eR.hasFDerivAt))
  have hBd : ∀ j x u, fderiv ℝ (B j) x u = (fderiv ℝ ℓ (eR x) (eR u) (eR (Pi.single j 1)) : ℂ) +
      Complex.I * (fderiv ℝ ℓ (eR x) (eR u) (eR (Pi.single j Complex.I)) : ℂ) := fun j x u => by
    have h1 : fderiv ℝ (B j) x = _ := ((hℓd _ x u).add ((hℓd _ x u).const_mul Complex.I)).fderiv
    rw [h1]
    simp
  have heT : Tendsto eR (𝓝 (eS z₀)) (𝓝 z₀) := by
    have h1 := eR.continuous.tendsto (eS z₀)
    have h2 : eR (eS z₀) = z₀ := e.apply_symm_apply z₀
    rwa [h2] at h1
  obtain ⟨f, hf, hfB⟩ := exists_dbar (eS z₀) hB (by
    filter_upwards [heT.eventually hinv] with x hx i j
    have h1 := hx (eR (Pi.single j 1)) (eR (Pi.single i 1))
    have h2 := hx (Complex.I • eR (Pi.single j 1)) (eR (Pi.single i 1))
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h2
    simp only [map_neg, neg_apply] at h2
    simp only [dbar, hBd, hsingle, heI]
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith)
  have hfS : ContDiff ℝ ∞ fun z => f (eS z) := hf.comp eS.contDiff
  have hfSd : ∀ z, HasFDerivAt (fun z => f (eS z)) ((fderiv ℝ f (eS z)).comp eS) z := fun z =>
    (hf.differentiable (by simp) (eS z)).hasFDerivAt.comp z eS.hasFDerivAt
  refine ⟨fun z => (f (eS z)).re, fun z => (f (eS z)).im, Complex.reCLM.contDiff.comp hfS,
    Complex.imCLM.contDiff.comp hfS, ?_⟩
  filter_upwards [(eS.continuous.tendsto z₀).eventually hfB] with z hz v
  have hez : eR (eS z) = z := e.apply_symm_apply z
  -- the two sides agree on a basis, and both are antilinear
  let J : (Fin (finrank ℂ E) → ℂ) →L[ℝ] (Fin (finrank ℂ E) → ℂ) :=
    Complex.I • ContinuousLinearMap.id ℝ (Fin (finrank ℂ E) → ℂ)
  have hJ : ∀ x, J x = Complex.I • x := fun x => rfl
  let Φ := fderiv ℝ f (eS z)
  let S : (Fin (finrank ℂ E) → ℂ) →L[ℝ] ℂ :=
    (Φ + (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Φ.comp J)) -
      (Complex.ofRealCLM.comp ((ℓ z).comp eR) +
        (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp ((ℓ z).comp (eR.comp J))))
  have hSa : ∀ x, S x = Φ x + Complex.I * Φ (Complex.I • x) -
      ((ℓ z (eR x) : ℂ) + Complex.I * (ℓ z (eR (Complex.I • x)) : ℂ)) := fun x => rfl
  have hS1 : ∀ j, S (Pi.single j 1) = 0 := fun j => by
    have h1 := hz j
    simp only [dbar, B, hez] at h1
    rw [hSa, ← hsingle, sub_eq_zero]
    exact h1
  have hSI : ∀ x, S (Complex.I • x) = -Complex.I * S x := fun x => by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [hSa, hSa, smul_smul, hI, neg_one_smul, map_neg, map_neg, map_neg, Complex.ofReal_neg]
    linear_combination (Φ (Complex.I • x) - (ℓ z (eR (Complex.I • x)) : ℂ)) * hI
  have hS : ∀ x, S x = 0 := fun x => by
    rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : (Pi.single j (x j) : Fin (finrank ℂ E) → ℂ) =
        (x j).re • (Pi.single j 1 : Fin (finrank ℂ E) → ℂ) +
          (x j).im • (Complex.I • (Pi.single j 1 : Fin (finrank ℂ E) → ℂ)) := by
      rw [← hsingle, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
      congr 1
      simp [Complex.re_add_im]
    rw [h1, map_add, map_smul, map_smul, hSI, hS1]
    simp
  have h1 := congrArg Complex.re (hS (eS v))
  have hev : eR (eS v) = v := e.apply_symm_apply v
  have hSv : eS (Complex.I • v) = Complex.I • eS v := e.symm.map_smul Complex.I v
  have h2 : fderiv ℝ (fun z => (f (eS z)).re) z v = (Φ (eS v)).re := by
    have h3 : fderiv ℝ (fun z => (f (eS z)).re) z = _ :=
      (Complex.reCLM.hasFDerivAt.comp z (hfSd z)).fderiv
    rw [h3]
    rfl
  have h4 : fderiv ℝ (fun z => (f (eS z)).im) z (Complex.I • v) = (Φ (Complex.I • eS v)).im := by
    have h3 : fderiv ℝ (fun z => (f (eS z)).im) z = _ :=
      (Complex.imCLM.hasFDerivAt.comp z (hfSd z)).fderiv
    rw [h3, ← hSv]
    rfl
  rw [h2, h4]
  rw [hSa, hev] at h1
  simp at h1
  linarith

/-- The local `dd^c`-lemma on a ball. The right side is the coordinate expression of `dd^c g`. -/
private theorem exists_flat_potential {η : E → E [⋀^Fin 2]→L[ℝ] ℝ} {z₀ : E} {R : ℝ} (hR : 0 < R)
    (hη : ContDiffOn ℝ ∞ η (Metric.ball z₀ R)) (hcl : ∀ z ∈ Metric.ball z₀ R, extDeriv η z = 0)
    (hinv : ∀ z ∈ Metric.ball z₀ R, ∀ v w : E, η z ![Complex.I • v, Complex.I • w] = η z ![v, w]) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ z in 𝓝 z₀, ∀ v w : E, η z ![v, w] =
      Real.pi⁻¹ * (2⁻¹ * (fderiv ℝ (fderiv ℝ g) z w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ g) z v (Complex.I • w))) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨α₀, hα₀, -, hα₀d⟩ := ((convex_ball z₀ R).starConvex
    (Metric.mem_ball_self hR)).exists_contDiffOn_forall_extDeriv_eq Metric.isOpen_ball le_top hη hcl
  obtain ⟨α, hα, -, hαe⟩ :=
    hα₀.exists_contDiff_eventuallyEq_of_finiteDimensional (Metric.ball_mem_nhds z₀ hR)
  let Λ := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  let ℓ : E → E →L[ℝ] ℝ := fun z => Λ.symm (α z)
  have hℓ : ContDiff ℝ ∞ ℓ := Λ.symm.contDiff.comp hα
  have hηℓ : ∀ᶠ z in 𝓝 z₀, ∀ v w : E, η z ![v, w] = fderiv ℝ ℓ z v w - fderiv ℝ ℓ z w v := by
    filter_upwards [hαe.eventuallyEq_nhds, Metric.ball_mem_nhds z₀ hR] with z hz hzb v w
    have h1 : (fun y => Λ (ℓ y)) = α := funext fun y => Λ.apply_symm_apply (α y)
    have h2 := extDeriv_ofSubsingletonLIE_apply_pair (hℓ.differentiable (by simp) z) v w
    rw [← h2]
    change _ = extDeriv (fun y => Λ (ℓ y)) z ![v, w]
    rw [h1, hz.extDeriv_eq, hα₀d z hzb]
  obtain ⟨a, b, ha, hb, hab⟩ := exists_re_im hℓ z₀ (by
    filter_upwards [hηℓ, Metric.ball_mem_nhds z₀ hR] with z hz hzb v w
    rw [← hz, ← hz, hinv z hzb])
  let J : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  have hcont : ∀ {g : E → ℝ}, ContDiff ℝ ∞ g → ∀ z, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    fun hg z => ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  refine ⟨fun z => (2 * Real.pi) * b z, contDiff_const.mul hb, ?_⟩
  have hg1 : fderiv ℝ (fun z => (2 * Real.pi) * b z) = fun z => (2 * Real.pi) • fderiv ℝ b z :=
    funext fun z => ((hb.differentiable (by simp) z).hasFDerivAt.const_mul (2 * Real.pi)).fderiv
  filter_upwards [hηℓ, hab.eventually_nhds] with z hz hzab v w
  have h1 : ℓ =ᶠ[𝓝 z] fun y => fderiv ℝ a y - (fderiv ℝ b y).comp J := by
    filter_upwards [hzab] with y hy
    ext u
    exact hy u
  have h2 : ∀ u u' : E, fderiv ℝ ℓ z u u' =
      fderiv ℝ (fderiv ℝ a) z u u' - fderiv ℝ (fderiv ℝ b) z u (Complex.I • u') := fun u u' => by
    have h3 := (hcont ha z).sub ((hcont hb z).clm_comp (hasFDerivAt_const J z))
    have h4 : fderiv ℝ (fun y => fderiv ℝ a y - (fderiv ℝ b y).comp J) z = _ := h3.fderiv
    rw [h1.fderiv_eq, h4]
    simp [J]
  have h5 : fderiv ℝ (fderiv ℝ a) z v w = fderiv ℝ (fderiv ℝ a) z w v :=
    (ha.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have h6 : fderiv ℝ (fun z => (2 * Real.pi) • fderiv ℝ b z) z =
      (2 * Real.pi) • fderiv ℝ (fderiv ℝ b) z := ((hcont hb z).const_smul (2 * Real.pi)).fderiv
  rw [hz, h2, h2, h5, hg1, h6]
  simp only [smul_apply, smul_eq_mul]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- A function that is smooth near a point agrees near the point with a smooth function. -/
private theorem exists_smoothFun_eventuallyEq {u : M → ℝ} {y : M}
    (hu : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u p) :
    ∃ G : SmoothFun E M, G =ᶠ[𝓝 y] u := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) y).mem_iff.1 hu
  refine ⟨⟨fun p => f p * u p, contMDiff_of_tsupport fun p hp => ?_⟩, ?_⟩
  · have h1 : p ∈ tsupport f := tsupport_mul_subset_left hp
    exact (f.contMDiff.contMDiffAt).mul (hf h1)
  · filter_upwards [f.eventuallyEq_one] with p hp
    change f p * u p = u p
    rw [hp]; simp

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The coordinate expression of an invariant form is invariant. -/
private theorem inChartAt_invariant {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (v w : E) :
    RoughForm.inChartAt σ.val p z ![Complex.I • v, Complex.I • w] =
      RoughForm.inChartAt σ.val p z ![v, w] := by
  let d : E → E := fun u => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (Set.range 𝓘(ℝ, E)) z u
  have hd : ∀ u, d (Complex.I • u) = SmoothAlmostComplexStructure.ofComplexManifold E M
      ((extChartAt 𝓘(ℝ, E) p).symm z) (d u) := fun u =>
    (SmoothAlmostComplexStructure.ofComplexManifold_apply_mfderivWithin_extChartAt_symm hz).symm
  have h1 : ∀ u u' : E, RoughForm.inChartAt σ.val p z ![u, u'] =
      σ.eval₂ ((extChartAt 𝓘(ℝ, E) p).symm z) (d u) (d u') := fun u u' => by
    rw [RoughForm.inChartAt_apply]
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_apply σ _ _ _).symm
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [h1, h1, hd, hd]
  exact hσ.apply _ (d v) (d w)

/-- **The local `dd^c`-lemma.** A Kähler form is `dd^c G` near a given point. -/
theorem exists_local_potential {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (p : M) :
    ∃ G : SmoothFun E M, ∀ᶠ q in 𝓝 p, ∀ a b : E, σ.eval₂ q a b = (ddc G).eval₂ q a b := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hopen _ (mem_extChartAt_target (I := 𝓘(ℝ, E)) p)
  have hsm : ContDiffOn ℝ ∞ (RoughForm.inChartAt σ.val p) (extChartAt 𝓘(ℝ, E) p).target := by
    simpa only [hopen.interior_eq] using σ.isSmoothForm.contDiffOn_inChartAt_interior_target p
  obtain ⟨g, hg, hgη⟩ := exists_flat_potential hR (hsm.mono hball)
    (fun z hz => hσ.isClosed.extDeriv_inChartAt_eq_zero p (by rw [hopen.interior_eq]; exact hball hz))
    (fun z hz => inChartAt_invariant (SmoothTwoForm.IsKahler.invariant hσ) p (hball hz))
  obtain ⟨G, hG⟩ := exists_smoothFun_eventuallyEq (E := E) (u := fun q => g (extChartAt 𝓘(ℝ, E) p q))
    (y := p) (by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds (mem_extChartAt_source p)]
        with q hq
      exact hg.contMDiff.contMDiffAt.comp q
        (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hq)))
  -- the function `G` in the chart is `g`
  have hsymm : Tendsto (extChartAt 𝓘(ℝ, E) p).symm (𝓝 (extChartAt 𝓘(ℝ, E) p p)) (𝓝 p) := by
    have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) p).tendsto
    rwa [extChartAt_to_inv] at h3
  have hGg : KahlerTorus.inChartIso G p =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) p p)] g := by
    filter_upwards [hsymm.eventually hG, hopen.mem_nhds (mem_extChartAt_target p)] with z hz hzt
    change G ((extChartAt 𝓘(ℝ, E) p).symm z) = g z
    rw [hz, (extChartAt 𝓘(ℝ, E) p).right_inv hzt]
  have hform : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) p p),
      RoughForm.inChartAt σ.val p z = RoughForm.inChartAt (ddc G).val p z := by
    filter_upwards [hgη, hGg.eventuallyEq_nhds, hopen.mem_nhds (mem_extChartAt_target p)] with z h1 h2 h3
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, h1, ← h2.fderiv.fderiv_eq, ← KahlerTorus.realIDelDelBar_inChartAt_iso G p h3,
      RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
    rfl
  refine ⟨G, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, E)) p).eventually hform,
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds (mem_extChartAt_source p)] with q hq hqs a b
  have h1 := (RoughForm.inChartAt_chart_eq_iff hqs).1 hq
  refine (SmoothBundleForm.eval₂_apply σ q a b).trans
    (Eq.trans ?_ (SmoothBundleForm.eval₂_apply (ddc G) q a b).symm)
  rw [h1]

end GeoEnvelope

end WeightedYTD
