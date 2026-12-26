/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Proofs.Assembly
public import WeightedYTD.Proofs.Orbit
public import WeightedYTD.Proofs.WeakRayJ

/-!
# The main theorem and its corollary

`M` is a compact connected Kähler manifold of dimension `n ≥ 1`, `D` fixes a Kähler class, a maximal
compact torus of reduced automorphisms and a moment map, `v` and `w` are smooth positive weights and
`q = w ℓ` with `ℓ` affine is determined by the affine moment equations.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

section Main

variable (hG : DarvasBermanLu D) (hT : TorusIsometries D)
  (hM : ApostolovJubertLahdili D) (hI : MabuchiInvariant D) (hP : JubertPan D)
  (hJ : DarvasRubinstein D) (hO : D.OrdinarySlopes) (hW : D.WeightedSlopeSmooth) (hR : D.Reduction)
  (hAp : D.Approximation) {v w : (Fin r → ℝ) → ℝ} (hv : D.IsPosWeight v) (hw : D.IsPosWeight w)
  {c₀ : ℝ} {c : Fin r → ℝ} (hb : D.AffineBalanced v fun y => w y * (c₀ + ∑ i, c i * y i))

include hG hT hM hI hO hW hR hAp hv hw hb in
/-- **Theorem 1.1, the threshold formula.** The coercivity threshold of the weighted Mabuchi energy
modulo the complex torus is the infimum of `F_{v,q}(𝒳, 𝒜) / N_T(U)` over the test configurations with
reduced central fibre and `N_T(U) > 0`. The infimum of the empty set is `+∞`. -/
theorem threshold_eq_iInf_futaki_div_norm :
    D.sigma (D.mabuchiFin v fun y => w y * (c₀ + ∑ i, c i * y i)) =
      ⨅ p ∈ {p : Test D × (ℝ → D.FinPot) | p.1.IsReduced ∧ p.1.IsRay p.2 ∧ 0 < D.normT p.2},
        ((p.1.futaki v (fun y => w y * (c₀ + ∑ i, c i * y i)) / D.normT p.2 : ℝ) : EReal) :=
  haveI := D.connected
  threshold_formula D.dim_pos hG hT hM hI hO hW hR hAp hv (hw.1.mul_affine c₀ c) hb

include hG hT hM hI hP hJ hO hW hR hAp hv hw hb in
/-- **Theorem 1.1, the existence criterion.** There is a `(v, w)`-extremal metric in the class exactly
when `F_{v,q}(𝒳, 𝒜) ≥ δ N_T(U)` for some `δ > 0` and all test configurations with reduced central
fibre. -/
theorem exists_isSolution_iff :
    (∃ u, D.IsSolution v (fun y => w y * (c₀ + ∑ i, c i * y i)) u) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        δ * D.normT U ≤ 𝒳.futaki v fun y => w y * (c₀ + ∑ i, c i * y i) := by
  haveI := D.connected
  have hq := hw.1.mul_affine c₀ c
  exact (hP v w c₀ c hv hw hb).trans
    ((coercive_iff_aubinJ D.dim_pos hG hT hM hI hJ hv hq hb).symm.trans
      (coercive_iff_test D.dim_pos hG hT hM hI hO hW hR hAp hv hq hb))

include hG hT hM hI hP hJ hO hW hR hAp hv hw hb in
/-- **Theorem 1.1, the criterion with the functional `J`.** In the existence criterion the orbit norm can be
replaced by the reduced slope `inf_ξ lim J(exp(-i s ξ) · U_s) / s` of `J` along the weak geodesic ray `U`, with
another `δ`. -/
theorem exists_isSolution_iff_reducedJFin :
    (∃ u, D.IsSolution v (fun y => w y * (c₀ + ∑ i, c i * y i)) u) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        (δ : EReal) * D.reducedJFin U ≤
          ((𝒳.futaki v fun y => w y * (c₀ + ∑ i, c i * y i) : ℝ) : EReal) := by
  haveI := D.connected
  rw [exists_isSolution_iff hG hT hM hI hP hJ hO hW hR hAp hv hw hb]
  obtain ⟨k, K, hk, hK, hkK⟩ := exists_reducedJFin_comparable D.dim_pos hG hT hJ
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / K, div_pos hδ hK, fun 𝒳 U h𝒳 hU => ?_⟩
    calc ((δ / K : ℝ) : EReal) * D.reducedJFin U
        ≤ ((δ / K : ℝ) : EReal) * ((K * D.normT U : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (hkK U hU.1).2 (EReal.coe_nonneg.2 (div_pos hδ hK).le)
      _ = ((δ * D.normT U : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          exact congrArg _ (by field_simp)
      _ ≤ _ := EReal.coe_le_coe_iff.2 (h 𝒳 U h𝒳 hU)
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ * k, mul_pos hδ hk, fun 𝒳 U h𝒳 hU => EReal.coe_le_coe_iff.1 ?_⟩
    calc ((δ * k * D.normT U : ℝ) : EReal) = (δ : EReal) * ((k * D.normT U : ℝ) : EReal) := by
          rw [← EReal.coe_mul, mul_assoc]
      _ ≤ (δ : EReal) * D.reducedJFin U :=
          mul_le_mul_of_nonneg_left (hkK U hU.1).1 (EReal.coe_nonneg.2 hδ.le)
      _ ≤ _ := h 𝒳 U h𝒳 hU

include hG hT hM hI hP hJ hO hW hR hAp hv hw hb in
/-- **Theorem 1.1, the criterion with the functional `J` along the smooth ray.** In the existence criterion the
orbit norm can be replaced by the infimum over the real torus twists of the asymptotic slope of `J` along the
smooth ray of the test configuration, as in the source that the paper cites. -/
theorem exists_isSolution_iff_reducedJ :
    (∃ u, D.IsSolution v (fun y => w y * (c₀ + ∑ i, c i * y i)) u) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot) (P : ℝ → D.Pot), 𝒳.IsReduced →
        𝒳.IsRay U → 𝒳.IsNormalizedRay P →
          δ * D.reducedJ P ≤ 𝒳.futaki v fun y => w y * (c₀ + ∑ i, c i * y i) := by
  haveI := D.connected
  rw [exists_isSolution_iff hG hT hM hI hP hJ hO hW hR hAp hv hw hb]
  obtain ⟨k, K, hk, hK, hkK⟩ := exists_reducedJ_comparable D.dim_pos hG hT hJ
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / K, div_pos hδ hK, fun 𝒳 U P h𝒳 hU hP' => ?_⟩
    obtain ⟨hU', P', L, hP'', hL⟩ := hU
    have hPP : ∀ s, 0 ≤ s → P s = P' s := fun s hs =>
      𝒳.isNormalizedRay_unique D.dim_pos hP' hP'' s hs
    have h1 := (hkK 𝒳 U P hU' hP' ⟨L, fun s hs => by rw [hPP s hs]; exact hL s hs⟩).2
    calc δ / K * D.reducedJ P ≤ δ / K * (K * D.normT U) :=
          mul_le_mul_of_nonneg_left h1 (div_pos hδ hK).le
      _ = δ * D.normT U := by field_simp
      _ ≤ _ := h 𝒳 U h𝒳 ⟨hU', P', L, hP'', hL⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ * k, mul_pos hδ hk, fun 𝒳 U h𝒳 hU => ?_⟩
    obtain ⟨hU', P, L, hP', hL⟩ := id hU
    calc δ * k * D.normT U = δ * (k * D.normT U) := by ring
      _ ≤ δ * D.reducedJ P := mul_le_mul_of_nonneg_left (hkK 𝒳 U P hU' hP' ⟨L, hL⟩).1 hδ.le
      _ ≤ _ := h 𝒳 U P h𝒳 hU hP'

end Main

section Corollary

variable (hG : DarvasBermanLu D) (hT : TorusIsometries D)
  (hM : ApostolovJubertLahdili D) (hI : MabuchiInvariant D) (hP : JubertPan D)
  (hJ : DarvasRubinstein D) (hV : FirstVariation D) (hF : FutakiIdentity D) (hC : CalabiSymmetry D)
  (hK : MaximalToriConjugate D) (hE : ExtremalAffine D) (hO : D.OrdinarySlopes)
  (hW : D.WeightedSlopeSmooth) (hR : D.Reduction) (hAp : D.Approximation)

include hG hT hM hI hP hJ hF hC hK hE hO hW hR hAp in
/-- **Corollary 1.2, extremal metrics.** For `v = w = 1` the criterion decides the existence of an
extremal Kähler metric in the class, invariant or not. -/
theorem exists_isExtremal_iff {c₀ : ℝ} {c : Fin r → ℝ}
    (hb : D.AffineBalanced (fun _ => 1) fun y => c₀ + ∑ i, c i * y i) :
    (∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ IsExtremal (D.form u)) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        δ * D.normT U ≤ 𝒳.futaki (fun _ => 1) fun y => c₀ + ∑ i, c i * y i := by
  haveI := D.connected
  have h1 := exists_isSolution_iff hG hT hM hI hP hJ hO hW hR hAp D.isPosWeight_one
    D.isPosWeight_one (c₀ := c₀) (c := c) (by simpa only [one_mul] using hb)
  simp only [one_mul] at h1
  rw [← h1, exists_isExtremal_iff_isSolution D.dim_pos hF hC hK hE hb]

include hG hT hM hI hP hJ hV hF hC hK hE hO hW hR hAp in
/-- **Corollary 1.2, constant scalar curvature.** There is a Kähler metric of constant scalar
curvature in the class exactly when `F_{1, R}(𝒳, 𝒜) ≥ δ N_T(U)` for some `δ > 0` and all test
configurations with reduced central fibre, where `R` is the average of the scalar curvature. The
vanishing of the Futaki character is not a hypothesis. -/
theorem exists_const_scal_iff :
    (∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ ∃ k : ℝ, ∀ x, scal (D.form u) x = k) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
        δ * D.normT U ≤ 𝒳.futaki (fun _ => 1) fun _ => D.scalAverage := by
  haveI := D.connected
  have key (hb : D.AffineBalanced (fun _ => 1) fun _ => D.scalAverage) :
      (∃ u : SmoothFun E M, (D.form u).IsKahlerForm E ∧ ∃ k : ℝ, ∀ x, scal (D.form u) x = k) ↔
        ∃ δ : ℝ, 0 < δ ∧ ∀ (𝒳 : Test D) (U : ℝ → D.FinPot), 𝒳.IsReduced → 𝒳.IsRay U →
          δ * D.normT U ≤ 𝒳.futaki (fun _ => 1) fun _ => D.scalAverage := by
    have h1 := exists_isSolution_iff hG hT hM hI hP hJ hO hW hR hAp D.isPosWeight_one
      D.isPosWeight_one (c₀ := D.scalAverage) (c := 0) (by simpa using hb)
    simp only [one_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
    rw [← h1, exists_const_scal_iff_isSolution D.dim_pos hF hC hK hE]
  constructor
  · intro h
    exact (key (affineBalanced_of_const_scal D.dim_pos hF hC hK hE h)).1 h
  · intro h
    exact (key (affineBalanced_of_uniform D.dim_pos hG hT hM hV hF hO hW hR hAp h)).2 h

end Corollary

end WeightedYTD
