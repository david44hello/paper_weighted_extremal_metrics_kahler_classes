/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.GeodesicEnvelope
import WeightedYTD.Proofs.Reduction

/-!
# Weak segments are finite-energy geodesics

A limit of weak geodesics between smooth potentials is
the finite-energy geodesic between its endpoints, because the distance between two such geodesics is convex.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- A point of `𝓔^{1,T}` that is given by the smooth potential `p` is `p`. -/
private theorem eq_toFin_of_representsE {x : D.FinPot} {p : D.Pot}
    (h : D.RepresentsE x fun y => (p.1 y : EReal)) : x = D.toFin p := by
  obtain ⟨u, hanti, hlim', hx⟩ := h
  have hlim : ∀ y, Tendsto (fun j => (u j).1 y) atTop (𝓝 (p.1 y)) := fun y =>
    EReal.tendsto_coe.1 (hlim' y)
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  -- the smooth potentials are uniformly below `p + ε` from some index on
  obtain ⟨j₀, hj₀⟩ := (isCompact_univ (X := M)).elim_directed_cover
    (fun j => {y | (u j).1 y - p.1 y < ε})
    (fun j => isOpen_lt ((u j).1.contMDiff.continuous.sub p.1.contMDiff.continuous) continuous_const)
    (fun y _ => by
      have h1 : p.1 y - p.1 y < ε := by rwa [sub_self]
      obtain ⟨j, hj⟩ := (((hlim y).sub_const (p.1 y)).eventually (gt_mem_nhds h1)).exists
      exact Set.mem_iUnion.2 ⟨j, hj⟩)
    (directed_of_isDirected_le fun i j hij y hy =>
      (sub_le_sub_right (hanti y hij) _).trans_lt hy)
  refine le_of_tendsto (hx.dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop j₀] with j hj
  refine (UniformSpace.Completion.dist_eq (u j) p).trans_le ?_
  rw [dist_eq_d1]
  refine d1_le_of_abs_le _ _ _ fun y => abs_le.2 ⟨?_, ?_⟩
  · have h1 := (hanti y).le_of_tendsto (hlim y) j
    linarith
  · have h1 : (u j₀).1 y - p.1 y < ε := hj₀ (Set.mem_univ y)
    have h2 := hanti y hj
    simp only at h2
    linarith

/-- The envelope and the weak geodesic represent the same points. -/
private theorem represents_envelope_iff (h : FiniteEnergyGeodesics D) (u w : D.Pot) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : D.FinPot) :
    D.Represents x (D.envelope u w t) ↔ D.RepresentsE x (D.geodesic u w t) := by
  have h1 : D.geodesic u w t = fun y => (D.envelope u w t y : EReal) :=
    funext fun y => (coe_envelope_eq_geodesic h u w ht y).symm
  simp only [h1, Represents, RepresentsE, EReal.tendsto_coe]

/-- The weak geodesic between two smooth potentials is a finite-energy geodesic. -/
private theorem isFiniteGeodesic_of_representsE {u w : D.Pot} {σ : ℝ → D.FinPot}
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1, D.RepresentsE (σ t) (D.geodesic u w t)) :
    D.IsFiniteGeodesic σ := by
  have h0 : σ 0 = D.toFin u := by
    have h1 := hσ 0 ⟨le_rfl, zero_le_one⟩
    have h2 : D.geodesic u w 0 = fun y => (u.1 y : EReal) := funext fun y => by simp [geodesic]
    rw [h2] at h1
    exact eq_toFin_of_representsE h1
  have h1 : σ 1 = D.toFin w := by
    have h1 := hσ 1 ⟨zero_le_one, le_rfl⟩
    have h2 : D.geodesic u w 1 = fun y => (w.1 y : EReal) := funext fun y => by simp [geodesic]
    rw [h2] at h1
    exact eq_toFin_of_representsE h1
  refine ⟨fun _ => u, fun _ => w, fun _ => σ, fun _ => antitone_const, fun _ => antitone_const, ?_, ?_,
    fun _ => hσ, fun _ _ => tendsto_const_nhds⟩
  · rw [h0]
    exact tendsto_const_nhds
  · rw [h1]
    exact tendsto_const_nhds

/-- A finite-energy geodesic depends only on the values on `[0, 1]`. -/
private theorem isFiniteGeodesic_congr {γ γ' : ℝ → D.FinPot} (h : D.IsFiniteGeodesic γ')
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ' t) : D.IsFiniteGeodesic γ := by
  obtain ⟨u, w, σ, hu, hw, h0, h1, hσ, hlim⟩ := h
  refine ⟨u, w, σ, hu, hw, ?_, ?_, hσ, fun t ht => ?_⟩
  · rwa [hγ 0 ⟨le_rfl, zero_le_one⟩]
  · rwa [hγ 1 ⟨zero_le_one, le_rfl⟩]
  · rw [hγ t ht]
    exact hlim t ht

/-- A pointwise limit of finite-energy geodesics is a finite-energy geodesic. -/
private theorem isFiniteGeodesic_of_tendsto (h : FiniteEnergyGeodesics D) {γ : ℝ → D.FinPot}
    {σ : ℕ → ℝ → D.FinPot} (hσ : ∀ j, D.IsFiniteGeodesic (σ j))
    (hlim : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun j => σ j t) atTop (𝓝 (γ t))) :
    D.IsFiniteGeodesic γ := by
  obtain ⟨γ', hγ', h0, h1⟩ := h.exists_geodesic (γ 0) (γ 1)
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine isFiniteGeodesic_congr hγ' fun t ht => tendsto_nhds_unique (hlim t ht) ?_
  have hbound : Tendsto (fun j => (1 - t) * dist (σ j 0) (γ 0) + t * dist (σ j 1) (γ 1)) atTop
      (𝓝 0) := by
    have h2 := ((tendsto_iff_dist_tendsto_zero.1 (hlim 0 hzero)).const_mul (1 - t)).add
      ((tendsto_iff_dist_tendsto_zero.1 (hlim 1 hone)).const_mul t)
    simpa only [mul_zero, add_zero] using h2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hbound)
  have h3 := (h.convex (σ j) γ' (hσ j) hγ').2 hzero hone (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] using h3

/-- A limit of weak geodesics between smooth potentials is a finite-energy geodesic, and conversely. -/
theorem isWeakSegment_iff_isFiniteGeodesic (h : FiniteEnergyGeodesics D) (γ : ℝ → D.FinPot) :
    D.IsWeakSegment γ ↔ D.IsFiniteGeodesic γ := by
  constructor
  · rintro ⟨u, w, σ, hσ, hlim⟩
    exact isFiniteGeodesic_of_tendsto h (fun j => isFiniteGeodesic_of_representsE fun t ht =>
      (represents_envelope_iff h (u j) (w j) ht _).1 (hσ j t ht)) hlim
  · rintro ⟨u, w, σ, -, -, -, -, hσ, hlim⟩
    exact ⟨u, w, σ, fun j t ht => (represents_envelope_iff h (u j) (w j) ht _).2 (hσ j t ht), hlim⟩

/-- The metric geometry of `𝓔^{1,T}` for the weak segments of `Defs.Space`. -/
theorem darvasBermanLu (h : FiniteEnergyGeodesics D) : DarvasBermanLu D where
  separates := h.separates
  energy_lipschitz := h.energy_lipschitz
  exists_seg x y := by
    obtain ⟨γ, hγ, h0, h1⟩ := h.exists_geodesic x y
    exact ⟨γ, (isWeakSegment_iff_isFiniteGeodesic h γ).2 hγ, h0, h1⟩
  speed γ hγ := h.speed γ ((isWeakSegment_iff_isFiniteGeodesic h γ).1 hγ)
  restrict γ hγ a ha b hb := (isWeakSegment_iff_isFiniteGeodesic h _).2
    (h.restrict γ ((isWeakSegment_iff_isFiniteGeodesic h γ).1 hγ) a ha b hb)
  convex γ σ hγ hσ := h.convex γ σ ((isWeakSegment_iff_isFiniteGeodesic h γ).1 hγ)
    ((isWeakSegment_iff_isFiniteGeodesic h σ).1 hσ)
  energy_affine γ hγ := h.energy_affine γ ((isWeakSegment_iff_isFiniteGeodesic h γ).1 hγ)

end WeightedYTD
