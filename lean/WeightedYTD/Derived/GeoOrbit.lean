/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Space
import WeightedYTD.Derived.GeoStrip
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Constancy
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The orbit of the reference metric is a subgeodesic and lies above every other one

On `ℂ × M` the form `ω + dd^c U` of the orbit is the pullback of `ω` under the holomorphic map
`Ψ(z, x) = exp(i z a) x`. The first sections are copied from `Proofs.OrbitPotential`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus

/-! ### The calculus of the action -/

namespace TorusAction

variable (T : TorusAction E M r)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_act (z : Fin r → ℂ) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (T.act z) :=
  T.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_act_real (z : Fin r → ℂ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (T.act z) := by
  simpa only [modelWithCornersSelf_restrictScalars] using (T.contMDiff_act z).restrictScalars ℝ

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_orbit (x : M) :
    ContMDiff 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, E) ∞ fun z => T.act z x :=
  T.holomorphic.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℂ E] in
private theorem contMDiff_orbit_real (x : M) :
    ContMDiff 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) ∞ fun z => T.act z x := by
  simpa only [modelWithCornersSelf_restrictScalars] using (T.contMDiff_orbit x).restrictScalars ℝ

/-- An element of the complex torus as a biholomorphic map. -/
private def diffeo (z : Fin r → ℂ) : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M where
  toFun := T.act z
  invFun := T.act (-z)
  left_inv x := by rw [← T.act_add, neg_add_cancel, T.act_zero]
  right_inv x := by rw [← T.act_add, add_neg_cancel, T.act_zero]
  contMDiff_toFun := T.contMDiff_act z
  contMDiff_invFun := T.contMDiff_act (-z)

omit [FiniteDimensional ℂ E] in
private theorem act_comm (z w : Fin r → ℂ) (x : M) : T.act z (T.act w x) = T.act w (T.act z x) := by
  rw [← T.act_add, add_comm, T.act_add]

/-- The vector field on `M` that generates the direction `z` of the complex torus. -/
private def vel (x : M) (z : Fin r → ℂ) : E :=
  (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun w => T.act w x) 0 z : E)

omit [FiniteDimensional ℂ E] in
private theorem vel_add (x : M) (z w : Fin r → ℂ) : T.vel x (z + w) = T.vel x z + T.vel x w :=
  map_add (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) (fun w => T.act w x) 0) z w

omit [FiniteDimensional ℂ E] in
private theorem vel_smul (x : M) (c : ℂ) (z : Fin r → ℂ) : T.vel x (c • z) = c • T.vel x z :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
    ((T.contMDiff_orbit x).mdifferentiableAt (by simp)) c z

omit [FiniteDimensional ℂ E] in
private theorem vel_eq_sum (x : M) (z : Fin r → ℂ) :
    T.vel x z = ∑ i, z i • T.vel x (Pi.single i 1) := by
  let L : (Fin r → ℂ) →ₗ[ℂ] E :=
    { toFun := T.vel x, map_add' := T.vel_add x, map_smul' := T.vel_smul x }
  refine (L.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (fun v => z i • T.vel x v) (funext fun j => ?_)
  simp [Pi.single_apply, eq_comm]

omit [FiniteDimensional ℂ E] in
/-- The velocity of the curve `t ↦ exp(z₀ + t z) x`. -/
private theorem mfderiv_curve (x : M) (z₀ z : Fin r → ℂ) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.act (z₀ + s • z) x) t (1 : ℝ) : E) =
      T.vel (T.act (z₀ + t • z) x) z := by
  have h1 : (fun s : ℝ => T.act (z₀ + s • z) x) =
      (fun w => T.act w (T.act (z₀ + t • z) x)) ∘ fun s : ℝ => (s - t) • z := by
    funext s
    simp only [Function.comp_apply, ← T.act_add]
    congr 1
    module
  have h2 : HasDerivAt (fun s : ℝ => (s - t) • z) z t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const z
  have h3 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin r → ℂ)) (I'' := 𝓘(ℝ, E))
    (y := (0 : Fin r → ℂ)) t
    ((T.contMDiff_orbit_real (T.act (z₀ + t • z) x)).mdifferentiableAt (by simp))
    h2.differentiableAt.mdifferentiableAt (by simp) (1 : ℝ)
  rw [h1]
  refine h3.trans ?_
  have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin r → ℂ) (fun s : ℝ => (s - t) • z) t (1 : ℝ) :
      Fin r → ℂ) = z := by
    rw [mfderiv_eq_fderiv]
    exact h2.deriv
  exact congrArg (mfderiv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E)
    (fun w => T.act w (T.act (z₀ + t • z) x)) 0) h4

omit [FiniteDimensional ℂ E] in
private theorem field_eq_vel (i : Fin r) (x : M) : T.field i x = T.vel x (Pi.single i 1) := by
  have h := T.mfderiv_curve x 0 (Pi.single i 1) 0
  rw [zero_smul, add_zero, T.act_zero] at h
  rw [← h, field]
  congr 2
  funext a
  unfold real
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [FiniteDimensional ℂ E] in
/-- The fields that generate the action are invariant. -/
private theorem mfderiv_act_vel (w z : Fin r → ℂ) (x : M) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T.act w) x (T.vel x z) : E) = T.vel (T.act w x) z := by
  have h1 : (fun z' => T.act z' (T.act w x)) = T.act w ∘ fun z' => T.act z' x :=
    funext fun z' => T.act_comm z' w x
  have h2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, Fin r → ℂ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (y := x) (0 : Fin r → ℂ) ((T.contMDiff_act_real w).mdifferentiableAt (by simp))
    ((T.contMDiff_orbit_real x).mdifferentiableAt (by simp)) (T.act_zero x) z
  unfold vel
  rw [h1]
  exact h2.symm

omit [FiniteDimensional ℂ E] in
/-- The derivative of a function along the curve `t ↦ exp(z₀ + t z) x`. -/
private theorem hasDerivAt_curve (f : SmoothFun E M) (x : M) (z₀ z : Fin r → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (T.act (z₀ + s • z) x))
      (mvfderiv 𝓘(ℝ, E) f (T.act (z₀ + t • z) x) (T.vel (T.act (z₀ + t • z) x) z)) t := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => T.act (z₀ + s • z) x) t := by
    refine ((T.contMDiff_orbit_real x).mdifferentiableAt (by simp)).comp t ?_
    exact ((differentiableAt_id.smul_const z).const_add z₀).mdifferentiableAt
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (T.act (z₀ + t • z) x) :=
    f.contMDiff.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun s : ℝ => f (T.act (z₀ + s • z) x)) t :=
    (hf.comp t hc).differentiableAt
  have h1 := mvfderiv_comp_apply t hf hc (1 : ℝ)
  have h2 : mvfderiv 𝓘(ℝ, ℝ) (f ∘ fun s : ℝ => T.act (z₀ + s • z) x) t (1 : ℝ) =
      deriv (fun s : ℝ => f (T.act (z₀ + s • z) x)) t := by
    rw [mvfderiv_eq_fderiv]; rfl
  rw [← T.mfderiv_curve x z₀ z t, ← h1, h2]
  exact hd.hasDerivAt

end TorusAction

namespace KahlerTorus

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mdiff (f : SmoothFun E M) (x : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x :=
  f.contMDiff.mdifferentiableAt (by simp)

/-- An element of the complex torus that preserves the reference form preserves its moment map: the
difference is a constant, and it is zero since the moment map is bounded. -/
private theorem moment_act [CompactSpace M] [ConnectedSpace M] (z : Fin r → ℂ)
    (h : ∀ x (y w : E), D.ω₀.eval₂ (D.T.act z x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.act z) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.act z) x w) =
        D.ω₀.eval₂ x y w) (i : Fin r) (x : M) : D.m i (D.T.act z x) = D.m i x := by
  have hg := D.T.contMDiff_act_real z
  let f : SmoothFun E M := (D.m i).comp ⟨D.T.act z, hg⟩ - D.m i
  have hf : ∀ x, f x = D.m i (D.T.act z x) - D.m i x := fun x => rfl
  have hd : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 := fun x => by
    have h1 : mvfderiv 𝓘(ℝ, E) f x = 0 := by
      ext w
      have h2 : mvfderiv 𝓘(ℝ, E) f x = mvfderiv 𝓘(ℝ, E) (D.m i ∘ D.T.act z) x -
          mvfderiv 𝓘(ℝ, E) (D.m i) x :=
        mvfderiv_sub ((mdiff (D.m i) _).comp x (hg.mdifferentiableAt (by simp))) (mdiff _ x)
      rw [h2, sub_apply, mvfderiv_comp_apply x (mdiff (D.m i) _) (hg.mdifferentiableAt (by simp)) w]
      have h3 := D.moment i (D.T.act z x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.act z) x w)
      have h4 := D.moment i x w
      have h5 := h x (D.T.vel x (Pi.single i 1)) w
      rw [D.T.field_eq_vel, ← D.T.mfderiv_act_vel z] at h3
      rw [D.T.field_eq_vel] at h4
      exact sub_eq_zero.2 (h3.trans ((congrArg (fun t : ℝ => -t) h5).trans h4.symm))
    ext w
    exact DFunLike.congr_fun h1 w
  have hconst : ∀ y, f y = f x := fun y =>
    MDifferentiable.apply_eq_of_mfderiv_eq_zero (fun y => mdiff f y) hd y x
  have hstep : ∀ y, D.m i (D.T.act z y) = D.m i y + f x := fun y => by
    rw [← hconst y, hf]; ring
  have hiter : ∀ n : ℕ, D.m i ((D.T.act z)^[n] x) = D.m i x + n * f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]; push_cast; ring
  obtain ⟨K, hK⟩ := (isCompact_range (D.m i).contMDiff.continuous).isBounded.exists_norm_le
  have hb : ∀ n : ℕ, n * |f x| ≤ 2 * K := fun n => by
    have h1 := hK _ ⟨(D.T.act z)^[n] x, rfl⟩
    have h2 := hK _ ⟨x, rfl⟩
    rw [hiter, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs] at h2
    have h3 : (n : ℝ) * |f x| = |(n : ℝ) * f x| := by rw [abs_mul, Nat.abs_cast]
    rw [h3]
    have h4 := abs_sub (D.m i x + n * f x) (D.m i x)
    rw [add_sub_cancel_left] at h4
    linarith
  have hz : f x = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * K / |f x|)
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hn
    exact absurd (hb n) (not_le.2 hn)
  rw [hstep, hz, add_zero]

/-- The moment map is invariant under the compact torus. -/
private theorem moment_real [CompactSpace M] [ConnectedSpace M] (b : Fin r → ℝ) (i : Fin r)
    (x : M) : D.m i (D.T.real b x) = D.m i x :=
  moment_act _ (D.preserves b) i x

end KahlerTorus

/-! ### Forms on the product `ℂ × M` -/

namespace Cylinder

/-- The point `(z, x)`. -/
private def pt (z : ℂ) (x : M) : Cylinder M := (z, x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem extChartAt_eq (z : ℂ) (x : M) :
    extChartAt 𝓘(ℝ, ℂ × E) (pt z x) =
      (PartialEquiv.refl ℂ).prod (extChartAt 𝓘(ℝ, E) x) := by
  rw [modelWithCornersSelf_prod]
  exact (extChartAt_prod (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) ((z, x) : ℂ × M)).trans
    (by rw [extChartAt_model_space_eq_id])

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The derivative of a map to `ℂ × M` is given by the derivatives of its components. -/
private theorem hasMFDerivAt_pt {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {f : N → ℂ} {g : N → M} {y : N} {f' : V →L[ℝ] ℂ}
    {g' : V →L[ℝ] E} (hf : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) f y f')
    (hg : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) g y g') :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ × E) (fun y => pt (f y) (g y)) y (f'.prod g') := by
  rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
  exact hf.prodMk hg

/-- The chart at a point of `ℂ × M`, read backwards, moves `∂/∂s` to `∂/∂s`. -/
private theorem mfderiv_chart_symm (z : ℂ) (x : M) {p : ℂ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x).target) (c : ℂ) :
    (mfderivWithin 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm
      (Set.range 𝓘(ℝ, ℂ × E)) p ((c, 0) : ℂ × E) : ℂ × E) = (c, 0) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm p.2 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hp)).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E)
      (fun q : ℂ × E => (extChartAt 𝓘(ℝ, E) x).symm q.2) p _ :=
    HasMFDerivAt.comp p h1.hasMFDerivAt (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt.hasMFDerivAt
  have h3 := hasMFDerivAt_pt (ContinuousLinearMap.fst ℝ ℂ E).hasFDerivAt.hasMFDerivAt h2
  rw [extChartAt_eq, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  refine (DFunLike.congr_fun h3.mfderiv ((c, 0) : ℂ × E)).trans ?_
  exact Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm p.2))

/-- The derivative of a function in a chart. -/
private theorem fderiv_chart {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
    (f : C^∞⟮𝓘(ℝ, V), N; 𝓘(ℝ, ℝ), ℝ⟯) (a : N) {q : V}
    (hq : q ∈ (extChartAt 𝓘(ℝ, V) a).target) (v : V) :
    fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, V) a).symm) q v =
      mvfderiv 𝓘(ℝ, V) f ((extChartAt 𝓘(ℝ, V) a).symm q)
        (mfderivWithin 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) a).symm (Set.range 𝓘(ℝ, V)) q v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) a).symm q :=
    ((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hq)).mdifferentiableAt (by simp)
  have h2 := mvfderiv_comp_apply q (f.contMDiff.mdifferentiableAt (by simp)) h1 v
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  refine Eq.trans ?_ h2
  rw [mvfderiv_eq_fderiv]
  rfl

private theorem contDiffAt_chart {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
    (f : C^∞⟮𝓘(ℝ, V), N; 𝓘(ℝ, ℝ), ℝ⟯) (a : N) {q : V}
    (hq : q ∈ (extChartAt 𝓘(ℝ, V) a).target) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, V) a).symm) q :=
  ((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hq)).contDiffAt

/-- In a chart, `∂/∂s` commutes with the derivatives of a function on `ℂ × M`. -/
private theorem fderiv_exchange (U G : SmoothFun (ℂ × E) (Cylinder M))
    (h1 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((1, 0) : ℂ × E) = G p) (z : ℂ) (x : M) {q : ℂ × E}
    (hq : q ∈ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).target) (v : ℂ × E) :
    HasFDerivAt (fun p => fderiv ℝ (U ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm) p v)
        (fderiv ℝ (fun p => fderiv ℝ (U ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm) p v) q) q ∧
      fderiv ℝ (fun p => fderiv ℝ (U ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm) p v) q (1, 0) =
        fderiv ℝ (G ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm) q v := by
  have hU := contDiffAt_chart U (pt z x) hq
  have hsymm := hU.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd : DifferentiableAt ℝ (fderiv ℝ (U ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm)) q :=
    (hU.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hv : ∀ v : ℂ × E, HasFDerivAt
      (fun p => fderiv ℝ (U ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm) p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fderiv ℝ (U ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm)) q)) q := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q hd.hasFDerivAt
  have hG : (fun p => fderiv ℝ (U ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm) p (1, 0)) =ᶠ[𝓝 q]
      G ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt z x)).symm := by
    filter_upwards [(isOpen_extChartAt_target (pt z x)).mem_nhds hq] with p hp
    have hp2 : p.2 ∈ (extChartAt 𝓘(ℝ, E) x).target := by
      rw [extChartAt_eq] at hp; exact hp.2
    rw [fderiv_chart U _ hp]
    exact (congrArg _ (mfderiv_chart_symm z x hp2 1)).trans (h1 _)
  refine ⟨(hv v).differentiableAt.hasFDerivAt, ?_⟩
  rw [← hG.fderiv_eq, (hv v).fderiv, (hv (1, 0)).fderiv]
  exact hsymm.eq (1, 0) v

/-- The contraction of `i ∂∂bar U` with `∂/∂s`, for a function `U` on `ℂ × M` that does not depend
on the imaginary part of the first variable. -/
private theorem realIDelDelBar_ds (U G : SmoothFun (ℂ × E) (Cylinder M))
    (h1 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((1, 0) : ℂ × E) = G p)
    (h2 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((Complex.I, 0) : ℂ × E) = 0) (z : ℂ) (x : M)
    (w : ℂ × E) : (realIDelDelBar (ℂ × E) U).eval₂ (pt z x) ((1, 0) : ℂ × E) w =
      -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, ℂ × E) G (pt z x) (Complex.I • w : ℂ × E) := by
  let χ := extChartAt 𝓘(ℝ, ℂ × E) (pt z x)
  let θ := realHalfDC (ℂ × E) U
  let α : ℂ × E → (ℂ × E) [⋀^Fin 1]→L[ℝ] ℝ :=
    RoughForm.inChartAt (I := 𝓘(ℝ, ℂ × E)) (F := ℝ) (k := 1) θ.val (pt z x)
  have hq : χ (pt z x) ∈ χ.target := mem_extChartAt_target _
  have hopen : IsOpen χ.target := isOpen_extChartAt_target _
  have hsm : IsSmoothForm 𝓘(ℝ, ℂ × E) 1 θ.val := θ.isSmoothForm.of_le (by simp)
  have hαd : DifferentiableAt ℝ α (χ (pt z x)) :=
    ((hsm.contDiffOn_inChartAt_interior_target _).contDiffAt
      (isOpen_interior.mem_nhds (by rwa [hopen.interior_eq]))).differentiableAt (by simp)
  have hα : ∀ v : ℂ × E, ∀ q ∈ χ.target,
      α q ![v] = -(2⁻¹ : ℝ) * fderiv ℝ (U ∘ χ.symm) q (Complex.I • v) := fun v q hq => by
    have h3 := RoughForm.inChartAt_apply (I := 𝓘(ℝ, ℂ × E)) (F := ℝ) (k := 1) θ.val (pt z x) q ![v]
    have h4 := realHalfDC_apply (E := ℂ × E) U (χ.symm q)
      (mfderivWithin 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E) χ.symm (Set.range 𝓘(ℝ, ℂ × E)) q v)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_mfderivWithin_extChartAt_symm hq] at h4
    refine h3.trans (Eq.trans ?_ (h4.trans ?_))
    · refine congrArg _ (funext fun i => ?_)
      fin_cases i; rfl
    · rw [fderiv_chart U _ hq]
  have hext : (realIDelDelBar (ℂ × E) U).val (pt z x) = extDeriv α (χ (pt z x)) := by
    rw [coe_realIDelDelBar]
    exact mextDeriv_eq_extDeriv_inChartAt _ _
  refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans ?_
  refine (DFunLike.congr_fun hext _).trans ?_
  have h5 := extDeriv_apply hαd ![((1, 0) : ℂ × E), w]
  rw [Fin.sum_univ_two] at h5
  have h6 : (fun q => α q ((0 : Fin 2).removeNth ![((1, 0) : ℂ × E), w])) =ᶠ[𝓝 (χ (pt z x))]
      fun q => -(2⁻¹ : ℝ) * fderiv ℝ (U ∘ χ.symm) q (Complex.I • w) := by
    filter_upwards [hopen.mem_nhds hq] with q hq
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (hα w q hq)
    fin_cases i; rfl
  have h7 : (fun q => α q ((1 : Fin 2).removeNth ![((1, 0) : ℂ × E), w])) =ᶠ[𝓝 (χ (pt z x))]
      fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hq] with q hq
    have hq2 : q.2 ∈ (extChartAt 𝓘(ℝ, E) x).target := by
      unfold χ at hq; rw [extChartAt_eq] at hq; exact hq.2
    have h8 : α q ![((1, 0) : ℂ × E)] = 0 := by
      have h9 : (Complex.I • ((1, 0) : ℂ × E)) = (Complex.I, 0) := by simp
      rw [hα _ q hq, h9, fderiv_chart U _ hq]
      exact mul_eq_zero_of_right _
        ((congrArg _ (mfderiv_chart_symm z x hq2 Complex.I)).trans (h2 _))
    refine Eq.trans (congrArg _ (funext fun i => ?_)) h8
    fin_cases i; rfl
  obtain ⟨h9, h10⟩ := fderiv_exchange U G h1 z x hq (Complex.I • w)
  rw [h6.fderiv_eq, h7.fderiv_eq, (h9.const_mul _).fderiv] at h5
  have h11 : fderiv ℝ (G ∘ χ.symm) (χ (pt z x)) (Complex.I • w) =
      mvfderiv 𝓘(ℝ, ℂ × E) G (pt z x) (Complex.I • w : ℂ × E) := by
    have h12 := fderiv_chart G (pt z x) hq (Complex.I • w)
    unfold χ at h12 ⊢
    rw [h12, mfderivWithin_range_extChartAt_symm, extChartAt_to_inv]
    rfl
  refine h5.trans ?_
  rw [← h11, ← h10]
  simp

/-- The derivative of a map on `ℂ × M` along the first factor. -/
private theorem mfderiv_line {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {f : Cylinder M → N}
    (hf : ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) ∞ f) (z c : ℂ) (x : M) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t : ℝ => f (pt (z + t • c) x)) 0 (1 : ℝ) : V) =
      mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x) ((c, 0) : ℂ × E) := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add z
  have h2 := hasMFDerivAt_pt h1.hasFDerivAt.hasMFDerivAt
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) x (0 : ℝ))
  have h3 := mfderiv_comp_apply_of_eq (y := pt z x) (0 : ℝ) (hf.mdifferentiableAt (by simp))
    h2.mdifferentiableAt (by simp) (1 : ℝ)
  refine h3.trans (congrArg (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x)) ?_)
  rw [h2.mfderiv]
  exact Prod.ext (one_smul ℝ c) rfl

/-- The derivative of a map on `ℂ × M` along the slice `{z} × M`. -/
private theorem mfderiv_slice {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {f : Cylinder M → N}
    (hf : ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) ∞ f) (z : ℂ) (x : M) (w : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun y => f (pt z y)) x w : V) =
      mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x) ((0, w) : ℂ × E) := by
  have h2 := hasMFDerivAt_pt (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) z x)
    (hasMFDerivAt_id (I := 𝓘(ℝ, E)) x)
  have h3 := mfderiv_comp_apply x (g := f) (hf.mdifferentiableAt (by simp))
    h2.mdifferentiableAt w
  refine h3.trans (congrArg (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, V) f (pt z x)) ?_)
  rw [h2.mfderiv]
  rfl

end Cylinder

/-! ### Pullback of `i ∂∂bar` under holomorphic maps -/

/-- Pullback along a holomorphic map commutes with `i ∂∂bar`. The proof is the one of
`mpullback_realIDelDelBar` in PaperLib. -/
private theorem realIDelDelBar_comp {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (φ : SmoothFun E' N) :
    SmoothForm.mpullback f hfR (realIDelDelBar E' φ) = realIDelDelBar E (φ.comp ⟨f, hfR⟩) := by
  have h1 : SmoothForm.mpullback f hfR (realHalfDC E' φ) = realHalfDC E (φ.comp ⟨f, hfR⟩) := by
    ext x v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
    have h2 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := funext fun i => by fin_cases i; rfl
    rw [h2, realHalfDC_apply,
      ← (hf.mdifferentiableAt (by simp)).mfderiv_ofComplexManifold_apply (v 0)]
    congr 1
    exact (mvfderiv_comp_apply x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) _).symm
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1, h1, realIDelDelBar_def]

/-! ### The Hamiltonian of a direction and the orbit of the reference form -/

namespace KahlerTorus

variable (D) in
/-- The Hamiltonian `∑ a_i m_i` of the direction `a`. -/
private def ham (a : Fin r → ℝ) : SmoothFun E M := ∑ i, a i • D.m i

/-- The direction `i a` of the complex torus. -/
private def imagDir (a : Fin r → ℝ) : Fin r → ℂ := fun i => Complex.I * (a i : ℂ)

private theorem imag_smul (a : Fin r → ℝ) (σ : ℝ) :
    D.T.imag (σ • a) = D.T.act ((σ : ℂ) • imagDir a) := by
  funext x
  unfold TorusAction.imag imagDir
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem ham_apply (a : Fin r → ℝ) (x : M) : D.ham a x = ∑ i, a i * D.m i x := by
  let L : SmoothFun E M →ₗ[ℝ] ℝ :=
    { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => map_smul L _ _)

/-- The differential of the Hamiltonian: `dh = -ω(ξ, ·)` where `ξ` generates the direction `a`. -/
private theorem mvfderiv_ham (a : Fin r → ℝ) (x : M) (w : E) :
    mvfderiv 𝓘(ℝ, E) (D.ham a) x w = -D.ω₀.eval₂ x (D.T.vel x fun i => (a i : ℂ)) w := by
  let L : SmoothFun E M →ₗ[ℝ] ℝ :=
    { toFun := fun f => mvfderiv 𝓘(ℝ, E) f x w
      map_add' := fun f g => DFunLike.congr_fun (mvfderiv_add (mdiff f x) (mdiff g x)) w
      map_smul' := fun c f => DFunLike.congr_fun (mvfderiv_const_smul (I := 𝓘(ℝ, E)) c (f := f)) w }
  let K : E →ₗ[ℝ] ℝ :=
    { toFun := fun v => D.ω₀.eval₂ x v w
      map_add' := fun v v' => SmoothBundleForm.eval₂_add_left _ _ _ _ _
      map_smul' := fun c v => SmoothBundleForm.eval₂_smul_left _ _ _ _ _ }
  have h1 : mvfderiv 𝓘(ℝ, E) (D.ham a) x w = ∑ i, a i * mvfderiv 𝓘(ℝ, E) (D.m i) x w :=
    (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => map_smul L _ _)
  have h2 : D.ω₀.eval₂ x (D.T.vel x fun i => (a i : ℂ)) w =
      ∑ i, a i * D.ω₀.eval₂ x (D.T.field i x) w := by
    have h3 : (D.T.vel x fun i => (a i : ℂ)) = ∑ i, a i • D.T.field i x := by
      rw [D.T.vel_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← D.T.field_eq_vel]
      exact Complex.coe_smul (a i) (D.T.field i x)
    rw [h3]
    exact (map_sum K _ _).trans (Finset.sum_congr rfl fun i _ => map_smul K _ _)
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.moment i x w, mul_neg]

omit [FiniteDimensional ℂ E] in
private theorem J_apply (x : M) (v : E) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M x v : E) = Complex.I • v :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v

/-- The reference form is invariant under `J`. -/
private theorem eval₂_I_I (x : M) (v w : E) :
    D.ω₀.eval₂ x (Complex.I • v : E) (Complex.I • w : E) = D.ω₀.eval₂ x v w := by
  have h := SmoothTwoForm.invariant_iff.1 D.kahler.invariant x v w
  exact (congrArg₂ (fun s t : E => D.ω₀.eval₂ x s t) (J_apply x v) (J_apply x w)).symm.trans h

private theorem eval₂_I_left (x : M) (v w : E) :
    D.ω₀.eval₂ x (Complex.I • v : E) w = -D.ω₀.eval₂ x v (Complex.I • w : E) := by
  have h1 := eval₂_I_I (D := D) x v (-(Complex.I • w))
  have h2 : Complex.I • (-(Complex.I • w)) = w := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  rw [h2] at h1
  exact h1.trans (SmoothBundleForm.eval₂_neg_right _ _ _ _)

private theorem eval₂_I_symm (x : M) (v w : E) :
    D.ω₀.eval₂ x v (Complex.I • w : E) = D.ω₀.eval₂ x w (Complex.I • v : E) := by
  have h1 := eval₂_I_left (D := D) x w v
  have h2 := SmoothBundleForm.eval₂_swap D.ω₀ x v (Complex.I • w : E)
  rw [h2, h1, neg_neg]

private theorem vel_imagDir (a : Fin r → ℝ) (x : M) :
    D.T.vel x (imagDir a) = Complex.I • D.T.vel x fun i => (a i : ℂ) :=
  D.T.vel_smul x Complex.I fun i => (a i : ℂ)

/-! ### The map `(z, x) ↦ exp(i z a) x` -/

variable (D) in
/-- The map `Ψ(z, x) = exp(i z a) x`. -/
private def orbitMap (a : Fin r → ℝ) (p : Cylinder M) : M := D.T.act (p.1 • imagDir a) p.2

private theorem contMDiff_orbitMap (a : Fin r → ℝ) :
    ContMDiff 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) ∞ (D.orbitMap a) := by
  rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
  have h1 : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, Fin r → ℂ) ∞
      fun p : ℂ × M => p.1 • imagDir a :=
    ((contDiff_id.smul contDiff_const).contMDiff (f := fun z : ℂ => z • imagDir a)).comp
      contMDiff_fst
  exact D.T.holomorphic.comp (h1.prodMk contMDiff_snd)

private theorem contMDiff_orbitMap_real (a : Fin r → ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) ∞ (D.orbitMap a) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_orbitMap (D := D) a).restrictScalars ℝ

/-- The derivative of `Ψ` along `∂/∂s` is `J ξ`. -/
private theorem mfderiv_orbitMap_ds (a : Fin r → ℝ) (z : ℂ) (x : M) :
    (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) (Cylinder.pt z x) ((1, 0) : ℂ × E) : E) =
      Complex.I • D.T.vel (D.T.act (z • imagDir a) x) fun i => (a i : ℂ) := by
  rw [← Cylinder.mfderiv_line (contMDiff_orbitMap_real a) z 1 x, ← vel_imagDir]
  have h1 := D.T.mfderiv_curve x (z • imagDir a) (imagDir a) 0
  rw [zero_smul, add_zero] at h1
  rw [← h1]
  congr 2
  funext t
  unfold orbitMap Cylinder.pt
  congr 1
  rw [add_smul, Complex.real_smul, mul_one, Complex.coe_smul]

variable [CompactSpace M] [ConnectedSpace M]

private theorem ham_real (a b : Fin r → ℝ) (x : M) : D.ham a (D.T.real b x) = D.ham a x := by
  simp only [ham_apply, moment_real]

/-- The Hamiltonian along `Ψ` depends only on the real part of the first variable. -/
private theorem ham_orbitMap (a : Fin r → ℝ) (z : ℂ) (x : M) :
    D.ham a (D.orbitMap a (Cylinder.pt z x)) = D.ham a (D.T.imag (z.re • a) x) := by
  have h1 : D.orbitMap a (Cylinder.pt z x) = D.T.real (-z.im • a) (D.T.imag (z.re • a) x) := by
    rw [imag_smul]
    unfold orbitMap Cylinder.pt TorusAction.real
    rw [← D.T.act_add]
    congr 1
    funext i
    have hz := Complex.re_add_im z
    simp only [imagDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_neg]
    conv_lhs => rw [← hz]
    linear_combination (z.im : ℂ) * (a i : ℂ) * Complex.I_mul_I
  rw [h1, ham_real]

end KahlerTorus

/-! ### The form of the orbit on `ℂ × M` -/

namespace KahlerTorus

omit [FiniteDimensional ℂ E] in
private theorem mfderiv_snd' (p : Cylinder M) (v : ℂ × E) :
    (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p v : E) = v.2 := by
  have h1 : mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p =
      ContinuousLinearMap.snd ℝ ℂ E := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact mfderiv_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) (M := ℂ) (M' := M)
  exact DFunLike.congr_fun h1 v

private theorem eval₂_cylinder (U : SmoothFun (ℂ × E) (Cylinder M)) (p : Cylinder M) (v w : ℂ × E) :
    (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc U).eval₂ p v w =
      D.ω₀.eval₂ p.2 v.2 w.2 + Real.pi⁻¹ * (realIDelDelBar (ℂ × E) U).eval₂ p v w := by
  have h2 : (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀).eval₂ p v w =
      D.ω₀.eval₂ p.2 v.2 w.2 := by
    refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
    exact congrArg₂ (fun s t : E => D.ω₀.eval₂ p.2 s t) (mfderiv_snd' p v) (mfderiv_snd' p w)
  exact (SmoothBundleForm.eval₂_add _ _ _ _ _).trans
    (congrArg₂ (· + ·) h2 (SmoothForm.eval₂_smul _ _ _ _ _))

variable (D) in
/-- The differential of `Ψ` with values in the model space. -/
private def dOrbit (a : Fin r → ℝ) (p : Cylinder M) (w : ℂ × E) : E :=
  mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w

private theorem mfderiv_orbitMap_I (a : Fin r → ℝ) (p : Cylinder M) (w : ℂ × E) :
    (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p (Complex.I • w : ℂ × E) : E) =
      Complex.I • dOrbit D a p w :=
  MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
    ((contMDiff_orbitMap a).mdifferentiableAt (by simp)) Complex.I w

private theorem mdiff_act (z : Fin r → ℂ) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.act z) x :=
  (D.T.contMDiff_act_real z).mdifferentiableAt (by simp)

/-- On the slice over `z` the pullback of `ω` depends only on the real part of `z`. -/
private theorem slice_orbitMap (a : Fin r → ℝ) (z : ℂ) (x : M) (v w : E) :
    D.ω₀.eval₂ (D.orbitMap a (Cylinder.pt z x))
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) (Cylinder.pt z x) ((0, v) : ℂ × E))
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) (Cylinder.pt z x) ((0, w) : ℂ × E)) =
      D.ω₀.eval₂ (D.T.imag (z.re • a) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (z.re • a)) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (z.re • a)) x w) := by
  have h1 : (fun y => D.orbitMap a (Cylinder.pt z y)) =
      D.T.real (-z.im • a) ∘ D.T.imag (z.re • a) := by
    funext y
    rw [Function.comp_apply, imag_smul]
    unfold orbitMap Cylinder.pt TorusAction.real
    rw [← D.T.act_add]
    congr 1
    funext i
    have hz := Complex.re_add_im z
    simp only [imagDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_neg]
    conv_lhs => rw [← hz]
    linear_combination (z.im : ℂ) * (a i : ℂ) * Complex.I_mul_I
  have h2 : ∀ v : E, (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) (Cylinder.pt z x)
      ((0, v) : ℂ × E) : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.real (-z.im • a)) (D.T.imag (z.re • a) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (z.re • a)) x v) := fun v => by
    rw [← Cylinder.mfderiv_slice (contMDiff_orbitMap_real a) z x v, h1]
    exact mfderiv_comp_apply x (mdiff_act _ _) (mdiff_act _ _) v
  have h3 : D.orbitMap a (Cylinder.pt z x) = D.T.real (-z.im • a) (D.T.imag (z.re • a) x) :=
    congrFun h1 x
  have h4 : ∀ {p q : M} (_ : p = q) (v v' w w' : E), v = v' → w = w' →
      D.ω₀.eval₂ p v w = D.ω₀.eval₂ q v' w' := by
    rintro p _ rfl v _ w _ rfl rfl; rfl
  exact (h4 h3 _ _ _ _ (h2 v) (h2 w)).trans (D.preserves _ _ _ _)

/-- The form `i ∂∂bar U` on a slice. -/
private theorem slice_realIDelDelBar {u : ℝ → SmoothFun E M} (U : SmoothFun (ℂ × E) (Cylinder M))
    (hU : ∀ p : Cylinder M, U p = u p.1.re p.2) (z : ℂ) (x : M) (v w : E) :
    (realIDelDelBar (ℂ × E) U).eval₂ (Cylinder.pt z x) ((0, v) : ℂ × E) ((0, w) : ℂ × E) =
      (realIDelDelBar E (u z.re)).eval₂ x v w := by
  have hι : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ × E) ∞ (Cylinder.pt z : M → Cylinder M) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact contMDiff_const.prodMk contMDiff_id
  have hιR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ × E) ∞ (Cylinder.pt z : M → Cylinder M) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hι.restrictScalars ℝ
  have h1 := realIDelDelBar_comp hι hιR U
  have h2 : U.comp ⟨Cylinder.pt z, hιR⟩ = u z.re := ContMDiffMap.ext fun y => hU _
  rw [h2] at h1
  rw [← h1]
  have hd : ∀ y : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × E) (Cylinder.pt z : M → Cylinder M) x y :
      ℂ × E) = (0, y) := fun y => by
    have h3 := Cylinder.hasMFDerivAt_pt (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ))
      z x) (hasMFDerivAt_id (I := 𝓘(ℝ, E)) x)
    exact DFunLike.congr_fun h3.mfderiv y
  refine Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
  exact (congrArg₂ (fun s t : ℂ × E => (realIDelDelBar (ℂ × E) U).eval₂
    (Cylinder.pt z x) s t) (hd v) (hd w)).symm

private theorem realIDelDelBar_I_I (U : SmoothFun (ℂ × E) (Cylinder M)) (p : Cylinder M)
    (v w : ℂ × E) : (realIDelDelBar (ℂ × E) U).eval₂ p (Complex.I • v : ℂ × E) (Complex.I • w : ℂ × E) =
      (realIDelDelBar (ℂ × E) U).eval₂ p v w := by
  have h := SmoothTwoForm.invariant_iff.1 (invariant_realIDelDelBar U) p v w
  exact (congrArg₂ (fun s t : ℂ × E => (realIDelDelBar (ℂ × E) U).eval₂ p s t)
    (J_apply p v) (J_apply p w)).symm.trans h

variable [CompactSpace M] [ConnectedSpace M]

/-- The form of the orbit on `ℂ × M` is the pullback of `ω` under `Ψ`. The number `k` is the slope of
a linear normalization of the potentials. -/
private theorem orbit_form (a : Fin r → ℝ) {u : ℝ → SmoothFun E M} {k : ℝ}
    (U : SmoothFun (ℂ × E) (Cylinder M)) (hU : ∀ p : Cylinder M, U p = u p.1.re p.2)
    (hform : ∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z))
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x) + k) σ)
    (p : Cylinder M) (v w : ℂ × E) :
    (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc U).eval₂ p v w =
      D.ω₀.eval₂ (D.orbitMap a p) (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p v)
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w) := by
  have hΨ := contMDiff_orbitMap_real (D := D) a
  let hh : SmoothFun (ℂ × E) (Cylinder M) := (D.ham a).comp ⟨D.orbitMap a, hΨ⟩
  let G₀ : SmoothFun (ℂ × E) (Cylinder M) := (-(2 * Real.pi)) • hh
  let G : SmoothFun (ℂ × E) (Cylinder M) := G₀ + ContMDiffMap.const k
  have hline : ∀ (z c : ℂ) (x : M), mvfderiv 𝓘(ℝ, ℂ × E) U (Cylinder.pt z x) ((c, 0) : ℂ × E) =
      deriv (fun t : ℝ => U (Cylinder.pt (z + t • c) x)) 0 := fun z c x => by
    refine (Cylinder.mfderiv_line U.contMDiff z c x).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  have hU1 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((1, 0) : ℂ × E) = G p := fun p => by
    refine (hline p.1 1 p.2).trans ?_
    have h1 : HasDerivAt (fun t : ℝ => u (p.1.re + t) p.2)
        (-(2 * Real.pi) * D.ham a (D.T.imag (p.1.re • a) p.2) + k) 0 := by
      have h2 : HasDerivAt (fun s => u s p.2)
          (-(2 * Real.pi) * D.ham a (D.T.imag (p.1.re • a) p.2) + k) (p.1.re + 0) := by
        rw [add_zero, ham_apply]; exact hder _ _
      exact h2.comp_const_add p.1.re 0
    have h3 : (fun t : ℝ => U (Cylinder.pt (p.1 + t • (1 : ℂ)) p.2)) =
        fun t : ℝ => u (p.1.re + t) p.2 := by
      funext t
      rw [hU]
      change u (p.1 + t • (1 : ℂ)).re p.2 = _
      simp
    rw [h3, h1.deriv]
    exact congrArg (-(2 * Real.pi) * · + k) (ham_orbitMap a p.1 p.2).symm
  have hU2 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((Complex.I, 0) : ℂ × E) = 0 := fun p => by
    refine (hline p.1 Complex.I p.2).trans ?_
    have h3 : (fun t : ℝ => U (Cylinder.pt (p.1 + t • Complex.I) p.2)) = fun _ => u p.1.re p.2 := by
      funext t
      rw [hU]
      change u (p.1 + t • Complex.I).re p.2 = _
      simp
    rw [h3, deriv_const]
  have hGd : ∀ (p : Cylinder M) (w : ℂ × E), mvfderiv 𝓘(ℝ, ℂ × E) G p w =
      -(2 * Real.pi) * mvfderiv 𝓘(ℝ, E) (D.ham a) (D.orbitMap a p)
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w) := fun p w => by
    have h0 : mvfderiv 𝓘(ℝ, ℂ × E) G p = mvfderiv 𝓘(ℝ, ℂ × E) G₀ p := by
      have h2 := mvfderiv_add (mdiff G₀ p) (mdiff (ContMDiffMap.const k : SmoothFun (ℂ × E) (Cylinder M)) p)
      have h3 : mvfderiv 𝓘(ℝ, ℂ × E) (ContMDiffMap.const k : SmoothFun (ℂ × E) (Cylinder M)) p = 0 := by
        have h4 : ((ContMDiffMap.const k : SmoothFun (ℂ × E) (Cylinder M)) : Cylinder M → ℝ) =
          fun _ => k := rfl
        rw [h4]
        exact mvfderiv_const k
      rw [h3, add_zero] at h2
      exact h2
    have h1 : mvfderiv 𝓘(ℝ, ℂ × E) G₀ p = (-(2 * Real.pi)) • mvfderiv 𝓘(ℝ, ℂ × E) hh p :=
      mvfderiv_const_smul (I := 𝓘(ℝ, ℂ × E)) _
    exact (DFunLike.congr_fun (h0.trans h1) w).trans (congrArg (-(2 * Real.pi) * ·)
      (mvfderiv_comp_apply p (mdiff (D.ham a) _) (hΨ.mdifferentiableAt (by simp)) w))
  -- the form `Ψ^* ω - ω - dd^c U`
  let ζ : SmoothTwoForm 𝓘(ℝ, ℂ × E) (Cylinder M) :=
    SmoothForm.mpullback (D.orbitMap a) hΨ D.ω₀ -
      (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ + ddc U)
  have hζe : ∀ (p : Cylinder M) (v w : ℂ × E), ζ.eval₂ p v w =
      D.ω₀.eval₂ (D.orbitMap a p) (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p v)
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w) -
      (D.ω₀.eval₂ p.2 v.2 w.2 + Real.pi⁻¹ * (realIDelDelBar (ℂ × E) U).eval₂ p v w) :=
      fun p v w =>
    (SmoothBundleForm.eval₂_sub _ _ _ _ _).trans
      (congrArg₂ (· - ·) (SmoothForm.eval₂_mpullback _ _ _ _ _ _) (eval₂_cylinder U p v w))
  have hζ1 : ∀ w : ℂ × E, ζ.eval₂ p ((1, 0) : ℂ × E) w = 0 := fun w => by
    have h1 := Cylinder.realIDelDelBar_ds U G hU1 hU2 p.1 p.2 w
    let dw : E := mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w
    let ξ : E := D.T.vel (D.orbitMap a p) fun i => (a i : ℂ)
    have h2 := mfderiv_orbitMap_I (D := D) a p w
    have h3 : mvfderiv 𝓘(ℝ, ℂ × E) G p (Complex.I • w : ℂ × E) =
        -(2 * Real.pi) * -D.ω₀.eval₂ (D.orbitMap a p) ξ (Complex.I • dw : E) :=
      (hGd p (Complex.I • w : ℂ × E)).trans (congrArg (-(2 * Real.pi) * ·)
        ((congrArg (fun s : E => mvfderiv 𝓘(ℝ, E) (D.ham a) (D.orbitMap a p) s) h2).trans
          (mvfderiv_ham a (D.orbitMap a p) (Complex.I • dw))))
    have h5 : D.ω₀.eval₂ (D.orbitMap a p)
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p ((1, 0) : ℂ × E)) dw =
          -D.ω₀.eval₂ (D.orbitMap a p) ξ (Complex.I • dw : E) :=
      (congrArg (fun s : E => D.ω₀.eval₂ (D.orbitMap a p) s dw)
        (mfderiv_orbitMap_ds a p.1 p.2)).trans (eval₂_I_left (D.orbitMap a p) ξ dw)
    have h6 : D.ω₀.eval₂ p.2 (0 : E) w.2 = 0 := SmoothBundleForm.eval₂_zero_left _ _ _
    have key : ∀ A B C X : ℝ, A = -X → B = 0 → C = -(2⁻¹ : ℝ) * (-(2 * Real.pi) * -X) →
        A - (B + Real.pi⁻¹ * C) = 0 := fun A B C X hA hB hC => by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hA, hB, hC]
      field_simp
      ring
    exact (hζe p _ w).trans (key _ _ _ _ h5 h6 (h1.trans (congrArg (-(2⁻¹ : ℝ) * ·) h3)))
  -- `ζ` is invariant under `J`
  have hζJ : ∀ v w : ℂ × E, ζ.eval₂ p (Complex.I • v : ℂ × E) (Complex.I • w : ℂ × E) =
      ζ.eval₂ p v w := fun v w => by
    refine (hζe _ _ _).trans (Eq.trans ?_ (hζe _ _ _).symm)
    have h1 := (congrArg₂ (fun s t : E => D.ω₀.eval₂ (D.orbitMap a p) s t)
      (mfderiv_orbitMap_I (D := D) a p v) (mfderiv_orbitMap_I (D := D) a p w)).trans (eval₂_I_I (D := D) _ _ _)
    have h2 : D.ω₀.eval₂ p.2 (Complex.I • v).2 (Complex.I • w).2 = D.ω₀.eval₂ p.2 v.2 w.2 :=
      eval₂_I_I (D := D) _ _ _
    exact congrArg₂ (· - ·) h1 (congrArg₂ (· + ·) h2
      (congrArg (Real.pi⁻¹ * ·) (realIDelDelBar_I_I U p v w)))
  have hζI : ∀ w : ℂ × E, ζ.eval₂ p ((Complex.I, 0) : ℂ × E) w = 0 := fun w => by
    have h1 := hζJ (1, 0) (-(Complex.I • w))
    have h2 : Complex.I • (-(Complex.I • w)) = w := by
      rw [smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
    have h3 : Complex.I • ((1, 0) : ℂ × E) = (Complex.I, 0) := by simp
    rw [h2, h3] at h1
    exact h1.trans (hζ1 _)
  have hζc : ∀ (c : ℂ) (w : ℂ × E), ζ.eval₂ p ((c, 0) : ℂ × E) w = 0 := fun c w => by
    let K : ℂ × E →ₗ[ℝ] ℝ :=
      { toFun := fun v => ζ.eval₂ p v w
        map_add' := fun v v' => SmoothBundleForm.eval₂_add_left _ _ _ _ _
        map_smul' := fun c v => SmoothBundleForm.eval₂_smul_left _ _ _ _ _ }
    have h1 : ((c, 0) : ℂ × E) = c.re • ((1, 0) : ℂ × E) + c.im • ((Complex.I, 0) : ℂ × E) := by
      refine Prod.ext ?_ (by simp)
      simp [Complex.re_add_im]
    have h2 : K (c, 0) = c.re * K (1, 0) + c.im * K (Complex.I, 0) := by
      rw [h1, map_add, map_smul, map_smul]; rfl
    have h3 : K (1, 0) = 0 := hζ1 w
    have h4 : K (Complex.I, 0) = 0 := hζI w
    rw [h3, h4, mul_zero, mul_zero, add_zero] at h2
    exact h2
  -- `ζ` vanishes on the slices
  have hζs : ∀ y z : E, ζ.eval₂ p ((0, y) : ℂ × E) ((0, z) : ℂ × E) = 0 := fun y z => by
    refine (hζe _ _ _).trans (sub_eq_zero.2 ?_)
    have h1 : (D.form (u p.1.re)).eval₂ p.2 y z =
        D.ω₀.eval₂ p.2 y z + Real.pi⁻¹ * (realIDelDelBar E (u p.1.re)).eval₂ p.2 y z :=
      (SmoothBundleForm.eval₂_add _ _ _ _ _).trans
        (congrArg _ (SmoothForm.eval₂_smul _ _ _ _ _))
    have h2 := slice_realIDelDelBar U hU p.1 p.2 y z
    refine (slice_orbitMap a p.1 p.2 y z).trans ((hform _ _ _ _).symm.trans (h1.trans ?_))
    exact congrArg (D.ω₀.eval₂ p.2 y z + Real.pi⁻¹ * ·) h2.symm
  have hsplit : ∀ v w : ℂ × E, ζ.eval₂ p v w = ζ.eval₂ p ((0, v.2) : ℂ × E) w := fun v w => by
    have h1 : v = (v.1, 0) + (0, v.2) := by simp
    have h2 := SmoothBundleForm.eval₂_add_left ζ p ((v.1, 0) : ℂ × E) ((0, v.2) : ℂ × E) w
    rw [hζc, zero_add] at h2
    refine Eq.trans ?_ h2
    exact congrArg (fun t : ℂ × E => ζ.eval₂ p t w) h1
  have hzero : ζ.eval₂ p v w = 0 := by
    rw [hsplit]
    refine (SmoothBundleForm.eval₂_swap ζ p _ _).trans ?_
    have h1 := (hsplit w ((0, v.2) : ℂ × E)).trans (hζs _ _)
    exact neg_eq_zero.2 h1
  have h1 := (hζe p v w).symm.trans hzero
  rw [eval₂_cylinder]
  exact (sub_eq_zero.1 h1).symm

variable [T2Space M]

omit [ConnectedSpace M] in
/-- The potential on `ℂ × M`. -/
private theorem exists_cylinderFun {u : ℝ → SmoothFun E M}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u p.1 p.2) :
    ∃ U : SmoothFun (ℂ × E) (Cylinder M), ∀ p : Cylinder M, U p = u p.1.re p.2 := by
  have hproj : ContMDiff 𝓘(ℝ, ℂ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      fun p : Cylinder M => ((p.1.re, p.2) : ℝ × M) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact (Complex.reCLM.contDiff.contMDiff.comp
      (contMDiff_fst (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) (M := ℂ) (N := M))).prodMk contMDiff_snd
  exact ⟨⟨fun p => u p.1.re p.2, hu.comp hproj⟩, fun _ => rfl⟩

/-- The potentials of `exp(i t a)^* ω` form a smooth subgeodesic. -/
theorem isSmoothSubgeodesic_orbit (a : Fin r → ℝ) {u : ℝ → SmoothFun E M} {k : ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u p.1 p.2)
    (hform : ∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z))
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x) + k) σ) :
    D.IsSmoothSubgeodesic fun t x => u t x := by
  obtain ⟨U, hU⟩ := exists_cylinderFun hu
  refine ⟨U, hU, fun p _ y => ?_⟩
  rw [orbit_form a U hU hform hder]
  let v : E := mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p y
  have h1 : 0 ≤ D.ω₀.eval₂ (D.orbitMap a p) v (Complex.I • v : E) := by
    by_cases hv : v = 0
    · rw [hv]
      exact (SmoothBundleForm.eval₂_zero_left _ _ _).ge
    · exact ((SmoothTwoForm.tames_iff.1 D.kahler.tames (D.orbitMap a p) v hv).trans_eq
        (congrArg (fun s : E => D.ω₀.eval₂ (D.orbitMap a p) v s) (J_apply _ _))).le
  exact h1.trans_eq (congrArg (fun s : E => D.ω₀.eval₂ (D.orbitMap a p) v s)
    (mfderiv_orbitMap_I (D := D) a p y).symm)

/-- Every smooth subgeodesic below the end points of the orbit lies below the orbit. -/
theorem le_orbit_of_isSmoothSubgeodesic (a : Fin r → ℝ) {u : ℝ → SmoothFun E M} {k : ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u p.1 p.2)
    (hform : ∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z))
    (hder : ∀ σ x, HasDerivAt (fun s => u s x)
      (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x) + k) σ)
    {φ : ℝ → M → ℝ} (hφ : D.IsSmoothSubgeodesic φ) (h0 : ∀ y, φ 0 y ≤ u 0 y)
    (h1 : ∀ y, φ 1 y ≤ u 1 y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : M) : φ t x ≤ u t x := by
  obtain ⟨U, hU⟩ := exists_cylinderFun hu
  obtain ⟨Φ, hΦ, hpos⟩ := hφ
  have hΨ := contMDiff_orbitMap_real (D := D) a
  let H : SmoothFun (ℂ × E) (Cylinder M) := Φ - U
  have hH : ∀ p : Cylinder M, H p = φ p.1.re p.2 - u p.1.re p.2 := fun p =>
    congrArg₂ (· - ·) (hΦ p) (hU p)
  -- the curve `z ↦ (z, exp(-i z a) y)`, on which `Ψ` is constant
  let y : M := D.T.act ((t : ℂ) • imagDir a) x
  let γ : ℂ → Cylinder M := fun z => Cylinder.pt z (D.T.act (-(z • imagDir a)) y)
  have hγ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × E) ∞ γ := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    refine contMDiff_id.prodMk ((D.T.contMDiff_orbit y).comp ?_)
    exact (ContDiff.contMDiff (by fun_prop) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin r → ℂ) ∞
      fun z : ℂ => -(z • imagDir a))
  have hγR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) ∞ γ := by
    simpa only [modelWithCornersSelf_restrictScalars] using hγ.restrictScalars ℝ
  have hΨγ : D.orbitMap a ∘ γ = fun _ => y := by
    funext z
    change D.T.act (z • imagDir a) (D.T.act (-(z • imagDir a)) y) = y
    rw [← D.T.act_add, add_neg_cancel, D.T.act_zero]
  let h : SmoothFun ℂ ℂ := H.comp ⟨γ, hγR⟩
  have hh : ∀ z, h z = H (γ z) := fun z => rfl
  have hlap : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I := fun z hz => by
    let w : ℂ × E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) γ z (1 : ℂ)
    have hwI : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × E) γ z Complex.I : ℂ × E) = Complex.I • w := by
      have h2 := MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
        (hγ.mdifferentiableAt (x := z) (by simp)) Complex.I (1 : ℂ)
      rw [smul_eq_mul, mul_one] at h2
      exact h2
    have hΨw : (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) (γ z) w : E) = 0 := by
      have h2 := mfderiv_comp_apply z (hΨ.mdifferentiableAt (by simp))
        (hγR.mdifferentiableAt (by simp)) (1 : ℂ)
      rw [hΨγ, mfderiv_const] at h2
      exact h2.symm
    have h2 : 0 ≤ D.ω₀.eval₂ (γ z).2 w.2 (Complex.I • w).2 +
        Real.pi⁻¹ * (realIDelDelBar (ℂ × E) Φ).eval₂ (γ z) w (Complex.I • w : ℂ × E) :=
      (hpos (γ z) hz w).trans_eq (eval₂_cylinder Φ (γ z) w _)
    have h3 : D.ω₀.eval₂ (γ z).2 w.2 (Complex.I • w).2 +
        Real.pi⁻¹ * (realIDelDelBar (ℂ × E) U).eval₂ (γ z) w (Complex.I • w : ℂ × E) = 0 := by
      refine (eval₂_cylinder U (γ z) w _).symm.trans
        ((orbit_form a U hU hform hder (γ z) w _).trans ?_)
      exact (congrArg (fun s : E => D.ω₀.eval₂ (D.orbitMap a (γ z)) s _) hΨw).trans
        (SmoothBundleForm.eval₂_zero_left _ _ _)
    have h4 : (realIDelDelBar (ℂ × E) H).eval₂ (γ z) w (Complex.I • w : ℂ × E) =
        (realIDelDelBar (ℂ × E) Φ).eval₂ (γ z) w (Complex.I • w : ℂ × E) -
          (realIDelDelBar (ℂ × E) U).eval₂ (γ z) w (Complex.I • w : ℂ × E) := by
      have h5 : realIDelDelBar (ℂ × E) H = realIDelDelBar (ℂ × E) Φ - realIDelDelBar (ℂ × E) U :=
        map_sub _ _ _
      rw [h5]
      exact SmoothBundleForm.eval₂_sub _ _ _ _ _
    have h5 : 0 ≤ (realIDelDelBar (ℂ × E) H).eval₂ (γ z) w (Complex.I • w : ℂ × E) := by
      rw [h4]
      have h6 : 0 ≤ Real.pi⁻¹ * ((realIDelDelBar (ℂ × E) Φ).eval₂ (γ z) w (Complex.I • w : ℂ × E) -
          (realIDelDelBar (ℂ × E) U).eval₂ (γ z) w (Complex.I • w : ℂ × E)) := by
        rw [mul_sub]; linarith
      exact nonneg_of_mul_nonneg_right h6 (inv_pos.2 Real.pi_pos)
    have h6 : (realIDelDelBar ℂ h).eval₂ z (1 : ℂ) Complex.I =
        (realIDelDelBar (ℂ × E) H).eval₂ (γ z) w (Complex.I • w : ℂ × E) := by
      rw [← realIDelDelBar_comp hγ hγR H]
      refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
      exact congrArg (fun s : ℂ × E => (realIDelDelBar (ℂ × E) H).eval₂ (γ z) w s) hwI
    have h7 := GeoStrip.realIDelDelBar_line h z
    rw [h6] at h7
    linarith
  -- the function `h` is bounded on the strip
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q : M, φ s q - u s q ≤ K := by
    have hc : Continuous fun p : ℝ × M => H (Cylinder.pt (p.1 : ℂ) p.2) := by
      refine H.contMDiff.continuous.comp ?_
      exact (Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) hc.continuousOn
    refine ⟨K, fun s hs q => ?_⟩
    have h2 := hK (s, q) ⟨hs, Set.mem_univ q⟩
    have h3 : H (Cylinder.pt (s : ℂ) q) = φ s q - u s q := hH _
    rw [← h3]
    exact (le_abs_self _).trans h2
  have hval : ∀ z : ℂ, h z = φ z.re (γ z).2 - u z.re (γ z).2 := fun z => hH (γ z)
  have h2 : h (t : ℂ) ≤ 0 := by
    refine GeoStrip.le_zero_of_strip (contMDiff_iff_contDiff.1 h.contMDiff) (K := K)
      (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) hlap (by simpa using ht)
    · rw [hval]; exact hK _ hz _
    · rw [hval, hz]; exact sub_nonpos.2 (h0 _)
    · rw [hval, hz]; exact sub_nonpos.2 (h1 _)
  have h3 : (γ (t : ℂ)).2 = x := by
    change D.T.act (-((t : ℂ) • imagDir a)) (D.T.act ((t : ℂ) • imagDir a) x) = x
    rw [← D.T.act_add, neg_add_cancel, D.T.act_zero]
  rw [hval, h3, Complex.ofReal_re] at h2
  exact sub_nonpos.1 h2

end KahlerTorus

end WeightedYTD
