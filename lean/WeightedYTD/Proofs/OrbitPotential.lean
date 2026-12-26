/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Constancy
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The potential of the orbit of the reference metric under the complex torus

The potentials of `exp(i σ a)^* ω`, and the proof that only the direction zero fixes `ω`.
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

/-- A form that is the pullback of the reference form under the action is a Kähler form. -/
theorem isKahlerForm_of_act {β : SmoothTwoForm 𝓘(ℝ, E) M} (z : Fin r → ℂ)
    (h : ∀ x (y w : E), β.eval₂ x y w = D.ω₀.eval₂ (D.T.act z x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.act z) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.act z) x w)) :
    β.IsKahlerForm E := by
  have h1 := D.kahler.mpullback_diffeomorph (D.T.diffeo z)
  have h2 : β = SmoothForm.mpullback (D.T.diffeo z)
      ((D.T.diffeo z).isLocalDiffeomorph.restrictScalars ℝ).contMDiff D.ω₀ := by
    refine SmoothBundleForm.ext_eval₂ fun x y w => ?_
    rw [SmoothForm.eval₂_mpullback]
    exact h x y w
  rw [h2]
  exact h1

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

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E M] in
/-- The coordinate expression of a form depends only on the chart. -/
private theorem inChartAt_congr {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {k : ℕ} (φ : RoughForm 𝓘(ℝ, V) N ℝ k) {a b : N}
    (h : extChartAt 𝓘(ℝ, V) a = extChartAt 𝓘(ℝ, V) b) : φ.inChartAt a = φ.inChartAt b := by
  funext p
  ext v
  rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply, h]

/-- A closed form on `ℂ × M` that vanishes on `∂/∂s` has the same restriction to all slices
`{s} × M` with `s` real. -/
private theorem eval₂_slice_eq (ζ : SmoothTwoForm 𝓘(ℝ, ℂ × E) (Cylinder M)) (hc : ζ.IsClosed)
    (h0 : ∀ (p : Cylinder M) (w : ℂ × E), ζ.eval₂ p ((1, 0) : ℂ × E) w = 0) (x : M) (v w : ℂ × E)
    (s : ℝ) : ζ.eval₂ (pt (s : ℂ) x) v w = ζ.eval₂ (pt 0 x) v w := by
  let e := extChartAt 𝓘(ℝ, E) x
  let α : ℂ × E → (ℂ × E) [⋀^Fin 2]→L[ℝ] ℝ :=
    RoughForm.inChartAt (I := 𝓘(ℝ, ℂ × E)) (F := ℝ) (k := 2) ζ.val (pt 0 x)
  have hx : e x ∈ e.target := mem_extChartAt_target x
  have hint : ∀ z : ℂ, ((z, e x) : ℂ × E) ∈
      interior (extChartAt 𝓘(ℝ, ℂ × E) (pt 0 x)).target := fun z => by
    rw [extChartAt_eq]
    refine mem_interior.2 ⟨Set.univ ×ˢ e.target, subset_rfl,
      isOpen_univ.prod (isOpen_extChartAt_target x), ⟨trivial, hx⟩⟩
  have hαv : ∀ z : ℂ, α (z, e x) = ζ.val (pt z x) := fun z => by
    have h1 := RoughForm.inChartAt_extChartAt_self (I := 𝓘(ℝ, ℂ × E)) (F := ℝ) ζ.val (pt z x)
    rw [← h1]
    have h2 : extChartAt 𝓘(ℝ, ℂ × E) (pt z x) (pt z x) = (z, e x) := by
      rw [extChartAt_eq]; rfl
    rw [h2]
    exact congrFun (inChartAt_congr _ ((extChartAt_eq 0 x).trans (extChartAt_eq z x).symm)) _
  have hsm : IsSmoothForm 𝓘(ℝ, ℂ × E) 1 ζ.val := ζ.isSmoothForm.of_le (by simp)
  have hαd : ∀ z : ℂ, DifferentiableAt ℝ α (z, e x) := fun z =>
    ((hsm.contDiffOn_inChartAt_interior_target _).contDiffAt
      (isOpen_interior.mem_nhds (hint z))).differentiableAt (by simp)
  have hαc : ∀ z : ℂ, extDeriv α (z, e x) = 0 := fun z => by
    rw [← hsm.inChartAt_mextDeriv_eq_extDeriv _ (hint z), (SmoothForm.isClosed_def _).1 hc,
      RoughForm.inChartAt_zero]
    rfl
  have hα0 : ∀ z : ℂ, ∀ w : ℂ × E, ∀ᶠ p in 𝓝 ((z, e x) : ℂ × E),
      α p ![((1, 0) : ℂ × E), w] = 0 := by
    intro z w
    have hopen : IsOpen (Set.univ ×ˢ e.target : Set (ℂ × E)) :=
      isOpen_univ.prod (isOpen_extChartAt_target x)
    filter_upwards [hopen.mem_nhds ⟨trivial, hx⟩] with p hp
    unfold α
    rw [RoughForm.inChartAt_apply]
    have h2 := h0 ((extChartAt 𝓘(ℝ, ℂ × E) (pt 0 x)).symm p)
      (mfderivWithin 𝓘(ℝ, ℂ × E) 𝓘(ℝ, ℂ × E)
        (extChartAt 𝓘(ℝ, ℂ × E) (pt 0 x)).symm (Set.range 𝓘(ℝ, ℂ × E)) p w)
    replace h2 := (SmoothBundleForm.eval₂_apply ζ _ _ _).symm.trans h2
    refine Eq.trans (congrArg _ (funext fun i => ?_)) h2
    fin_cases i
    · exact mfderiv_chart_symm 0 x hp.2 1
    · rfl
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => α ((s : ℂ), e x) ![v, w]) 0 s := fun s => by
    have h1 := extDeriv_apply (hαd s) ![((1, 0) : ℂ × E), v, w]
    rw [hαc, Fin.sum_univ_three] at h1
    have h2 : (fun p => α p ((1 : Fin 3).removeNth ![((1, 0) : ℂ × E), v, w])) =ᶠ[𝓝 ((s : ℂ), e x)]
        fun _ => 0 := by
      filter_upwards [hα0 s w] with p hp
      rw [← hp]; congr 1; funext i; fin_cases i <;> rfl
    have h3 : (fun p => α p ((2 : Fin 3).removeNth ![((1, 0) : ℂ × E), v, w])) =ᶠ[𝓝 ((s : ℂ), e x)]
        fun _ => 0 := by
      filter_upwards [hα0 s v] with p hp
      rw [← hp]; congr 1; funext i; fin_cases i <;> rfl
    have h4 : (fun p => α p ((0 : Fin 3).removeNth ![((1, 0) : ℂ × E), v, w])) =
        fun p => α p ![v, w] := by
      funext p; congr 1
    rw [h2.fderiv_eq, h3.fderiv_eq, h4] at h1
    have h5 : fderiv ℝ (fun p => α p ![v, w]) ((s : ℂ), e x) (1, 0) = 0 := by
      simpa using h1.symm
    have h6 : DifferentiableAt ℝ (fun p => α p ![v, w]) ((s : ℂ), e x) := by
      have h := hαd s
      fun_prop
    have h7 : HasDerivAt (fun s : ℝ => (((s : ℂ), e x) : ℂ × E)) (1, 0) s :=
      (Complex.ofRealCLM.hasDerivAt (x := s)).prodMk (hasDerivAt_const s (e x))
    have h8 := h6.hasFDerivAt.comp_hasDerivAt s h7
    rw [h5] at h8
    exact h8
  have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) s 0
  simp only [hαv, Complex.ofReal_zero] at hconst
  exact (SmoothBundleForm.eval₂_apply ζ _ v w).trans
    (hconst.trans (SmoothBundleForm.eval₂_apply ζ _ v w).symm)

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

/-- `∂/∂s` commutes with the differential of a function on `ℂ × M`. -/
private theorem hasDerivAt_mvfderiv (U G : SmoothFun (ℂ × E) (Cylinder M))
    (h1 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((1, 0) : ℂ × E) = G p) (x : M) (v : ℂ × E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => mvfderiv 𝓘(ℝ, ℂ × E) U (pt s x) v)
      (mvfderiv 𝓘(ℝ, ℂ × E) G (pt s x) v) s := by
  let e := extChartAt 𝓘(ℝ, E) x
  have hx : e x ∈ e.target := mem_extChartAt_target x
  have hq : ∀ z : ℂ, ((z, e x) : ℂ × E) ∈ (extChartAt 𝓘(ℝ, ℂ × E) (pt 0 x)).target := fun z => by
    rw [extChartAt_eq]; exact ⟨trivial, hx⟩
  have hkey : ∀ (F : SmoothFun (ℂ × E) (Cylinder M)) (z : ℂ),
      fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, ℂ × E) (pt 0 x)).symm) (z, e x) v =
        mvfderiv 𝓘(ℝ, ℂ × E) F (pt z x) v := fun F z => by
    have h2 : extChartAt 𝓘(ℝ, ℂ × E) (pt 0 x) = extChartAt 𝓘(ℝ, ℂ × E) (pt z x) :=
      (extChartAt_eq 0 x).trans (extChartAt_eq z x).symm
    have h3 : ((z, e x) : ℂ × E) = extChartAt 𝓘(ℝ, ℂ × E) (pt z x) (pt z x) := by
      rw [extChartAt_eq]; rfl
    rw [h2, h3, fderiv_chart F (pt z x) (mem_extChartAt_target _),
      mfderivWithin_range_extChartAt_symm, extChartAt_to_inv]
    rfl
  obtain ⟨h4, h5⟩ := fderiv_exchange U G h1 0 x (hq s) v
  have h6 : HasDerivAt (fun s : ℝ => (((s : ℂ), e x) : ℂ × E)) (1, 0) s :=
    (Complex.ofRealCLM.hasDerivAt (x := s)).prodMk (hasDerivAt_const s (e x))
  have h7 := h4.comp_hasDerivAt s h6
  rw [h5, hkey] at h7
  exact h7.congr_of_eventuallyEq (Eventually.of_forall fun t => (hkey U t).symm)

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

/-- The derivative of a real function on `ℂ × M` along the first factor. It is stated for an arbitrary function,
because a check with all definitions open would otherwise unfold the integral in the potential. -/
private theorem mvfderiv_line (F : SmoothFun (ℂ × E) (Cylinder M)) (z c : ℂ) (x : M) :
    mvfderiv 𝓘(ℝ, ℂ × E) F (pt z x) ((c, 0) : ℂ × E) =
      deriv (fun t : ℝ => F (pt (z + t • c) x)) 0 := by
  refine (mfderiv_line F.contMDiff z c x).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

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

/-! ### Functions that depend on a real parameter -/

omit [FiniteDimensional ℂ E] in
/-- The integral `∫₀ˢ g(τ, x) dτ` of a smooth function is smooth in `(s, x)`. The proof follows the
one of `contMDiff_intervalIntegral_manifold_uncurry` in PaperLib. -/
private theorem contMDiff_integral {g : ℝ × M → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => ∫ τ in (0 : ℝ)..p.1, g (τ, p.2) := by
  have heq : (fun p : ℝ × M => ∫ τ in (0 : ℝ)..p.1, g (τ, p.2)) =
      fun p : ℝ × M => p.1 * ∫ t in (0 : ℝ)..1, g (p.1 * t, p.2) := by
    funext ⟨s, x⟩
    by_cases hs : s = 0
    · subst hs; simp
    · have h := intervalIntegral.integral_comp_mul_left (fun τ => g (τ, x)) hs (a := 0) (b := 1)
      simp only [mul_zero, mul_one] at h
      rw [h, smul_eq_mul, mul_inv_cancel_left₀ hs]
  rw [heq]
  refine contMDiff_fst.mul ?_
  intro ⟨s₀, x₀⟩
  let e := extChartAt 𝓘(ℝ, E) x₀
  have hopen : IsOpen (Set.univ ×ˢ e.target : Set (ℝ × E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target x₀)
  have hflat : ContDiffOn ℝ ∞ (fun q : (ℝ × E) × ℝ => g (q.1.1 * q.2, e.symm q.1.2))
      ((Set.univ ×ˢ e.target) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : (ℝ × E) × ℝ => q.1.1 * q.2)
        ((Set.univ ×ˢ e.target) ×ˢ Set.uIcc (0 : ℝ) 1) := by
      refine ContDiff.contMDiff ?_ |>.contMDiffOn
      fun_prop
    have h2 : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ, E) ∞ (fun q : (ℝ × E) × ℝ => q.1.2)
        ((Set.univ ×ˢ e.target) ×ˢ Set.uIcc (0 : ℝ) 1) := by
      refine ContDiff.contMDiff ?_ |>.contMDiffOn
      fun_prop
    exact hg.comp_contMDiffOn
      (h1.prodMk ((contMDiffOn_extChartAt_symm x₀).comp h2 fun q hq => hq.1.2))
  have hint : ContDiffOn ℝ ∞ (fun z : ℝ × E => ∫ t in (0 : ℝ)..1, g (z.1 * t, e.symm z.2))
      (Set.univ ×ˢ e.target) :=
    ContDiffOn.parametric_intervalIntegral
      (f := fun (z : ℝ × E) t => g (z.1 * t, e.symm z.2)) hopen hflat
  have hat : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × E => ∫ t in (0 : ℝ)..1, g (z.1 * t, e.symm z.2)) (s₀, e x₀) :=
    (hint.contDiffAt (hopen.mem_nhds ⟨trivial, mem_extChartAt_target x₀⟩)).contMDiffAt
  have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × M => (p.1, e p.2)) (s₀, x₀) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffAt_fst.prodMk
      ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp (s₀, x₀) contMDiffAt_snd)
  refine (hat.comp (s₀, x₀) harg).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀)).mem_nhds
    (show ((s₀, x₀) : ℝ × M) ∈ _ from ⟨trivial, mem_extChartAt_source x₀⟩)] with p hp
  simp only [Function.comp_apply, e, (extChartAt 𝓘(ℝ, E) x₀).left_inv hp.2]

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

namespace KahlerTorus

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The potentials of the forms `exp(i σ a)^* ω`. Their time derivative is `-2π` times the transported
Hamiltonian of `a`, and the moment map of the transported form is the transported moment map. -/
theorem exists_orbitPotential (D : KahlerTorus E M r) (a : Fin r → ℝ) :
    ∃ u : ℝ → SmoothFun E M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2) ∧ u 0 = 0 ∧
      (∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z)) ∧
      (∀ σ b x, u σ (D.T.real b x) = u σ x) ∧
      (∀ σ x, HasDerivAt (fun s => u s x)
        (-(2 * Real.pi) * ∑ i, a i * D.m i (D.T.imag (σ • a) x)) σ) ∧
      ∀ σ x i, D.mom (u σ) x i = D.m i (D.T.imag (σ • a) x) := by
  have hΨ := contMDiff_orbitMap_real (D := D) a
  -- the Hamiltonian along the orbit, on `ℝ × M` and on `ℂ × M`
  have hincl : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ × E) ∞
      fun p : ℝ × M => Cylinder.pt (p.1 : ℂ) p.2 := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  let g : ℝ × M → ℝ := fun p => D.ham a (D.T.imag (p.1 • a) p.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g := by
    refine ((D.ham a).contMDiff.comp (hΨ.comp hincl)).congr fun p => ?_
    simp only [g, imag_smul]
    rfl
  -- the potentials
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => -(2 * Real.pi) * ∫ τ in (0 : ℝ)..p.1, g (τ, p.2) :=
    contMDiff_const.mul (contMDiff_integral hg)
  let u : ℝ → SmoothFun E M := fun σ =>
    ⟨fun x => -(2 * Real.pi) * ∫ τ in (0 : ℝ)..σ, g (τ, x),
      hu.comp (contMDiff_const.prodMk contMDiff_id)⟩
  have hu0 : u 0 = 0 := by
    ext x
    change -(2 * Real.pi) * ∫ τ in (0 : ℝ)..0, g (τ, x) = 0
    rw [intervalIntegral.integral_same, mul_zero]
  have huinv : ∀ σ b x, u σ (D.T.real b x) = u σ x := fun σ b x => by
    have h1 : ∀ τ, g (τ, D.T.real b x) = g (τ, x) := fun τ => by
      have h2 : D.T.imag (τ • a) (D.T.real b x) = D.T.real b (D.T.imag (τ • a) x) :=
        D.T.act_comm _ _ x
      change D.ham a (D.T.imag (τ • a) (D.T.real b x)) = _
      rw [h2, ham_real]
    change -(2 * Real.pi) * ∫ τ in (0 : ℝ)..σ, g (τ, D.T.real b x) = _
    simp only [h1]
    rfl
  have hud : ∀ σ x, HasDerivAt (fun s => u s x) (-(2 * Real.pi) * g (σ, x)) σ := fun σ x => by
    have h1 : Continuous fun τ : ℝ => g (τ, x) :=
      hg.continuous.comp (continuous_id.prodMk continuous_const)
    exact (h1.integral_hasStrictDerivAt 0 σ).hasDerivAt.const_mul _
  -- the potential on `ℂ × M` and its derivative along `∂/∂s`
  have hproj : ContMDiff 𝓘(ℝ, ℂ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      fun p : Cylinder M => ((p.1.re, p.2) : ℝ × M) := by
    rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
    exact (Complex.reCLM.contDiff.contMDiff.comp
      (contMDiff_fst (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) (M := ℂ) (N := M))).prodMk contMDiff_snd
  let U : SmoothFun (ℂ × E) (Cylinder M) := ⟨fun p => u p.1.re p.2, hu.comp hproj⟩
  let hh : SmoothFun (ℂ × E) (Cylinder M) := (D.ham a).comp ⟨D.orbitMap a, hΨ⟩
  let G : SmoothFun (ℂ × E) (Cylinder M) := (-(2 * Real.pi)) • hh
  have hline : ∀ (z c : ℂ) (x : M), mvfderiv 𝓘(ℝ, ℂ × E) U (Cylinder.pt z x) ((c, 0) : ℂ × E) =
      deriv (fun t : ℝ => U (Cylinder.pt (z + t • c) x)) 0 := Cylinder.mvfderiv_line U
  have hU1 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((1, 0) : ℂ × E) = G p := fun p => by
    refine (hline p.1 1 p.2).trans ?_
    have h1 : HasDerivAt (fun t : ℝ => u (p.1.re + t) p.2)
        (-(2 * Real.pi) * g (p.1.re, p.2)) 0 := by
      have h2 : HasDerivAt (fun s => u s p.2) (-(2 * Real.pi) * g (p.1.re, p.2)) (p.1.re + 0) := by
        rw [add_zero]; exact hud _ _
      exact h2.comp_const_add p.1.re 0
    have h3 : (fun t : ℝ => U (Cylinder.pt (p.1 + t • (1 : ℂ)) p.2)) =
        fun t : ℝ => u (p.1.re + t) p.2 := by
      funext t
      change u (p.1 + t • (1 : ℂ)).re p.2 = _
      simp
    rw [h3, h1.deriv]
    exact congrArg (-(2 * Real.pi) * ·) (ham_orbitMap a p.1 p.2).symm
  have hU2 : ∀ p, mvfderiv 𝓘(ℝ, ℂ × E) U p ((Complex.I, 0) : ℂ × E) = 0 := fun p => by
    refine (hline p.1 Complex.I p.2).trans ?_
    have h3 : (fun t : ℝ => U (Cylinder.pt (p.1 + t • Complex.I) p.2)) = fun _ => u p.1.re p.2 := by
      funext t
      change u (p.1 + t • Complex.I).re p.2 = _
      simp
    rw [h3, deriv_const]
  have hGd : ∀ (p : Cylinder M) (w : ℂ × E), mvfderiv 𝓘(ℝ, ℂ × E) G p w =
      -(2 * Real.pi) * mvfderiv 𝓘(ℝ, E) (D.ham a) (D.orbitMap a p)
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w) := fun p w => by
    have h1 : mvfderiv 𝓘(ℝ, ℂ × E) G p = (-(2 * Real.pi)) • mvfderiv 𝓘(ℝ, ℂ × E) hh p :=
      mvfderiv_const_smul (I := 𝓘(ℝ, ℂ × E)) _
    exact (DFunLike.congr_fun h1 w).trans (congrArg (-(2 * Real.pi) * ·)
      (mvfderiv_comp_apply p (mdiff (D.ham a) _) (hΨ.mdifferentiableAt (by simp)) w))
  -- the closed form `Ψ^* ω - ω - dd^c U`
  let ζ : SmoothTwoForm 𝓘(ℝ, ℂ × E) (Cylinder M) :=
    SmoothForm.mpullback (D.orbitMap a) hΨ D.ω₀ -
      SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀ - ddc U
  have hζc : ζ.IsClosed :=
    ((D.kahler.isClosed.mpullback _ hΨ).sub
      (D.kahler.isClosed.mpullback _ Cylinder.contMDiff_snd)).sub
        ((isClosed_realIDelDelBar U).smul _)
  have hζe : ∀ (p : Cylinder M) (v w : ℂ × E), ζ.eval₂ p v w =
      D.ω₀.eval₂ (D.orbitMap a p) (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p v)
        (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w) -
      D.ω₀.eval₂ p.2 v.2 w.2 - Real.pi⁻¹ * (realIDelDelBar (ℂ × E) U).eval₂ p v w := fun p v w => by
    have hsnd : ∀ v : ℂ × E, (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p v : E) =
        v.2 := fun v => by
      have h1 : mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (Cylinder.snd : Cylinder M → M) p =
          ContinuousLinearMap.snd ℝ ℂ E := by
        rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
        exact mfderiv_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) (M := ℂ) (M' := M)
      exact DFunLike.congr_fun h1 v
    have h2 : (SmoothForm.mpullback Cylinder.snd Cylinder.contMDiff_snd D.ω₀).eval₂ p v w =
        D.ω₀.eval₂ p.2 v.2 w.2 := by
      refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
      exact congrArg₂ (fun s t : E => D.ω₀.eval₂ p.2 s t) (hsnd v) (hsnd w)
    refine (SmoothBundleForm.eval₂_sub _ _ _ _ _).trans ?_
    refine congrArg₂ (· - ·) ((SmoothBundleForm.eval₂_sub _ _ _ _ _).trans
      (congrArg₂ (· - ·) (SmoothForm.eval₂_mpullback _ _ _ _ _ _) h2)) ?_
    exact SmoothForm.eval₂_smul _ _ _ _ _
  have hζ0 : ∀ (p : Cylinder M) (w : ℂ × E), ζ.eval₂ p ((1, 0) : ℂ × E) w = 0 := fun p w => by
    have h1 := Cylinder.realIDelDelBar_ds U G hU1 hU2 p.1 p.2 w
    let dw : E := mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p w
    let ξ : E := D.T.vel (D.orbitMap a p) fun i => (a i : ℂ)
    have h2 : (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) p (Complex.I • w : ℂ × E) : E) =
        Complex.I • dw :=
      MDifferentiableAt.mfderiv_modelWithCornersSelf_smul ℝ
        ((contMDiff_orbitMap a).mdifferentiableAt (by simp)) Complex.I w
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
        A - B - Real.pi⁻¹ * C = 0 := fun A B C X hA hB hC => by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hA, hB, hC]
      field_simp
      ring
    exact (hζe p _ w).trans (key _ _ _ _ h5 h6 (h1.trans (congrArg (-(2⁻¹ : ℝ) * ·) h3)))
  -- restriction to the slices
  have hsl : ∀ (σ : ℝ) (x : M) (y : E),
      (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) (Cylinder.pt (σ : ℂ) x) ((0, y) : ℂ × E) : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y := fun σ x y => by
    rw [imag_smul]
    exact (Cylinder.mfderiv_slice hΨ (σ : ℂ) x y).symm
  have hslice : ∀ (σ : ℝ) (x : M) (y z : E),
      (realIDelDelBar (ℂ × E) U).eval₂ (Cylinder.pt (σ : ℂ) x) ((0, y) : ℂ × E) ((0, z) : ℂ × E) =
        (realIDelDelBar E (u σ)).eval₂ x y z := fun σ x y z => by
    have hι : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ × E) ∞ (Cylinder.pt (σ : ℂ) : M → Cylinder M) := by
      rw [modelWithCornersSelf_prod (E := ℂ) (F := E)]
      exact contMDiff_const.prodMk contMDiff_id
    have hιR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ × E) ∞ (Cylinder.pt (σ : ℂ) : M → Cylinder M) := by
      simpa only [modelWithCornersSelf_restrictScalars] using hι.restrictScalars ℝ
    have h1 := realIDelDelBar_comp hι hιR U
    have h2 : U.comp ⟨Cylinder.pt (σ : ℂ), hιR⟩ = u σ := rfl
    rw [h2] at h1
    rw [← h1]
    have hd : ∀ y : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × E) (Cylinder.pt (σ : ℂ) : M → Cylinder M) x y :
        ℂ × E) = (0, y) := fun y => by
      have h3 := Cylinder.hasMFDerivAt_pt (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ))
        (σ : ℂ) x) (hasMFDerivAt_id (I := 𝓘(ℝ, E)) x)
      exact DFunLike.congr_fun h3.mfderiv y
    refine Eq.trans ?_ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
    exact (congrArg₂ (fun s t : ℂ × E => (realIDelDelBar (ℂ × E) U).eval₂
      (Cylinder.pt (σ : ℂ) x) s t) (hd y) (hd z)).symm
  have hform : ∀ σ x (y z : E), (D.form (u σ)).eval₂ x y z = D.ω₀.eval₂ (D.T.imag (σ • a) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z) := fun σ x y z => by
    have hev : ∀ σ : ℝ, ζ.eval₂ (Cylinder.pt (σ : ℂ) x) ((0, y) : ℂ × E) ((0, z) : ℂ × E) =
        D.ω₀.eval₂ (D.T.imag (σ • a) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z) - (D.form (u σ)).eval₂ x y z := by
      intro σ
      have h1 : (D.form (u σ)).eval₂ x y z =
          D.ω₀.eval₂ x y z + Real.pi⁻¹ * (realIDelDelBar E (u σ)).eval₂ x y z :=
        (SmoothBundleForm.eval₂_add _ _ _ _ _).trans
          (congrArg _ (SmoothForm.eval₂_smul _ _ _ _ _))
      refine (hζe _ _ _).trans ?_
      rw [h1, hslice σ x y z]
      have h2 : D.orbitMap a (Cylinder.pt (σ : ℂ) x) = D.T.imag (σ • a) x := by
        rw [imag_smul]; rfl
      have h3 := congrArg₂ (fun s t : E => D.ω₀.eval₂ (D.orbitMap a (Cylinder.pt (σ : ℂ) x)) s t)
        (hsl σ x y) (hsl σ x z)
      have h4 := SmoothForm.eval₂_congr_basePoint D.ω₀ h2
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.imag (σ • a)) x z)
      rw [← h4, ← h3]
      exact sub_sub _ _ _
    have h1 := Cylinder.eval₂_slice_eq ζ hζc hζ0 x ((0, y) : ℂ × E) ((0, z) : ℂ × E) σ
    have h2 := hev 0
    have h3 : D.T.imag ((0 : ℝ) • a) = id := by
      funext x
      rw [imag_smul, Complex.ofReal_zero, zero_smul]
      exact D.T.act_zero x
    have h4 : (D.form (u 0)).eval₂ x y z = D.ω₀.eval₂ x y z := by
      rw [hu0]
      simp [form, addDdc, ddc]
    rw [h3, h4, mfderiv_id] at h2
    have h5 := (hev σ).symm.trans (h1.trans (h2.trans (sub_self _)))
    linarith
  refine ⟨u, hu, hu0, hform, huinv, fun σ x => ?_, fun σ x i => ?_⟩
  · rw [← ham_apply]
    exact hud σ x
  · -- the moment map: both sides have the same derivative in `σ`
    let w : E := Complex.I • D.T.field i x
    have hK : ∀ s : ℝ, mvfderiv 𝓘(ℝ, ℂ × E) U (Cylinder.pt (s : ℂ) x) ((0, w) : ℂ × E) =
        mvfderiv 𝓘(ℝ, E) (u s) x w := fun s =>
      (Cylinder.mfderiv_slice U.contMDiff (s : ℂ) x w).symm
    have hd1 : ∀ s : ℝ, HasDerivAt (fun s => mvfderiv 𝓘(ℝ, E) (u s) x w)
        (2 * Real.pi * D.ω₀.eval₂ (D.T.imag (s • a) x)
          (D.T.vel (D.T.imag (s • a) x) fun j => (a j : ℂ))
          (Complex.I • D.T.field i (D.T.imag (s • a) x) : E)) s := fun s => by
      have h1 := Cylinder.hasDerivAt_mvfderiv U G hU1 x ((0, w) : ℂ × E) s
      simp only [hK] at h1
      let y : M := D.orbitMap a (Cylinder.pt (s : ℂ) x)
      have h2 : (mfderiv 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) (D.orbitMap a) (Cylinder.pt (s : ℂ) x)
          ((0, w) : ℂ × E) : E) = Complex.I • D.T.field i y := by
        have h3 : w = D.T.vel x (Complex.I • Pi.single i 1) := by
          rw [D.T.vel_smul, ← D.T.field_eq_vel]
        rw [h3, D.T.field_eq_vel, ← D.T.vel_smul]
        refine Eq.trans ?_ (D.T.mfderiv_act_vel ((s : ℂ) • imagDir a) _ x)
        exact (Cylinder.mfderiv_slice hΨ (s : ℂ) x _).symm
      have h4 : y = D.T.imag (s • a) x := by
        rw [imag_smul]; rfl
      refine h1.congr_deriv ((hGd _ _).trans ((congrArg (-(2 * Real.pi) * ·)
        ((congrArg (fun t : E => mvfderiv 𝓘(ℝ, E) (D.ham a) y t) h2).trans
          (mvfderiv_ham a y (Complex.I • D.T.field i y)))).trans ?_))
      refine Eq.trans ?_ (congrArg (fun y : M => 2 * Real.pi * D.ω₀.eval₂ y
        (D.T.vel y fun j => (a j : ℂ)) (Complex.I • D.T.field i y : E)) h4)
      ring
    have hd2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => D.m i (D.T.imag (s • a) x))
        (-D.ω₀.eval₂ (D.T.imag (s • a) x) (D.T.field i (D.T.imag (s • a) x))
          (Complex.I • D.T.vel (D.T.imag (s • a) x) fun j => (a j : ℂ) : E)) s := fun s => by
      have h2 : ∀ s : ℝ, D.T.act (0 + s • imagDir a) x = D.T.imag (s • a) x := fun s => by
        rw [imag_smul, zero_add, Complex.coe_smul]
      refine ((D.T.hasDerivAt_curve (D.m i) x 0 (imagDir a) s).congr_of_eventuallyEq
        (Eventually.of_forall fun t => congrArg (D.m i) (h2 t).symm)).congr_deriv ?_
      refine Eq.trans ?_ (congrArg (fun y : M => -D.ω₀.eval₂ y (D.T.field i y)
        (Complex.I • D.T.vel y fun j => (a j : ℂ) : E)) (h2 s))
      rw [vel_imagDir]
      exact D.moment i _ _
    have hd3 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => D.m i x +
        -(2 * Real.pi)⁻¹ * mvfderiv 𝓘(ℝ, E) (u s) x w - D.m i (D.T.imag (s • a) x)) 0 s :=
        fun s => by
      refine ((((hd1 s).const_mul (-(2 * Real.pi)⁻¹)).const_add (D.m i x)).fun_sub
        (hd2 s)).congr_deriv ?_
      rw [eval₂_I_symm (D := D) (D.T.imag (s • a) x) (D.T.field i (D.T.imag (s • a) x))]
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    have h1 := is_const_of_deriv_eq_zero (fun s => (hd3 s).differentiableAt)
      (fun s => (hd3 s).deriv) σ 0
    have h2 : mvfderiv 𝓘(ℝ, E) (u 0) x w = 0 := by
      have h3 : ((0 : SmoothFun E M) : M → ℝ) = fun _ => 0 := rfl
      rw [hu0, h3, mvfderiv_const]
      rfl
    have h3 : D.T.imag ((0 : ℝ) • a) x = x := by
      rw [imag_smul, Complex.ofReal_zero, zero_smul, D.T.act_zero]
    simp only [h2, h3, mul_zero, add_zero, sub_self] at h1
    exact sub_eq_zero.1 h1

/-- Only the direction zero fixes the reference metric. -/
theorem eq_zero_of_isTranslate (D : KahlerTorus E M r) {a : Fin r → ℝ} {o : D.Pot} (ho : o.1 = 0)
    (h : D.IsTranslate a o o) : a = 0 := by
  have hform : D.form o.1 = D.ω₀ := by rw [ho]; simp [form, addDdc, ddc]
  have h1 := h.2
  rw [hform] at h1
  have hm : ∀ i x, D.m i (D.T.imag a x) = D.m i x :=
    moment_act (D := D) _ fun x y w => (h1 x y w).symm
  -- the generating field of the direction `a` vanishes
  have hvel : ∀ x, D.T.vel x (fun i => (a i : ℂ)) = 0 := fun x => by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => D.ham a (D.T.act (0 + s • imagDir a) x)) _ t :=
      fun t => D.T.hasDerivAt_curve (D.ham a) x 0 (imagDir a) t
    have h01 : D.ham a (D.T.act (0 + (0 : ℝ) • imagDir a) x) =
        D.ham a (D.T.act (0 + (1 : ℝ) • imagDir a) x) := by
      have h2 : D.T.act (0 + (1 : ℝ) • imagDir a) x = D.T.imag a x := by
        rw [zero_add, one_smul]; rfl
      rw [h2, zero_smul, add_zero, D.T.act_zero, ham_apply, ham_apply]
      simp only [hm]
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero one_pos
      (fun s _ => (hd s).continuousAt.continuousWithinAt) h01 fun s _ => hd s
    rw [mvfderiv_ham, vel_imagDir] at ht
    set y := D.T.act (0 + t • imagDir a) x with hy
    have hy0 : D.T.vel y (fun i => (a i : ℂ)) = 0 := by
      by_contra hne
      have h3 := SmoothTwoForm.tames_iff.1 D.kahler.tames y _ hne
      have h5 := h3.trans_eq (congrArg (fun s : E => D.ω₀.eval₂ y
        (D.T.vel y fun i => (a i : ℂ)) s) (J_apply y _))
      exact absurd (neg_eq_zero.1 ht) h5.ne'
    have hx : D.T.act (-(0 + t • imagDir a)) y = x := by
      rw [hy, ← D.T.act_add, neg_add_cancel, D.T.act_zero]
    have h4 := D.T.mfderiv_act_vel (-(0 + t • imagDir a)) (fun i => (a i : ℂ)) y
    rw [hy0, hx] at h4
    exact h4.symm.trans (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.T.act (-(0 + t • imagDir a))) y))
  -- so the direction `a` acts trivially
  have htriv : ∀ (s : ℝ) (x : M), D.T.real (s • a) x = x := fun s x => by
    have hc : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        fun s : ℝ => D.T.act (0 + s • fun i => (a i : ℂ)) x := fun t =>
      ((D.T.contMDiff_orbit_real x).mdifferentiableAt (by simp)).comp t
        ((differentiableAt_id.smul_const _).const_add _).mdifferentiableAt
    have hz : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun s : ℝ => D.T.act (0 + s • fun i => (a i : ℂ)) x) t = 0 := fun t =>
      ContinuousLinearMap.ext_ring ((D.T.mfderiv_curve x 0 _ t).trans (hvel _))
    have h2 := hc.apply_eq_of_mfderiv_eq_zero hz s 0
    rw [zero_smul, add_zero, D.T.act_zero, zero_add] at h2
    refine Eq.trans ?_ h2
    unfold TorusAction.real
    congr 1
    funext i
    simp
  funext i
  by_contra hne
  have hne' : a i ≠ 0 := hne
  obtain ⟨k, hk⟩ := D.T.effective ((2 * a i)⁻¹ • a) (htriv _)
  have h2 := hk i
  rw [Pi.smul_apply, smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hne', mul_one] at h2
  have h3 : (1 : ℝ) = 2 * (k i : ℝ) := by rw [← h2]; norm_num
  have h4 : (1 : ℤ) = 2 * k i := by exact_mod_cast h3
  omega

end KahlerTorus

end WeightedYTD
