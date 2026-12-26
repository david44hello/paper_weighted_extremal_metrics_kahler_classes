/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Basic
import WeightedYTD.Proofs.Corollary
import all WeightedYTD.Proofs.Corollary

/-!
# The weighted scalar curvature of a potential is continuous

The moment map of a potential is smooth, so all terms of the weighted scalar curvature are continuous as soon as the
moment map stays in the polytope, where the weight is smooth.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}
  {D : KahlerTorus E M r}

namespace KahlerTorus

/-- The function `du (J ξ_i)` for a generating field `ξ_i` is smooth. -/
private theorem contMDiff_dc_field_lahdiliSum (T : TorusAction E M r) (u : SmoothFun E M) (i : Fin r) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      fun y => mvfderiv 𝓘(ℝ, E) u y (Complex.I • T.field i y : E) := fun x => by
  refine contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.2 ?_
  have hu2 := contDiffAt_inChart u x (mem_extChartAt_target x)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (inChart u x)) (extChartAt 𝓘(ℝ, E) x x) :=
    hu2.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℂ ∞ (chartField T i x) (extChartAt 𝓘(ℝ, E) x x) := by
    have h := ((contMDiff_field T i) x).contMDiffWithinAt (s := Set.univ)
    exact h.contDiffWithinAt_mpullbackWithin_extChartAt_symm.contDiffAt (by simp)
  exact (hd.clm_apply ((h1.restrict_scalars ℝ).const_smul Complex.I)).congr_of_eventuallyEq
    (dc_field_chart T u i x)

/-- The moment map of a potential is smooth. -/
theorem contMDiff_mom_pot (u : SmoothFun E M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℝ) ∞ (D.mom u) := by
  refine contMDiff_pi_module_iff.mpr fun i => ?_
  exact (D.m i).contMDiff.add (contMDiff_const.mul (contMDiff_dc_field_lahdiliSum D.T u i))

/-- The weighted scalar curvature of a potential is continuous if its moment map stays in the polytope. -/
theorem continuous_scalPot_of_mem [T2Space M] (u : D.Pot) {v : (Fin r → ℝ) → ℝ} (hv : D.IsWeight v)
    (hm : ∀ x, D.mom u.1 x ∈ D.polytope) : Continuous (D.scalPot v u.1) := by
  obtain ⟨O, hO, hPO, hvO⟩ := hv
  have hat : ∀ y, ContDiffAt ℝ ∞ v (D.mom u.1 y) := fun y =>
    hvO.contDiffAt (hO.mem_nhds (hPO (hm y)))
  have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun y => v (D.mom u.1 y) := fun y =>
    ((hat y).contMDiffAt).comp y (contMDiff_mom_pot u.1 y)
  have hmom : Continuous (D.mom u.1) := (contMDiff_mom_pot u.1).continuous
  have h2 : ∀ i j, Continuous fun x =>
      iteratedFDeriv ℝ 2 v (D.mom u.1 x) ![Pi.single i 1, Pi.single j 1] := fun i j => by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h3 : ContinuousAt (iteratedFDeriv ℝ 2 v) (D.mom u.1 x) :=
      ((hat x).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt
    have h4 : ContinuousAt (fun x => iteratedFDeriv ℝ 2 v (D.mom u.1 x)) x :=
      ContinuousAt.comp (f := D.mom u.1) h3 hmom.continuousAt
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin r → ℝ) ℝ
      ![Pi.single i 1, Pi.single j 1]).continuous.continuousAt).comp h4
  have h5 : ∀ i j, Continuous fun x =>
      (D.form u.1).eval₂ x (D.T.field i x) (Complex.I • D.T.field j x : E) := fun i j => by
    let w : SmoothFun E M := ⟨fun y => D.mom u.1 y i,
      contMDiff_pi_module_iff.mp (contMDiff_mom_pot u.1) i⟩
    have h6 : (fun x => (D.form u.1).eval₂ x (D.T.field i x) (Complex.I • D.T.field j x : E)) =
        fun x => -mvfderiv 𝓘(ℝ, E) w x (Complex.I • D.T.field j x : E) := funext fun x => by
      have h7 := mvfderiv_mom' u i x (Complex.I • D.T.field j x : E)
      exact (neg_eq_iff_eq_neg.2 h7).symm
    rw [h6]
    exact (mdifferentiable_dc_field D.T w j).continuous.neg
  unfold scalPot scalV
  refine ((hcomp.continuous.mul (continuous_scal u.kahler)).add
    (continuous_const.mul (continuous_laplacian u.kahler (hcomp.of_le (by simp))))).add ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h2 i j).mul (h5 i j)

end KahlerTorus

end WeightedYTD
