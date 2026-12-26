/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Derived.SemistableLevi
import all WeightedYTD.Proofs.WeightedSlope
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import WeightedYTD.Library.TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The form `dd^c` on a complex line

On the pair `(w, i w)` the form `dd^c u` is a Laplacian of `u` in a chart. So a factor from below is a constant
for the kernel of the differential, and `dd^c` of the logarithm of a relative embedding is positive there.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD.SemistableDdc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℂ, F') ∞ N']

/-- The form `dd^c u` on a complex line is a Laplacian in the preferred chart. -/
theorem ddc_line (u : SmoothFun F N) (x : N) (w : F) :
    (ddc u).eval₂ x w (Complex.I • w : F) = (2 * Real.pi)⁻¹ *
      (fderiv ℝ (fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, F) x).symm)) (extChartAt 𝓘(ℝ, F) x x) w w +
        fderiv ℝ (fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, F) x).symm)) (extChartAt 𝓘(ℝ, F) x x)
          (Complex.I • w) (Complex.I • w)) := by
  have h := realIDelDelBar_inChartAt u x (mem_extChartAt_target x) w (Complex.I • w)
  rw [RoughForm.inChartAt_extChartAt_self, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
  rw [ddc_eval]
  refine (congrArg (Real.pi⁻¹ * ·)
    ((SmoothBundleForm.eval₂_apply (realIDelDelBar F u) x w (Complex.I • w : F)).trans h)).trans ?_
  rw [mul_inv]
  ring

theorem ddc_sum_eval {ι : Type*} (s : Finset ι) (u : ι → SmoothFun F N) (x : N) (a b : F) :
    (ddc (∑ i ∈ s, u i)).eval₂ x a b = ∑ i ∈ s, (ddc (u i)).eval₂ x a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ddc_zero_eval x a b
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ddc_add_eval, ih]

/-- On the kernel of the differential a factor from below is a constant for `dd^c`. -/
theorem ddc_comp_mul {f : N → N'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F') ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f) (ψ : SmoothFun F' N') (H : SmoothFun F N) (z : N) (w : F)
    (hw : (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F') f z w : F') = 0) :
    (ddc (ψ.comp ⟨f, hfR⟩ * H : SmoothFun F N)).eval₂ z w (Complex.I • w : F) =
      ψ (f z) * (ddc H).eval₂ z w (Complex.I • w : F) := by
  have hw1 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f z w : F') = 0 :=
    ((hf.mdifferentiableAt (by simp)).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ w).trans hw
  have hw2 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f z (Complex.I • w : F) : F') = 0 := by
    refine (mfderiv_smul_I hf z w).trans ((congrArg (fun v : F' => Complex.I • v) hw1).trans ?_)
    exact smul_zero (A := F') Complex.I
  let χ : SmoothFun F N := ψ.comp ⟨f, hfR⟩
  have hd : ∀ v : F, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f z v : F') = 0 →
      fderiv ℝ (χ ∘ (extChartAt 𝓘(ℝ, F) z).symm) (extChartAt 𝓘(ℝ, F) z z) v = 0 := fun v hv => by
    have h1 := DFunLike.congr_fun
      (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := 𝓘(ℝ, F)) (f := χ) (x := z)) v
    refine h1.symm.trans ?_
    refine (mvfderiv_comp_apply z (ψ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)) v).trans ?_
    exact (congrArg (fun a : F' => mvfderiv 𝓘(ℝ, F') ψ (f z) a) hv).trans (map_zero _)
  have h3 : (ddc χ).eval₂ z w (Complex.I • w : F) = 0 := by
    refine (ddc_comp hf hfR ψ z w (Complex.I • w : F)).trans ?_
    refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans ?_
    exact ((ddc ψ).val (f z)).map_coord_zero 0 hw1
  have hz : (extChartAt 𝓘(ℝ, F) z).symm (extChartAt 𝓘(ℝ, F) z z) = z := extChartAt_to_inv z
  have hcd : ∀ u : SmoothFun F N,
      ContDiffAt ℝ 2 (u ∘ (extChartAt 𝓘(ℝ, F) z).symm) (extChartAt 𝓘(ℝ, F) z z) := fun u =>
    (contDiffAt_inChart u z (mem_extChartAt_target z)).of_le (by simp)
  have hmul : ((χ * H : SmoothFun F N) : N → ℝ) ∘ (extChartAt 𝓘(ℝ, F) z).symm = fun x =>
      (χ ∘ (extChartAt 𝓘(ℝ, F) z).symm) x * (H ∘ (extChartAt 𝓘(ℝ, F) z).symm) x := rfl
  change (ddc (χ * H)).eval₂ z w (Complex.I • w : F) = χ z * _
  rw [ddc_line, hmul, SemistableLevi.second_mul (hcd χ) (hcd H), SemistableLevi.second_mul (hcd χ) (hcd H),
    hd w hw1, hd (Complex.I • w) hw2, ddc_line H]
  rw [ddc_line] at h3
  have h4 : ∀ u : SmoothFun F N, (u ∘ (extChartAt 𝓘(ℝ, F) z).symm) (extChartAt 𝓘(ℝ, F) z z) = u z :=
    fun u => congrArg u hz
  rw [h4, h4]
  linear_combination H z * h3

/-- Near a point where one of the holomorphic functions `u j` is not zero, half of the logarithm of
`∑ ‖u j‖²` is smooth. -/
theorem exists_log_sum [FiniteDimensional ℂ F] [T2Space N] [CompactSpace N] {m : ℕ} (u : Fin m → N → ℂ)
    (z : N) (hu : ∀ j, ∀ᶠ p in 𝓝 z, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (u j) p) (j₀ : Fin m)
    (h0 : u j₀ z ≠ 0) :
    ∃ H : SmoothFun F N, (fun p => 2⁻¹ * Real.log (∑ j, ‖u j p‖ ^ 2)) =ᶠ[𝓝 z] H := by
  refine exists_smoothFun_eq ?_
  filter_upwards [eventually_all.2 hu, (hu j₀).self_of_nhds.continuousAt.eventually_ne h0] with p hp hp0
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) ∞ (fun p j => u j p) p :=
    contMDiffAt_pi_space.2 fun j => by
      simpa only [modelWithCornersSelf_restrictScalars] using (hp j).restrictScalars ℝ
  have h2 : ContDiffAt ℝ ∞ (fun a : Fin m → ℂ => 2⁻¹ * Real.log (∑ j, ‖a j‖ ^ 2)) fun j => u j p := by
    refine contDiffAt_const.mul (ContDiffAt.log (ContDiffAt.sum fun j _ => ?_) ?_)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j).contDiff.norm_sq ℝ).contDiffAt
    · refine (Finset.sum_pos' (fun j _ => by positivity) ⟨j₀, Finset.mem_univ _, ?_⟩).ne'
      have := norm_pos_iff.2 hp0
      positivity
  exact ContMDiffAt.comp p (g := fun a : Fin m → ℂ => 2⁻¹ * Real.log (∑ j, ‖a j‖ ^ 2))
    (f := fun p j => u j p) h2.contMDiffAt h1

/-- The form `dd^c` of half of the logarithm of `∑ ‖u j‖²` is positive on a complex line on which one of the
quotients `u j / u j₀` has a derivative that is not zero. -/
theorem ddc_log_pos {m : ℕ} (u : Fin m → N → ℂ) (z : N)
    (hu : ∀ j, ∀ᶠ p in 𝓝 z, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (u j) p) (j₀ : Fin m) (h0 : u j₀ z ≠ 0)
    (H : SmoothFun F N) (hH : (fun p => 2⁻¹ * Real.log (∑ j, ‖u j p‖ ^ 2)) =ᶠ[𝓝 z] H) (w : F)
    (hw : ∃ j, (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, ℂ) (fun p => u j p / u j₀ p) z w : ℂ) ≠ 0) :
    0 < (ddc H).eval₂ z w (Complex.I • w : F) := by
  let κ : F → N := (extChartAt 𝓘(ℂ, F) z).symm
  let x₀ : F := extChartAt 𝓘(ℂ, F) z z
  have hκ : ((extChartAt 𝓘(ℝ, F) z).symm : F → N) = κ := by ext; simp [κ]
  have hx₀ : extChartAt 𝓘(ℝ, F) z z = x₀ := by simp [x₀]
  have hκz : κ x₀ = z := extChartAt_to_inv z
  have hκc : Tendsto κ (𝓝 x₀) (𝓝 z) := by
    have h3 := (continuousAt_extChartAt_symm (I := 𝓘(ℂ, F)) z).tendsto
    rwa [extChartAt_to_inv] at h3
  let Φ : F → EuclideanSpace ℂ (Fin m) := fun x => WithLp.toLp 2 fun j => u j (κ x)
  have hΦ : ContDiffAt ℂ 2 Φ x₀ := contDiffAt_euclidean.2 fun j =>
    ((hu j).self_of_nhds.contDiffAt_comp_extChartAt_symm).of_le (by simp)
  have hΦ0 : Φ x₀ ≠ 0 := fun h => h0 (by
    have h1 : Φ x₀ j₀ = 0 := by rw [h]; rfl
    rwa [show Φ x₀ j₀ = u j₀ (κ x₀) from rfl, hκz] at h1)
  have hcomp : ∀ j, HasFDerivAt (fun x => u j (κ x))
      ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).comp (fderiv ℂ Φ x₀)) x₀ := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).hasFDerivAt.comp x₀
      (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hmul : ∀ r : ℂ, fderiv ℂ Φ x₀ w ≠ r • Φ x₀ := fun r hr => by
    obtain ⟨j, hj⟩ := hw
    refine hj ?_
    have h1 : (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, ℂ) (fun p => u j p / u j₀ p) z w : ℂ) =
        fderiv ℂ ((fun p => u j p / u j₀ p) ∘ κ) x₀ w :=
      DFunLike.congr_fun (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := 𝓘(ℂ, F))
        (f := fun p => u j p / u j₀ p) (x := z)) w
    refine h1.trans ?_
    -- the derivative of the quotient along the line
    have hl : HasDerivAt (fun t : ℂ => x₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add x₀
    have hx : x₀ + (0 : ℂ) • w = x₀ := by simp
    have h2 : ∀ i, HasDerivAt (fun t : ℂ => u i (κ (x₀ + t • w))) (r * u i z) 0 := fun i => by
      have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) (f := fun t : ℂ => x₀ + t • w)
        (l := fun x => u i (κ x)) (by rw [hx]; exact hcomp i) hl
      refine h3.congr_deriv ?_
      have h4 : (fderiv ℂ Φ x₀ w) i = (r • Φ x₀) i := by rw [hr]
      refine h4.trans ?_
      change r * u i (κ x₀) = _
      rw [hκz]
    have h0' : u j₀ (κ (x₀ + (0 : ℂ) • w)) ≠ 0 := by rwa [hx, hκz]
    have h5 := (h2 j).div (h2 j₀) h0'
    have hdiff : DifferentiableAt ℂ ((fun p => u j p / u j₀ p) ∘ κ) (x₀ + (0 : ℂ) • w) := by
      rw [hx]
      have h8 : u j₀ (κ x₀) ≠ 0 := by rwa [hκz]
      have h10 : DifferentiableAt ℂ (fun x => u j (κ x) * (u j₀ (κ x))⁻¹) x₀ :=
        (hcomp j).differentiableAt.fun_mul
          ((differentiableAt_inv h8).comp x₀ (hcomp j₀).differentiableAt)
      exact h10.congr_of_eventuallyEq (Eventually.of_forall fun x => div_eq_mul_inv _ _)
    have h6 := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hl
    have h7 := h6.unique h5
    rw [hx, hκz] at h7
    have h9 : (r * u j z * u j₀ z - u j z * (r * u j₀ z)) / u j₀ z ^ 2 = 0 := by ring
    exact h7.trans h9
  have hev : (H : N → ℝ) ∘ κ =ᶠ[𝓝 x₀] fun x => 2⁻¹ * Real.log (‖Φ x‖ ^ 2) := by
    filter_upwards [hκc.eventually hH] with x hx
    rw [EuclideanSpace.norm_sq_eq]
    exact hx.symm
  rw [ddc_line, hκ, hx₀, hev.fderiv.fderiv_eq]
  have h9 := SemistableLevi.levi_log_pos hΦ hΦ0 w hmul
  have h10 := Real.pi_pos
  positivity

end WeightedYTD.SemistableDdc
