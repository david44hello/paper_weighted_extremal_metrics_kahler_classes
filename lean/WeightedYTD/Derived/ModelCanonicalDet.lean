/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Transvection.Basic
import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# The determinant of a map that is ramified along hyperplanes

If the functionals `e i` of a holomorphic map `P` are units times powers `l ^ (c i)` of one linear function `l`,
then `l * det (dP)` is divisible by the product of these functions. This is log canonicity of a simple normal
crossing pair in coordinates.
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace WeightedYTD

section Algebra

variable {V κ : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [DecidableEq κ]

/-- The map that multiplies the coordinate `e i` by `Z i` has the determinant `∏ Z i`. -/
private theorem mc_det_scale {e : κ → V →ₗ[ℂ] ℂ} {w : κ → V} (Z : κ → ℂ) (S : Finset κ)
    (h : ∀ i ∈ S, ∀ j ∈ S, e i (w j) = if i = j then 1 else 0) :
    LinearMap.det (LinearMap.id + ∑ i ∈ S, (e i).smulRight ((Z i - 1) • w i) : V →ₗ[ℂ] V) =
      ∏ i ∈ S, Z i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 : (LinearMap.id + ∑ i ∈ insert a S, (e i).smulRight ((Z i - 1) • w i) : V →ₗ[ℂ] V) =
        (LinearMap.id + ∑ i ∈ S, (e i).smulRight ((Z i - 1) • w i)) ∘ₗ
          LinearMap.transvection (e a) ((Z a - 1) • w a) := by
      ext v
      have h2 : ∀ i ∈ S, e i (w a) = 0 := fun i hi => by
        rw [h i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a S), if_neg]
        rintro rfl
        exact ha hi
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.comp_apply, LinearMap.transvection.apply, Finset.sum_insert ha]
      rw [add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_add, map_smul, map_smul, h2 i hi]
      simp
    rw [h1, LinearMap.det_comp, ih fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj), LinearMap.transvection.det, Finset.prod_insert ha, map_smul,
      h a (Finset.mem_insert_self a S) a (Finset.mem_insert_self a S)]
    simp [mul_comm]

/-- The algebraic identity: when the coordinates `e i` of `L ∘ T` are divisible by `Z i`, where `T` multiplies
the coordinate `l` by `t`, then `t * det L` is divisible by `∏ Z i`. -/
private theorem mc_det_eq {e : κ → V →ₗ[ℂ] ℂ} {w : κ → V} {Z : κ → ℂ} {S : Finset κ}
    (h : ∀ i ∈ S, ∀ j ∈ S, e i (w j) = if i = j then 1 else 0) {L T : V →ₗ[ℂ] V} {l : V →ₗ[ℂ] ℂ} {w₀ : V}
    {t : ℂ} (hw : l w₀ = 1) (hT : ∀ v, T v = v + ((t - 1) * l v) • w₀) {β : κ → V →ₗ[ℂ] ℂ}
    (hβ : ∀ i ∈ S, ∀ v, e i (L (T v)) = Z i * β i v) :
    LinearMap.det L * t =
      LinearMap.det (L ∘ₗ T + ∑ i ∈ S, (β i - e i ∘ₗ L ∘ₗ T).smulRight (w i)) * ∏ i ∈ S, Z i := by
  have hT' : T = LinearMap.transvection l ((t - 1) • w₀) := by
    ext v
    rw [hT, LinearMap.transvection.apply, smul_smul, mul_comm (l v)]
  have hdet : LinearMap.det T = t := by
    rw [hT', LinearMap.transvection.det, map_smul, hw]
    simp
  have hN : ∀ v, ∀ j ∈ S, e j ((L ∘ₗ T + ∑ i ∈ S, (β i - e i ∘ₗ L ∘ₗ T).smulRight (w i)) v) = β j v := by
    intro v j hj
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, map_add, map_sum, map_smul]
    rw [Finset.sum_eq_single j]
    · rw [h j hj j hj]
      simp
    · intro i hi hij
      rw [h j hj i hi, if_neg (Ne.symm hij), smul_zero]
    · exact fun h' => absurd hj h'
  have hfac : L ∘ₗ T = (LinearMap.id + ∑ i ∈ S, (e i).smulRight ((Z i - 1) • w i)) ∘ₗ
      (L ∘ₗ T + ∑ i ∈ S, (β i - e i ∘ₗ L ∘ₗ T).smulRight (w i)) := by
    ext v
    rw [LinearMap.comp_apply (LinearMap.id + _), LinearMap.add_apply LinearMap.id, LinearMap.id_apply,
      LinearMap.sum_apply]
    have h1 : ∑ i ∈ S, ((e i).smulRight ((Z i - 1) • w i))
        ((L ∘ₗ T + ∑ i ∈ S, (β i - e i ∘ₗ L ∘ₗ T).smulRight (w i)) v) =
          ∑ i ∈ S, (β i v * (Z i - 1)) • w i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [LinearMap.smulRight_apply, hN v i hi, smul_smul]
    rw [h1]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearMap.sub_apply]
    rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro i hi
    rw [hβ i hi, ← add_smul]
    ring_nf
    simp
  have h2 := congrArg LinearMap.det hfac
  rw [LinearMap.det_comp, LinearMap.det_comp, hdet, mc_det_scale Z S h] at h2
  rw [h2, mul_comm]

end Algebra

section Calculus

variable {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The derivative of a unit times a power of a linear function, in the direction that is stretched. -/
private theorem mc_deriv_monomial {f U : V → ℂ} {l : V →L[ℂ] ℂ} {x₀ x : V} {c : ℕ} {f' : V →L[ℂ] ℂ}
    (hf : HasFDerivAt f f' x) (hU : DifferentiableAt ℂ U x) (hU0 : U x ≠ 0)
    (h : f =ᶠ[𝓝 x] fun z => U z * l (z - x₀) ^ c) {v v' : V} (hv : l v' = l (x - x₀) * l v) :
    f' v' = f x * ((U x)⁻¹ * fderiv ℂ U x v' + c * l v) := by
  have h1 : HasFDerivAt (fun z => l (z - x₀)) l x := l.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  have h2 := (hU.hasFDerivAt.mul (h1.pow c)).congr_of_eventuallyEq h
  rw [hf.unique h2, h.self_of_nhds]
  change U x * ((c • l (x - x₀) ^ (c - 1)) * l v') + l (x - x₀) ^ c * fderiv ℂ U x v' = _
  rw [hv, nsmul_eq_mul]
  rcases c with - | c
  · simp
    field_simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

/-- **Log canonicity in coordinates.** The function `l * det (dP)` is divisible by the product of the functions
`e i ∘ P`, when each of these is a unit times a power of `l`. -/
theorem isBigO_det_fderiv_mul {P : V → V} {x₀ y₀ : V} (hP : ContDiffAt ℂ ∞ P x₀) (S : Finset κ)
    {e : κ → V →L[ℂ] ℂ} {w : κ → V} (he : ∀ i ∈ S, e i (w i) = 1) (he' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e i (w j) = 0)
    {l : V →L[ℂ] ℂ} {w₀ : V} (hw : l w₀ = 1) {U : κ → V → ℂ} (hU : ∀ i ∈ S, ContDiffAt ℂ ∞ (U i) x₀)
    (hU0 : ∀ i ∈ S, U i x₀ ≠ 0) {c : κ → ℕ}
    (h : ∀ i ∈ S, ∀ᶠ x in 𝓝 x₀, e i (P x - y₀) = U i x * l (x - x₀) ^ c i) :
    (fun x => (fderiv ℂ P x).det * l (x - x₀)) =O[𝓝 x₀] fun x => ∏ i ∈ S, e i (P x - y₀) := by
  classical
  let T : V → V →L[ℂ] V := fun x =>
    ContinuousLinearMap.id ℂ V + (l (x - x₀) - 1) • (ContinuousLinearMap.toSpanSingleton ℂ w₀).comp l
  let β : κ → V → V →L[ℂ] ℂ := fun i x =>
    (U i x)⁻¹ • (fderiv ℂ (U i) x).comp (T x) + (c i : ℂ) • l
  let N : V → V →L[ℂ] V := fun x => (fderiv ℂ P x).comp (T x) +
    ∑ i ∈ S, (ContinuousLinearMap.toSpanSingleton ℂ (w i)).comp
      (β i x - (e i).comp ((fderiv ℂ P x).comp (T x)))
  have hTv : ∀ x v, T x v = v + ((l (x - x₀) - 1) * l v) • w₀ := fun x v => by
    simp [T, smul_smul]
  have hTc : ContinuousAt T x₀ := by
    have h1 : ContinuousAt (fun x => l (x - x₀) - 1) x₀ := by fun_prop
    exact continuousAt_const.add (h1.smul continuousAt_const)
  have hdP : ContinuousAt (fderiv ℂ P) x₀ := (hP.fderiv_right (m := 0) (by simp)).continuousAt
  have hLT : ContinuousAt (fun x => (fderiv ℂ P x).comp (T x)) x₀ := hdP.clm_comp hTc
  have hN : ContinuousAt N x₀ := by
    refine hLT.add (tendsto_finsetSum _ fun i hi => ?_)
    have h1 : ContinuousAt (β i) x₀ := by
      have h2 : ContinuousAt (fderiv ℂ (U i)) x₀ := ((hU i hi).fderiv_right (m := 0) (by simp)).continuousAt
      exact (((hU i hi).continuousAt.inv₀ (hU0 i hi)).smul (h2.clm_comp hTc)).add continuousAt_const
    exact ContinuousAt.clm_comp continuousAt_const (h1.sub (ContinuousAt.clm_comp continuousAt_const hLT))
  have hdet : ContinuousAt (fun x => (N x).det) x₀ :=
    ContinuousAt.comp (g := fun A : V →L[ℂ] V => LinearMap.det (A : V →ₗ[ℂ] V))
      (ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := V) (r := 0)).continuous.continuousAt hN
  have key : ∀ᶠ x in 𝓝 x₀, (fderiv ℂ P x).det * l (x - x₀) = (N x).det * ∏ i ∈ S, e i (P x - y₀) := by
    have hPd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ P x :=
      ((hP.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
    have hUd : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ S, DifferentiableAt ℂ (U i) x ∧ U i x ≠ 0 :=
      (Finset.eventually_all S).2 fun i hi => ((((hU i hi).of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx =>
        hx.differentiableAt (by simp)).and ((hU i hi).continuousAt.eventually_ne (hU0 i hi))
    have hh : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ S, (fun x => e i (P x - y₀)) =ᶠ[𝓝 x] fun x => U i x * l (x - x₀) ^ c i :=
      (Finset.eventually_all S).2 fun i hi => (h i hi).eventually_nhds
    filter_upwards [hPd, hUd, hh] with x h1 h2 h3
    have h4 := mc_det_eq (S := S) (e := fun i => (e i : V →ₗ[ℂ] ℂ)) (w := w)
      (Z := fun i => e i (P x - y₀)) (L := (fderiv ℂ P x : V →ₗ[ℂ] V)) (T := (T x : V →ₗ[ℂ] V))
      (l := (l : V →ₗ[ℂ] ℂ)) (w₀ := w₀) (t := l (x - x₀)) (β := fun i => (β i x : V →ₗ[ℂ] ℂ))
      (fun i hi j hj => by
        by_cases hij : i = j
        · subst hij
          simpa using he i hi
        · rw [if_neg hij]
          exact he' i hi j hj hij) hw (hTv x) (fun i hi v => by
        have h5 : HasFDerivAt (fun x => e i (P x - y₀)) ((e i).comp (fderiv ℂ P x)) x :=
          (e i).hasFDerivAt.comp x (h1.hasFDerivAt.sub_const y₀)
        have h6 := mc_deriv_monomial h5 (h2 i hi).1 (h2 i hi).2 (h3 i hi) (v := v) (v' := T x v) (by
          rw [hTv, map_add, map_smul, hw, smul_eq_mul]
          ring)
        exact h6)
    refine Eq.trans h4 ?_
    congr 1
    change LinearMap.det _ = LinearMap.det _
    congr 1
    ext v
    simp [N, sub_smul]
  refine ((hdet.isBigO_one ℂ).mul (isBigO_refl (fun x => ∏ i ∈ S, e i (P x - y₀)) (𝓝 x₀))).congr' ?_ ?_
  · filter_upwards [key] with x hx using hx.symm
  · exact Eventually.of_forall fun x => one_mul _

end Calculus

end WeightedYTD
