/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import WeightedYTD.Derived.GeodesicEnvelopePompeiu

/-!
# The `∂bar`-equation near a point of `ℂ^n`

A smooth `∂bar`-closed form of type `(0, 1)` is `∂bar f` near a given point. The proof is the one of Dolbeault and
Grothendieck: the equation is solved in one variable after the other with the Cauchy transform of a cut-off.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open Complex (I)
open scoped ContDiff Convolution

namespace WeightedYTD

namespace GeoEnvelope

variable {n : ℕ}

/-- Twice the derivative `∂f / ∂(conj z_j)`. -/
def dbar (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  fderiv ℝ f z (Pi.single j 1) + I * fderiv ℝ f z (Pi.single j I)

private theorem contDiff_dbar {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    ContDiff ℝ ∞ (dbar f j) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))

private theorem dbar_congr {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (h : f =ᶠ[𝓝 z] g) (j : Fin n) :
    dbar f j z = dbar g j z := by
  rw [dbar, dbar, h.fderiv_eq]

private theorem dbar_zero (j : Fin n) (z : Fin n → ℂ) : dbar (fun _ => 0) j z = 0 := by
  simp [dbar]

private theorem dbar_sub {f g : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin n) (z : Fin n → ℂ) : dbar (fun z => f z - g z) j z = dbar f j z - dbar g j z := by
  simp only [dbar]
  rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp only [sub_apply]
  ring

private theorem dbar_add {f g : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin n) (z : Fin n → ℂ) : dbar (fun z => f z + g z) j z = dbar f j z + dbar g j z := by
  simp only [dbar]
  rw [fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp only [add_apply]
  ring

/-- The operators commute. -/
private theorem dbar_comm {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin n) (z : Fin n → ℂ) :
    dbar (dbar f i) j z = dbar (dbar f j) i z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h1 : ∀ (k : Fin n) (v : Fin n → ℂ), fderiv ℝ (dbar f k) z v =
      fderiv ℝ (fderiv ℝ f) z v (Pi.single k 1) + I * fderiv ℝ (fderiv ℝ f) z v (Pi.single k I) :=
    fun k v => by
      have h2 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k (1 : ℂ) : Fin n → ℂ) z)).add
        ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k I : Fin n → ℂ) z)).const_mul I)
      have h3 : fderiv ℝ (dbar f k) z = _ := h2.fderiv
      rw [h3]
      simp
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ f) z v w = fderiv ℝ (fderiv ℝ f) z w v :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq
  rw [dbar, dbar, h1, h1, h1, h1, hs (Pi.single j 1) (Pi.single i 1), hs (Pi.single j 1) (Pi.single i I),
    hs (Pi.single j I) (Pi.single i 1), hs (Pi.single j I) (Pi.single i I)]
  ring

/-! ### One variable -/

/-- The point with the `k`-th coordinate replaced. -/
private def upd (k : Fin n) : (Fin n → ℂ) × ℂ →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => if i = k then ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ else
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℂ)

private theorem upd_apply (k : Fin n) (q : (Fin n → ℂ) × ℂ) (i : Fin n) :
    upd k q i = if i = k then q.2 else q.1 i := by
  by_cases h : i = k <;> simp [upd, h]

private theorem upd_self (k : Fin n) (z : Fin n → ℂ) : upd k (z, z k) = z := by
  ext i
  rw [upd_apply]
  split_ifs with h
  · rw [h]
  · rfl

private theorem upd_single_self (k : Fin n) (c d : ℂ) : upd k (Pi.single k c, d) = Pi.single k d := by
  ext i
  rw [upd_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h]

private theorem upd_single_of_ne {j k : Fin n} (h : j ≠ k) (c : ℂ) :
    upd k (Pi.single j c, 0) = Pi.single j c := by
  ext i
  rw [upd_apply]
  by_cases hi : i = k
  · subst hi; simp [Pi.single_eq_of_ne h.symm]
  · simp [hi]

/-- The Cauchy transform in the `k`-th variable of a cut-off of `B` solves the equation in this variable and
keeps the equations `∂B / ∂(conj z_j) = 0`. -/
private theorem exists_solve {B : (Fin n → ℂ) → ℂ} (hB : ContDiff ℝ ∞ B) (k : Fin n) (c : ℂ) {r : ℝ}
    (hr : 0 < r) : ∃ T : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ T ∧
      (∀ z, z k ∈ Metric.ball c (r / 2) → dbar T k z = B z) ∧
      ∀ j ≠ k, ∀ z, (∀ a ∈ Metric.ball c r, dbar B j (upd k (z, a)) = 0) → dbar T j z = 0 := by
  let ψ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let χ : ℂ → ℂ := fun w => (ψ w : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hχ0 : ∀ w, w ∉ tsupport ψ → χ =ᶠ[𝓝 w] fun _ => 0 := fun w hw => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with x hx
    change ((ψ x : ℝ) : ℂ) = 0
    rw [hx]; simp
  let g : (Fin n → ℂ) → ℂ → ℂ := fun z w => χ w * B (upd k (z, w))
  have hg : ContDiff ℝ ∞ ↿g :=
    (hχ.comp contDiff_snd).mul (hB.comp (upd k).contDiff)
  have hK : IsCompact (tsupport ψ) := ψ.hasCompactSupport
  have hg0 : ∀ z w, w ∉ tsupport ψ → g z w = 0 := fun z w hw => by
    change χ w * _ = 0
    rw [(hχ0 w hw).self_of_nhds, zero_mul]
  let L := ContinuousLinearMap.mul ℝ ℂ
  let f : ℂ → ℂ := fun ζ => ζ⁻¹
  let T₀ : (Fin n → ℂ) → ℂ := fun z => (f ⋆[L, volume] g z) (z k)
  have hT₀ : ContDiff ℝ ∞ T₀ := by
    rw [← contDiffOn_univ]
    exact contDiffOn_convolution_right_with_param_comp L (v := fun z : Fin n → ℂ => z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).contDiff.contDiffOn isOpen_univ hK
      (fun z w _ hw => hg0 z w hw) locallyIntegrable_inv hg.contDiffOn
  -- the derivative of `g`
  have hgd : ∀ (z : Fin n → ℂ) (a : ℂ) (v : (Fin n → ℂ) × ℂ), fderiv ℝ ↿g (z, a) v =
      χ a * fderiv ℝ B (upd k (z, a)) (upd k v) + B (upd k (z, a)) * fderiv ℝ χ a v.2 := fun z a v => by
    have h1 : HasFDerivAt (fun q : (Fin n → ℂ) × ℂ => χ q.2) ((fderiv ℝ χ a).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ)) (z, a) :=
      HasFDerivAt.comp (z, a) (hχ.differentiable (by simp) a).hasFDerivAt hasFDerivAt_snd
    have h2 : HasFDerivAt (fun q : (Fin n → ℂ) × ℂ => B (upd k q))
        ((fderiv ℝ B (upd k (z, a))).comp (upd k)) (z, a) :=
      HasFDerivAt.comp (z, a) (hB.differentiable (by simp) _).hasFDerivAt (upd k).hasFDerivAt
    have h3 : fderiv ℝ ↿g (z, a) = _ := (h1.mul h2).fderiv
    rw [h3]
    simp
  have hdc : ∀ z, HasCompactSupport fun a => fderiv ℝ ↿g (z, a) := fun z =>
    HasCompactSupport.intro hK fun a ha => by
      have h1 : (↿g : (Fin n → ℂ) × ℂ → ℂ) =ᶠ[𝓝 (z, a)] fun _ => 0 := by
        have h2 : Tendsto (Prod.snd : (Fin n → ℂ) × ℂ → ℂ) (𝓝 (z, a)) (𝓝 a) := continuous_snd.tendsto _
        filter_upwards [h2.eventually (hχ0 a ha)] with q hq
        change χ q.2 * _ = 0
        rw [hq, zero_mul]
      rw [h1.fderiv_eq]
      simp
  have hdcont : ∀ z, Continuous fun a => fderiv ℝ ↿g (z, a) := fun z =>
    (hg.continuous_fderiv (by simp)).comp (by fun_prop)
  -- the derivative of `T₀`
  have hTd : ∀ (z v : Fin n → ℂ), fderiv ℝ T₀ z v =
      (f ⋆[L, volume] fun a => fderiv ℝ ↿g (z, a) (v, v k)) (z k) := fun z v => by
    have h1 := hasFDerivAt_convolution_right_with_param L (f := f) (μ := volume) (g := g) isOpen_univ hK
      (fun z w _ hw => hg0 z w hw) locallyIntegrable_inv (hg.of_le (by simp)).contDiffOn (z, z k)
      (mem_univ _)
    have h2 : HasFDerivAt (fun z : Fin n → ℂ => (z, z k))
        ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prod (ContinuousLinearMap.proj k)) z :=
      (hasFDerivAt_id z).prodMk (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).hasFDerivAt
    have h3 : HasFDerivAt T₀ _ z :=
      HasFDerivAt.comp (g := fun q : (Fin n → ℂ) × ℂ => (f ⋆[L, volume] g q.1) q.2) z h1 h2
    rw [h3.fderiv]
    exact convolution_precompR_apply L locallyIntegrable_inv (hdc z) (hdcont z) (z k) (v, v k)
  have hint : ∀ (z v : Fin n → ℂ) (x : ℂ),
      Integrable (fun ζ => ζ⁻¹ * fderiv ℝ ↿g (z, x - ζ) (v, v k)) volume := fun z v x => by
    have h1 : HasCompactSupport fun a => fderiv ℝ ↿g (z, a) (v, v k) :=
      (hdc z).comp_left (g := fun A : (Fin n → ℂ) × ℂ →L[ℝ] ℂ => A (v, v k)) (by simp)
    exact h1.convolutionExists_right L locallyIntegrable_inv
      ((hdcont z).clm_apply continuous_const) x
  have hTb : ∀ (j : Fin n) (z : Fin n → ℂ), dbar T₀ j z =
      ∫ ζ, ζ⁻¹ * (fderiv ℝ ↿g (z, z k - ζ) (Pi.single j 1, (Pi.single j 1 : Fin n → ℂ) k) +
        I * fderiv ℝ ↿g (z, z k - ζ) (Pi.single j I, (Pi.single j I : Fin n → ℂ) k)) := fun j z => by
    rw [dbar, hTd, hTd]
    simp only [convolution_def]
    change (∫ ζ, ζ⁻¹ * _) + I * (∫ ζ, ζ⁻¹ * _) = _
    rw [← integral_const_mul, ← integral_add (hint z _ _) ((hint z _ _).const_mul I)]
    congr 1 with ζ
    ring
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hTs : ∀ j z, dbar (fun z => (2 * Real.pi : ℂ)⁻¹ * T₀ z) j z = (2 * Real.pi : ℂ)⁻¹ * dbar T₀ j z :=
    fun j z => by
      have h1 := ((hT₀.differentiable (by simp) z).hasFDerivAt.const_mul (2 * Real.pi : ℂ)⁻¹).fderiv
      simp only [dbar]
      rw [h1]
      simp only [smul_apply, smul_eq_mul]
      ring
  refine ⟨fun z => (2 * Real.pi : ℂ)⁻¹ * T₀ z, contDiff_const.mul hT₀, fun z hz => ?_, fun j hj z hz => ?_⟩
  · -- the Cauchy–Pompeiu formula in the variable `z k`
    have hgz : ContDiff ℝ ∞ (g z) := hg.comp (contDiff_const.prodMk contDiff_id)
    have hgc : HasCompactSupport (g z) := HasCompactSupport.intro hK (hg0 z)
    have h1 : ∀ a d : ℂ, fderiv ℝ ↿g (z, a) (Pi.single k d, (Pi.single k d : Fin n → ℂ) k) =
        fderiv ℝ (g z) a d := fun a d => by
      have h2 : HasFDerivAt (fun a : ℂ => (z, a)) (ContinuousLinearMap.inr ℝ (Fin n → ℂ) ℂ) a :=
        hasFDerivAt_prodMk_right z a
      have h3 : HasFDerivAt (g z) _ a :=
        HasFDerivAt.comp a (hg.differentiable (by simp) (z, a)).hasFDerivAt h2
      rw [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hgd, hgd,
        Pi.single_eq_same, upd_single_self]
      have h4 : ((0 : Fin n → ℂ), d) = (Pi.single k 0, d) := by simp
      rw [h4, upd_single_self]
    have h5 := pompeiu hgc (hgz.of_le (by simp)) (z k)
    have h6 : χ (z k) = 1 := by
      change ((ψ (z k) : ℝ) : ℂ) = 1
      rw [ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
      simp
    rw [hTs, hTb]
    simp only [h1]
    rw [h5, inv_mul_cancel_left₀ hpi]
    change χ (z k) * B (upd k (z, z k)) = B z
    rw [h6, upd_self, one_mul]
  · rw [hTs, hTb]
    refine mul_eq_zero_of_right _ ((integral_congr_ae (Eventually.of_forall fun ζ => ?_)).trans
      (integral_zero ℂ ℂ))
    beta_reduce
    rw [hgd, hgd, Pi.single_eq_of_ne hj.symm, Pi.single_eq_of_ne hj.symm, upd_single_of_ne hj,
      upd_single_of_ne hj]
    simp only [map_zero, mul_zero, add_zero]
    by_cases ha : z k - ζ ∈ Metric.ball c r
    · have h1 := hz _ ha
      rw [dbar] at h1
      have h2 : ∀ x y s t : ℂ, x * (s * y + I * (s * t)) = x * s * (y + I * t) := fun _ _ _ _ => by ring
      rw [h2, h1, mul_zero]
    · have h1 : χ (z k - ζ) = 0 := by
        change ((ψ (z k - ζ) : ℝ) : ℂ) = 0
        rw [ψ.zero_of_le_dist (not_lt.1 ha)]
        simp
      rw [h1]
      ring

/-! ### All variables -/

private theorem exists_dbar_aux (z₀ : Fin n → ℂ) (m : ℕ) : ∀ B : Fin n → (Fin n → ℂ) → ℂ,
    (∀ j, ContDiff ℝ ∞ (B j)) → (∀ᶠ z in 𝓝 z₀, ∀ i j, dbar (B i) j z = dbar (B j) i z) →
    (∀ᶠ z in 𝓝 z₀, ∀ j : Fin n, m ≤ j → B j z = 0) →
    ∃ f : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ f ∧ ∀ᶠ z in 𝓝 z₀, ∀ j, dbar f j z = B j z := by
  induction m with
  | zero =>
    intro B _ _ h0
    refine ⟨fun _ => 0, contDiff_const, ?_⟩
    filter_upwards [h0] with z hz j
    rw [dbar_zero, hz j (Nat.zero_le _)]
  | succ m ih =>
    intro B hB hcl h0
    by_cases hm : m < n
    swap
    · exact ih B hB hcl (Eventually.of_forall fun z j hj => absurd (hj.trans_lt j.2) hm)
    let k : Fin n := ⟨m, hm⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hcl.and h0)
    obtain ⟨T, hT, hT1, hT2⟩ := exists_solve (hB k) k (z₀ k) hr
    -- the components after `k` do not depend on `conj z_j`
    have hz0 : ∀ j : Fin n, m + 1 ≤ j → ∀ z ∈ Metric.ball z₀ r, dbar (B k) j z = 0 := fun j hj z hz => by
      rw [(hball z hz).1 k j]
      have h1 : B j =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact (hball w hw).2 j hj
      rw [dbar_congr h1, dbar_zero]
    have hr2 : 0 < r / 2 := by positivity
    have hB' : ∀ j, ContDiff ℝ ∞ fun z => B j z - dbar T j z := fun j => (hB j).sub (contDiff_dbar hT j)
    obtain ⟨f, hf, hfB⟩ := ih (fun j z => B j z - dbar T j z) hB' (by
      filter_upwards [hcl] with z hz i j
      rw [dbar_sub (hB i) (contDiff_dbar hT i), dbar_sub (hB j) (contDiff_dbar hT j), hz i j,
        dbar_comm hT i j]) (by
      filter_upwards [Metric.ball_mem_nhds z₀ hr2] with z hz j hj
      have hzk : ∀ i, dist (z i) (z₀ i) < r / 2 := fun i => (dist_le_pi_dist z z₀ i).trans_lt hz
      rcases hj.eq_or_lt with h | h
      · have h1 : j = k := Fin.ext h.symm
        subst h1
        rw [hT1 z (hzk _), sub_self]
      · have h1 : j ≠ k := fun h2 => by
          rw [h2] at h
          exact lt_irrefl _ h
        have h2 : z ∈ Metric.ball z₀ r := Metric.ball_subset_ball (by linarith) hz
        rw [(hball z h2).2 j h, hT2 j h1 z fun a ha => hz0 j h _ ?_, sub_zero]
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        rw [upd_apply]
        split_ifs with hi
        · rw [hi]; exact ha
        · exact (hzk i).trans (by linarith))
    refine ⟨fun z => f z + T z, hf.add hT, ?_⟩
    filter_upwards [hfB] with z hz j
    rw [dbar_add hf hT, hz j, sub_add_cancel]

/-- **The local `∂bar`-lemma for forms of type `(0, 1)`.** -/
theorem exists_dbar (z₀ : Fin n → ℂ) {B : Fin n → (Fin n → ℂ) → ℂ} (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hcl : ∀ᶠ z in 𝓝 z₀, ∀ i j, dbar (B i) j z = dbar (B j) i z) :
    ∃ f : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ f ∧ ∀ᶠ z in 𝓝 z₀, ∀ j, dbar f j z = B j z :=
  exists_dbar_aux z₀ n B hB hcl (Eventually.of_forall fun _ j hj => absurd j.2 (not_lt.2 hj))

end GeoEnvelope

end WeightedYTD
