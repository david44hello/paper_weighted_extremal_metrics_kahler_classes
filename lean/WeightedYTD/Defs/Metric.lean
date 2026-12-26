/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Integration.ZeroDim

/-!
# The distance `d_1` on invariant Kähler potentials

The length of a smooth path `u_t` of invariant Kähler potentials is
`∫ V⁻¹ ∫ |∂_t u_t| ω_{u_t}^n dt`. The distance is the infimum of the lengths of piecewise smooth paths.
-/

@[expose] public section

noncomputable section

open Module TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

namespace KahlerTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {r : ℕ} (D : KahlerTorus E M r)

/-- A smooth path of invariant Kähler potentials, parametrized by `[0, 1]`. -/
structure SmoothPath (u w : D.Pot) where
  /-- The potential at time `t`. -/
  toFun : ℝ → SmoothFun E M
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => toFun p.1 p.2
  mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (D.form (toFun t)).IsKahlerForm E ∧ ∀ a x, toFun t (D.T.real a x) = toFun t x
  source : toFun 0 = u.1
  target : toFun 1 = w.1

/-- The length `∫₀¹ V⁻¹ ∫ |∂_t u_t| ω_{u_t}^n dt` of a smooth path. -/
def SmoothPath.length {D : KahlerTorus E M r} {u w : D.Pot} (γ : D.SmoothPath u w) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    D.vol⁻¹ * intPow (D.form (γ.toFun t)) fun x => |deriv (fun s => γ.toFun s x) t|

/-- `L` is the length of a piecewise smooth path from `u` to `w`. -/
inductive IsPathLength : D.Pot → D.Pot → ℝ → Prop
  | refl (u : D.Pot) : IsPathLength u u 0
  | step {u v w : D.Pot} {L : ℝ} (γ : D.SmoothPath u v) (h : IsPathLength v w L) :
      IsPathLength u w (γ.length + L)

/-- The distance `d_1`, the infimum of the lengths of piecewise smooth paths. -/
def d1 (u w : D.Pot) : ℝ := sInf {L | D.IsPathLength u w L}

variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- The top power of a Kähler form is nonnegative on positively oriented bases. -/
private theorem wedgePow_nonneg {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) (x : M)
    (b : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : b.orientation = (complexManifoldOrientation E M).orientationAt x) :
    0 ≤ (β.wedgePow (finrank ℂ E)).val x b := by
  have hnR : finrank ℝ E = 2 * finrank ℂ E := finrank_real_of_complex E
  have ho := hβ.tames.volumeOrientation_eq_complexManifoldOrientation (n := finrank ℂ E) rfl
  rw [finCongr_refl, Manifold.Orientation.reindex_refl] at ho
  rw [← ho] at hb
  have h := (hβ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
  rw [SmoothTwoForm.volumeForm_apply, _root_.smul_apply, smul_eq_mul] at h
  rw [SmoothForm.wedgePow_apply]
  exact ((mul_pos_iff_of_pos_left (by positivity)).mp h).le

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
/-- A compact manifold of dimension zero is finite. -/
private theorem finite_of_subsingleton [Subsingleton E] : Finite M := by
  have hd : DiscreteTopology M := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    have h : (chartAt E x).source = {x} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_chart_source E x, fun y hy => ?_⟩
      exact (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _)
    exact h ▸ (chartAt E x).open_source
  exact finite_of_compact_of_discrete

omit [T2Space M] in
/-- In dimension zero, a top form that is nonnegative on positively oriented bases has nonnegative
integral, if every point has such a basis. -/
private theorem integralTopForm_nonneg_zeroDim [Subsingleton E] {k : ℕ} (hk : k = 0)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin k)) {φ : RoughForm 𝓘(ℝ, E) M ℝ k}
    (hφ : ∀ x (c : Module.Basis (Fin k) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      c.orientation = o.orientationAt x → 0 ≤ φ x c)
    (ho : ∀ x, ∃ c : Module.Basis (Fin k) ℝ E, c.orientation = o.orientationAt x) :
    0 ≤ integralTopForm o φ := by
  subst hk
  have : Finite M := finite_of_subsingleton (E := E)
  have := Fintype.ofFinite M
  let b : Module.Basis (Fin 0) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (Module.finrank_zero_iff.mpr inferInstance)
  rw [integralTopForm_finite_zeroDim o b]
  refine Finset.sum_nonneg fun x _ => ?_
  obtain ⟨c, hc⟩ := ho x
  have hcb : c = b := Module.Basis.eq_of_apply_eq fun i => i.elim0
  rw [hcb] at hc
  have h := hφ x b hc
  have hs : Orientation.signBasis (o.orientationAt x) b = 1 := by
    rw [← hc]; exact Orientation.signBasis_orientation b
  rw [hs, Units.val_one, Int.cast_one, one_mul]
  convert h using 2

omit [T2Space M] in
/-- The integral of a nonnegative function against the top power of a Kähler form is
nonnegative. -/
private theorem intPow_nonneg {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) {f : M → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ intPow β f := by
  have hnn : ∀ x (c : Module.Basis (Fin (2 * finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      c.orientation = (complexManifoldOrientation E M).orientationAt x →
        0 ≤ (f x • (β.wedgePow (finrank ℂ E)).val x) c := fun x c hc => by
    rw [_root_.smul_apply, smul_eq_mul]
    exact mul_nonneg (hf x) (wedgePow_nonneg hβ x c hc)
  rcases Nat.eq_zero_or_pos (finrank ℂ E) with h | h
  · have : Subsingleton E := Module.finrank_zero_iff.mp h
    refine integralTopForm_nonneg_zeroDim (by omega) _ hnn fun x => ?_
    refine ⟨(Module.finBasis ℂ E).complexToReal.reindex (complexRealIndexEquiv _), ?_⟩
    rw [orientationAt_complexManifoldOrientation_eq_complexOrientation,
      Module.Basis.orientation_reindex]
    exact ((Module.finBasis ℂ E).complexOrientation_eq).symm
  · have : NeZero (2 * finrank ℂ E) := ⟨by omega⟩
    exact integralTopForm_nonneg _ hnn

theorem SmoothPath.length_nonneg {D : KahlerTorus E M r} {u w : D.Pot} (γ : D.SmoothPath u w) :
    0 ≤ γ.length :=
  intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (inv_nonneg.mpr (intPow_nonneg D.kahler fun _ => zero_le_one))
      (intPow_nonneg (γ.mem t ht).1 fun _ => abs_nonneg _)

omit [T2Space M] [CompactSpace M] in
private theorem form_convex (u w : SmoothFun E M) (t : ℝ) :
    D.form ((1 - t) • u + t • w) = (1 - t) • D.form u + t • D.form w := by
  simp only [form, addDdc, ddc, map_add, map_smul]
  module

/-- The straight path. -/
private def straight (u w : D.Pot) : D.SmoothPath u w where
  toFun t := (1 - t) • u.1 + t • w.1
  smooth := by
    have hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => u.1 p.2 :=
      u.1.contMDiff.comp contMDiff_snd
    have hw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => w.1 p.2 :=
      w.1.contMDiff.comp contMDiff_snd
    exact ((contMDiff_const.sub contMDiff_fst).mul hu).add (contMDiff_fst.mul hw)
  mem t ht := by
    refine ⟨?_, fun a x => ?_⟩
    · rw [form_convex]
      exact SmoothTwoForm.IsKahler.convex_combination (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t) u.kahler w.kahler
    · simp [u.invariant a x, w.invariant a x]
  source := by simp
  target := by simp

theorem exists_isPathLength (u w : D.Pot) : ∃ L, D.IsPathLength u w L :=
  ⟨_, .step (straight D u w) (.refl w)⟩

/-- The reversed path. -/
private def SmoothPath.reverse {D : KahlerTorus E M r} {u w : D.Pot} (γ : D.SmoothPath u w) :
    D.SmoothPath w u where
  toFun t := γ.toFun (1 - t)
  smooth := γ.smooth.comp (f := fun p : ℝ × M => ((1 - p.1, p.2) : ℝ × M))
    ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)
  mem t ht := γ.mem (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  source := by simpa using γ.target
  target := by simpa using γ.source

omit [T2Space M] [CompactSpace M] in
private theorem SmoothPath.length_reverse {D : KahlerTorus E M r} {u w : D.Pot}
    (γ : D.SmoothPath u w) : γ.reverse.length = γ.length := by
  let F : ℝ → ℝ := fun t =>
    D.vol⁻¹ * intPow (D.form (γ.toFun t)) fun x => |deriv (fun s => γ.toFun s x) t|
  have h : γ.reverse.length = ∫ t in (0 : ℝ)..1, F (1 - t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hd : ∀ x, deriv (fun s => γ.toFun (1 - s) x) t = -deriv (fun s => γ.toFun s x) (1 - t) :=
      fun x => deriv_comp_const_sub (f := fun s => γ.toFun s x) 1 t
    simp only [F, SmoothPath.reverse, hd, abs_neg]
  rw [h, intervalIntegral.integral_comp_sub_left F 1, sub_self, sub_zero]
  rfl

omit [T2Space M] [CompactSpace M] in
theorem IsPathLength.trans {D : KahlerTorus E M r} {u v w : D.Pot} {L L' : ℝ}
    (h : D.IsPathLength u v L) (h' : D.IsPathLength v w L') : D.IsPathLength u w (L + L') := by
  induction h with
  | refl => simpa using h'
  | step γ _ ih => rw [add_assoc]; exact .step γ (ih h')

omit [T2Space M] [CompactSpace M] in
private theorem IsPathLength.symm_aux {D : KahlerTorus E M r} {u w : D.Pot} {L : ℝ}
    (h : D.IsPathLength u w L) : D.IsPathLength w u L := by
  induction h with
  | refl => exact .refl _
  | step γ _ ih =>
    have h := ih.trans (.step γ.reverse (.refl _))
    rwa [γ.length_reverse, add_zero, add_comm] at h

theorem IsPathLength.symm {D : KahlerTorus E M r} {u w : D.Pot} {L : ℝ}
    (h : D.IsPathLength u w L) : D.IsPathLength w u L :=
  h.symm_aux

theorem IsPathLength.nonneg {D : KahlerTorus E M r} {u w : D.Pot} {L : ℝ}
    (h : D.IsPathLength u w L) : 0 ≤ L := by
  induction h with
  | refl => exact le_rfl
  | step γ _ ih => exact add_nonneg γ.length_nonneg ih

theorem bddBelow_isPathLength (u w : D.Pot) : BddBelow {L | D.IsPathLength u w L} :=
  ⟨0, fun _ h => h.nonneg⟩

/-- The space `(H^T, d_1)`. That different potentials have positive distance is a theorem of
Darvas, so the structure here is a pseudometric. -/
instance : PseudoMetricSpace D.Pot where
  dist := D.d1
  dist_self u := le_antisymm (csInf_le (D.bddBelow_isPathLength u u) (.refl u))
    (le_csInf ⟨0, .refl u⟩ fun _ h => h.nonneg)
  dist_comm u w := by
    change D.d1 u w = D.d1 w u
    unfold d1
    congr 1
    ext L
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  dist_triangle u v w := by
    change D.d1 u w ≤ D.d1 u v + D.d1 v w
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨L, hL, hL'⟩ := Real.lt_sInf_add_pos (s := {L | D.IsPathLength u v L})
      (D.exists_isPathLength u v) (half_pos hε)
    obtain ⟨K, hK, hK'⟩ := Real.lt_sInf_add_pos (s := {L | D.IsPathLength v w L})
      (D.exists_isPathLength v w) (half_pos hε)
    have h := csInf_le (D.bddBelow_isPathLength u w) (IsPathLength.trans hL hK)
    unfold d1
    linarith

theorem dist_eq_d1 (u w : D.Pot) : dist u w = D.d1 u w := rfl

end KahlerTorus

end WeightedYTD
