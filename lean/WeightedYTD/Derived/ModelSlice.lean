/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.ModelAnalytic
import all WeightedYTD.Derived.PrincipalOrder

/-!
# Holomorphic maps that are injective off a hyperplane

A holomorphic map between manifolds of the same dimension that is injective off a hyperplane and immersive on it is a
local isomorphism.
-/

@[expose] public section

noncomputable section

open Module Filter Topology Asymptotics

namespace WeightedYTD.ModelAnalytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A quotient of powers of a coordinate is a power of the coordinate times a unit. -/
private theorem exists_power_factor [FiniteDimensional ℂ V] {f U : V → ℂ} {l : V →L[ℂ] ℂ} {v₀ w : V}
    (hf : AnalyticAt ℂ f v₀) (hU : AnalyticAt ℂ U v₀) (hw : l w = 1) (hl : l v₀ = 0) {m m' : ℕ} (hm : 0 < m)
    (hU0 : U v₀ ≠ 0) (hfac : ∀ᶠ v in 𝓝 v₀, f v ^ m = U v * l v ^ m') :
    ∃ (c : ℕ) (G : V → ℂ), m * c = m' ∧ AnalyticAt ℂ G v₀ ∧ G v₀ ≠ 0 ∧ ∀ᶠ v in 𝓝 v₀, f v = l v ^ c * G v := by
  have hline : Tendsto (fun t : ℂ => v₀ + t • w) (𝓝 0) (𝓝 v₀) := by
    have h1 : Continuous fun t : ℂ => v₀ + t • w := by fun_prop
    simpa using h1.tendsto 0
  have hlt : ∀ t : ℂ, l (v₀ + t • w) = t := fun t => by simp [hl, hw]
  have hγ : AnalyticAt ℂ (fun t : ℂ => v₀ + t • w) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hφ : AnalyticAt ℂ (fun t : ℂ => f (v₀ + t • w)) 0 := AnalyticAt.comp (g := f) (by simpa using hf) hγ
  have hu : AnalyticAt ℂ (fun t : ℂ => U (v₀ + t • w)) 0 := AnalyticAt.comp (g := U) (by simpa using hU) hγ
  obtain ⟨c, hc⟩ : ∃ c : ℕ, m * c = m' := by
    have h1 : analyticOrderAt ((fun t : ℂ => f (v₀ + t • w)) ^ m) 0 =
        analyticOrderAt ((fun t : ℂ => U (v₀ + t • w)) * (fun t : ℂ => t) ^ m') 0 := by
      refine analyticOrderAt_congr ?_
      filter_upwards [hline.eventually hfac] with t ht
      simpa [hlt] using ht
    have h2 : analyticOrderAt (fun t : ℂ => U (v₀ + t • w)) 0 = 0 :=
      hu.analyticOrderAt_eq_zero.2 (by simpa using hU0)
    have h3 : analyticOrderAt (fun t : ℂ => t) 0 = 1 := analyticOrderAt_id
    have hid : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
    rw [analyticOrderAt_pow hφ, analyticOrderAt_mul hu (hid.pow m'), h2,
      analyticOrderAt_pow hid, h3, zero_add] at h1
    generalize analyticOrderAt (fun t : ℂ => f (v₀ + t • w)) 0 = N at h1
    induction N using ENat.recTopCoe with
    | top =>
      rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, ENat.mul_top (by exact_mod_cast hm.ne')] at h1
      exact absurd h1.symm (ENat.coe_ne_top _)
    | coe c =>
      refine ⟨c, ?_⟩
      rw [nsmul_eq_mul, nsmul_eq_mul, mul_one] at h1
      exact_mod_cast h1
  have hO : f =O[𝓝 v₀] fun v => l v ^ c := by
    refine IsBigO.of_bound (‖U v₀‖ + 1) ?_
    filter_upwards [hfac, hU.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖U v₀‖))] with v h1 h2
    refine le_of_pow_le_pow_left₀ hm.ne' (by positivity) ?_
    rw [← norm_pow, h1, norm_mul, mul_pow, norm_pow, norm_pow, ← hc, ← pow_mul, mul_comm c m]
    refine mul_le_mul_of_nonneg_right (h2.le.trans (le_self_pow₀ ?_ hm.ne')) (by positivity)
    linarith [norm_nonneg (U v₀)]
  obtain ⟨G, hG, hfG⟩ := exists_pow_division hw hl c hf hO
  refine ⟨c, G, hc, hG, fun hG0 => ?_, hfG⟩
  have h1 : Tendsto (fun t : ℂ => G (v₀ + t • w) ^ m) (𝓝[≠] 0) (𝓝 (G v₀ ^ m)) :=
    ((hG.continuousAt.tendsto.comp hline).pow m).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℂ => U (v₀ + t • w)) (𝓝[≠] 0) (𝓝 (U v₀)) :=
    (hU.continuousAt.tendsto.comp hline).mono_left nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique_of_eventuallyEq h1 h2 (by
    filter_upwards [(hline.eventually (hfac.and hfG)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t h4 h5
    have h5' : t ≠ 0 := h5
    obtain ⟨h6, h7⟩ := h4
    rw [h7, hlt, mul_pow, ← pow_mul, mul_comm c m, hc, mul_comm] at h6
    exact mul_right_cancel₀ (pow_ne_zero _ h5') h6)
  rw [hG0, zero_pow hm.ne'] at h3
  exact hU0 h3.symm

/-- Let `P` be a holomorphic map that maps the hyperplane `l = 0` to the hyperplane `μ = 0`, with an injective
derivative on the hyperplane, and that is injective off it. Then `P` has a bijective derivative. -/
theorem bijective_of_slice [FiniteDimensional ℂ V] {P : V → V} {l μ : V →L[ℂ] ℂ} {v₀ w e : V} {U : V → ℂ}
    (hP : AnalyticAt ℂ P v₀) (hU : AnalyticAt ℂ U v₀) (hw : l w = 1) (he : μ e = 1) (hl : l v₀ = 0) {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m') (hU0 : U v₀ ≠ 0) (hfac : ∀ᶠ v in 𝓝 v₀, μ (P v) ^ m = U v * l v ^ m')
    (hinj : ∃ O ∈ 𝓝 v₀, ∀ v ∈ O, ∀ v' ∈ O, l v ≠ 0 → l v' ≠ 0 → P v = P v' → v = v')
    (hker : ∀ ξ, l ξ = 0 → fderiv ℂ P v₀ ξ = 0 → ξ = 0) :
    Function.Bijective (fderiv ℂ P v₀) ∧ m = m' := by
  have hf : AnalyticAt ℂ (fun v => μ (P v)) v₀ := (μ.analyticAt _).comp hP
  obtain ⟨c, G, hc, hG, hG0, hfG⟩ := exists_power_factor hf hU hw hl hm hU0 hfac
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  have hPd := hP.differentiableAt.hasFDerivAt
  have hbij : ∀ {T : V →L[ℂ] V}, (∀ ξ, T ξ = 0 → ξ = 0) → Function.Bijective T := fun {T} hT => by
    have h1 : Function.Injective (T : V →ₗ[ℂ] V) := (injective_iff_map_eq_zero _).2 hT
    exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩
  -- the derivative of `μ ∘ P`
  have hder : HasFDerivAt (fun v => l v ^ c * G v) (μ.comp (fderiv ℂ P v₀)) v₀ :=
    (μ.hasFDerivAt.comp v₀ hPd).congr_of_eventuallyEq (hfG.mono fun v hv => hv.symm)
  have hder' := (l.hasFDerivAt (x := v₀)).pow c |>.mul hG.differentiableAt.hasFDerivAt
  have hd : ∀ ξ, μ (fderiv ℂ P v₀ ξ) = G v₀ * (c * l v₀ ^ (c - 1) * l ξ) := fun ξ => by
    have h1 := congrArg (fun T : V →L[ℂ] ℂ => T ξ) (hder.unique hder')
    simpa [hl, hc0, mul_assoc, mul_comm, mul_left_comm] using h1
  rcases Nat.lt_or_ge 1 c with hc1 | hc1
  swap
  · have hc1' : c = 1 := by omega
    subst hc1'
    refine ⟨hbij fun ξ hξ => hker ξ ?_ hξ, by omega⟩
    have h1 := hd ξ
    rw [hξ, map_zero] at h1
    simpa [hG0] using h1.symm
  -- a root of the unit
  exfalso
  let ρ : V → ℂ := fun v => Complex.exp (Complex.log (G v / G v₀) / c)
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have hρ : AnalyticAt ℂ ρ v₀ := by
    have h1 : AnalyticAt ℂ (fun v => G v / G v₀) v₀ := hG.div analyticAt_const hG0
    exact ((h1.clog (by rw [div_self hG0]; exact Complex.one_mem_slitPlane)).div analyticAt_const hcC).cexp'
  have hρ0 : ρ v₀ = 1 := by simp [ρ, hG0]
  have hρc : ∀ᶠ v in 𝓝 v₀, G v = G v₀ * ρ v ^ c := by
    filter_upwards [hG.continuousAt.eventually_ne hG0] with v hv
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hcC, Complex.exp_log (div_ne_zero hv hG0),
      mul_div_cancel₀ _ hG0]
  let q : V → ℂ := fun v => l v * ρ v
  have hq0 : q v₀ = 0 := by simp [q, hl]
  have hqP : ∀ᶠ v in 𝓝 v₀, μ (P v) = G v₀ * q v ^ c := by
    filter_upwards [hfG, hρc] with v h1 h2
    rw [h1, h2]
    simp only [q]
    ring
  let Φ : V → V := fun v => P v - μ (P v) • e + q v • e
  have hqa : AnalyticAt ℂ q v₀ := (l.analyticAt _).mul hρ
  have hΦ : AnalyticAt ℂ Φ v₀ := (hP.sub (hf.smul analyticAt_const)).add (hqa.smul analyticAt_const)
  have hμΦ : ∀ v, μ (Φ v) = q v := fun v => by simp [Φ, he]
  have hqd : HasFDerivAt q l v₀ := by
    have h1 := (l.hasFDerivAt (x := v₀)).mul hρ.differentiableAt.hasFDerivAt
    convert h1 using 1
    ext ξ
    simp [hl, hρ0]
  have hΦd : HasFDerivAt Φ (fderiv ℂ P v₀ - (μ.comp (fderiv ℂ P v₀)).smulRight e + l.smulRight e) v₀ :=
    (hPd.sub ((μ.hasFDerivAt.comp v₀ hPd).smul_const e)).add (hqd.smul_const e)
  obtain ⟨Θ, hΘ, hΘ0, -, hright⟩ := exists_inverse hΦ (by
    rw [hΦd.fderiv]
    refine hbij fun ξ hξ => ?_
    have h1 : fderiv ℂ P v₀ ξ - μ (fderiv ℂ P v₀ ξ) • e + l ξ • e = 0 := hξ
    have h2 : l ξ = 0 := by
      have h3 := congrArg μ h1
      simpa [he] using h3
    have h3 := hd ξ
    rw [h2, mul_zero, mul_zero] at h3
    rw [h2, h3, zero_smul, sub_zero, add_zero] at h1
    exact hker ξ h2 h1)
  obtain ⟨O, hO, hOinj⟩ := hinj
  have hΘc : Tendsto Θ (𝓝 (Φ v₀)) (𝓝 v₀) := by
    have h1 := hΘ.continuousAt.tendsto
    rwa [hΘ0] at h1
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / c)
  have hζ : IsPrimitiveRoot ζ c := Complex.isPrimitiveRoot_exp c hc0
  have hT : Tendsto (fun s : ℂ => Φ v₀ + s • e) (𝓝 0) (𝓝 (Φ v₀)) := by
    have h1 : Continuous fun s : ℂ => Φ v₀ + s • e := by fun_prop
    simpa using h1.tendsto 0
  have hT' : Tendsto (fun s : ℂ => Φ v₀ + (ζ * s) • e) (𝓝 0) (𝓝 (Φ v₀)) := by
    have h1 : Continuous fun s : ℂ => Φ v₀ + (ζ * s) • e := by fun_prop
    simpa using h1.tendsto 0
  have hgood : ∀ᶠ y in 𝓝 (Φ v₀), Φ (Θ y) = y ∧ Θ y ∈ O ∧ μ (P (Θ y)) = G v₀ * q (Θ y) ^ c :=
    hright.and ((hΘc.eventually hO).and (hΘc.eventually hqP))
  obtain ⟨s, ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, hs⟩ := ((((hT.eventually hgood).and
    (hT'.eventually hgood)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  have hs' : s ≠ 0 := hs
  have hμ0 : μ (Φ v₀) = 0 := by rw [hμΦ, hq0]
  have h7 : q (Θ (Φ v₀ + s • e)) = s := by rw [← hμΦ, h1]; simp [hμ0, he]
  have h8 : q (Θ (Φ v₀ + (ζ * s) • e)) = ζ * s := by rw [← hμΦ, h4]; simp [hμ0, he]
  have hPΦ : ∀ v, P v = Φ v + μ (P v) • e - q v • e := fun v => by
    simp only [Φ]
    abel
  have h9 : P (Θ (Φ v₀ + s • e)) = P (Θ (Φ v₀ + (ζ * s) • e)) := by
    rw [hPΦ, hPΦ (Θ (Φ v₀ + (ζ * s) • e)), h1, h4, h3, h6, h7, h8, mul_pow, hζ.pow_eq_one, one_mul]
    abel
  have hlne : ∀ {v}, q v ≠ 0 → l v ≠ 0 := fun {v} hv h => hv (by simp [q, h])
  have h10 := hOinj _ h2 _ h5 (hlne (by rw [h7]; exact hs'))
    (hlne (by rw [h8]; exact mul_ne_zero (hζ.ne_zero hc0) hs')) h9
  have h11 : s = ζ * s := h7.symm.trans ((congrArg q h10).trans h8)
  exact hζ.ne_one hc1 (mul_right_cancel₀ hs' (by rw [one_mul]; exact h11.symm))

end WeightedYTD.ModelAnalytic
