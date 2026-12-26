/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Derived.PrincipalOrder
import all WeightedYTD.Derived.PrincipalOrder
import WeightedYTD.Library.TauCeti.Topology.ConnectedComponents
import WeightedYTD.Library.TauCeti.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Images of small rank of holomorphic maps

The image of a set on which a holomorphic map has no surjective derivative is near some of its points contained in
the zero set of a holomorphic function. Such a zero set does not separate a convex set. These two facts replace the
proper mapping theorem in the study of strict transforms.
-/

@[expose] public section

noncomputable section

open Module Filter Topology Asymptotics

namespace WeightedYTD.ModelAnalytic

universe u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem convex_line {U : Set V} (hU : Convex ℝ U) (a b : V) :
    Convex ℝ ((AffineMap.lineMap a b : ℂ → V) ⁻¹' U) := by
  have h1 := (hU.translate_preimage_right a).linear_preimage
    ((LinearMap.toSpanSingleton ℂ V (b - a)).restrictScalars ℝ)
  convert h1 using 1
  ext t
  simp [AffineMap.lineMap_apply, add_comm]

private theorem analyticAt_apply {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C] {f : A → B →L[ℂ] C} {g : A → B} {x : A}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => f y (g y)) x :=
  ((ContinuousLinearMap.id ℂ (B →L[ℂ] C)).analyticAt_bilinear _).comp₂ hf hg

private theorem analyticAt_comp {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D]
    [NormedSpace ℂ D] {f : A → C →L[ℂ] D} {g : A → B →L[ℂ] C} {x : A}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => (f y).comp (g y)) x :=
  ((ContinuousLinearMap.compL ℂ B C D).analyticAt_bilinear _).comp₂ hf hg

/-- The zeros of a holomorphic function do not separate a convex open set. -/
theorem isPreconnected_diff_zeros {U : Set V} (hU : IsOpen U) (hUc : Convex ℝ U) {g : V → ℂ}
    (hg : AnalyticOnNhd ℂ g U) : IsPreconnected (U \ {x | g x = 0}) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  let γ : ℂ → V := AffineMap.lineMap a b
  have hγ : ∀ t, γ t = t • (b - a) + a := fun t => by simp [γ, AffineMap.lineMap_apply]
  have hγa : ∀ t, AnalyticAt ℂ γ t := fun t => by
    have h1 : γ = fun t => t • (b - a) + a := funext hγ
    rw [h1]
    exact (analyticAt_id.smul analyticAt_const).add analyticAt_const
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγa t).continuousAt
  let T : Set ℂ := γ ⁻¹' U
  have hT : IsOpen T := hU.preimage hγc
  have hTc : Convex ℝ T := convex_line hUc a b
  have hG : AnalyticOnNhd ℂ (g ∘ γ) T := fun t ht => (hg _ ht).comp (hγa t)
  have h0 : (0 : ℂ) ∈ T := by simpa [T, hγ] using ha.1
  have h1 : (1 : ℂ) ∈ T := by simpa [T, hγ] using hb.1
  let Z : Set ℂ := {t | g (γ t) = 0}
  have hZ : ∀ᶠ t in codiscreteWithin T, (g ∘ γ) t ≠ 0 := by
    refine (hG.eqOn_zero_or_eventually_ne_zero_of_preconnected hTc.isPreconnected).resolve_left fun h => ?_
    have h2 := h h0
    simp only [Function.comp_apply, hγ, zero_smul, zero_add, Pi.zero_apply] at h2
    exact ha.2 h2
  have hS : IsPreconnected (T \ Z) := by
    refine hTc.isPreconnected.sdiff_of_isDiscrete ?_ ?_ ?_
    · have h2 : ContinuousOn (g ∘ γ) T := fun t ht => (hG t ht).continuousAt.continuousWithinAt
      exact isClosed_singleton.preimage h2.domRestrict
    · have h2 : IsDiscrete (Z ∩ T) := isDiscrete_of_codiscreteWithin hZ
      have h3 := h2.preimage (f := (Subtype.val : T → ℂ)) continuous_subtype_val.continuousOn
        Subtype.val_injective
      convert h3 using 1
      ext t
      simp [t.2]
    · intro x _ W hW
      obtain ⟨W', hW', hWW'⟩ := mem_nhds_subtype _ _ _ |>.1 hW
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hW' (hT.mem_nhds x.2))
      refine ⟨Subtype.val ⁻¹' Metric.ball (x : ℂ) r,
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
        fun y hy => hWW' (hball hy).1, ?_⟩
      have h2 : (Subtype.val '' ((Subtype.val ⁻¹' Metric.ball (x : ℂ) r : Set T) \ {x}) : Set ℂ) =
          Metric.ball (x : ℂ) r \ {(x : ℂ)} := by
        ext z
        constructor
        · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
          exact ⟨hy, fun h => hyx (Subtype.ext h)⟩
        · rintro ⟨hz, hzx⟩
          exact ⟨⟨z, (hball hz).2⟩, ⟨hz, fun h => hzx (congrArg Subtype.val h)⟩, rfl⟩
      have h3 := TauCeti.isConnected_ball_sdiff_singleton (E := ℂ) (by
        rw [Complex.rank_real_complex]; exact_mod_cast one_lt_two) (x : ℂ) hr
      rw [← h2] at h3
      exact ⟨Set.image_nonempty.1 h3.nonempty,
        Topology.IsInducing.subtypeVal.isPreconnected_image.1 h3.isPreconnected⟩
  refine ⟨γ '' (T \ Z), ?_, ⟨0, ⟨h0, fun h => ha.2 ?_⟩, by simp [hγ]⟩, ⟨1, ⟨h1, fun h => hb.2 ?_⟩, by simp [hγ]⟩,
    hS.image _ hγc.continuousOn⟩
  · rintro _ ⟨t, ⟨ht, htZ⟩, rfl⟩
    exact ⟨ht, htZ⟩
  · simpa [Z, hγ] using h
  · simpa [Z, hγ] using h

/-- The inverse function theorem for holomorphic maps. -/
theorem exists_inverse [FiniteDimensional ℂ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {Φ : V → W} {a : V} (hΦ : AnalyticAt ℂ Φ a)
    (hb : Function.Bijective (fderiv ℂ Φ a)) : ∃ Θ : W → V, AnalyticAt ℂ Θ (Φ a) ∧ Θ (Φ a) = a ∧
      (∀ᶠ x in 𝓝 a, Θ (Φ x) = x) ∧ ∀ᶠ y in 𝓝 (Φ a), Φ (Θ y) = y := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  let e : V ≃L[ℂ] W := (LinearEquiv.ofBijective (fderiv ℂ Φ a : V →ₗ[ℂ] W) hb).toContinuousLinearEquiv
  have he : (e : V →L[ℂ] W) = fderiv ℂ Φ a := by ext v; rfl
  have h1 : HasFDerivAt Φ (e : V →L[ℂ] W) a := by rw [he]; exact hΦ.differentiableAt.hasFDerivAt
  have h2 : ContDiffAt ℂ ⊤ Φ a := hΦ.contDiffAt
  have h3 : HasStrictFDerivAt Φ (e : V →L[ℂ] W) a := by rw [he]; exact hΦ.hasStrictFDerivAt
  refine ⟨h3.localInverse Φ e a, ?_, h3.localInverse_apply_image, h3.eventually_left_inverse,
    h3.eventually_right_inverse⟩
  exact (h2.to_localInverse h1 (by simp)).analyticAt

private theorem exists_fderiv_aux {Y : Set V} {y : V} (hy : y ∈ Y) (N : ℕ) : ∀ {h : V → ℂ}, AnalyticAt ℂ h y →
    (∀ᶠ x in 𝓝 y, x ∈ Y → h x = 0) → (∃ v, iteratedDeriv N (fun t : ℂ => h (y + t • v)) 0 ≠ 0) →
      ∃ y' ∈ Y, ∃ h' : V → ℂ, AnalyticAt ℂ h' y' ∧ (∀ᶠ x in 𝓝 y', x ∈ Y → h' x = 0) ∧
        fderiv ℂ h' y' ≠ 0 := by
  induction N with
  | zero =>
    rintro h - h0 ⟨v, hv⟩
    simp only [iteratedDeriv_zero, zero_smul, add_zero] at hv
    exact absurd (h0.self_of_nhds hy) hv
  | succ N ih =>
    rintro h hh h0 ⟨v, hv⟩
    have hhv : AnalyticAt ℂ (fun x => fderiv ℂ h x v) y := analyticAt_apply hh.fderiv analyticAt_const
    by_cases h1 : ∀ᶠ x in 𝓝 y, x ∈ Y → fderiv ℂ h x v = 0
    · refine ih hhv h1 ⟨v, ?_⟩
      rw [iteratedDeriv_succ'] at hv
      rwa [Filter.EventuallyEq.iteratedDeriv_eq N (g := deriv fun t : ℂ => h (y + t • v))]
      have h2 : Tendsto (fun t : ℂ => y + t • v) (𝓝 0) (𝓝 y) := by
        have h3 : Continuous fun t : ℂ => y + t • v := by fun_prop
        simpa using h3.tendsto 0
      filter_upwards [h2.eventually hh.eventually_analyticAt] with t ht
      have h3 : HasDerivAt (fun t : ℂ => y + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t h3).deriv.symm
    · obtain ⟨x, h2, h3, h4⟩ := ((not_eventually.1 h1).and_eventually
        (h0.eventually_nhds.and hh.eventually_analyticAt)).exists
      push Not at h2
      exact ⟨x, h2.1, h, h4, h3, fun h5 => h2.2 (by rw [h5]; rfl)⟩

/-- If a holomorphic function that is not identically zero vanishes on a set, then near some point of the set a
holomorphic function with a nonzero derivative vanishes on it. -/
theorem exists_fderiv_ne_zero {Y : Set V} {y : V} (hy : y ∈ Y) {h : V → ℂ} (hh : AnalyticAt ℂ h y)
    (h0 : ∀ᶠ x in 𝓝 y, x ∈ Y → h x = 0) (hne : ¬∀ᶠ x in 𝓝 y, h x = 0) :
    ∃ y' ∈ Y, ∃ h' : V → ℂ, AnalyticAt ℂ h' y' ∧ (∀ᶠ x in 𝓝 y', x ∈ Y → h' x = 0) ∧
      fderiv ℂ h' y' ≠ 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hh.eventually_analyticAt
  obtain ⟨x, hx, hxb⟩ := ((not_eventually.1 hne).and_eventually (Metric.ball_mem_nhds y hρ)).exists
  let γ : ℂ → V := AffineMap.lineMap y x
  have hγ : ∀ t, γ t = y + t • (x - y) := fun t => by simp [γ, AffineMap.lineMap_apply, add_comm]
  have hγa : ∀ t, AnalyticAt ℂ γ t := fun t => by
    have h1 : γ = fun t => y + t • (x - y) := funext hγ
    rw [h1]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hTc : Convex ℝ (γ ⁻¹' Metric.ball y ρ) :=
    convex_line (convex_ball y ρ) y x
  have hG : AnalyticOnNhd ℂ (h ∘ γ) (γ ⁻¹' Metric.ball y ρ) := fun t ht => (hball _ ht).comp (hγa t)
  have h1 : (0 : ℂ) ∈ γ ⁻¹' Metric.ball y ρ := by simpa [hγ] using hρ
  have h2 : (1 : ℂ) ∈ γ ⁻¹' Metric.ball y ρ := by simpa [hγ] using hxb
  have h3 : analyticOrderAt (h ∘ γ) 0 ≠ ⊤ := fun h3 => by
    have h4 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hTc.isPreconnected h1
      (analyticOrderAt_eq_top.1 h3) h2
    simp [hγ] at h4
    exact hx h4
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h3
  have h4 : ¬∀ i < n + 1, iteratedDeriv i (h ∘ γ) 0 = 0 := fun h4 => by
    have h5 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hG 0 h1)).2 h4
    rw [← hn] at h5
    have h6 : n + 1 ≤ n := by exact_mod_cast h5
    omega
  push Not at h4
  obtain ⟨N, -, hN⟩ := h4
  refine exists_fderiv_aux hy N hh h0 ⟨x - y, ?_⟩
  have h5 : (fun t : ℂ => h (y + t • (x - y))) = h ∘ γ := funext fun t => by rw [Function.comp_apply, hγ]
  rwa [h5]

/-- A holomorphic map of constant rank has its image in a hypersurface. -/
private theorem exists_thin_const [FiniteDimensional ℂ V] {W R : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup R] [NormedSpace ℂ R] {F : V → W} {y : V} (hF : AnalyticAt ℂ F y)
    {D : V →L[ℂ] W} (hDdef : D = fderiv ℂ F y) {σ : R →L[ℂ] V} {P : W →L[ℂ] R} (hPDσ : ∀ r, P (D (σ r)) = r)
    {μ : W →L[ℂ] ℂ} {w₀ : W} (hPw : P w₀ = 0) (hw₀ : μ w₀ ≠ 0)
    (hL0 : ∀ᶠ x in 𝓝 y, ∀ u, P (fderiv ℂ F x u) = 0 → μ (fderiv ℂ F x u) = 0) :
    ∃ g : W → ℂ, AnalyticAt ℂ g (F y) ∧ (¬∀ᶠ w in 𝓝 (F y), g w = 0) ∧ ∀ᶠ x in 𝓝 y, g (F x) = 0 := by
  -- new coordinates on the source
  let Ψ : V → V := fun x => σ (P (F x)) + (x - σ (P (D x)))
  have hΨd : ∀ x, DifferentiableAt ℂ F x → HasFDerivAt Ψ
      ((σ.comp (P.comp (fderiv ℂ F x))) + (ContinuousLinearMap.id ℂ V - σ.comp (P.comp D))) x := fun x hx =>
    (((σ.comp P).hasFDerivAt.comp x hx.hasFDerivAt).add
      ((hasFDerivAt_id x).sub (σ.comp (P.comp D)).hasFDerivAt))
  have hΨa : AnalyticAt ℂ Ψ y :=
    (((σ.comp P).analyticAt _).comp (hF)).add (analyticAt_id.sub ((σ.comp (P.comp D)).analyticAt _))
  obtain ⟨Θ, hΘ, hΘ0, hleft, hright⟩ := exists_inverse hΨa (by
    rw [(hΨd y (hF).differentiableAt).fderiv, ← hDdef, add_sub_cancel]
    exact Function.bijective_id)
  let c : W → V := fun w => σ (P w) + (y - σ (P (D y)))
  have hcy : c (F y) = Ψ y := rfl
  have hca : ∀ w, AnalyticAt ℂ c w := fun w => ((σ.comp P).analyticAt w).add analyticAt_const
  let H : V → ℂ := fun ξ => μ (F (Θ ξ))
  have hFΘ : AnalyticAt ℂ F (Θ (Ψ y)) := by rw [hΘ0]; exact hF
  have hΘc : Tendsto Θ (𝓝 (Ψ y)) (𝓝 y) := by
    have h1 := hΘ.continuousAt.tendsto
    rwa [hΘ0] at h1
  refine ⟨fun w => μ w - H (c w), ?_, ?_, ?_⟩
  · refine (μ.analyticAt _).sub ?_
    have h1 : AnalyticAt ℂ H (c (F y)) := by
      rw [hcy]
      exact (μ.analyticAt _).comp (AnalyticAt.comp (g := F) hFΘ hΘ)
    exact AnalyticAt.comp (g := H) h1 (hca _)
  · intro hev
    have h1 : Tendsto (fun t : ℂ => F y + t • w₀) (𝓝 0) (𝓝 (F y)) := by
      have h2 : Continuous fun t : ℂ => F y + t • w₀ := by fun_prop
      simpa using h2.tendsto 0
    obtain ⟨t, ht, ht0⟩ := (((h1.eventually hev).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    have h3 : c (F y + t • w₀) = Ψ y := by
      rw [← hcy]
      simp only [c, map_add, map_smul, hPw, smul_zero, add_zero]
    simp only [h3, H, hΘ0, map_add, map_smul, add_sub_cancel_left, smul_eq_mul] at ht
    exact (mul_ne_zero ht0 hw₀) ht
  · obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and
      (hright.and ((hΘc.eventually (hF).eventually_analyticAt).and (hΘc.eventually hL0))))
    have h1 : Tendsto (fun x => c (F x)) (𝓝 y) (𝓝 (Ψ y)) :=
      (hca (F y)).continuousAt.tendsto.comp (hF).continuousAt.tendsto
    filter_upwards [hleft, hΨa.continuousAt.eventually (Metric.ball_mem_nhds _ hρ),
      h1.eventually (Metric.ball_mem_nhds _ hρ)] with x h2 h3 h4
    -- the function `H` is constant on the segment from `c (F x)` to `Ψ x`
    let γ : ℂ → V := AffineMap.lineMap (c (F x)) (Ψ x)
    set k : V := Ψ x - c (F x) with hk
    have hγ : ∀ t, γ t = c (F x) + t • k := fun t => by simp [γ, AffineMap.lineMap_apply, add_comm, hk]
    have hk0 : P (D k) = 0 := by
      simp only [hk, Ψ, c, map_sub, map_add, hPDσ]
      abel
    have hγd : ∀ t, HasDerivAt γ k t := fun t => by
      have h5 : γ = fun t => c (F x) + t • k := funext hγ
      rw [h5]
      simpa using ((hasDerivAt_id t).smul_const k).const_add (c (F x))
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
    have hHd : ∀ t ∈ γ ⁻¹' Metric.ball (Ψ y) ρ, HasDerivAt (H ∘ γ) 0 t := by
      intro t ht
      obtain ⟨h5, h6, h7, h8⟩ := hball _ ht
      set A : V →L[ℂ] W := fderiv ℂ F (Θ (γ t)) with hA
      set u : V := fderiv ℂ Θ (γ t) k with hu
      have h9 : HasFDerivAt H (μ.comp (A.comp (fderiv ℂ Θ (γ t)))) (γ t) :=
        μ.hasFDerivAt.comp _ (h7.differentiableAt.hasFDerivAt.comp _ h5.differentiableAt.hasFDerivAt)
      have h10 : HasFDerivAt (fun ξ => Ψ (Θ ξ)) (((σ.comp (P.comp A)) + (ContinuousLinearMap.id ℂ V -
          σ.comp (P.comp D))).comp (fderiv ℂ Θ (γ t))) (γ t) :=
        (hΨd _ h7.differentiableAt).comp _ h5.differentiableAt.hasFDerivAt
      have h11 : HasFDerivAt (fun ξ => Ψ (Θ ξ)) (ContinuousLinearMap.id ℂ V) (γ t) := by
        refine (hasFDerivAt_id (γ t)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with ξ hξ using (hball ξ hξ).2.1
      have h12 : σ (P (A u)) + (u - σ (P (D u))) = k :=
        congrArg (fun T : V →L[ℂ] V => T k) (h10.unique h11)
      have h13 : P (A u) = 0 := by
        have h14 := congrArg (fun v => P (D v)) h12
        simp only [map_add, map_sub, hPDσ, hk0, sub_self, add_zero] at h14
        exact h14
      have h15 : μ (A u) = 0 := h8 u h13
      have h17 := h9.comp_hasDerivAt t (hγd t)
      have h18 : (μ.comp (A.comp (fderiv ℂ Θ (γ t)))) k = 0 := h15
      rwa [h18] at h17
    have hT : IsOpen (γ ⁻¹' Metric.ball (Ψ y) ρ) := Metric.isOpen_ball.preimage hγc
    have hconst := hT.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := H ∘ γ)
      (convex_line (convex_ball _ _) _ _).isPreconnected
      (fun t ht => (hHd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        ext
        simp [(hHd t ht).hasFDerivAt.fderiv])
      (x := 0) (y := 1) (by simpa [hγ] using h4) (by simpa [hγ, hk] using h3)
    have h5 : γ 0 = c (F x) := by simp [hγ]
    have h6 : γ 1 = Ψ x := by simp [hγ, hk]
    rw [Function.comp_apply, Function.comp_apply, h5, h6] at hconst
    rw [hconst]
    change μ (F x) - μ (F (Θ (Ψ x))) = 0
    rw [h2, sub_self]

/-- **Images of small rank are thin.** If a holomorphic map `F` has no surjective derivative at the points of a set
`Y`, then near some point of `Y` the image of `Y` lies in the zero set of a holomorphic function that does not vanish
identically. -/
theorem exists_thin {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (m : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V], finrank ℂ V = m →
      ∀ (Y : Set V) (F : V → W), Y.Nonempty → (∀ y ∈ Y, AnalyticAt ℂ F y) →
        (∀ y ∈ Y, ¬Function.Surjective (fderiv ℂ F y)) →
          ∃ y ∈ Y, ∃ g : W → ℂ, AnalyticAt ℂ g (F y) ∧ (¬∀ᶠ w in 𝓝 (F y), g w = 0) ∧
            ∀ᶠ x in 𝓝 y, x ∈ Y → g (F x) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V _ _ _ hm Y F hY hF hD
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  by_cases hcase : ∃ y ∈ Y, ∃ h : V → ℂ, AnalyticAt ℂ h y ∧ (∀ᶠ x in 𝓝 y, x ∈ Y → h x = 0) ∧
      ¬∀ᶠ x in 𝓝 y, h x = 0
  · -- the set lies in a hypersurface near one of its points
    obtain ⟨y₀, hy₀, h₀, hh₀, h00, hne⟩ := hcase
    obtain ⟨y', hy', h', hh', h0', hd⟩ := exists_fderiv_ne_zero hy₀ hh₀ h00 hne
    set l : V →L[ℂ] ℂ := fderiv ℂ h' y' with hl
    obtain ⟨w, hw⟩ : ∃ w, l w = 1 := by
      obtain ⟨w₀, hw₀⟩ : ∃ w₀, l w₀ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hd (ContinuousLinearMap.ext hcon)
      exact ⟨(l w₀)⁻¹ • w₀, by simp [hw₀]⟩
    have hy0 : h' y' = 0 := h0'.self_of_nhds hy'
    let Φ : V → V := fun x => (x - y') + (h' x - l (x - y')) • w
    have hΦ0 : Φ y' = 0 := by simp [Φ, hy0]
    have hΦa : AnalyticAt ℂ Φ y' := by
      have h1 : AnalyticAt ℂ (fun x => x - y') y' := analyticAt_id.sub analyticAt_const
      exact h1.add ((hh'.sub ((l.analyticAt _).comp h1)).smul analyticAt_const)
    have hΦd : fderiv ℂ Φ y' = ContinuousLinearMap.id ℂ V := by
      have h1 : HasFDerivAt (fun x => x - y') (ContinuousLinearMap.id ℂ V) y' := (hasFDerivAt_id y').sub_const y'
      have h2 := h1.add ((hh'.differentiableAt.hasFDerivAt.sub (l.hasFDerivAt.comp y' h1)).smul_const w)
      refine (HasFDerivAt.fderiv (f := Φ) h2).trans ?_
      ext v
      simp [← hl]
    have hlΦ : ∀ x, l (Φ x) = h' x := fun x => by
      simp only [Φ, map_add, map_smul, hw, smul_eq_mul, mul_one]
      ring
    obtain ⟨Θ, hΘ, hΘ0, hleft, hright⟩ := exists_inverse hΦa (by
      rw [hΦd]; exact Function.bijective_id)
    rw [hΦ0] at hΘ hΘ0 hright
    let K : Submodule ℂ V := LinearMap.ker (l : V →ₗ[ℂ] ℂ)
    have hK : finrank ℂ K < m := by
      rw [← hm]
      refine Submodule.finrank_lt fun h => ?_
      have h1 : w ∈ K := h ▸ Submodule.mem_top
      have h2 : l w = 0 := h1
      rw [hw] at h2
      exact one_ne_zero h2
    obtain ⟨O₁, hO₁, hO₁o, hyO₁⟩ := eventually_nhds_iff.1
      (h0'.and (hleft.and hΦa.eventually_analyticAt))
    have hΘc : Tendsto Θ (𝓝 0) (𝓝 y') := by
      have h1 := hΘ.continuousAt.tendsto
      rwa [hΘ0] at h1
    obtain ⟨N₀, hN₀, hN₀o, h0N₀⟩ := eventually_nhds_iff.1
      (hΘ.eventually_analyticAt.and (hright.and (hΘc.eventually (hO₁o.mem_nhds hyO₁))))
    have hcomp : ∀ v : K, (v : V) ∈ N₀ → Θ v ∈ Y →
        AnalyticAt ℂ (fun v : K => F (Θ v)) v := fun v hv hvY =>
      AnalyticAt.comp (g := F) (f := fun v : K => Θ v) (hF _ hvY)
        (AnalyticAt.comp (g := Θ) (f := K.subtypeL) (hN₀ _ hv).1 (K.subtypeL.analyticAt v))
    obtain ⟨v, ⟨hvN, hvY⟩, g, hg, hgne, hgz⟩ := ih _ hK K rfl {v : K | (v : V) ∈ N₀ ∧ Θ v ∈ Y}
      (fun v => F (Θ v)) ⟨0, h0N₀, by simpa [hΘ0] using hy'⟩ (fun v hv => hcomp v hv.1 hv.2)
      (fun v hv hs => by
        apply hD _ hv.2
        have h1 : HasFDerivAt (fun v : K => F (Θ v))
            ((fderiv ℂ F (Θ v)).comp ((fderiv ℂ Θ v).comp K.subtypeL)) v :=
          (hF _ hv.2).differentiableAt.hasFDerivAt.comp v
            ((hN₀ _ hv.1).1.differentiableAt.hasFDerivAt.comp v K.subtypeL.hasFDerivAt)
        rw [h1.fderiv] at hs
        exact Function.Surjective.of_comp hs)
    refine ⟨Θ v, hvY, g, hg, hgne, ?_⟩
    obtain ⟨-, hvr, hvO⟩ := hN₀ _ hvN
    rw [nhds_subtype_eq_comap, eventually_comap] at hgz
    have h1 : Tendsto Φ (𝓝 (Θ v)) (𝓝 (v : V)) := by
      have h2 := (hO₁ _ hvO).2.2.continuousAt.tendsto
      rwa [hvr] at h2
    filter_upwards [h1.eventually hgz, h1.eventually (hN₀o.mem_nhds hvN), hO₁o.mem_nhds hvO] with x h2 h3 h4 h5
    obtain ⟨h6, h7, -⟩ := hO₁ _ h4
    have h8 : Φ x ∈ K := by
      change l (Φ x) = 0
      rw [hlΦ, h6 h5]
    have h9 := h2 ⟨Φ x, h8⟩ rfl ⟨h3, by change Θ (Φ x) ∈ Y; rwa [h7]⟩
    change g (F (Θ (Φ x))) = 0 at h9
    rwa [h7] at h9
  · -- every function that vanishes on the set vanishes near it, so the rank is constant
    push Not at hcase
    obtain ⟨y, hy, hmax⟩ : ∃ y ∈ Y, ∀ x ∈ Y,
        finrank ℂ (LinearMap.range (fderiv ℂ F x : V →ₗ[ℂ] W)) ≤
          finrank ℂ (LinearMap.range (fderiv ℂ F y : V →ₗ[ℂ] W)) := by
      let S : Set ℕ := (fun x => finrank ℂ (LinearMap.range (fderiv ℂ F x : V →ₗ[ℂ] W))) '' Y
      have hS : BddAbove S := ⟨finrank ℂ W, by rintro _ ⟨x, -, rfl⟩; exact Submodule.finrank_le _⟩
      obtain ⟨y, hy, h1⟩ := Nat.sSup_mem (hY.image _) hS
      refine ⟨y, hy, fun x hx => ?_⟩
      have h2 := le_csSup hS (Set.mem_image_of_mem _ hx)
      rw [← h1] at h2
      exact h2
    set D : V →L[ℂ] W := fderiv ℂ F y with hDdef
    let R : Submodule ℂ W := LinearMap.range (D : V →ₗ[ℂ] W)
    have hDR : ∀ v, D v ∈ R := fun v => ⟨v, rfl⟩
    obtain ⟨σ₀, hσ₀⟩ := (D : V →ₗ[ℂ] W).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    let σ : R →L[ℂ] V := σ₀.toContinuousLinearMap
    have hσ : ∀ r : R, D (σ r) = r := fun r => congrArg Subtype.val (LinearMap.congr_fun hσ₀ r)
    obtain ⟨P₀, hP₀⟩ := R.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    let P : W →L[ℂ] R := P₀.toContinuousLinearMap
    have hP : ∀ r : R, P r = r := fun r => LinearMap.congr_fun hP₀ r
    obtain ⟨μ, ⟨w₁, hw₁⟩, hμR⟩ : ∃ μ : W →L[ℂ] ℂ, (∃ w, μ w ≠ 0) ∧ ∀ r : R, μ r = 0 := by
      have h1 : R < ⊤ := lt_top_iff_ne_top.2 fun h => hD y hy (LinearMap.range_eq_top.1 h)
      obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ h1
      refine ⟨g.toContinuousLinearMap, ?_, fun r => hle r.2⟩
      by_contra hcon
      push Not at hcon
      exact hg (LinearMap.ext hcon)
    let B : V → R →L[ℂ] R := fun x => P.comp ((fderiv ℂ F x).comp σ)
    have hBy : B y = 1 := by
      ext r
      change ((P (D (σ r)) : R) : W) = r
      rw [hσ, hP]
    have hF' : AnalyticAt ℂ (fderiv ℂ F) y := (hF y hy).fderiv
    have hBa : AnalyticAt ℂ B y := analyticAt_comp analyticAt_const (analyticAt_comp hF' analyticAt_const)
    have hBi : AnalyticAt ℂ (fun x => Ring.inverse (B x)) y := by
      refine AnalyticAt.comp (g := Ring.inverse) ?_ hBa
      rw [hBy]
      exact analyticAt_inverse (𝕜 := ℂ) (1 : (R →L[ℂ] R)ˣ)
    let L : V → V →L[ℂ] ℂ := fun x => μ.comp (fderiv ℂ F x) -
      (μ.comp (fderiv ℂ F x)).comp (σ.comp ((Ring.inverse (B x)).comp (P.comp (fderiv ℂ F x))))
    have hLa : AnalyticAt ℂ L y := (analyticAt_comp analyticAt_const hF').sub
      (analyticAt_comp (analyticAt_comp analyticAt_const hF')
        (analyticAt_comp analyticAt_const (analyticAt_comp hBi (analyticAt_comp analyticAt_const hF'))))
    have hBu : ∀ᶠ x in 𝓝 y, IsUnit (B x) :=
      hBa.continuousAt.eventually (Units.isOpen.mem_nhds (by rw [hBy]; exact isUnit_one))
    have hLY : ∀ᶠ x in 𝓝 y, x ∈ Y → L x = 0 := by
      filter_upwards [hBu] with x hx hxY
      set A : V →L[ℂ] W := fderiv ℂ F x with hA
      have h1 : ∀ r, (Ring.inverse (B x)) (B x r) = r := fun r =>
        congrArg (fun T : R →L[ℂ] R => T r) (Ring.inverse_mul_cancel _ hx)
      have h2 : LinearMap.range ((A.comp σ : R →L[ℂ] W) : R →ₗ[ℂ] W) = LinearMap.range (A : V →ₗ[ℂ] W) := by
        refine Submodule.eq_of_le_of_finrank_le ?_ ?_
        · rintro _ ⟨r, rfl⟩
          exact ⟨σ r, rfl⟩
        · refine (hmax x hxY).trans ?_
          have h3 : Function.Injective ((A.comp σ : R →L[ℂ] W) : R →ₗ[ℂ] W) := by
            intro r r' hr
            have h4 : B x r = B x r' := congrArg P hr
            rw [← h1 r, h4, h1]
          exact (LinearMap.finrank_range_of_inj h3).ge
      ext u
      obtain ⟨r, hr⟩ : A u ∈ LinearMap.range ((A.comp σ : R →L[ℂ] W) : R →ₗ[ℂ] W) := h2 ▸ ⟨u, rfl⟩
      have hr' : A (σ r) = A u := hr
      change μ (A u) - μ (A (σ (Ring.inverse (B x) (P (A u))))) = 0
      have h5 : P (A u) = B x r := by rw [← hr']; rfl
      rw [h5, h1, hr', sub_self]
    have hL0 : ∀ᶠ x in 𝓝 y, L x = 0 := by
      let b := Module.finBasis ℂ V
      have h1 : ∀ i, ∀ᶠ x in 𝓝 y, L x (b i) = 0 := fun i =>
        hcase y hy _ (analyticAt_apply hLa analyticAt_const) (hLY.mono fun x hx hxY => by rw [hx hxY]; rfl)
      filter_upwards [eventually_all.2 h1] with x hx
      have h2 : (L x : V →ₗ[ℂ] ℂ) = 0 := b.ext fun i => hx i
      ext u
      exact LinearMap.congr_fun h2 u
    have hL1 : ∀ᶠ x in 𝓝 y, ∀ u, P (fderiv ℂ F x u) = 0 → μ (fderiv ℂ F x u) = 0 := by
      filter_upwards [hL0] with x hx u hu
      have h1 : μ (fderiv ℂ F x u) -
          μ (fderiv ℂ F x (σ (Ring.inverse (B x) (P (fderiv ℂ F x u))))) = 0 :=
        congrArg (fun T : V →L[ℂ] ℂ => T u) hx
      simpa [hu] using h1
    have hP0 : P (w₁ - (P w₁ : W)) = 0 := by simp [hP]
    have hμ0 : μ (w₁ - (P w₁ : W)) ≠ 0 := by simpa [hμR] using hw₁
    obtain ⟨g, h1, h2, h3⟩ := exists_thin_const (hF y hy) hDdef (fun r => by rw [hσ, hP]) hP0 hμ0 hL1
    exact ⟨y, hy, g, h1, h2, h3.mono fun x hx _ => hx⟩

end WeightedYTD.ModelAnalytic
