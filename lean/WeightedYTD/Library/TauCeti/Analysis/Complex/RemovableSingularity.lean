/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Complex.RemovableSingularity of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Complex.RemovableSingularity
import WeightedYTD.Library.TauCeti.Analysis.Complex.CauchyIntegralPolydisc

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Removable singularities along a coordinate hyperplane

Let `V` be a finite-dimensional complex normed space, `U ⊆ V` and `s ⊆ ℂ` open sets, and `c` a
point of `ℂ`. This file proves the Riemann extension theorem across the coordinate hyperplane
`V × {c}`: a function `f` analytic on `U × (s \ {c})` whose slices `z ↦ f (w, z)` are bounded near
`c` extends to a function analytic on all of `U × s`, and the extension is unique.

Only the slices of `f` are assumed bounded, not `f` itself near `U × {c}`. Each slice extends
across `c` by the one-variable removable singularity theorem
(`Complex.differentiableOn_update_limUnder_of_bddAbove`), and the slice extensions together form
the extension of `f`. They do not give its joint analyticity: near a point `(w₀, c)` the extension
is written as the Cauchy integral
`(w, z) ↦ (2πi)⁻¹ ∮ ζ in C(c, ρ), (ζ - z)⁻¹ • f (w, ζ)`
over a circle on which `f` is jointly analytic, and this integral depends analytically on the
parameter `(w, z)` by `TauCeti.analyticAt_circleIntegral`.

This extension theorem is the step of Puiseux-type arguments with parameters in which the roots of
a polynomial with analytic coefficients, known to be analytic off a hyperplane and bounded near
it, are shown to be analytic across it.

The file also records the one-variable removable singularity at infinity used to extend
functions to the Riemann sphere: if a `C^n` map `u : ℂ → E` is holomorphic near infinity and
tends to `0` there, then `s ↦ u (1 / s)`, extended by `0` at `s = 0`, is `C^n`
(`TauCeti.contDiff_update_comp_inv`). For compactly supported `u` this holds without
holomorphy, since then `s ↦ u (1 / s)` vanishes near `0`
(`HasCompactSupport.contDiff_update_comp_inv`).

Finally, it provides one-variable removable-singularity patching across a relatively closed
discrete subset `E` (`Eᶜ ∈ codiscreteWithin Ω`): a function `f : ℂ → F` complex-differentiable on
`Ω \ E` that agrees on `𝓝[≠] a` with a function analytic at `a` for every `a ∈ Ω ∩ E` agrees on
`Ω \ E` with a function complex-differentiable on all of `Ω`
(`TauCeti.exists_differentiableOn_eqOn_of_analyticAt_nhdsNE`). Together with the one-point
removable singularity theorem this gives the removable singularity theorem across such a set, for
functions bounded near it (`TauCeti.exists_differentiableOn_eqOn_sdiff_of_bddAbove`).

## Main results

* `TauCeti.exists_analyticOnNhd_prod_eqOn`: **the Riemann extension theorem across a coordinate
  hyperplane.**
* `TauCeti.eqOn_prod_of_eqOn_prod_diff_singleton`: uniqueness of the extension, for continuous
  functions.
* `TauCeti.eqOn_conj_extension`: compatibility of continuous extensions with complex conjugation
  of the punctured coordinate, carried through the exceptional hyperplane by continuity.
* `TauCeti.bddAbove_slice_of_local`, `TauCeti.extension_ne_zero_of_local`: the transverse slices
  of a function locally equal off the hyperplane to a function continuous on it are bounded, and
  an extension across the hyperplane keeps a local nonvanishing witness nonvanishing there.
* `TauCeti.exists_differentiableOn_eqOn_of_analyticAt_nhdsNE`: removable-singularity patching across
  a relatively closed discrete subset.
* `TauCeti.exists_differentiableOn_eqOn_sdiff_of_bddAbove`: in one variable, a function
  holomorphic off a discrete set and locally bounded near it extends holomorphically.

## References

* R. C. Gunning, H. Rossi, *Analytic Functions of Several Complex Variables*, Chapter I (the
  Riemann extension theorem).
* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, J. Symbolic Comput. 92 (2019), §4, for its use in Puiseux-type arguments with
  parameters.
-/

public section

open Complex ComplexConjugate Filter Function Metric Real Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V × ℂ → E} {U : Set V} {s : Set ℂ}
  {c : ℂ}

variable [FiniteDimensional ℂ V]

/-! ### A removable singularity at infinity -/

/-! ### Patching removable singularities across a relatively closed discrete subset -/

/-- **Removable-singularity patching across a relatively closed discrete subset.** If `f : ℂ → F` is
complex-differentiable on `Ω \ E` with `Eᶜ ∈ codiscreteWithin Ω` and agrees on `𝓝[≠] a` with a
function analytic at `a` for each `a ∈ Ω ∩ E`, then `f` agrees on `Ω \ E` with a function
complex-differentiable on all of `Ω`. Neither openness of `Ω`, completeness of `F`, nor `E ⊆ Ω` is
required. -/
theorem exists_differentiableOn_eqOn_of_analyticAt_nhdsNE
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω E : Set ℂ} (hE : Eᶜ ∈ codiscreteWithin Ω) {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (Ω \ E))
    (hg : ∀ a ∈ Ω ∩ E, ∃ g : ℂ → F, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝[≠] a] g) :
    ∃ h : ℂ → F, DifferentiableOn ℂ h Ω ∧ EqOn f h (Ω \ E) := by
  classical
  let h : ℂ → F := fun z ↦ if hz : z ∈ Ω ∩ E then (hg z hz).choose z else f z
  have hfh : EqOn f h (Ω \ E) := fun z hz ↦ by simp [h, hz.2]
  refine ⟨h, fun z₀ hz₀ ↦ ?_, hfh⟩
  have hcod : ∀ᶠ z in 𝓝[Ω \ {z₀}] z₀, z ∉ E :=
    mem_codiscreteWithin_iff_forall_mem_nhdsWithin.mp hE z₀ hz₀
  by_cases hz₀E : z₀ ∈ E
  · have hz₀' : z₀ ∈ Ω ∩ E := ⟨hz₀, hz₀E⟩
    obtain ⟨hgan, hfg⟩ := (hg z₀ hz₀').choose_spec
    have hev : h =ᶠ[𝓝[Ω] z₀] (hg z₀ hz₀').choose := by
      have hcod' := eventually_nhdsWithin_iff.mp hcod
      have hfg' := eventuallyEq_nhdsWithin_iff.mp hfg
      refine eventuallyEq_nhdsWithin_iff.mpr ?_
      filter_upwards [hcod', hfg'] with z hzE hzf hzΩ
      rcases eq_or_ne z z₀ with rfl | hne
      · simp [h, hz₀, hz₀E]
      · have hzE' : z ∉ E := hzE ⟨hzΩ, hne⟩
        simp [h, hzE', hzf hne]
    exact hgan.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq hev
      (by simp [h, hz₀, hz₀E])
  · have hE_nhds : Eᶜ ∈ 𝓝[Ω] z₀ := by
      obtain ⟨V, hVopen, hz₀V, hVsub⟩ := mem_nhdsWithin.mp hcod
      refine mem_nhdsWithin.mpr ⟨V, hVopen, hz₀V, fun z hz ↦ ?_⟩
      rcases eq_or_ne z z₀ with rfl | hne
      · exact hz₀E
      · exact hVsub ⟨hz.1, hz.2, hne⟩
    have hev : h =ᶠ[𝓝[Ω] z₀] f := by
      filter_upwards [self_mem_nhdsWithin, hE_nhds] with z hzΩ hzE using (hfh ⟨hzΩ, hzE⟩).symm
    have hdiff : DifferentiableWithinAt ℂ f Ω z₀ :=
      (hf z₀ ⟨hz₀, hz₀E⟩).mono_of_mem_nhdsWithin
        (by rw [Set.sdiff_eq]; exact inter_mem self_mem_nhdsWithin hE_nhds)
    exact hdiff.congr_of_eventuallyEq hev (hfh ⟨hz₀, hz₀E⟩).symm

/-- **Removable singularities across a discrete set.** Let `s ⊆ ℂ` be open and let `S` have no
accumulation point in `s`. A function complex differentiable on `s \ S` and bounded off `S` near
every point of `s ∩ S` agrees on `s \ S` with a function complex differentiable on `s`. -/
theorem exists_differentiableOn_eqOn_sdiff_of_bddAbove
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {s S : Set ℂ} (hs : IsOpen s)
    (hS : Sᶜ ∈ codiscreteWithin s) (hf : DifferentiableOn ℂ f (s \ S))
    (hb : ∀ z ∈ s ∩ S, ∃ t ∈ 𝓝 z, BddAbove (norm ∘ f '' (t \ S))) :
    ∃ g : ℂ → F, DifferentiableOn ℂ g s ∧ EqOn g f (s \ S) := by
  suffices hg : ∀ z ∈ s ∩ S, ∃ g : ℂ → F, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g by
    obtain ⟨g, hg, hfg⟩ := exists_differentiableOn_eqOn_of_analyticAt_nhdsNE hS hf hg
    exact ⟨g, hg, hfg.symm⟩
  intro z hz
  -- Near `z`, all other points lie in `s \ S`, so `f` extends across `z` by its limit there.
  obtain ⟨t, ht, htb⟩ := hb z hz
  have hcod := mem_codiscreteWithin_iff_forall_mem_nhdsWithin.mp hS z hz.1
  rw [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz.1))] at hcod
  set N := insert z (t ∩ (s \ S))
  have hmem : N ∈ 𝓝 z := insert_mem_nhds_iff.2 (inter_mem (mem_nhdsWithin_of_mem_nhds ht)
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz.1)) hcod))
  have hsub : N \ {z} ⊆ t ∩ (s \ S) := fun y hy ↦ (mem_insert_iff.1 hy.1).resolve_left hy.2
  have hsubt : t ∩ (s \ S) ⊆ t \ S := fun y hy ↦ ⟨hy.1, hy.2.2⟩
  have hd := differentiableOn_update_limUnder_of_bddAbove hmem
    (hf.mono (hsub.trans inter_subset_right)) (htb.mono (image_mono (hsub.trans hsubt)))
  exact ⟨_, hd.analyticAt hmem,
    eventually_mem_nhdsWithin.mono fun y hy ↦ (update_of_ne hy _ _).symm⟩

end TauCeti
