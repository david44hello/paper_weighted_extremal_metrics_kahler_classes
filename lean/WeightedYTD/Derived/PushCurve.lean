/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Slopes
public import WeightedYTD.Inputs.Symmetry
import WeightedYTD.Derived.PushZero

/-!
# The weighted energy on the base in dimension one

Lahdili assumes that the complex dimension is at least two. The formula holds on curves, too.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {r : ℕ} {D : KahlerTorus E M r}

open KahlerTorus Published

/-- The formula of `LahdiliPush` for curves. -/
theorem lahdiliPush_curve (hV : FirstVariation D) (hn : finrank ℂ E = 1) : LahdiliPush D := by
  intro 𝒳 v q hred hv hq P hP F hF hc
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hrot := Push.pot_norm 𝒳 hred
  obtain ⟨f, hf, O, -, hsub, hfv, -⟩ := Push.exists_global_weight D hv.1
  have hRY := Push.RY_cont 𝒳 hV hv.1 hq
  have hG1 := Push.G1_cont 𝒳 hn he hrot hV hv.1 hq
  -- integration by parts in the plane
  have h1 := Push.plane_ibp (Push.modified_second 𝒳 hn he hrot hV hv hq hP).1
    (Push.BL_cont 𝒳 hn he hrot hV hv hq hf)
    (fun l hl => Push.BL_eq 𝒳 hn he hrot hV hf hsub hfv hP hl)
    (Push.GQ_cont 𝒳 hn he hrot hV hv.1 hq)
    (fun l hl => Push.GQ_eq 𝒳 hn he hrot hV hv hq hP hl) hF hc
  simp only [Push.lapC_eq hF]
  rw [h1]
  -- the two parts of the Laplacian
  set V := intDiv D.ω₀ fun x => v fun i => D.m i x with hVdef
  have hint : ∀ {H : ℂ → ℝ}, Continuous H → Integrable fun l => F l * H l := fun hH =>
    (hF.continuous.mul hH).integrable_of_hasCompactSupport hc.mul_right
  have h2 : ∀ l, F l * Push.GQ 𝒳 e v q l = F l * intDiv D.ω₀ (fun x => Push.RY 𝒳 v q (𝒳.point x l) *
      Push.DG 𝒳 e l x) + 2 * V * (F l * (4 / (1 + ‖l‖ ^ 2) ^ 2)) := fun l => by
    rw [Push.GQ, ← hVdef]; ring
  simp only [h2]
  rw [integral_add (hint hG1) ((hint Push.round_cont).const_mul _), integral_const_mul]
  congr 1
  -- the theorem of Fubini on the total space
  exact (Push.fubini 𝒳 hn he hrot hF.continuous hc hRY).symm

end WeightedYTD
