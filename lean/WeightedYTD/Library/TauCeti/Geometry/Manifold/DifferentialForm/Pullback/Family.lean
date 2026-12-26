/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Pullback of differential forms along smooth families of maps

Let `f : N → M → M'` be a family of maps depending jointly `C^n` on the parameter `p ∈ N` and the
point `y ∈ M`, and let `g : N → M` be `C^m`, with `m + 1 ≤ n`. For a `C^m` form `φ` on `M'`, the
pullbacks `(f p)^* φ` evaluated at `g p` form a section of the bundle of alternating maps on `TM`
along `g`, and this section is `C^m` (`ContMDiffAt.mpullback_form_family`). For the constant
family `f p = f₀` and `g = id` this is `ContMDiffAt.mpullback_form`. The form may itself vary with
the parameter: for forms `φ p` whose section `(p, y) ↦ φ p y` is jointly `C^m`, the pullbacks
`(f p)^* (φ p)` at `g p` again form a `C^m` section along `g`
(`ContMDiffAt.mpullback_form_family_of_family`).

The main instance is the family of **slices** of a form `α` on a product `N × M`: the forms
`α_t = ι_t^* α` on `M` pulled back along the inclusions `ι_t : y ↦ (t, y)`. They depend smoothly on
`(t, y)` (`TauCeti.contMDiff_mpullback_prodMk_form`). So do their exterior derivatives, which are
the slices of the exterior derivative (`TauCeti.SmoothForm.contMDiff_mextDeriv_mpullback_prodMk`).
A smooth form on `ℝ × M` is how a smooth time-dependent family of forms on `M` is represented,
and this joint smoothness is what makes pointwise constructions from the slices, such as Reeb and
Moser vector fields, into smooth time-dependent vector fields. The basic example is the linear
interpolation `α₀ + c(t) (α₁ - α₀)` of two forms (`TauCeti.SmoothForm.lineMapFamily`).

In coordinates, the coordinate expression of a slice in a chart of `M` is that of `α` in a product
chart, precomposed with the inclusion of the second factor (`TauCeti.inChartAt_mpullback_prodMk`).
So for a `C^m` form `α` the coordinate expressions of the slices are jointly `C^m` in the chart
coordinates of the parameter and the point
(`TauCeti.IsSmoothForm.contDiffOn_inChartAt_mpullback_prodMk`).

## Main results

* `ContMDiffAt.mpullback_form_family`: pullbacks along a jointly smooth family of maps, evaluated
  along a smooth map, depend smoothly on the parameter.
* `ContMDiffAt.mpullback_form_family_of_family`: the same for a jointly smooth family of forms.
* `TauCeti.isSmoothForm_of_contMDiffAt_family`: each form of a jointly `C^n` family is `C^n`.
* `ContMDiffAt.continuousAt_apply_curveVelocity_family_of_family`: a jointly continuous family of
  one-forms evaluated on the velocities of a jointly `C¹` family of curves is jointly continuous in
  the parameter and the time.
* `TauCeti.contMDiff_mpullback_prodMk_form`: the slices `ι_t^* α` of a smooth form on `N × M` are
  jointly smooth in `(t, y)`.
* `TauCeti.SmoothForm.contMDiff_mpullback_prodMk`: the same for smooth pullback of smooth forms.
* `TauCeti.SmoothForm.contMDiff_mextDeriv_mpullback_prodMk`: the exterior derivatives of the slices
  of a smooth form on `N × M` are jointly smooth in `(t, y)`.
* `TauCeti.inChartAt_mpullback_prodMk`: the coordinate expression of a slice of a form on `N × M`
  in terms of that of the form in a product chart.
* `TauCeti.IsSmoothForm.contDiffOn_inChartAt_mpullback_prodMk`: the coordinate expressions of the
  slices of a `C^m` form on `N × M` are jointly `C^m` in the chart coordinates of the parameter and
  the point, on the product chart target.
* `TauCeti.SmoothForm.mpullback_prodMk_mpullback_prodMap_id`: reparametrizing a family along
  `g × id` replaces the slice at `u` by the slice at `g u`.
* `TauCeti.SmoothForm.lineMapFamily`, `TauCeti.SmoothForm.mpullback_prodMk_lineMapFamily`: the
  family `t ↦ α₀ + c(t) (α₁ - α₀)` interpolating two forms, as a form on `ℝ × M`.
* `TauCeti.mpullback_prodMk_mpullback_prodMap`: the slices of the pullback of a family along
  `id × g` are the pullbacks along `g` of the slices.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M E' H' M' EN HN N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [TopologicalSpace N] [ChartedSpace HN N] {J : ModelWithCorners ℝ EN HN}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I 1 M] [IsManifold I' 1 M']
  {k : ℕ} {m n : WithTop ℕ∞}

omit [TopologicalSpace N] in
/-- In fibre coordinates centred at `g p₀` and `f p₀ (g p₀)`, the pullback of `φ` along `f p` at
`g p` precomposes the coordinates of `φ` with the coordinates of the derivative of `f p`. The
target tangent trivialization must be valid at `f p (g p)`. -/
theorem inCoordinates_mpullback_family (φ : RoughForm I' M' F k) (f : N → M → M') (g : N → M)
    (p₀ p : N)
    (hp : f p (g p) ∈ (trivializationAt E' (TangentSpace I') (f p₀ (g p₀))).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F (g p₀) (g p) (g p₀) (g p)
        (mpullback I I' (f p) φ (g p)) =
      (ContinuousAlternatingMap.inCoordinates E' F (f p₀ (g p₀)) (f p (g p)) (f p₀ (g p₀))
        (f p (g p)) (φ (f p (g p)))).compContinuousLinearMap
          (inTangentCoordinates I I' g (fun p ↦ f p (g p)) (fun p ↦ mfderiv I I' (f p) (g p))
            p₀ p) := by
  have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
    (F₁ := E) (F₂ := E') (F₃ := F) (V₁ := TangentSpace I) (V₂ := TangentSpace I')
    (V₃ := Trivial M' F) (x₀ := g p₀) (y₀ := f p₀ (g p₀)) (z₀ := f p₀ (g p₀))
    (φ (f p (g p))) (mfderiv I I' (f p) (g p)) hp
  ext v
  simpa only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) (g p₀)),
    Bundle.Trivial.eq_trivialization M' F (trivializationAt F (Trivial M' F) (f p₀ (g p₀))),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_def,
    ContinuousLinearMap.id_apply, inTangentCoordinates, id_eq, mpullback_apply]
    using congrArg (fun a ↦ a v) h

/-- **Pullback of a smooth family of forms along a smooth family of maps.** Let `φ : N → M' → ⋯`
be a family of forms on `M'` whose section `(p, y) ↦ φ p y` along the projection to `M'` is `C^m`
at `(p₀, f p₀ (g p₀))`, let `f : N → M → M'` be jointly `C^n` at `(p₀, g p₀)` and `g : N → M` be
`C^m` at `p₀`, with `m + 1 ≤ n`. Then the pullbacks `(f p)^* (φ p)` at `g p` form a `C^m` section
along `g` at `p₀`. -/
theorem _root_.ContMDiffAt.mpullback_form_family_of_family [IsManifold J 1 N]
    {φ : N → RoughForm I' M' F k} {f : N → M → M'} {g : N → M} {p₀ : N}
    (hφ : ContMDiffAt (J.prod I') (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun q : N × M' ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M' ↦ TangentSpace I' y [⋀^Fin k]→L[ℝ] Trivial M' F y) q.2 (φ q.1 q.2))
      (p₀, f p₀ (g p₀)))
    (hf : ContMDiffAt (J.prod I) I' n (Function.uncurry f) (p₀, g p₀))
    (hg : ContMDiffAt J I m g p₀) (hmn : m + 1 ≤ n) :
    ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) (g p)
        (mpullback I I' (f p) (φ p) (g p))) p₀ := by
  have hfg : ContMDiffAt J I' m (fun p ↦ f p (g p)) p₀ :=
    (hf.of_le ((le_add_of_nonneg_right zero_le_one).trans hmn)).comp p₀
      (contMDiffAt_id.prodMk hg)
  have hcoeff := ((contMDiffAt_continuousAlternatingMap_bundle _).mp hφ).2
  have hc := hcoeff.comp p₀ (contMDiffAt_id.prodMk hfg)
  have hd := hf.mfderiv f g hg hmn
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := E') (G := F) (ι := Fin k) m
  have hp := (hpre.comp_contMDiffAt hd).clm_apply hc
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨hg, hp.congr_of_eventuallyEq ?_⟩
  have hmem : (fun p ↦ f p (g p)) ⁻¹'
      (trivializationAt E' (TangentSpace I') (f p₀ (g p₀))).baseSet ∈ 𝓝 p₀ :=
    hfg.continuousAt.preimage_mem_nhds
      ((trivializationAt E' (TangentSpace I') (f p₀ (g p₀))).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f p₀ (g p₀))))
  filter_upwards [hmem] with p hp
  simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    id_eq] using inCoordinates_mpullback_family (I := I) (φ p) f g p₀ p hp

/-- **Pullback along a smooth family of maps.** Let `f : N → M → M'` be jointly `C^n` at
`(p₀, g p₀)` and `g : N → M` be `C^m` at `p₀`, with `m + 1 ≤ n`. If the form `φ` is `C^m` at
`f p₀ (g p₀)`, then the pullbacks `(f p)^* φ` at `g p` form a `C^m` section along `g` at `p₀`. -/
theorem _root_.ContMDiffAt.mpullback_form_family [IsManifold J 1 N] {φ : RoughForm I' M' F k}
    {f : N → M → M'} {g : N → M} {p₀ : N}
    (hφ : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (φ y)) (f p₀ (g p₀)))
    (hf : ContMDiffAt (J.prod I) I' n (Function.uncurry f) (p₀, g p₀))
    (hg : ContMDiffAt J I m g p₀) (hmn : m + 1 ≤ n) :
    ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) (g p)
        (mpullback I I' (f p) φ (g p))) p₀ :=
  ContMDiffAt.mpullback_form_family_of_family (φ := fun _ ↦ φ)
    (hφ.comp (p₀, f p₀ (g p₀)) contMDiffAt_snd) hf hg hmn

/-! ### Readings of jointly regular families of forms -/

section Readings

variable [IsManifold I ∞ M] {θ : N → RoughForm I M F k}

/-- In the trivialization at `x₀`, a family of forms whose section `(a, x) ↦ θ_a x` is jointly `C^n`
at `p` is jointly `C^n` in the parameter and the point at `p`, when `p` lies over the trivializing
set. -/
theorem _root_.ContMDiffAt.contMDiffAt_trivializationAt_family {n : ℕ∞} {p : N × M}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2)) p)
    (x₀ : M) (hp : p.2 ∈ (chartAt H x₀).source) :
    ContMDiffAt (J.prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) n
      (fun q : N × M ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀
        ⟨q.2, θ q.1 q.2⟩).2) p :=
  ((Trivialization.contMDiffAt_iff (by simpa using hp)).1 hθ).2

/-- In the chart at `x`, the coordinate expressions of a family of forms whose section
`(a, x) ↦ θ_a x` is jointly `C^n` at `(a, x)` are jointly `C^n` in the chart point and the
parameter, at the chart point of `x`. -/
theorem _root_.ContMDiffAt.contMDiffAt_inChartAt_family [I.Boundaryless] {n : ℕ∞} {x : M} {a : N}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) n
      (Function.uncurry fun (z : E) (b : N) ↦ (θ b).inChartAt x z) (extChartAt I x x, a) := by
  have hchart : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x).symm (extChartAt I x x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).of_le
        (by exact_mod_cast le_top)
  have hsymm : ContMDiffAt (𝓘(ℝ, E).prod J) (J.prod I) n
      (fun q : E × N ↦ (q.2, (extChartAt I x).symm q.1)) (extChartAt I x x, a) :=
    contMDiffAt_snd.prodMk (hchart.comp (extChartAt I x x, a) contMDiffAt_fst)
  have h := (hθ.contMDiffAt_trivializationAt_family x (mem_chart_source H x)).comp_of_eq hsymm
    (by rw [extChartAt_to_inv])
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_extChartAt_target x).prod isOpen_univ).mem_nhds
    (show (extChartAt I x x, a) ∈ (extChartAt I x).target ×ˢ (univ : Set N) from
      ⟨mem_extChartAt_target x, mem_univ a⟩)] with q hq
  exact RoughForm.inChartAt_eq_trivializationAt _ x hq.1

end Readings

/-! ### Linear interpolation of two forms -/

end TauCeti
