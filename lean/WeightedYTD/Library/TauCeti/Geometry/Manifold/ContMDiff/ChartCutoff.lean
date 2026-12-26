/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Cutting a function off in a chart

Let `u` be a `C¹` real function on a manifold without boundary and `b` a smooth bump function on
the model space, centred at the chart image of a point `c`, whose closed support ball lies in the
target of the extended chart at `c`. The product `y ↦ b y * u ((extChartAt I c).symm y)` is then a
compactly supported `C¹` function on the model space, agreeing with the coordinate expression of
`u` where `b = 1`. This is the standard way to localize an estimate from the model space to a
manifold. This file records its regularity and the bound on its derivative.

Conversely, a compactly supported function on the model space whose support lies in the chart
target is the coordinate expression of a compactly supported function on the manifold, extended by
zero outside the chart. This is the standard way to transplant a test function from the model
space to a manifold.

## Main results

* `ContDiff.mul_comp_extChartAt_symm`: a `C^n` function supported in the chart target, times the
  coordinate expression of a `C^n` function, is `C^n`.
* `ContDiffBump.contDiff_mul_comp_extChartAt_symm`: the cut-off coordinate expression is `C¹`.
* `ContDiffBump.norm_fderiv_mul_comp_extChartAt_symm_le`: in the chart target its derivative is
  bounded by the derivative of the coordinate expression plus `G |u|`, where `G` bounds the
  derivative of the bump.
* `ContDiffBump.fderiv_mul_comp_extChartAt_symm_eq_zero`: its derivative vanishes outside the
  closed support ball of the bump.
* `OpenPartialHomeomorph.contMDiff_indicator_comp_extend_of_tsupport_subset`: for a chart `e` of
  the maximal atlas, a `C^n` function on the model space, read in the chart and extended by zero
  outside the chart source, is `C^n` when its support closes up inside the chart source.
* `OpenPartialHomeomorph.contMDiff_indicator_comp_extend`: the same for a `C^n` function on the
  model space with compact support in the target of the extended chart.
* `OpenPartialHomeomorph.exists_contMDiff_eq_comp_prodMap`: the same through the product of two
  charts, giving a compactly supported `C^n` function on a product of manifolds.
* `PartialDiffeomorph.contMDiff_indicator_comp`: the same through a partial diffeomorphism to
  another manifold, such as a chart to a vector space other than the model space; its support
  lies in the compact set `κ⁻¹ (supp w)`
  (`OpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport`).
* `TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq`: a `C^n` function on the model
  space with compact support in the chart target is the coordinate expression of a compactly
  supported `C^n` function on the manifold, and
  `TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_comp_symm_eq`, the same for a function
  read through a continuous linear equivalence with the model space.
* `TauCeti.Manifold.exists_contDiff_eq_comp_extChartAt_symm`: conversely, a `C^n` function
  (`n ≤ ∞`) on a finite-dimensional manifold without boundary supported in the chart preimage of a
  coordinate ball has a compactly supported `C^n` coordinate expression on the model space,
  supported in any larger concentric ball inside the chart target.
* `TauCeti.Manifold.exists_contMDiff_transplant`: a `C^n` nonnegative function on the model space
  supported in a compact subset of a coordinate ball transplants to a `C^n` nonnegative compactly
  supported function on the manifold supported in any prescribed set containing the chart
  preimage of the ball.
* `TauCeti.Manifold.exists_contMDiff_eq_comp_extChartAt`: a `C^n` map from the model space to a
  manifold that is constant outside a closed ball in the chart target is the coordinate expression
  of a `C^n` map on the manifold, constant off the chart domain.
-/

public section

open Function Metric Set
open scoped Manifold

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : WithTop ℕ∞}
  {e : OpenPartialHomeomorph M H} {w : E → F}

omit [NormedSpace 𝕜 F] [ChartedSpace H M] in
/-- For a function `w` on the model space whose support is a compact subset of the target of the
extended chart `e.extend I`, the function equal to `w ∘ e.extend I` on the chart source and to `0`
elsewhere is supported in the chart preimage of the support of `w`. -/
theorem tsupport_indicator_comp_extend_subset (hwc : HasCompactSupport w)
    (hwe : tsupport w ⊆ (e.extend I).target) :
    tsupport (e.source.indicator (w ∘ e.extend I)) ⊆ (e.extend I).symm '' tsupport w := by
  refine closure_minimal (fun x hx ↦ ?_)
    (hwc.isCompact.image_of_continuousOn (e.continuousOn_extend_symm.mono hwe)).isClosed
  by_cases hxs : x ∈ e.source
  · rw [mem_support, indicator_of_mem hxs] at hx
    exact ⟨e.extend I x, subset_tsupport _ hx, e.extend_left_inv hxs⟩
  · exact absurd (indicator_of_notMem hxs _) hx

omit [T2Space M] in
/-- **Transplanting a function through an arbitrary chart.** For a chart `e` of the maximal `C^n`
atlas and a `C^n` function `w` on the model space, the function equal to `w ∘ e.extend I` on the
chart source and to `0` elsewhere is `C^n` as soon as its support closes up inside the chart
source. -/
theorem contMDiff_indicator_comp_extend_of_tsupport_subset (he : e ∈ IsManifold.maximalAtlas I n M)
    (hw : ContDiff 𝕜 n w) (hs : tsupport (e.source.indicator (w ∘ e.extend I)) ⊆ e.source) :
    ContMDiff I 𝓘(𝕜, F) n (e.source.indicator (w ∘ e.extend I)) := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  -- On the chart source, the function is the coordinate expression `w ∘ e.extend I`.
  refine ContMDiffAt.congr_of_eventuallyEq (f := w ∘ e.extend I) ?_
    (Filter.eventually_of_mem (e.open_source.mem_nhds (hs hx)) fun z hz ↦ indicator_of_mem hz _)
  exact hw.contMDiff.contMDiffAt.comp _ (e.contMDiffAt_extend he (hs hx))

/-- **Transplanting a compactly supported function through an arbitrary chart.** For a chart `e`
of the maximal `C^n` atlas, and a `C^n` function `w` on the model space whose support is a compact
subset of the target of the extended chart `e.extend I`, the function equal to `w ∘ e.extend I` on
the chart source and to `0` elsewhere is `C^n`. -/
theorem contMDiff_indicator_comp_extend (he : e ∈ IsManifold.maximalAtlas I n M)
    (hw : ContDiff 𝕜 n w) (hwc : HasCompactSupport w) (hwe : tsupport w ⊆ (e.extend I).target) :
    ContMDiff I 𝓘(𝕜, F) n (e.source.indicator (w ∘ e.extend I)) :=
  contMDiff_indicator_comp_extend_of_tsupport_subset he hw
    ((tsupport_indicator_comp_extend_subset hwc hwe).trans (image_subset_iff.2 fun y hy ↦ by
      simpa only [e.extend_source, mem_preimage] using (e.extend I).map_target (hwe hy)))

end OpenPartialHomeomorph

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **Transplanting a function from a chart.** A `C^n` function `w` on the model space whose
support is a compact subset of the target of the extended chart at `c` is, on that target, the
coordinate expression of a compactly supported `C^n` function `u` on `M` whose support lies in the
chart preimage of the support of `w`. -/
theorem exists_contMDiff_comp_extChartAt_symm_eq {n : WithTop ℕ∞} [IsManifold I n M] {c : M}
    {w : E → F} (hw : ContDiff 𝕜 n w) (hwc : HasCompactSupport w)
    (hwt : tsupport w ⊆ (extChartAt I c).target) :
    ∃ u : M → F, ContMDiff I 𝓘(𝕜, F) n u ∧ HasCompactSupport u ∧
      tsupport u ⊆ (extChartAt I c).symm '' tsupport w ∧
      ∀ y ∈ (extChartAt I c).target, u ((extChartAt I c).symm y) = w y := by
  -- `extChartAt I c` is `(chartAt H c).extend I` by definition; unfolding it lets the lemmas
  -- about `e.extend I` with `e = chartAt H c` match syntactically.
  unfold extChartAt at hwt ⊢
  have hsupp := (chartAt H c).tsupport_indicator_comp_extend_subset hwc hwt
  have hK : IsCompact (((chartAt H c).extend I).symm '' tsupport w) :=
    hwc.isCompact.image_of_continuousOn ((chartAt H c).continuousOn_extend_symm.mono hwt)
  refine ⟨_, (chartAt H c).contMDiff_indicator_comp_extend
    (IsManifold.chart_mem_maximalAtlas c) hw hwc hwt,
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp, fun y hy ↦ ?_⟩
  -- On the chart target, the function is `w` read through the chart and its inverse.
  rw [indicator_of_mem (by
    simpa only [(chartAt H c).extend_source] using ((chartAt H c).extend I).map_target hy)]
  exact congrArg w (((chartAt H c).extend I).right_inv hy)

/-- **Transplanting a function from a chart through a linear equivalence.** For a continuous
linear equivalence `L` from the model space to `E'`, a `C^n` function `w` on `E'` with compact
support which `L⁻¹` maps into the target of the extended chart at `c` is, read through `L⁻¹` and
the inverse chart, the coordinate expression of a compactly supported `C^n` function `u` on `M`
whose support lies in the chart preimage of the image of the support of `w` under `L⁻¹`. -/
theorem exists_contMDiff_comp_extChartAt_symm_comp_symm_eq {n : WithTop ℕ∞} [IsManifold I n M]
    {c : M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (L : E ≃L[𝕜] E')
    {w : E' → F} (hw : ContDiff 𝕜 n w) (hwc : HasCompactSupport w)
    (hwt : MapsTo L.symm (tsupport w) (extChartAt I c).target) :
    ∃ u : M → F, ContMDiff I 𝓘(𝕜, F) n u ∧ HasCompactSupport u ∧
      tsupport u ⊆ (extChartAt I c).symm '' (L.symm '' tsupport w) ∧
      ∀ y, L.symm y ∈ (extChartAt I c).target → u ((extChartAt I c).symm (L.symm y)) = w y := by
  -- Apply `exists_contMDiff_comp_extChartAt_symm_eq` to `w ∘ L`, supported in `L⁻¹ (tsupport w)`.
  have hts : tsupport (w ∘ L) = L.symm '' tsupport w := by
    rw [L.image_symm_eq_preimage]
    exact tsupport_comp_eq_preimage w L.toHomeomorph
  obtain ⟨u, hu, huc, hut, hu_eq⟩ := exists_contMDiff_comp_extChartAt_symm_eq (c := c)
    (hw.comp L.contDiff) (hwc.comp_homeomorph L.toHomeomorph)
    (hts ▸ mapsTo_iff_image_subset.1 hwt)
  refine ⟨u, hu, huc, hts ▸ hut, fun y hy ↦ ?_⟩
  rw [hu_eq _ hy, Function.comp_apply, L.apply_symm_apply]

end TauCeti.Manifold


