/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Function.LocallyIntegrable of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Separation.Regular
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Function.Holder
import WeightedYTD.Library.TauCeti.Topology.Algebra.Support

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Local integrability

Local integrability on an open set is equivalent to local integrability on every open subdomain
whose closure is compact and contained in the original set. This form is useful when a proof can be
localized to relatively compact subdomains.

For a right-translation-invariant measure on an additive group with continuous addition, local
integrability is preserved by translating a function onto any set whose translate stays inside the
original domain, and for a measure invariant under left translations and negation it is preserved by
the reflection `y ↦ x - y`. Likewise, for an additive Haar measure on a finite-dimensional real
vector space, it is preserved by a nonzero dilation, and more generally by a linear change of
variables, onto any set whose image stays inside the original domain. For such a measure local
integrability does not depend on the choice of the Haar measure, since any two differ by a finite
positive factor. More generally, precomposition with any continuous map `Φ` with `Φ_* μ ≤ K ν`,
`K ≠ ∞`, carries functions locally integrable for `ν` to functions locally integrable for `μ`.

Local integrability on an open set `V` pulls back along the first projection to `V × Y`, for a
product with a measure finite on compact sets (`MeasureTheory.LocallyIntegrableOn.comp_fst`).

In an order with compact closed intervals, a function locally integrable on `[a, ∞)` is
integrable on every interval `(a, b]`.

On a space with continuous addition and zero, a locally integrable function on an open set agrees
with a globally integrable one on any compact subset and on all sufficiently small translates of it.

Pointwise suprema and infima of locally integrable functions are locally integrable in a
normed lattice with solid norm, and finite sums of functions locally integrable on a set are
locally integrable on it.

Local integrability is a local property: it holds on a set once it holds on an open neighbourhood
of each point of the set.

Local integrability on the trace `U ∩ s` of a closed set on an open set is local integrability on
`U` for the measure restricted to `s`.

A function locally integrable on `s` up to the closure of a null-measurable set `t`, cut off to
`t`, is locally integrable on `s` (`MeasureTheory.LocallyIntegrableOn.indicator_of_closure`).

A function locally integrable on `s` stays so after multiplication by a measurable factor that is
bounded where the function does not vanish
(`MeasureTheory.LocallyIntegrableOn.bdd_mul_of_ne_zero`), and an integer-valued function locally
integrable on `s` has support of finite measure in the compact subsets of `s`
(`MeasureTheory.LocallyIntegrableOn.measure_setOf_intCast_ne_zero_inter_ne_top`). For `f` locally
integrable on a measurable set `s`, the measure `‖f‖ μ` pulled back to the subtype `s` is locally
finite (`MeasureTheory.LocallyIntegrableOn.isLocallyFiniteMeasure_comap_withDensity`).

Pairing a locally integrable function with a fixed vector in an inner product space gives a
locally integrable scalar function, as Mathlib records for `Integrable` and `MemLp`.

For a locally finite measure, Lipschitz postcomposition preserves local integrability on any
set, without a condition on the value of the outer map at zero.

An `Lᵖ` function for a locally finite restriction of a measure to a set, with `1 ≤ p`, is locally
integrable on that set.

Likewise, a function locally integrable on `s` times a continuous function whose compact support
lies in `s`, on either side, is integrable on the whole space, and applying a field of continuous
linear maps that is continuous on a locally closed set `s` to a function locally integrable on `s`
keeps it locally integrable on `s`, as does applying a locally integrable field of operators to a
continuous function. On the whole space, applying a continuous field of operators to a locally
integrable function keeps it locally integrable. Applying a field of operators integrable on a
set `s` to a function continuous on a compact set of full measure for `μ.restrict s` keeps it
integrable on `s`, as does applying a field of operators continuous on such a compact set to a
function integrable on `s`; in a Hausdorff space this applies to `s` compact itself.

A function continuous on a compact set is bounded there, so for a measure finite on compact sets
it lies in every `Lᵖ` on each measurable subset of that compact set. On a compact space, an
integrable function therefore stays integrable after multiplication by a continuous function.
In particular, the squared norm of a continuous compactly supported function is integrable, and so
is the product of a continuous function whose compact support lies in a set `U` with a
function continuous on `U`, as are the coordinatewise pairing `∑ₖ gₖ fₖ` and the weighted squared
length `h ∑ₖ fₖ²` of a continuous family of coordinate vectors `f` compactly supported in `U`, for
`g` and `h` continuous on `U`.

For a locally finite measure, the indicator of a constant on a set that is null-measurable for
the restriction of the measure to `s` is locally integrable on `s`.

A real function with values in `[0, 1]` almost everywhere on a set `s`, and almost everywhere
strongly measurable for the restriction of the measure to `s`, agrees almost everywhere there with a
function that is locally integrable on the whole space and everywhere `[0, 1]`-valued: clamp a
globally strongly measurable representative to `[0, 1]`. The set `s` needs no measurability.

## Main declarations

* `MeasureTheory.LocallyIntegrableOn.comp_add_right_of_mapsTo`: translation onto a smaller set
  preserves local integrability.
* `MeasureTheory.LocallyIntegrable.comp_sub_left`: so does the reflection `y ↦ x - y`.
* `MeasureTheory.LocallyIntegrableOn.comp_continuousLinearEquiv_of_mapsTo`: a linear change of
  variables onto a smaller set preserves local integrability for an additive Haar measure.
* `MeasureTheory.LocallyIntegrableOn.comp_smul_of_mapsTo`: in particular, so does a nonzero
  dilation.
* `MeasureTheory.LocallyIntegrableOn.smul_measure`: multiplying the measure by a finite constant
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.of_isAddHaarMeasure`: on a locally compact second-countable
  group, local integrability for one additive Haar measure gives it for every other.
* `MeasureTheory.LocallyIntegrable.comp_of_map_le`: precomposition with a continuous map whose
  push-forward of `μ` is at most a finite multiple of `ν` preserves local integrability.
* `MeasureTheory.LocallyIntegrable.apply_inv_norm_smul`: the values `G x (‖x‖⁻¹ • x)` of a
  locally integrable operator-valued map on the normalized vectors are locally integrable.
* `MeasureTheory.LocallyIntegrableOn.exists_integrable_eqOn_add_of_isCompact`: localization to
  a compact set and its small translates by a globally integrable function.
* `MeasureTheory.LocallyIntegrableOn.integrableOn_Icc_of_Ici`: local integrability on `[a, ∞)`
  gives integrability on every `[a, b]`, hence
  `MeasureTheory.LocallyIntegrableOn.integrableOn_Ioc_of_Ici` on every `(a, b]`, and
  `MeasureTheory.LocallyIntegrableOn.integrableOn_uIcc_of_Ici` on every `uIcc a b` with `a ≤ b`.
* `MeasureTheory.locallyIntegrableOn_iff_forall_isCompact_closure`: characterization by
  relatively compact open subdomains.
* `MeasureTheory.locallyIntegrableOn_of_forall_exists_mem_nhdsWithin`: local integrability on a
  set follows from local integrability on a neighbourhood within it of each of its points.
* `MeasureTheory.locallyIntegrableOn_indicator_const`: the indicator of a constant on a
  null-measurable set is locally integrable.
* `MeasureTheory.LocallyIntegrableOn.indicator_of_isClosed`: local integrability of relative
  zero extension when the support avoids the added boundary.
* `MeasureTheory.LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport`: a function
  locally integrable on `s`, scaling a function with compact support in `s` that is continuous on
  its support, is integrable.
* `MeasureTheory.LocallyIntegrableOn.integrable_inner_left_of_hasCompactSupport`: a function
  locally integrable on `s`, paired with a vector field with compact support in `s` that is
  continuous on its support, is integrable.
* `MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport`: a locally
  integrable function paired with a continuous compactly supported field is integrable.
* `MeasureTheory.LocallyIntegrableOn.integrable_clm_apply_of_hasCompactSupport` and
  `MeasureTheory.LocallyIntegrableOn.integrable_smul_clm_apply_of_hasCompactSupport`: operator-field
  counterparts for `x ↦ A x (f x)` and `x ↦ φ x • A x (f x)`.
* `MeasureTheory.LocallyIntegrableOn.continuousOn_smul_of_isOpen`: a function locally integrable
  on an open set, times a function continuous on it, is locally integrable on it.
* `MeasureTheory.IntegrableOn.clm_apply_continuousOn_of_ae_mem`: a field of operators integrable
  on a set `s`, applied to a function continuous on a compact set of full measure for
  `μ.restrict s`, is integrable on `s`.
* `MeasureTheory.IntegrableOn.continuousOn_clm_apply_of_ae_mem`: a field of operators continuous
  on a compact set of full measure for `μ.restrict s`, applied to a function integrable on `s`, is
  integrable on `s`.
* `MeasureTheory.locallyIntegrableOn_finsetSum`: finite sums preserve local integrability on a
  set.
* `MeasureTheory.LocallyIntegrable.inner_const`: pairing with a fixed vector preserves local
  integrability.
* `MeasureTheory.LocallyIntegrable.indicator₀`: restriction to a null-measurable set preserves
  local integrability.
* `MeasureTheory.LocallyIntegrableOn.bdd_mul_of_ne_zero`: a factor bounded on the support
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.measure_setOf_intCast_ne_zero_inter_ne_top`: an integer-valued
  locally integrable function has support of finite measure in compact subsets.
* `MeasureTheory.LocallyIntegrableOn.isLocallyFiniteMeasure_comap_withDensity`: the measure
  `‖f‖ μ` on the subtype `s` is locally finite.
* `MeasureTheory.Lp.locallyIntegrableOn`: an `Lᵖ` function on a set, with `1 ≤ p`, is locally
  integrable on it.
* `ContinuousOn.memLp_restrict_of_subset_isCompact`: a function continuous on a compact set is in
  every `Lᵖ` on its measurable subsets.
* `ContinuousOn.memLp_restrict_Icc`: a function continuous on `[a, b]` is in every `Lᵖ` there.
* `Continuous.memLp_restrict_Ioc`: a continuous function is in every `Lᵖ` on a bounded interval
  `(a, b]`.
* `Continuous.memLp_restrict_of_isBounded_of_measure_ne_top`: in a proper metric space, a
  continuous function is in every `Lᵖ` of any measure restricted to a bounded set of finite
  measure, without requiring the set to be measurable.
* `Continuous.memLp_restrict_of_isBounded`: in a proper metric space, a continuous function is in
  every `Lᵖ` on any bounded set, for a measure finite on compact sets.
* `Continuous.integrable_of_support_subset_isCompact`: a continuous function supported in a
  compact set is integrable, without a separation assumption on the domain.
* `Continuous.integrable_norm_pow_of_hasCompactSupport` and
  `Continuous.integrable_norm_sq_of_hasCompactSupport`: a positive power, in particular the
  square, of the norm of a continuous compactly supported function is integrable.
* `Continuous.integrable_sq_of_hasCompactSupport` and
  `ContDiff.integrable_deriv_sq_of_hasCompactSupport`: the square of a continuous compactly
  supported real function, and of the derivative of a `C¹` compactly supported function on `ℝ`,
  is integrable.
* `Continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport`: the same after multiplying by
  the square of a continuous real weight.
* `Continuous.integrable_inner_of_hasCompactSupport_left` and
  `Continuous.integrable_inner_of_hasCompactSupport_right`: the pairing of two continuous
  functions, one of them compactly supported, is integrable.
* `Continuous.integrable_mul_of_continuousOn`: a continuous function compactly supported in
  a set `U`, times a function continuous on `U`, is integrable.
* `Continuous.integrable_smul_of_continuousOn`: the same for a scalar multiple of a continuous
  compactly supported function by a function continuous on `U`, with `U` not required to be open.
* `Continuous.integrable_clm_apply_of_continuousOn`: the same for a continuous compactly
  supported function to which an operator family continuous on `U` is applied.
* `Continuous.integrable_sum_mul_of_continuousOn` and
  `Continuous.integrable_mul_sum_sq_of_continuousOn`: the same for the coordinatewise pairing of a
  family of coordinate vectors continuous on `U` with a continuous one compactly supported in `U`,
  and for the squared length of the latter weighted by a function continuous on `U`.

A function locally integrable for a measure `ν` becomes locally integrable for any measure `ρ`
dominating `ν`, when `ν` has a Lebesgue decomposition with respect to `ρ`, after multiplication
by the Radon–Nikodym derivative `dν/dρ` (`locallyIntegrable_toReal_rnDeriv_smul`).

On a finite-dimensional real normed space, a smooth bump detects the failure of local
integrability: an almost everywhere strongly measurable function `g` that is not locally
integrable has an infinite weighted integral `∫⁻ ψ ‖g‖ₑ = ∞` against some nonnegative smooth
compactly supported weight `ψ`
(`exists_lintegral_ofReal_mul_enorm_eq_top_of_not_locallyIntegrable`).

## Attribution

The characterization uses Mathlib's `exists_open_between_and_isCompact_closure`
to find relatively compact open neighborhoods of individual points.
Compact localization adapts Mathlib's `LocallyIntegrable.integrableOn_nhds_isCompact` to
an open domain and uses `compact_open_separated_add_right` for the translation neighborhood.
Dilation rests on Mathlib's `map_addHaar_smul`, which computes the image of a Haar measure.
A factor continuous on a compact set keeps an integrable function integrable when the function
vanishes off that set (`MeasureTheory.integrable_continuousOn_smul_of_forall_notMem_eq_zero`).
-/

public section

open _root_.MeasureTheory Set TopologicalSpace

namespace MeasureTheory

/-- A finite sum of functions locally integrable on a set is locally integrable on it. This is the
local form of `MeasureTheory.locallyIntegrable_finsetSum`. -/
theorem locallyIntegrableOn_finsetSum {X F ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {s : Set X} (t : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ t, LocallyIntegrableOn (f i) s μ) :
    LocallyIntegrableOn (fun x => ∑ i ∈ t, f i x) s μ := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f
    (fun g => LocallyIntegrableOn g s μ) (fun _ _ => LocallyIntegrableOn.add)
    (fun _ _ => ⟨univ, Filter.univ_mem, integrableOn_zero⟩) hf

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [MeasurableSpace E] [AddGroup E] [TopologicalSpace E]
  [ContinuousAdd E] [BorelSpace E]
  [TopologicalSpace F] [ContinuousENorm F] {mu : Measure E} [mu.IsAddRightInvariant]
  {Omega V : Set E} {u : E → F} {h : E}

/-- Local integrability is preserved by a translation whose image stays in the original
domain. -/
theorem LocallyIntegrableOn.comp_add_right_of_mapsTo
    (hu : LocallyIntegrableOn u Omega mu) (hVO : MapsTo (· + h) V Omega) :
    LocallyIntegrableOn (fun x => u (x + h)) V mu := by
  intro x hx
  obtain ⟨s, hs, hus⟩ := hu (x + h) (hVO hx)
  refine ⟨(· + h) ⁻¹' s, ?_, ?_⟩
  · exact ((continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin hVO) hs
  · simpa only [Function.comp_def] using
      ((measurePreserving_add_right mu h).integrableOn_comp_preimage
        (Homeomorph.addRight h).measurableEmbedding).2 hus

end MeasureTheory

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

open Topology in
/-- **Local integrability is local.** A function is locally integrable on a set `s` as soon as
every point of `s` has a neighbourhood within `s` on which it is locally integrable. -/
theorem locallyIntegrableOn_of_forall_exists_mem_nhdsWithin {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : X → ε} {s : Set X}
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, LocallyIntegrableOn f t μ) :
    LocallyIntegrableOn f s μ := by
  intro x hx
  obtain ⟨t, ht, hf⟩ := h x hx
  exact (hf x (mem_of_mem_nhdsWithin hx ht)).filter_mono (nhdsWithin_le_of_mem ht)

section RelativelyCompactSubdomains

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [LocallyCompactSpace X] [RegularSpace X] {f : X → ε} {Ω : Opens X}

/-- A function is locally integrable on an open set exactly when it is locally integrable on every
open subdomain with compact closure contained in that set. -/
theorem locallyIntegrableOn_iff_forall_isCompact_closure :
    LocallyIntegrableOn f Ω μ ↔
      ∀ V : Opens X, IsCompact (closure (V : Set X)) → closure (V : Set X) ⊆ Ω →
        LocallyIntegrableOn f V μ := by
  constructor
  · intro hf V _ hV
    exact hf.mono_set (subset_closure.trans hV)
  · intro h
    refine locallyIntegrableOn_of_forall_exists_mem_nhdsWithin fun x hx => ?_
    obtain ⟨V, hVo, hxV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton Ω.isOpen
        (singleton_subset_iff.mpr hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds (hxV (mem_singleton x))),
      h ⟨V, hVo⟩ hVc hVΩ⟩

end RelativelyCompactSubdomains

end MeasureTheory

namespace MeasureTheory.LocallyIntegrableOn

section CompactLocalization

open Filter Topology

variable {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [AddZeroClass E]
  [ContinuousAdd E] [OpensMeasurableSpace E] [TopologicalSpace F]
  [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {μ : Measure E} {u : E → F} {s K : Set E}

/-- A function locally integrable on an open set agrees with a globally integrable function
on all sufficiently small translates of each compact subset; taking the translation `0` shows that
they agree on the subset itself. -/
theorem exists_integrable_eqOn_add_of_isCompact (hu : LocallyIntegrableOn u s μ)
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ w : E → F, Integrable w μ ∧ ∀ᶠ y in 𝓝 (0 : E), ∀ x ∈ K, w (x + y) = u (x + y) := by
  obtain ⟨U, hU, hKU, huU⟩ : ∃ U, IsOpen U ∧ K ⊆ U ∧ IntegrableOn u U μ := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, Subset.rfl, integrableOn_empty⟩
    · rintro A B hAB ⟨U, hU, hBU, huU⟩
      exact ⟨U, hU, hAB.trans hBU, huU⟩
    · rintro A B ⟨U, hU, hAU, huU⟩ ⟨V, hV, hBV, huV⟩
      exact ⟨U ∪ V, hU.union hV, union_subset_union hAU hBV, huU.union huV⟩
    · intro x hx
      obtain ⟨V, hV, huV⟩ := hu x (hKs hx)
      rw [hs.nhdsWithin_eq (hKs hx)] at hV
      obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
      exact ⟨U, nhdsWithin_le_nhds (hU.mem_nhds hxU),
        U, hU, Subset.rfl, huV.mono_set hUV⟩
  refine ⟨U.indicator u, (integrable_indicator_iff hU.measurableSet).2 huU, ?_⟩
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_add_right hK hU hKU
  filter_upwards [hV] with y hy x hx
  exact indicator_of_mem (hKV ⟨x, hx, y, hy, rfl⟩) u

end CompactLocalization

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section RelativeExtension

variable [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {f : X → F} {s t K : Set X}

/-- Extension by zero preserves local integrability on `t` when the function vanishes off a
closed set `K` and `t ∩ K` lies in its original domain `s`, which is null-measurable. The support
may meet the boundary of `t`; it need not be compact. -/
theorem indicator_of_isClosed (hf : LocallyIntegrableOn f s μ) (hs : NullMeasurableSet s μ)
    (ht : IsLocallyClosed t) (hK : IsClosed K) (hKs : t ∩ K ⊆ s)
    (hzero : ∀ᵐ x ∂μ.restrict s, x ∉ K → f x = 0) :
    LocallyIntegrableOn (s.indicator f) t μ := by
  apply (locallyIntegrableOn_iff ht).2
  intro C hCt hC
  have hCK : C ∩ K ⊆ s := fun x hx => hKs ⟨hCt hx.1, hx.2⟩
  have hi := (hf.integrableOn_compact_subset hCK (hC.inter_right hK)).integrable_indicator
    (hC.isClosed.measurableSet.inter hK.measurableSet)
  refine (hi.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem hC.isClosed.measurableSet,
    ((ae_restrict_iff'₀ hs).1 hzero).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hxC hx
  by_cases hxK : x ∈ K
  · simp [hxC, hxK, hCK ⟨hxC, hxK⟩]
  · by_cases hxs : x ∈ s
    · simp [hxC, hxK, hxs, hx hxs hxK]
    · simp [hxC, hxK, hxs]

end RelativeExtension

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.Lp

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {s : Set X} [IsLocallyFiniteMeasure (μ.restrict s)] [NormedAddCommGroup E]
  {p : ENNReal}

/-- An `Lᵖ` function on `s`, for `1 ≤ p` and a measure whose restriction to `s` is locally finite,
is locally integrable on `s`. -/
theorem locallyIntegrableOn (g : Lp E p (μ.restrict s)) (hp : 1 ≤ p) :
    LocallyIntegrableOn g s μ := by
  intro x _
  obtain ⟨U, hU, hgU⟩ := ((Lp.memLp g).locallyIntegrable hp) x
  refine ⟨s ∩ U, inter_mem_nhdsWithin s hU, ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (inter_subset_left (s := s) (t := U))]
  exact Integrable.mono_measure hgU (Measure.restrict_mono inter_subset_right le_rfl)

end MeasureTheory.Lp

section ContinuousOn

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]

/-- A function continuous on a compact set `K` lies in every `Lᵖ` on each measurable subset of
`K`, for a measure that is finite on compact sets: it is bounded there, and the subset has finite
measure. -/
theorem ContinuousOn.memLp_restrict_of_subset_isCompact {f : X → E} {K s : Set X}
    (hf : ContinuousOn f K) (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K)
    (p : ENNReal) : MemLp f p (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) :=
    isFiniteMeasure_restrict.2 (measure_lt_top_of_subset hsK hK.measure_lt_top.ne).ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable_of_subset_isCompact hK hs hsK) C
    ((ae_restrict_iff' hs).2 (ae_of_all _ fun x hx => hC x (hsK hx)))

end ContinuousOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [SecondCountableTopologyEither X 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] {μ : Measure X} {s : Set X} {f : X → E} {g : X → 𝕜}

/-- A function locally integrable on an open set stays locally integrable on it after
multiplication by a function continuous on the set. Unlike
`MeasureTheory.LocallyIntegrableOn.continuousOn_smul`, this needs no local compactness: near each
point the factor is bounded and measurable on a small open set. -/
theorem continuousOn_smul_of_isOpen (hs : IsOpen s) (hf : LocallyIntegrableOn f s μ)
    (hg : ContinuousOn g s) : LocallyIntegrableOn (fun x => g x • f x) s μ := by
  intro x hx
  obtain ⟨t, ht, hft⟩ := hf x hx
  rw [hs.nhdsWithin_eq hx] at ht
  have hgx : ∀ᶠ y in nhds x, ‖g y‖ ≤ ‖g x‖ + 1 :=
    ((hg.continuousAt (hs.mem_nhds hx)).norm.tendsto.eventually
      (gt_mem_nhds (lt_add_one ‖g x‖))).mono fun _ h => h.le
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem ht hgx)
    (hs.mem_nhds hx))
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), ?_⟩
  exact ((hft.mono_set (fun y hy => (hVsub hy).1.1)).bdd_smul (‖g x‖ + 1)
    ((hg.mono fun y hy => (hVsub hy).2).aestronglyMeasurable hV.measurableSet)
    (ae_restrict_of_forall_mem hV.measurableSet fun y hy => (hVsub hy).1.2))

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

section CompactlySupportedSmul

variable {E F 𝕜 : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [T2Space E] [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [SecondCountableTopologyEither E 𝕜] {μ : Measure E}

/-- A factor continuous on a compact set `s` keeps an integrable function integrable when the
function vanishes off `s`. -/
theorem integrable_continuousOn_smul_of_forall_notMem_eq_zero {s : Set E}
    (hs : IsCompact s) {w : E → F} (hw : Integrable w μ) (hw0 : ∀ x ∉ s, w x = 0)
    {f : E → 𝕜} (hf : ContinuousOn f s) : Integrable (fun x => f x • w x) μ :=
  (hw.integrableOn.continuousOn_smul hf hs).integrable_of_forall_notMem_eq_zero
    fun x hx => by simp [hw0 x hx]

end CompactlySupportedSmul

end MeasureTheory
