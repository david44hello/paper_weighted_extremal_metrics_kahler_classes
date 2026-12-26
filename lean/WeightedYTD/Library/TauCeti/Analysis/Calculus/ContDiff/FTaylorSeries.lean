/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Shortened copy of the module TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.FDeriv.Submodule
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Taylor derivative series: transport, limits, and gluing

`HasFTaylorSeriesUpToOn.apply_mem_of_mapsTo`: for a Taylor derivative series `q` of `f` up to
order `n` on a set `s` of unique differentiability, if `f` maps `s` into a closed subspace, then
the coefficients `q x m` take values there at every `x ∈ s` and every order `m ≤ n`. The proof
uses the closed-subspace derivative criterion at each successive order; on a set of unique
differentiability the tangent cone densely spans the domain, so derivatives within the set stay
in the subspace.

`LinearIsometry.exists_hasFTaylorSeriesUpToOn_of_comp`: a Taylor derivative series of `i ∘ f` up
to order `n` on a set `s` lifts through a linear isometry `i` to one of `f` on `s` when its
coefficients of orders `m ≤ n` at points of `s` lie in the range of `i`; this lifting does not
require the range to be closed.

These set versions adapt the arguments of the global results
`HasFTaylorSeriesUpTo.apply_mem_of_range_subset` and
`LinearIsometry.exists_hasFTaylorSeriesUpTo_of_comp`, which are their specializations to
`Set.univ`.

Over a real or complex normed field, locally uniform limits of the coefficients of Taylor
derivative series are again Taylor derivative series, provided the underlying functions converge
pointwise. This is the derivative-compatibility step in completeness of smooth function spaces.
The set need not be open: it suffices that each of its points has a convex neighbourhood within
it, as for the closed half-spaces and orthants that are the chart targets of manifolds with
boundary or corners. The limit argument along segments in those neighbourhoods is
`Convex.hasFDerivWithinAt_of_tendstoLocallyUniformlyOn`.
`IsOpen.exists_smooth_of_locallyUniform_jet_limits` specializes this to canonical iterated
derivatives on an open set, recovering a smooth limit with those derivatives, and
`IsOpen.exists_contDiffOn_tendstoLocallyUniformlyOn_iteratedFDeriv` produces a `Cᵏ` limit of maps
whose derivatives through order `k` are uniformly Cauchy on compact sets, for a complete target.

Taylor series with matching coefficients glue across two closed sets on their union.
For a closed cover of the whole space this gives a global piecewise Cᵏ criterion.
Finite sums and constant scalar multiples carry the corresponding coefficientwise series.
Basic evaluation and identity formulas for `ftaylorSeries` are also provided
(`TauCeti.ftaylorSeries_apply`, `TauCeti.ftaylorSeries_id`).
-/

public section

open Filter Set
open scoped ContDiff Topology

variable {𝕜 D F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : D → F} {q : D → FormalMultilinearSeries 𝕜 D F}
  {S : Submodule 𝕜 F}

/-- Let `q` be a Taylor derivative series up to order `n` of `f` on a set `s` of unique
differentiability, and let `f` map `s` into a closed subspace. Then at every point `x ∈ s`, the
coefficients of every order `m ≤ n` take values in that subspace. -/
theorem HasFTaylorSeriesUpToOn.apply_mem_of_mapsTo
    {s : Set D} (hq : HasFTaylorSeriesUpToOn n f q s) (hs : UniqueDiffOn 𝕜 s)
    (hS : IsClosed (S : Set F))
    (hf : MapsTo f s S) (m : ℕ) (hm : m ≤ n) {x : D} (hx : x ∈ s)
    (v : Fin m → D) : q x m v ∈ S := by
  let R (m : ℕ) : Submodule 𝕜 (D [×m]→L[𝕜] F) :=
    { carrier := {a | ∀ v, a v ∈ S}
      zero_mem' := fun _ ↦ S.zero_mem
      add_mem' := fun ha hb v ↦ S.add_mem (ha v) (hb v)
      smul_mem' := fun c _ ha v ↦ S.smul_mem c (ha v) }
  have hR (m : ℕ) : IsClosed (R m : Set (D [×m]→L[𝕜] F)) := by
    -- Unfold the carrier so closedness follows from the evaluation preimages.
    change IsClosed {a : D [×m]→L[𝕜] F | ∀ v, a v ∈ S}
    simp only [ofPred_forall]
    exact isClosed_iInter fun v ↦ hS.preimage (continuous_eval_const v)
  induction m generalizing x with
  | zero =>
    rw [hq.zero_eq' hx]
    exact hf hx
  | succ m ih =>
    have hmn : (m : WithTop ℕ∞) < n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hm
    let A := (q x (m + 1)).curryLeft
    let P := (R m).comap A.toLinearMap
    have hP : IsClosed (P : Set D) := (hR m).preimage A.continuous
    have hcone : tangentConeAt 𝕜 s x ⊆ P := fun u hu ↦
      (hq.fderivWithin m hmn x hx).apply_mem_of_eventually_sub_mem (hR m)
        (eventually_mem_nhdsWithin.mono fun y hy ↦ (R m).sub_mem
          (ih (le_of_lt hmn) hy) (ih (le_of_lt hmn) hx)) hu
    have hv : A (v 0) ∈ R m :=
      closure_minimal (Submodule.span_le.mpr hcone) hP ((hs x hx).dense_tangentConeAt _)
    simpa only [A, ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      using hv (Fin.tail v)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A Taylor derivative series of `i ∘ f` up to order `n` on a set `s` lifts through the linear
isometry `i` to a Taylor derivative series of `f` up to order `n` on `s`, when its coefficients of
orders `m ≤ n` at points of `s` lie in the range of `i`. -/
theorem LinearIsometry.exists_hasFTaylorSeriesUpToOn_of_comp (i : E →ₗᵢ[𝕜] F)
    {s : Set D} {f : D → E} {n : WithTop ℕ∞} {q : D → FormalMultilinearSeries 𝕜 D F}
    (hq : HasFTaylorSeriesUpToOn n (i ∘ f) q s)
    (hQ : ∀ m : ℕ, m ≤ n → ∀ x ∈ s, ∀ v, q x m v ∈ i.toLinearMap.range) :
    ∃ p : D → FormalMultilinearSeries 𝕜 D E, HasFTaylorSeriesUpToOn n f p s := by
  classical
  -- Postcomposition by an isometry is itself isometric, and hence is an embedding.
  let J (m : ℕ) : (D [×m]→L[𝕜] E) →ₗᵢ[𝕜] (D [×m]→L[𝕜] F) :=
    { toLinearMap := (ContinuousLinearMap.compContinuousMultilinearMapL
        𝕜 (fun _ : Fin m ↦ D) E F i.toContinuousLinearMap).toLinearMap
      norm_map' := i.norm_compContinuousMultilinearMap }
  let p : D → FormalMultilinearSeries 𝕜 D E := fun x m ↦
    if h : (m : WithTop ℕ∞) ≤ n ∧ x ∈ s then
      i.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((q x m).codRestrict i.toLinearMap.range (hQ m h.1 x h.2))
    else 0
  have hJp (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ n) :
      EqOn (J m ∘ (p · m)) (q · m) s := by
    intro x hx
    ext v
    -- Evaluation of postcomposition applies the isometry to the evaluated coefficient.
    change i (p x m v) = q x m v
    have h : (m : WithTop ℕ∞) ≤ n ∧ x ∈ s := ⟨hm, hx⟩
    simp only [p, dite_eq_left h, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply]
    exact congrArg Subtype.val (i.equivRange.apply_symm_apply ⟨q x m v, hQ m hm x hx v⟩)
  have hc (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ n) : ContinuousOn (p · m) s :=
    (J m).isEmbedding.isInducing.continuousOn_iff.2 ((hq.cont m hm).congr (hJp m hm))
  refine ⟨p, ⟨?_, ?_, hc⟩⟩
  · intro x hx
    apply i.injective
    rw [ContinuousMultilinearMap.curry0_apply]
    -- At order zero the same postcomposition can be read before evaluating the empty tuple.
    change (J 0 (p x 0)) 0 = (i ∘ f) x
    calc
      _ = q x 0 0 := DFunLike.congr_fun (hJp 0 (by simp) hx) 0
      _ = _ := by rw [← ContinuousMultilinearMap.curry0_apply, hq.zero_eq x hx]
  · intro m hm x hx
    have hs : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n := ENat.add_one_natCast_le_withTop_of_lt hm
    have hd : (J m).toContinuousLinearMap.comp (p x (m + 1)).curryLeft =
        (q x (m + 1)).curryLeft := by
      ext v w
      exact DFunLike.congr_fun (hJp (m + 1) hs hx) (Fin.cons v w)
    exact HasFDerivWithinAt.of_comp_of_isEmbedding (t := Set.univ)
      (by rw [nhdsWithin_univ]; exact hc m (le_of_lt hm) x hx)
      (J m).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt (J m).isEmbedding
      (by simpa only [hd] using hq.fderivWithin m hm x hx)
      (eventually_mem_nhdsWithin.mono fun _ hy ↦ hJp m (le_of_lt hm) hy) hx


