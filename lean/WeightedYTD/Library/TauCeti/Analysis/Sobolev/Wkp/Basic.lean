/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Sobolev.Wkp.Basic of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.GraphStep.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Sobolev.W1p.Basic
import WeightedYTD.Library.TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.Normed.Affine.MazurUlam

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Arbitrary-order weak Sobolev spaces

This file constructs the real-valued Sobolev space `W^{k,p}(Ω)` for every natural number
`k`, on an open subset of a finite-dimensional real inner product space.  The first-order stage
is `TauCeti.W1p`.  Every successor stage applies `TauCeti.WeakDerivStep` to the highest weak
derivative of the preceding stage.  Thus an element of `W^{k+1,p}(Ω)` records an element of
`W^{k,p}(Ω)` and an `Lᵖ` weak derivative of its order-`k` derivative.

The iterated derivative fields are basis-free.  `TauCeti.IteratedGradient E 0` is `E`, the weak
gradient identified with a linear functional by the real inner product, and
`TauCeti.IteratedGradient E (j+1)` adds one continuous-linear derivative direction on the left.
Consequently the highest field of `W^{k+1,p}` has type
`Lᵖ(Ω; TauCeti.IteratedGradient E k)`.

Every stage is a closed weak-derivative graph, hence complete.  No boundedness or boundary
regularity of `Ω` is used.  The norm of `W^{1,p}(Ω)` is that of `TauCeti.W1p`: the `Lᵖ` norm of
the pointwise Euclidean norm of the value and the gradient.  Each later stage takes the Euclidean
product norm of its two components, so at every order `k + 2` and for every `p` the squared norm is
the sum of the squared norm of the one-order-lower component and the squared norm of the highest
weak derivative.  At order one this identity holds for `p = 2` but not in general; it fails, for
instance, for `sin` in `W^{1,∞}(ℝ)`.  The derivative fields above first order carry operator norms,
so the norm of `W^{k,2}(Ω)` with `k ≥ 2` need not be induced by an inner product: on
`Ω = (0,1)² ⊆ ℝ²`, for instance, `x²/2` and `y²/2` violate the parallelogram law.  It is a
Banach-space norm, not in general the Hilbert-space norm of `H^k(Ω)`.

For finite `p`, the full iterated weak-derivative graph topology is second countable, hence
separable. No separability assertion is made for `p = ∞`.

## Implementation notes

The bundled stage machinery `TauCeti.SobolevStage`, `TauCeti.firstSobolevStage`,
`TauCeti.SobolevStage.next`, and `TauCeti.sobolevStage` is public on purpose: it is what indexes
the type `TauCeti.Wkp`, so its normed, complete structure and the order `0` and `1` boundary cases
are recovered by unfolding it rather than by transport.  `TauCeti.firstSobolevStage`,
`TauCeti.SobolevStage.next`, and `TauCeti.Wkp` are reducible.  The recursion
`TauCeti.sobolevStage` is exposed but semireducible, so that at a concrete order instance search
stops at `(sobolevStage j).Space` and finds the
`TauCeti.SobolevStage` shortcut instances keyed there.  The shortcut instances are provided at both
the bundled-stage and `Wkp` indexings so instance search need not rederive these structures
through the recursion.  The identifications of `Wkp … 1` with `TauCeti.W1p` and of
`Wkp … (k + 2)` with a `TauCeti.WeakDerivStep` are therefore definitional but not reducible, and
`rw` and `simp` do not unfold `TauCeti.sobolevStage` to match across them in either direction: a
lemma stated for `TauCeti.W1p` or `TauCeti.WeakDerivStep` applied to a `Wkp … 1` or
`Wkp … (k + 2)` term, and a `Wkp`-indexed lemma applied to a term typed as `TauCeti.W1p` or
`TauCeti.WeakDerivStep`, must both be given their argument explicitly.
The projections below are sealed instead, and are used through their characteristic equations
`TauCeti.Wkp.lowerOrder_zero`, `TauCeti.Wkp.lowerOrder_succ`, `TauCeti.Wkp.iteratedGradient_zero`,
`TauCeti.Wkp.iteratedGradient_succ`, `TauCeti.Wkp.value_zero`, and `TauCeti.Wkp.value_succ`.

## Main declarations

* `TauCeti.Wkp`: `W^{k,p}(Ω)`, with `Wkp 0 = Lᵖ(Ω)` and `Wkp 1 = W1p`.
* `TauCeti.Wkp.lowerOrder`: the continuous projection `W^{k+1,p} → W^{k,p}`.
* `TauCeti.Wkp.toOrderL`: continuous linear truncation `W^{k,p}(Ω) →L[ℝ] W^{j,p}(Ω)` for `j ≤ k`.
* `TauCeti.Wkp.iteratedGradient`: the highest weak derivative of a positive-order Sobolev function.
* `TauCeti.Wkp.antilipschitzWith_lowerOrderL_prod_iteratedGradientL`: the lower-order part and the
  highest weak derivative together embed `W^{k+1,p}(Ω)` antilipschitz.
* `TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient`: adjacent recorded derivatives satisfy the weak
  derivative identity.
* `TauCeti.Wkp.ae_value_add_sum_eq`: almost everywhere, the value of a sum of Sobolev functions is
  the sum of the almost-everywhere values of the summands.
* `TauCeti.Wkp.tendsto_eLpNorm_sub_of_tendsto`: convergence in `W^{k,p}(Ω)` gives convergence in
  `Lᵖ(Ω)` of any almost-everywhere representatives of the values.

## References

The iterated weak-derivative definition and closed-graph completeness argument follow
L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace

universe u

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 <= p)]

/-- The bundled data used to iterate weak-derivative graph spaces.  Its `j`th stage carries the
space of order `j + 1` and its highest derivative projection. -/
structure SobolevStage (mu : Measure E) (Omega : Opens E)
    (p : ENNReal) [Fact (1 <= p)] (j : ℕ) where
  /-- The Sobolev space of order `j + 1`. -/
  Space : Type u
  /-- The normed additive commutative group structure on the order-`j + 1` Sobolev space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The normed `ℝ`-space structure on the order-`j + 1` Sobolev space. -/
  [normedSpace : NormedSpace ℝ Space]
  /-- The completeness instance for the order-`j + 1` Sobolev space. -/
  [completeSpace : CompleteSpace Space]
  /-- The continuous projection to the highest weak derivative field. -/
  iteratedGradientL : Space →L[ℝ] Lp (IteratedGradient E j) p (mu.restrict Omega)

/-- The first stage of the arbitrary-order construction is `W1p`, whose highest-derivative
projection is the weak gradient. -/
@[reducible, expose] def firstSobolevStage : SobolevStage mu Omega p 0 where
  Space := W1p mu Omega p
  iteratedGradientL := W1p.gradient

/-- Adjoin the weak derivative of a stage's highest derivative field. -/
@[reducible, expose] def SobolevStage.next {j : ℕ} (S : SobolevStage mu Omega p j) :
    SobolevStage mu Omega p (j + 1) :=
  letI : NormedAddCommGroup S.Space := S.normedAddCommGroup
  letI : NormedSpace ℝ S.Space := S.normedSpace
  letI : CompleteSpace S.Space := S.completeSpace
  { Space := WeakDerivStep mu Omega p S.iteratedGradientL
    iteratedGradientL := WeakDerivStep.weakFDerivL S.iteratedGradientL }

/-- The `j`th iterated weak-derivative stage, representing Sobolev order `j + 1`. -/
@[expose] def sobolevStage : (j : ℕ) → SobolevStage mu Omega p j
  | 0 => firstSobolevStage
  | j + 1 => (sobolevStage j).next

@[instance_reducible, expose] def SobolevStage.instNormedAddCommGroup
    (j : ℕ) : NormedAddCommGroup
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space :=
  (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).normedAddCommGroup

attribute [instance] SobolevStage.instNormedAddCommGroup

@[instance_reducible, expose] def SobolevStage.instNormedSpace
    (j : ℕ) : NormedSpace ℝ
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space :=
  (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).normedSpace

attribute [instance] SobolevStage.instNormedSpace

/-- The arbitrary-order, real-valued weak Sobolev space `W^{k,p}(Ω)`.  At order zero this is
`Lᵖ(Ω)`; order one is `W1p`; every further order adjoins the weak derivative of the highest
derivative field from the preceding order. -/
@[reducible, expose] def Wkp (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ENNReal) [Fact (1 <= p)] : ℕ → Type u
  | 0 => Lp ℝ p (mu.restrict Omega)
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).Space

@[instance_reducible, expose] def Wkp.instNormedAddCommGroup :
    (k : ℕ) → NormedAddCommGroup (Wkp mu Omega p k)
  | 0 => inferInstance
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).normedAddCommGroup

attribute [instance] Wkp.instNormedAddCommGroup

@[instance_reducible, expose] def Wkp.instNormedSpace :
    (k : ℕ) → NormedSpace ℝ (Wkp mu Omega p k)
  | 0 => inferInstance
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).normedSpace

attribute [instance] Wkp.instNormedSpace

/-- Every weak Sobolev space `W^{k,p}(Ω)` is complete in its iterated graph norm. -/
theorem Wkp.instCompleteSpace :
    (k : ℕ) → CompleteSpace (Wkp mu Omega p k)
  | 0 => inferInstance
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).completeSpace

attribute [instance] Wkp.instCompleteSpace

namespace Wkp

/-- The continuous projection that forgets the highest weak derivative. -/
def lowerOrderL : (k : ℕ) → Wkp mu Omega p (k + 1) →L[ℝ] Wkp mu Omega p k
  | 0 => W1p.value
  | k + 1 => WeakDerivStep.prevL
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL

/-- A positive-order Sobolev function regarded as a Sobolev function of one lower order. -/
def lowerOrder (k : ℕ) (u : Wkp mu Omega p (k + 1)) : Wkp mu Omega p k :=
  lowerOrderL k u

/-- Evaluating the continuous lower-order projection equals `lowerOrder`. -/
theorem lowerOrderL_apply (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    lowerOrderL k u = lowerOrder k u :=
  (rfl)

/-- The continuous projection to the first-order part of a positive-order Sobolev function. -/
def firstOrderL : (k : ℕ) → Wkp mu Omega p (k + 1) →L[ℝ] W1p mu Omega p
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (firstOrderL k).comp (lowerOrderL (k + 1))

/-- Forget the derivatives above first order in a higher-order Sobolev function. -/
def firstOrder (k : ℕ) (u : Wkp mu Omega p (k + 1)) : W1p mu Omega p :=
  firstOrderL k u

/-- Forgetting one derivative before taking the first-order part has no effect. -/
theorem firstOrder_succ (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    firstOrder (k + 1) u = firstOrder k (lowerOrder (k + 1) u) :=
  (rfl)

/-- The continuous projection to the highest weak derivative of a positive-order Sobolev
function.  For `W^{k+1,p}` its target is `Lᵖ(Ω; IteratedGradient E k)`. -/
def iteratedGradientL (k : ℕ) : Wkp mu Omega p (k + 1) →L[ℝ]
    Lp (IteratedGradient E k) p (mu.restrict Omega) :=
  (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL

/-- The highest weak derivative recorded by a positive-order Sobolev function. -/
def iteratedGradient (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    Lp (IteratedGradient E k) p (mu.restrict Omega) :=
  iteratedGradientL k u

/-- Evaluating the continuous highest-derivative projection equals `iteratedGradient`. -/
theorem iteratedGradientL_apply (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    iteratedGradientL k u = iteratedGradient k u :=
  (rfl)

/-- The continuous projection of a Sobolev function to its `Lᵖ` value component. -/
def valueL : (k : ℕ) → Wkp mu Omega p k →L[ℝ] Lp ℝ p (mu.restrict Omega)
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (valueL k).comp (lowerOrderL k)

/-- The `Lᵖ` value component of an arbitrary-order Sobolev function. -/
def value (k : ℕ) (u : Wkp mu Omega p k) : Lp ℝ p (mu.restrict Omega) :=
  valueL k u

/-- Evaluating the continuous value projection equals `value`. -/
@[simp]
theorem valueL_apply (k : ℕ) (u : Wkp mu Omega p k) : valueL k u = value k u :=
  (rfl)

/-- The value component preserves addition. -/
@[simp]
theorem value_add (k : ℕ) (u v : Wkp mu Omega p k) :
    value k (u + v) = value k u + value k v :=
  map_add (valueL k) u v

/-- The value component preserves subtraction. -/
@[simp]
theorem value_sub (k : ℕ) (u v : Wkp mu Omega p k) :
    value k (u - v) = value k u - value k v :=
  map_sub (valueL k) u v

/-- The value component preserves scalar multiplication. -/
@[simp]
theorem value_smul (k : ℕ) (c : ℝ) (u : Wkp mu Omega p k) :
    value k (c • u) = c • value k u :=
  map_smul (valueL k) c u

/-- The value component of the zero Sobolev function is zero. (The name `value_zero` is the
order-zero characteristic equation below.) -/
@[simp]
theorem value_zero' (k : ℕ) : value k (0 : Wkp mu Omega p k) = 0 :=
  map_zero (valueL k)

/-- The value of the zero Sobolev function vanishes almost everywhere. -/
theorem value_zero_ae (k : ℕ) : ⇑(value k (0 : Wkp mu Omega p k)) =ᵐ[mu.restrict Omega] 0 := by
  simpa only [value_zero'] using Lp.coeFn_zero ℝ p (mu.restrict Omega)

/-- The value of a sum of two Sobolev functions is almost everywhere the sum of their values. -/
theorem value_add_ae (k : ℕ) (u v : Wkp mu Omega p k) :
    ⇑(value k (u + v)) =ᵐ[mu.restrict Omega] ⇑(value k u) + ⇑(value k v) := by
  simpa only [value_add] using Lp.coeFn_add (value k u) (value k v)

/-- The value of a scalar multiple of a Sobolev function is almost everywhere the scalar multiple
of its value. -/
theorem value_smul_ae (k : ℕ) (c : ℝ) (u : Wkp mu Omega p k) :
    ⇑(value k (c • u)) =ᵐ[mu.restrict Omega] c • ⇑(value k u) := by
  simpa only [value_smul] using Lp.coeFn_smul c (value k u)

/-- The value of a finite sum of Sobolev functions is almost everywhere the sum of their values. -/
theorem value_finsetSum_ae {κ : Type*} (k : ℕ) (s : Finset κ) (u : κ → Wkp mu Omega p k) :
    ∀ᵐ x ∂mu.restrict Omega, value k (∑ j ∈ s, u j) x = ∑ j ∈ s, value k (u j) x := by
  have h : value k (∑ j ∈ s, u j) = ∑ j ∈ s, value k (u j) := by
    simp only [← valueL_apply, map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum s fun j => value k (u j)] with x hx
  rw [h, hx]

/-- At order zero, the value component of a Sobolev function is the function itself. -/
@[simp]
theorem value_zero (u : Wkp mu Omega p 0) : value 0 u = u :=
  (rfl)

/-- Taking the value component commutes with forgetting the highest derivative. -/
theorem value_succ (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    value (k + 1) u = value k (lowerOrder k u) :=
  (rfl)

/-- A function agreeing almost everywhere with the value of an element of `W^{k+1,p}(Ω)` agrees
almost everywhere with the value of an element of `W^{k,p}(Ω)`, its lower-order part. -/
theorem exists_value_ae_eq_of_succ {k : ℕ} {ν : Measure E} {f : E → ℝ}
    (h : ∃ u : Wkp mu Omega p (k + 1), (value (k + 1) u : E → ℝ) =ᵐ[ν] f) :
    ∃ u : Wkp mu Omega p k, (value k u : E → ℝ) =ᵐ[ν] f :=
  let ⟨u, hu⟩ := h
  ⟨lowerOrder k u, by rwa [← value_succ]⟩

/-- A function agreeing almost everywhere on `Ω` with the value of an element of `W^{k,p}(Ω)` lies
in `Lᵖ(Ω)`. -/
theorem memLp_of_exists_value_ae_eq {k : ℕ} {f : E → ℝ}
    (h : ∃ u : Wkp mu Omega p k, (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    MemLp f p (mu.restrict Omega) :=
  let ⟨u, hu⟩ := h
  (Lp.memLp (value k u)).ae_eq hu

/-- Convergence in `W^{k,p}(Ω)` gives convergence of the values in `Lᵖ(Ω)`. -/
theorem tendsto_value {α : Type*} {l : Filter α} {k : ℕ} {u : α → Wkp mu Omega p k}
    {v : Wkp mu Omega p k} (h : Filter.Tendsto u l (nhds v)) :
    Filter.Tendsto (fun i => value k (u i)) l (nhds (value k v)) :=
  ((valueL k).continuous.tendsto v).comp h

/-- At first order, the generic lower-order projection is the `W1p` value projection. -/
@[simp]
theorem lowerOrder_zero (u : Wkp mu Omega p 1) : lowerOrder 0 u = W1p.value u :=
  -- `lowerOrderL 0` is `W1p.value`, and `Wkp … 1` unfolds to `W1p` (`sobolevStage 0` is
  -- `firstSobolevStage`).
  (rfl)

/-- At first order, the generic value projection is the `W1p` value projection. -/
@[simp]
theorem value_one (u : Wkp mu Omega p 1) : value 1 u = W1p.value u := by
  simp only [value_succ, value_zero, lowerOrder_zero]

/-- At first order, the generic highest derivative is the `W1p` weak gradient. -/
@[simp]
theorem iteratedGradient_zero (u : Wkp mu Omega p 1) :
    iteratedGradient 0 u = W1p.gradient u :=
  -- `iteratedGradientL 0` is `W1p.gradient`, and `Wkp … 1` unfolds to `W1p` (`sobolevStage 0`
  -- is `firstSobolevStage`).
  (rfl)

/-- Forgetting higher derivatives preserves the `Lᵖ` value. -/
@[simp] theorem value_firstOrder (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    W1p.value (firstOrder k u) = value (k + 1) u := by
  induction k with
  | zero => exact (value_one u).symm
  | succ k ih => rw [firstOrder_succ, ih, value_succ (k + 1) u]

/-- The highest derivative projection is the one stored in the corresponding recursive stage. -/
theorem iteratedGradient_eq_sobolevStage_iteratedGradientL
    (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    iteratedGradient k u =
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u :=
  (rfl)

/-- Above first order, the lower-order projection is the preceding-component projection of the
generic weak-derivative graph step. -/
theorem lowerOrder_succ (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    lowerOrder (k + 1) u = WeakDerivStep.prev
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u :=
  WeakDerivStep.prevL_apply
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- Above first order, the highest derivative is the derivative component of the generic
weak-derivative graph step. -/
theorem iteratedGradient_succ (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    iteratedGradient (k + 1) u = WeakDerivStep.weakFDeriv
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u :=
  WeakDerivStep.weakFDerivL_apply
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- The first weak derivative identity, with the gradient identified with a linear functional
through the real inner product. -/
theorem hasWeakFDerivOn_value (u : Wkp mu Omega p 1) :
    HasWeakFDerivOn mu Omega (value 1 u)
      (fun x => innerSL ℝ (iteratedGradient 0 u x)) := by
  simpa only [value_one, iteratedGradient_zero] using
    W1p.hasWeakFDerivOn u

/-- Construct an order-`k+2` Sobolev function from an order-`k+1` function and a weak
derivative of its highest derivative. -/
def mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) : Wkp mu Omega p (k + 2) :=
  WeakDerivStep.mk
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u D h

/-- Forgetting the adjoined derivative of `mk k u D h` recovers `u`. -/
@[simp]
theorem lowerOrder_mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) :
    lowerOrder (k + 1) (mk k u D h) = u := by
  rw [lowerOrder_succ]
  exact WeakDerivStep.prev_mk
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u D h

/-- The value component of `mk k u D h` is the value component of `u`. -/
@[simp]
theorem value_mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) :
    value (k + 2) (mk k u D h) = value (k + 1) u := by
  rw [value_succ, lowerOrder_mk]

/-- The highest weak derivative of `mk k u D h` is the adjoined derivative `D`. -/
@[simp]
theorem iteratedGradient_mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) :
    iteratedGradient (k + 1) (mk k u D h) = D := by
  rw [iteratedGradient_succ]
  exact WeakDerivStep.weakFDeriv_mk
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u D h

/-- The highest derivative of an order-`k+2` Sobolev function is the weak Fréchet derivative
of the highest derivative of its order-`k+1` projection. -/
theorem hasWeakFDerivOn_iteratedGradient (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    HasWeakFDerivOn mu Omega (iteratedGradient k (lowerOrder (k + 1) u))
      (iteratedGradient (k + 1) u) := by
  rw [iteratedGradient_eq_sobolevStage_iteratedGradientL, lowerOrder_succ,
    iteratedGradient_succ]
  exact WeakDerivStep.hasWeakFDerivOn_base_prev
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- Two positive-order Sobolev functions are equal when their lower-order components are equal;
uniqueness of weak derivatives determines the highest components. -/
theorem ext_lowerOrder (k : ℕ) {u v : Wkp mu Omega p (k + 1)}
    (h : lowerOrder k u = lowerOrder k v) : u = v := by
  cases k with
  | zero => exact W1p.ext_value (by simpa only [lowerOrder_zero] using h)
  | succ k =>
      rw [lowerOrder_succ, lowerOrder_succ] at h
      exact WeakDerivStep.ext h

/-- Two arbitrary-order Sobolev functions are equal when their `Lᵖ` value components are equal.
Successive uniqueness of weak derivatives determines every higher component. -/
@[ext]
theorem ext : ∀ (k : ℕ) {u v : Wkp mu Omega p k}, value k u = value k v → u = v
  | 0, _, _, h => by simpa only [value_zero] using h
  | k + 1, _, _, h => ext_lowerOrder k (ext k (by simpa only [value_succ] using h))

/-- On a null domain every Sobolev space is trivial. -/
theorem subsingleton_of_restrict_eq_zero (k : ℕ) (h : mu.restrict (Omega : Set E) = 0) :
    Subsingleton (Wkp mu Omega p k) :=
  ⟨fun _ _ ↦ ext k (Lp.ext (Filter.Eventually.filter_mono (ae_eq_bot.2 h).le
    Filter.eventually_bot))⟩

/-- On an empty domain every Sobolev space is trivial. -/
theorem subsingleton_of_eq_empty (k : ℕ) (h : (Omega : Set E) = ∅) :
    Subsingleton (Wkp mu Omega p k) :=
  subsingleton_of_restrict_eq_zero k (Measure.restrict_eq_zero.2 (by simp [h]))

/-- The graph norm controls the one-order-lower Sobolev component. -/
theorem norm_lowerOrder_le (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    ‖lowerOrder k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
      rw [lowerOrder_zero]
      exact W1p.norm_value_le u
  | succ k =>
      rw [lowerOrder_succ]
      exact WeakDerivStep.norm_prev_le
        (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- The graph norm controls the highest weak derivative. -/
theorem norm_iteratedGradient_le (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    ‖iteratedGradient k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
      rw [iteratedGradient_zero]
      exact W1p.norm_gradient_le u
  | succ k =>
      rw [iteratedGradient_succ]
      exact WeakDerivStep.norm_weakFDeriv_le
        (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- At order at least two, and for every exponent `p`, the squared graph norm is the sum of the
squared norms of the lower-order component and the highest weak derivative. -/
theorem norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ (k : ℕ)
    (u : Wkp mu Omega p (k + 2)) :
    ‖u‖ ^ 2 = ‖lowerOrder (k + 1) u‖ ^ 2 + ‖iteratedGradient (k + 1) u‖ ^ 2 := by
  rw [lowerOrder_succ, iteratedGradient_succ]
  exact WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- The Sobolev norm is bounded by the sum of the preceding component norm and the highest
weak-derivative norm, for every exponent and positive order. -/
theorem norm_le_norm_lowerOrder_add_norm_iteratedGradient (k : ℕ)
    (u : Wkp mu Omega p (k + 1)) :
    ‖u‖ ≤ ‖lowerOrder k u‖ + ‖iteratedGradient k u‖ := by
  cases k with
  | zero =>
      rw [lowerOrder_zero, iteratedGradient_zero]
      exact W1p.norm_le_norm_value_add_norm_gradient u
  | succ k =>
      rw [lowerOrder_succ, iteratedGradient_succ]
      exact WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv
        (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- Convergence in a positive-order Sobolev norm is equivalent to convergence of the
preceding Sobolev component and the highest weak derivative. -/
theorem tendsto_iff_lowerOrder_iteratedGradient (k : ℕ) {I : Type*} {l : Filter I}
    {v : I → Wkp mu Omega p (k + 1)} {u : Wkp mu Omega p (k + 1)} :
    Filter.Tendsto v l (nhds u) ↔
      Filter.Tendsto (fun i => lowerOrder k (v i)) l (nhds (lowerOrder k u)) ∧
      Filter.Tendsto (fun i => iteratedGradient k (v i)) l
        (nhds (iteratedGradient k u)) := by
  cases k with
  | zero =>
      simp only [lowerOrder_zero, iteratedGradient_zero]
      exact W1p.tendsto_iff_value_gradient
  | succ k =>
      simp only [lowerOrder_succ, iteratedGradient_succ]
      exact WeakDerivStep.tendsto_iff_prev_weakFDeriv
        (base := (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL)

/-- Approximations defined at every order converge at every order once they converge at order
zero and in each highest weak derivative, provided they commute with `lowerOrder`. For each `u`
of order `k` satisfying a side condition `P k u` inherited by `lowerOrder`, `v k u hu` is a family
of approximations of `w k u`. -/
theorem tendsto_of_tendsto_iteratedGradient {U : Opens E} {I : Type*} {l : Filter I}
    {P : ∀ k, Wkp mu Omega p k → Prop} (hP : ∀ k u, P (k + 1) u → P k (lowerOrder k u))
    {v : ∀ k (u : Wkp mu Omega p k), P k u → I → Wkp mu U p k}
    {w : ∀ k, Wkp mu Omega p k → Wkp mu U p k}
    (hv : ∀ k u hu i, lowerOrder k (v (k + 1) u hu i) = v k (lowerOrder k u) (hP k u hu) i)
    (hw : ∀ k u, lowerOrder k (w (k + 1) u) = w k (lowerOrder k u))
    (hzero : ∀ u hu, Filter.Tendsto (v 0 u hu) l (nhds (w 0 u)))
    (hgrad : ∀ k u hu, Filter.Tendsto (fun i => iteratedGradient k (v (k + 1) u hu i)) l
      (nhds (iteratedGradient k (w (k + 1) u)))) :
    ∀ k u hu, Filter.Tendsto (v k u hu) l (nhds (w k u)) := by
  intro k
  induction k with
  | zero => exact hzero
  | succ k ih =>
      intro u hu
      refine (tendsto_iff_lowerOrder_iteratedGradient k).2 ⟨?_, hgrad k u hu⟩
      simpa only [hv, hw] using ih _ (hP k u hu)

/-! ### Order truncation -/

/-- Forget weak derivatives above order `j`, as a continuous linear map
`W^{k,p}(Ω) →L[ℝ] W^{j,p}(Ω)` for `j ≤ k`. At `j = k` this is the identity, and each step in `k`
precomposes with `TauCeti.Wkp.lowerOrderL`. -/
def toOrderL {j k : ℕ} (h : j ≤ k) : Wkp mu Omega p k →L[ℝ] Wkp mu Omega p j :=
  Nat.leRec (motive := fun k _ => Wkp mu Omega p k →L[ℝ] Wkp mu Omega p j)
    (ContinuousLinearMap.id ℝ _) (fun k _ ih => ih.comp (lowerOrderL k)) h

/-- Truncating a Sobolev space to its own order is the identity operator. -/
@[simp]
theorem toOrderL_self {k : ℕ} (h : k ≤ k) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h = ContinuousLinearMap.id ℝ _ := by
  obtain rfl : h = le_rfl := Subsingleton.elim _ _
  exact Nat.leRec_self _ _

/-- Truncation from order `k + 1` to order `j ≤ k` factors through forgetting the top derivative at
order `k + 1` followed by truncation from `k` to `j`. -/
theorem toOrderL_succ {j k : ℕ} (h₁ : j ≤ k) (h₂ : j ≤ k + 1) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h₂ = (toOrderL h₁).comp (lowerOrderL k) := by
  obtain rfl : h₂ = Nat.le_succ_of_le h₁ := Subsingleton.elim _ _
  exact Nat.leRec_succ _ _ _

/-- One-step truncation from `k + 1` to `k` is `TauCeti.Wkp.lowerOrderL`. -/
theorem toOrderL_le_succ (k : ℕ) (h : k ≤ k + 1) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h = lowerOrderL k := by
  rw [toOrderL_succ le_rfl h, toOrderL_self, ContinuousLinearMap.id_comp]

/-- Order truncations compose transitively as continuous linear maps. -/
@[simp]
theorem toOrderL_comp_toOrderL {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (toOrderL (mu := mu) (Omega := Omega) (p := p) hij).comp (toOrderL hjk) =
      toOrderL (hij.trans hjk) := by
  induction hjk with
  | refl => simp
  | @step m hm ih =>
      rw [toOrderL_succ hm (Nat.le_succ_of_le hm), ← ContinuousLinearMap.comp_assoc, ih,
        ← toOrderL_succ (hij.trans hm) (hij.trans (Nat.le_succ_of_le hm))]

/-- Applying two successive order truncations equals truncating directly to the lowest order. -/
@[simp]
theorem toOrderL_toOrderL {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (u : Wkp mu Omega p k) :
    toOrderL hij (toOrderL hjk u) = toOrderL (hij.trans hjk) u := by
  rw [← ContinuousLinearMap.comp_apply, toOrderL_comp_toOrderL]

/-- Evaluating truncation to order zero yields the `Lᵖ` value component. -/
theorem toOrderL_zero_left_apply (k : ℕ) (h : 0 ≤ k) (u : Wkp mu Omega p k) :
    toOrderL h u = value k u := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [toOrderL_succ (Nat.zero_le k) h, ContinuousLinearMap.comp_apply, lowerOrderL_apply,
        ih (Nat.zero_le k), ← value_succ]

/-- Truncating to order zero is the continuous `Lᵖ` value projection `valueL`. -/
theorem toOrderL_zero_left (k : ℕ) (h : 0 ≤ k) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h = valueL k :=
  ContinuousLinearMap.ext fun u => (toOrderL_zero_left_apply k h u).trans (valueL_apply k u).symm

/-- The `Lᵖ` value projection commutes with order truncation at the operator level. -/
@[simp]
theorem valueL_comp_toOrderL {j k : ℕ} (h : j ≤ k) :
    (valueL (mu := mu) (Omega := Omega) (p := p) j).comp (toOrderL h) = valueL k := by
  rw [← toOrderL_zero_left j (Nat.zero_le j), toOrderL_comp_toOrderL, toOrderL_zero_left]

/-- Order truncation preserves the `Lᵖ` value component. -/
@[simp]
theorem value_toOrderL {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p k) :
    value j (toOrderL h u) = value k u := by
  rw [← valueL_apply, ← ContinuousLinearMap.comp_apply, valueL_comp_toOrderL, valueL_apply]

end Wkp

end TauCeti
