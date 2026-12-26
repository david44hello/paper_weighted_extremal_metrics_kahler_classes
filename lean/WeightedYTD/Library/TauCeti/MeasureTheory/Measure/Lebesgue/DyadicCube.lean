/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Dyadic cubes in `ι → ℝ`

For `k : ℤ` and `m : ι → ℤ`, the **dyadic cube** of level `k` at position `m` is the half-open box

`Q(k, m) = ∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)`

(`TauCeti.dyadicCube`). The cubes of a fixed level partition `ι → ℝ`, the cube of level `k`
containing `x` being `Q(k, ⌊x / 2ᵏ⌋)` (`TauCeti.dyadicIndex`), and the levels are nested: two
dyadic cubes are either disjoint or one contains the other. Together with the **Lebesgue
differentiation theorem along dyadic cubes**, which says that the averages of a locally integrable
function over the dyadic cubes containing `x` converge to its value at `x` as the level tends to
`-∞`, this is what the stopping-time arguments of harmonic analysis need, starting with the
Calderón–Zygmund decomposition.

The ambient space carries the sup norm, for which closed balls are closed boxes. A dyadic cube is
therefore a closed ball up to a null set of its boundary
(`TauCeti.dyadicCube_ae_eq_closedBall`), and the differentiation theorem along dyadic cubes is
Mathlib's differentiation theorem along closed balls with moving centres.

## Main declarations

* `TauCeti.dyadicIndex`, `TauCeti.dyadicCube`, `TauCeti.dyadicCube_eq_pi`: dyadic cubes and the
  position of the cube of a given level containing a point.
* `TauCeti.dyadicCube_nonempty`, `TauCeti.centre_mem_dyadicCube`: dyadic cubes are nonempty, and
  contain their centres.
* `TauCeti.dyadicIndex_add_one`, `TauCeti.dyadicCube_subset_dyadicCube`,
  `TauCeti.dyadicCube_subset_or_disjoint`, `TauCeti.disjoint_dyadicCube`: the nesting of the
  dyadic levels.
* `TauCeti.isPiSystem_dyadicCube`: the dyadic cubes form a π-system. They generate the Borel
  σ-algebra (`TauCeti.generateFrom_shiftedDyadicCube` with the zero shift).
* `TauCeti.closure_dyadicCube`: the closure of a dyadic cube is a closed sup-norm ball.
* `TauCeti.ball_subset_dyadicCube`: a dyadic cube contains the open sup-norm ball of half its side
  length around its centre.
* `TauCeti.dist_lt_of_mem_dyadicCube`: two points of a cube of level `k` are at sup distance less
  than `2ᵏ`.
* `TauCeti.dyadicCube_subset_ball_two_mul`: a ball centred outside the concentric cube of three
  times the side of `Q` that meets `Q` contains `Q` once its radius is doubled.
* `TauCeti.volume_dyadicCube`, `TauCeti.volume_dyadicCube_add_one`: a cube of level `k` has
  volume `(2ᵏ)ⁿ`, so its parent is `2ⁿ` times larger.
* `TauCeti.map_volume_floor_div`: more generally, the cells `∏ᵢ [mᵢ r, (mᵢ + 1) r)` of side `r`
  all have volume `rⁿ`: the map `x ↦ (⌊xᵢ / r⌋)ᵢ` carries Lebesgue measure to `rⁿ` times counting
  measure.
* `TauCeti.volume_closedBall_dyadicCube_le`, `TauCeti.volume_ball_dyadicCube_le`: the concentric
  cube of `c` times the side, a sup-norm ball, has at most `cⁿ` times the volume.
* `TauCeti.exists_forall_lt_of_mul_volume_dyadicCube_lt`: in positive dimension, the dyadic cubes
  `Q` with `δ |Q| < a`, for `δ ≠ 0` and `a` finite, have bounded level.
* `TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset`: in a family of dyadic cubes
  of bounded level, the maximal cubes are pairwise disjoint and contain every cube of the family.
* `TauCeti.ae_tendsto_setLAverage_dyadicCube`: the Lebesgue differentiation theorem along dyadic
  cubes.

## References

* E. Stein, *Harmonic Analysis*, Chapter I, §3.
* L. Grafakos, *Classical Fourier Analysis*, Section 2.1.
-/

public section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set
open scoped ENNReal Topology

variable {ι : Type*}

/-- The position of the dyadic cube of level `k` containing `x`: its `i`-th coordinate is
`⌊xᵢ / 2ᵏ⌋`. -/
noncomputable def dyadicIndex (k : ℤ) (x : ι → ℝ) : ι → ℤ :=
  fun i => ⌊x i / 2 ^ k⌋

@[simp]
theorem dyadicIndex_apply (k : ℤ) (x : ι → ℝ) (i : ι) : dyadicIndex k x i = ⌊x i / 2 ^ k⌋ :=
  (rfl)

/-- The **dyadic cube** of level `k` at position `m`: the points whose dyadic index of level `k`
is `m`, that is, the half-open box `∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)` (`TauCeti.dyadicCube_eq_pi`). -/
def dyadicCube (k : ℤ) (m : ι → ℤ) : Set (ι → ℝ) :=
  {x | dyadicIndex k x = m}

variable {j k : ℤ} {m m' : ι → ℤ} {x y : ι → ℝ}

@[simp]
theorem mem_dyadicCube : x ∈ dyadicCube k m ↔ dyadicIndex k x = m :=
  Iff.rfl

/-- Every point lies in the dyadic cube of each level indexed by its own dyadic index. -/
theorem mem_dyadicCube_dyadicIndex (k : ℤ) (x : ι → ℝ) : x ∈ dyadicCube k (dyadicIndex k x) :=
  mem_dyadicCube.2 rfl

/-- A dyadic cube is the half-open box `∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)`. -/
theorem dyadicCube_eq_pi (k : ℤ) (m : ι → ℤ) :
    dyadicCube k m = univ.pi fun i => Ico ((m i : ℝ) * 2 ^ k) ((m i + 1) * 2 ^ k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  ext x
  simp only [mem_dyadicCube, funext_iff, dyadicIndex_apply, Int.floor_eq_iff, mem_univ_pi, mem_Ico,
    le_div_iff₀ h2, div_lt_iff₀ h2]

/-- Dyadic cubes are measurable. -/
theorem measurableSet_dyadicCube [Countable ι] (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (dyadicCube k m) := by
  rw [dyadicCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The dyadic index of level `k + 1` is obtained from the one of level `k` by halving and rounding
down: the parent of a dyadic cube. -/
theorem dyadicIndex_add_one (k : ℤ) (x : ι → ℝ) :
    dyadicIndex (k + 1) x = fun i => dyadicIndex k x i / 2 := by
  ext i
  rw [dyadicIndex_apply, dyadicIndex_apply, zpow_add_one₀ two_ne_zero, ← div_div]
  exact_mod_cast Int.floor_div_natCast (x i / 2 ^ k) 2

/-- Points in the same dyadic cube of level `j` are in the same dyadic cube of every level
`k ≥ j`. -/
theorem dyadicIndex_eq_of_le (hjk : j ≤ k) (h : dyadicIndex j x = dyadicIndex j y) :
    dyadicIndex k x = dyadicIndex k y := by
  induction k, hjk using Int.leInduction with
  | base => exact h
  | succ k _ ih => rw [dyadicIndex_add_one, dyadicIndex_add_one, ih]

/-- A dyadic cube of level `j` is contained in the dyadic cube of each level `k ≥ j` that meets
it. -/
theorem dyadicCube_subset_dyadicCube (hjk : j ≤ k) (hx : x ∈ dyadicCube j m) :
    dyadicCube j m ⊆ dyadicCube k (dyadicIndex k x) :=
  fun _ hy => dyadicIndex_eq_of_le hjk (hy.trans hx.symm)

/-- Of two dyadic cubes, either the one of lower level is contained in the other or they are
disjoint. -/
theorem dyadicCube_subset_or_disjoint (hjk : j ≤ k) (m m' : ι → ℤ) :
    dyadicCube j m ⊆ dyadicCube k m' ∨ Disjoint (dyadicCube j m) (dyadicCube k m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨x, hxj, hxk⟩
  rw [← mem_dyadicCube.1 hxk]
  exact dyadicCube_subset_dyadicCube hjk hxj

section Fintype

variable [Fintype ι]

private theorem closedBall_dyadicCenter (k : ℤ) (m : ι → ℤ) :
    closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) =
      univ.pi fun i => Icc ((m i : ℝ) * 2 ^ k) ((m i + 1) * 2 ^ k) := by
  rw [closedBall_pi _ (by positivity)]
  refine pi_congr rfl fun i _ => ?_
  rw [Real.closedBall_eq_Icc]
  congr 1 <;> ring

/-- A dyadic cube is contained in the closed sup-norm ball around its centre whose radius is half
its side length. -/
theorem dyadicCube_subset_closedBall (k : ℤ) (m : ι → ℤ) :
    dyadicCube k m ⊆ closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
  rw [closedBall_dyadicCenter, dyadicCube_eq_pi]
  exact pi_mono fun _ _ => Ico_subset_Icc_self

/-- Up to a null set, a dyadic cube is the closed sup-norm ball around its centre whose radius is
half its side length. -/
theorem dyadicCube_ae_eq_closedBall (k : ℤ) (m : ι → ℤ) :
    dyadicCube k m =ᵐ[volume] closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
  rw [closedBall_dyadicCenter, dyadicCube_eq_pi, volume_pi]
  exact Measure.pi_Ico_ae_eq_pi_Icc

/-- A dyadic cube of level `k` has volume `(2ᵏ)ⁿ`. -/
theorem volume_dyadicCube (k : ℤ) (m : ι → ℤ) :
    volume (dyadicCube k m) = ENNReal.ofReal ((2 ^ k) ^ Fintype.card ι) := by
  simp [dyadicCube_eq_pi, Real.volume_pi_Ico, add_one_mul, ENNReal.ofReal_pow, zpow_nonneg]

/-- Dyadic cubes have positive volume. -/
theorem volume_dyadicCube_pos (k : ℤ) (m : ι → ℤ) : 0 < volume (dyadicCube k m) := by
  rw [volume_dyadicCube]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- Dyadic cubes have finite volume. -/
theorem volume_dyadicCube_ne_top (k : ℤ) (m : ι → ℤ) : volume (dyadicCube k m) ≠ ∞ := by
  rw [volume_dyadicCube]
  exact ENNReal.ofReal_ne_top

/-- Passing to the next dyadic level multiplies the volume of a cube by `2ⁿ`. -/
theorem volume_dyadicCube_add_one (k : ℤ) (m m' : ι → ℤ) :
    volume (dyadicCube (k + 1) m') = 2 ^ Fintype.card ι * volume (dyadicCube k m) := by
  simp [volume_dyadicCube, zpow_add_one₀, mul_pow, ENNReal.ofReal_mul, mul_comm]

/-- The closed sup-norm ball about the centre of a dyadic cube of level `k` whose radius is `c`
times half the side of the cube, the concentric cube of `c` times its side, has at most `cⁿ` times
the volume of the cube. -/
theorem volume_closedBall_dyadicCube_le (c : ℝ) (k : ℤ) (m : ι → ℤ) :
    volume (closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (c * (2 ^ k / 2))) ≤
      ENNReal.ofReal c ^ Fintype.card ι * volume (dyadicCube k m) := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [closedBall_eq_empty.2 (mul_neg_of_neg_of_pos hc (by positivity)), measure_empty]
    exact zero_le
  have hr : (2 : ℝ) * (c * (2 ^ k / 2)) = c * 2 ^ k := by ring
  rw [Real.volume_pi_closedBall _ (by positivity), volume_dyadicCube, hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hc]

/-- In positive dimension, dyadic cubes become arbitrarily large as the level tends to `+∞`. -/
theorem tendsto_volume_dyadicCube_atTop [Nonempty ι] (m : ℤ → ι → ℤ) :
    Tendsto (fun k => volume (dyadicCube k (m k))) atTop (𝓝 ∞) := by
  simp_rw [volume_dyadicCube]
  refine ENNReal.tendsto_ofReal_atTop.comp <|
    (tendsto_pow_atTop Fintype.card_ne_zero).comp <|
      tendsto_atTop_atTop_of_monotone (fun _ _ h => zpow_le_zpow_right₀ one_le_two h) fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact ⟨n, hn.le.trans <| by exact_mod_cast (Nat.lt_two_pow_self).le⟩

/-- Lebesgue's differentiation theorem along dyadic cubes for an integrable `g`. -/
private theorem ae_tendsto_setLAverage_dyadicCube_of_lintegral_ne_top {g : (ι → ℝ) → ℝ≥0∞}
    (hg : AEMeasurable g) (hg' : ∫⁻ x, g x ≠ ∞) :
    ∀ᵐ x, Tendsto (fun k => ⨍⁻ y in dyadicCube k (dyadicIndex k x), g y ∂volume) atBot
      (𝓝 (g x)) := by
  let c : ℤ → (ι → ℝ) → ι → ℝ := fun k x i => ((dyadicIndex k x i : ℝ) + 2⁻¹) * 2 ^ k
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_lintegral_div hg hg']
    with x hx
  have hδ : Tendsto (fun k : ℤ => (2 : ℝ) ^ k / 2) atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => mem_Ioi.2 (by positivity)⟩
    have htwo : Tendsto (fun k : ℤ => (2 : ℝ) ^ k) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.rpow_intCast] using
        (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
          ((tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id)
    simpa using htwo.div_const 2
  have hball := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume (c · x) _ hδ
    (Eventually.of_forall fun k => by
      rw [one_mul]
      exact dyadicCube_subset_closedBall k _ (mem_dyadicCube_dyadicIndex k x))
  refine (hx.comp hball).congr fun k => ?_
  simp only [Function.comp_apply, setLAverage_eq]
  rw [setLIntegral_congr (dyadicCube_ae_eq_closedBall k (dyadicIndex k x)),
    measure_congr (dyadicCube_ae_eq_closedBall k (dyadicIndex k x))]

/-- **Lebesgue's differentiation theorem along dyadic cubes**: for a locally integrable `g`, at
almost every `x` the averages of `g` over the dyadic cubes containing `x` converge to `g x` as the
level tends to `-∞`. -/
theorem ae_tendsto_setLAverage_dyadicCube {g : (ι → ℝ) → ℝ≥0∞} (hg : LocallyIntegrable g) :
    ∀ᵐ x, Tendsto (fun k => ⨍⁻ y in dyadicCube k (dyadicIndex k x), g y ∂volume) atBot
      (𝓝 (g x)) := by
  -- On each cube `Q` of level `0`, apply the integrable case to `g` restricted to `Q`; the cubes
  -- of level at most `0` containing a point of `Q` lie in `Q`.
  have hQ (m : ι → ℤ) : ∀ᵐ x, x ∈ dyadicCube 0 m → Tendsto
      (fun k => ⨍⁻ y in dyadicCube k (dyadicIndex k x), g y ∂volume) atBot (𝓝 (g x)) := by
    have hm := measurableSet_dyadicCube (0 : ℤ) m
    have hint : ∫⁻ x, (dyadicCube 0 m).indicator g x ≠ ∞ := by
      rw [lintegral_indicator hm]
      refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (dyadicCube_subset_closedBall 0 m))
      simpa only [eNorm_eq_self] using (hg.integrableOn_isCompact (isCompact_closedBall _ _)).2.ne
    filter_upwards [ae_tendsto_setLAverage_dyadicCube_of_lintegral_ne_top
      (hg.aestronglyMeasurable.aemeasurable.indicator hm) hint]
      with x hx hxm
    rw [indicator_of_mem hxm] at hx
    refine hx.congr' ?_
    filter_upwards [eventually_le_atBot 0] with k hk
    have hsub : dyadicCube k (dyadicIndex k x) ⊆ dyadicCube 0 m := by
      simpa only [mem_dyadicCube.1 hxm] using
        dyadicCube_subset_dyadicCube hk (mem_dyadicCube_dyadicIndex k x)
    simp only [setLAverage_eq]
    rw [setLIntegral_indicator hm, inter_eq_right.2 hsub]
  filter_upwards [ae_all_iff.2 hQ] with x hx using hx _ (mem_dyadicCube_dyadicIndex 0 x)

end Fintype

end TauCeti
