/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.PDE.Ellipticity.Extension of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Holder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import WeightedYTD.Library.TauCeti.Analysis.PDE.Ellipticity.Regularity
import WeightedYTD.Library.TauCeti.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Extending a uniformly elliptic field to the whole space

Results about a divergence-form operator on the whole space or on a half-space, such as global
`H²` regularity, ask for a coefficient field that is uniformly elliptic and Lipschitz there. A field
`a` that is uniformly elliptic and Lipschitz only on a set `S`, possibly up to part of its
boundary, can be brought into that form near a compact set `C` without changing it on `S` near
`C`. Extend `a` from `S` entrywise by McShane's extension, and clamp each extended entry to
`[-Λ, Λ]`, the entrywise bound of a field uniformly elliptic with constants `λ, Λ`. This gives a
field `ā` on the whole space that agrees with `a` on `S`, has Lipschitz bilinear forms, and is
bounded. Take a smooth cutoff `χ` equal to one near `C` and supported in an open `U ⊇ C`. The
field `χ ā + (1 - χ) λ I` is bounded and Lipschitz on the whole space, it agrees with `a` on
`S ∩ W` for an open `W` with `C ⊆ W ⊆ U`, and it is uniformly elliptic with the same constants
`λ, Λ` on any prescribed set `T` with `T ∩ U ⊆ S`, such as a half-space that coincides with `S`
near `C`. For a fixed cutoff, its Lipschitz constant `K'` and norm bound `M` depend only on the
Lipschitz bound `K` of `a`, on `λ, Λ` and on the cutoff, not on the field itself.

When `a` has entries of class `Cᵏ` near `C`, for some `k ≥ 1`, the same cutoff gives a field `a'`
whose entries are of class `Cᵏ`, with derivatives of every order at most `k` bounded on the whole
space, since `a' - λ I` has compact support. This is the form needed by the higher regularity
theorems on a half-space.

The case of a field that is locally Lipschitz and uniformly elliptic on an open set `Ω`, with
`C ⊆ Ω` and `T` the whole space, is a corollary: apply the construction with `S` a compact
neighbourhood of `C` in `Ω`, on which `a` is Lipschitz.

Without any regularity there is a simpler extension: a measurable field that is uniformly elliptic
on an open set `Ω`, extended by `λ I` off `Ω`, is a measurable field that is uniformly elliptic with
the same constants on the whole space. The boundary De Giorgi estimates use it to pass from a
subsolution on `Ω` to its zero extension on the whole space.

## Main declarations

* `TauCeti.PDE.exists_lipschitzWith_matrixBilinearForm_eqOn`: a coefficient field with
  `K`-Lipschitz bilinear forms on a set agrees there with one whose bilinear forms are
  `∑ i, ∑ j, K`-Lipschitz on the whole space.
* `TauCeti.PDE.exists_bounded_lipschitzWith_matrixBilinearForm_eqOn`: the same extension,
  clamped at an entrywise bound `Λ`, has bilinear-form norm at most `(card ι)² Λ`.
* `TauCeti.PDE.lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul`: explicit
  Lipschitz and norm bounds for `χ ā + (1 - χ) c`.
* `TauCeti.PDE.UniformlyEllipticOn.smul_add_one_sub_smul_smul_one`: `χ a + (1 - χ) λ I` keeps the
  ellipticity constants `λ, Λ` on `T` when `tsupport χ ∩ T` lies in the domain of `a`.
* `TauCeti.PDE.exists_bounded_lipschitzWith_extension_of_cutoff`: for a fixed cutoff, constants
  `K'` and `M` such that every uniformly elliptic `K`-Lipschitz field on `S` has a bounded
  `K'`-Lipschitz extension, uniformly elliptic on `T`, that agrees with it on the part of `S`
  where the cutoff is one.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter`: a field uniformly elliptic
  and Lipschitz on a set `S` agrees, near a compact set `C` that may meet the boundary of `S`,
  with a bounded Lipschitz field on the whole space that is uniformly elliptic on a prescribed
  set `T`, such as a half-space that coincides with `S` near `C`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_contDiff_eqOn_inter`: the same for a field with entries
  of class `Cᵏ` near `C`, giving a field with entries of class `Cᵏ` whose derivatives of every
  order at most `k` are bounded.
* `TauCeti.PDE.exists_lipschitzWith_contDiff_smul_add_one_sub_smul`: blending a field with entries
  of class `Cᵏ` on `U` with a constant matrix by a cutoff supported in `U` gives entries of class
  `Cᵏ` on the whole space with bounded derivatives and bounded Lipschitz bilinear forms.
* `TauCeti.PDE.norm_iteratedFDeriv_smul_add_one_sub_smul_le`: if the field is uniformly elliptic
  with Lipschitz bilinear forms and entries of class `C^{m+1}` whose derivatives are bounded by
  multiples of `λ`, then so are those of `χ a + (1 - χ) λ I`, with a factor depending only on `m`,
  the cutoff and the bounds, not on the field.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn`: near a compact subset of `Ω`, a
  locally Lipschitz uniformly elliptic field agrees with a Lipschitz uniformly elliptic field on
  the whole space.
* `TauCeti.PDE.UniformlyEllipticOn.exists_aestronglyMeasurable_eqOn`: a measurable field uniformly
  elliptic on `Ω`, extended by `λ I` off `Ω`, is measurable and uniformly elliptic on the whole
  space.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §8.3
  (localization of the coefficients in the proof of Theorem 8.8).
-/

public section

noncomputable section

open _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- Extend each matrix entry with the same Lipschitz bound as the original bilinear forms. -/
theorem exists_lipschitzWith_entries_eqOn {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix ι ι ℝ} {K : ℝ≥0} {S : Set X}
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S) :
    ∃ g : ι → ι → X → ℝ, (∀ i j, LipschitzWith K (g i j)) ∧
      ∀ i j, EqOn (g i j) (fun x => a x i j) S := by
  choose g hgL hgS using fun i j =>
    (lipschitzOnWith_apply_apply_of_matrixBilinearForm hK i j).extend_real
  exact ⟨g, hgL, fun i j x hx => (hgS i j hx).symm⟩

/-- Entrywise Lipschitz extension and clamping give a global bound on the bilinear-form norm.
The Lipschitz bound is the sum of the entrywise constants. -/
theorem exists_bounded_lipschitzWith_matrixBilinearForm_eqOn {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix ι ι ℝ} {S : Set X} {K : ℝ≥0} {Lam : ℝ} (hM₀ : 0 ≤ Lam)
    (hM : ∀ x ∈ S, ∀ i j, |a x i j| ≤ Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S) :
    ∃ abar : X → Matrix ι ι ℝ, EqOn abar a S ∧
      (∀ x, ‖matrixBilinearForm (abar x)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * Lam) ∧
      LipschitzWith (∑ _i : ι, ∑ _j : ι, K) (fun x => matrixBilinearForm (abar x)) := by
  classical
  obtain ⟨g, hgL, hgS⟩ := exists_lipschitzWith_entries_eqOn hK
  let g' (i j : ι) (x : X) := min (max (g i j x) (-Lam)) Lam
  refine ⟨fun x => Matrix.of fun i j => g' i j x, ?_, ?_, ?_⟩
  · intro x hx
    ext i j
    obtain ⟨hl, hu⟩ := abs_le.mp (hM x hx i j)
    simp only [Matrix.of_apply, g']
    rw [hgS i j hx, max_eq_left hl, min_eq_left hu]
  · intro x
    refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, Lam := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ =>
          abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · exact lipschitzWith_matrixBilinearForm_of_forall
      (a := fun x => Matrix.of fun i j => g' i j x)
      fun i j => ((hgL i j).max_const (-Lam)).min_const Lam

private theorem matrixBilinearForm_smul_add_one_sub_smul
    (a c : Matrix ι ι ℝ) (t : ℝ) :
    matrixBilinearForm (t • a + (1 - t) • c) =
      matrixBilinearForm c + t • (matrixBilinearForm a + -matrixBilinearForm c) := by
  ext η ξ
  simp only [matrixBilinearForm_add_apply, matrixBilinearForm_smul_apply, add_apply,
    FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Blending a Lipschitz field with a constant matrix by a Lipschitz cutoff has explicit bounds in
the bilinear-form norm, in terms of the Lipschitz constants and a bound on the difference on the
cutoff support. -/
theorem lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul
    {X : Type*} [PseudoMetricSpace X] {K L B : ℝ≥0} {abar : X → Matrix ι ι ℝ}
    (hK : LipschitzWith K (fun x => matrixBilinearForm (abar x)))
    {χ : X → ℝ} (hL : LipschitzWith L χ)
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (c : Matrix ι ι ℝ)
    (hB : ∀ x ∈ tsupport χ, ‖matrixBilinearForm (abar x) + -matrixBilinearForm c‖ ≤ B) :
    LipschitzWith (K + B * L)
        (fun x => matrixBilinearForm (χ x • abar x + (1 - χ x) • c)) ∧
      ∀ x, ‖matrixBilinearForm (χ x • abar x + (1 - χ x) • c)‖ ≤ ‖matrixBilinearForm c‖ + B := by
  let C := matrixBilinearForm c
  let F := fun x => matrixBilinearForm (abar x) + -C
  have hF := hK.add (LipschitzWith.const (-C))
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hχabs (x) : ‖χ x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hχI x).1] using (hχI x).2
  have hχF := (holderWith_one.2 hL).smul_of_eq_zero (holderOnWith_one.2 hF.lipschitzOnWith)
    (Mc := 1) (by simpa only [NNReal.coe_one] using hχabs) hB hχ0
  have hform : (fun x => matrixBilinearForm (χ x • abar x + (1 - χ x) • c)) =
      fun x => C + χ x • F x :=
    funext fun x => matrixBilinearForm_smul_add_one_sub_smul (abar x) c (χ x)
  rw [hform]
  refine ⟨?_, fun x => ?_⟩
  · simpa only [zero_add, add_zero, one_mul] using
      (LipschitzWith.const C).add (holderWith_one.1 hχF)
  · rw [congrFun hform x]
    have hscaled : ‖χ x • F x‖ ≤ (B : ℝ) := by
      refine (ContinuousLinearMap.opNorm_smul_le (χ x) (F x)).trans ?_
      by_cases hx : x ∈ tsupport χ
      · exact (mul_le_of_le_one_left (norm_nonneg (F x)) (hχabs x)).trans (hB x hx)
      · rw [hχ0 x hx, norm_zero, zero_mul]
        exact B.coe_nonneg
    exact (norm_add_le C (χ x • F x)).trans (add_le_add le_rfl hscaled)

/-- Blending with the constant elliptic matrix preserves the original ellipticity constants
where the support of the cutoff lies in the original coefficient domain. -/
theorem UniformlyEllipticOn.smul_add_one_sub_smul_smul_one [DecidableEq ι] {X : Type*}
    [TopologicalSpace X] {a : X → Matrix ι ι ℝ} {lam Lam : ℝ} {S T : Set X}
    (ha : UniformlyEllipticOn S a lam Lam)
    {χ : X → ℝ} (hχI : ∀ x, χ x ∈ Icc 0 1) (hχs : tsupport χ ∩ T ⊆ S) :
    UniformlyEllipticOn T (fun x => χ x • a x + (1 - χ x) • (lam • 1)) lam Lam := by
  classical
  have hT := ha.smul_add_one_sub_smul
    (uniformlyEllipticOn_const_smul_one univ ha.pos le_rfl ha.le)
    (χ := fun x => if x ∈ T then χ x else 0)
    (fun x => by split_ifs <;> simp [hχI x])
    (fun x hx => by
      split_ifs with hxT
      · exact image_eq_zero_of_notMem_tsupport fun h => hx (hχs ⟨h, hxT⟩)
      · rfl)
  refine (hT.mono_set (subset_univ T)).congr fun x hx => ?_
  simp only [hx, ite_true]

/-- A uniformly elliptic Lipschitz matrix field extends across a cutoff, with uniform global
norm and Lipschitz bounds fixed before the coefficient field is chosen. The extension has the
same ellipticity constants on the prescribed target set and agrees with the field on the part of
`S` where the cutoff equals one. -/
theorem exists_bounded_lipschitzWith_extension_of_cutoff [DecidableEq ι] {X : Type*}
    [PseudoMetricSpace X] {lam Lam : ℝ} {K : ℝ≥0} {T S : Set X} {χ : X → ℝ} {L : ℝ≥0}
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hL : LipschitzWith L χ)
    (hχs : tsupport χ ∩ T ⊆ S) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ K' : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ {a : X → Matrix ι ι ℝ},
        UniformlyEllipticOn S a lam Lam →
        LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S →
        ∃ a' : X → Matrix ι ι ℝ, UniformlyEllipticOn T a' lam Lam ∧
          (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ M) ∧
          LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          EqOn a' a (S ∩ χ ⁻¹' {1}) := by
  classical
  let B : ℝ := (Fintype.card ι : ℝ) ^ 2 * Lam + lam
  have hLam₀ : 0 ≤ Lam := hlam.le.trans hLam
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(∑ _i : ι, ∑ _j : ι, K) + B.toNNReal * L, lam + B, add_nonneg hlam.le hB, ?_⟩
  intro a ha hK
  obtain ⟨abar, hab, hMbar, hKbar⟩ := exists_bounded_lipschitzWith_matrixBilinearForm_eqOn
    hLam₀ (fun x hx i j => ha.abs_apply_le hx i j) hK
  let C := matrixBilinearForm (lam • (1 : Matrix ι ι ℝ))
  let a' := fun x => χ x • abar x + (1 - χ x) • (lam • 1)
  have hC : ‖C‖ ≤ lam := opNorm_matrixBilinearForm_smul_one_le (abs_of_pos hlam).le
  have hCneg : ‖-C‖ ≤ lam := (ContinuousLinearMap.opNorm_neg C).trans_le hC
  have hF (x) (_ : x ∈ tsupport χ) : ‖matrixBilinearForm (abar x) + -C‖ ≤ B.toNNReal := by
    calc
      ‖matrixBilinearForm (abar x) + -C‖ ≤ ‖matrixBilinearForm (abar x)‖ + ‖-C‖ :=
        norm_add_le (matrixBilinearForm (abar x)) (-C)
      _ ≤ B := add_le_add (hMbar x) hCneg
      _ ≤ B.toNNReal := Real.le_coe_toNNReal B
  obtain ⟨hLip, hnorm⟩ := lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul
    hKbar hL hχI (lam • 1) hF
  refine ⟨a', (ha.congr hab).smul_add_one_sub_smul_smul_one hχI hχs, ?_, hLip, ?_⟩
  · intro x
    rw [Real.coe_toNNReal B hB] at hnorm
    exact (hnorm x).trans (add_le_add hC le_rfl)
  · intro x hx
    have hχ1 : χ x = 1 := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx.2)
    simp [a', hχ1, hab hx.1]

/-- **A uniformly elliptic field, Lipschitz up to part of the boundary, agrees near a compact set
with a Lipschitz field on the whole space.** Let `a` be uniformly elliptic on a set `S` with
constants `λ, Λ`, with `x ↦ a(x)` Lipschitz on `S` in the operator norm of its bilinear forms. Let
`U` be open, let `T` be a set with `T ∩ U ⊆ S`, and let `C ⊆ U` be compact. Then there is a bounded
field `a'` on the whole space, Lipschitz there and uniformly elliptic on `T` with the same
constants, that agrees with `a` on `S ∩ W` for an open `W` with `C ⊆ W ⊆ U`.

Here `C` need not lie in `S`: typically `S = Ω ∩ U` for a domain `Ω` and a half-space `T` with
`Ω ∩ U = T ∩ U`, and `C` meets the flat part of `∂Ω`. One may take
`a' = χ ā + (1 - χ) λ I`, where `ā` extends `a` from `S` entrywise by McShane's extension
(`LipschitzOnWith.extend_real`) followed by clamping at the original coefficient bound.
The smooth cutoff `χ` equals one near `C` and is supported in `U`. -/
theorem UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter [DecidableEq ι] {lam Lam : ℝ}
    {K : ℝ≥0} {S T C : Set (EuclideanSpace ℝ ι)} {U : Opens (EuclideanSpace ℝ ι)}
    (ha : UniformlyEllipticOn S a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S)
    (hTU : T ∩ U ⊆ S) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, ∃ K' : ℝ≥0, ∃ M : ℝ,
      ∃ W : Opens (EuclideanSpace ℝ ι), C ⊆ W ∧ W ≤ U ∧ UniformlyEllipticOn T a' lam Lam ∧
        LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ M) ∧ EqOn a' a (S ∩ W) := by
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχs⟩ := hC.exists_contDiff_cutoff U.isOpen hCU
  obtain ⟨L, hL⟩ := (hχ.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hχc (by simp)
  obtain ⟨K', M, -, hext⟩ := exists_bounded_lipschitzWith_extension_of_cutoff (ι := ι)
    (K := K) (T := T) (S := S) (fun x => hχr (mem_range_self x)) hL
    (fun _ hx => hTU ⟨hx.2, hχs hx.1⟩) ha.pos ha.le
  obtain ⟨a', hT, hM, hK', heq⟩ := hext ha hK
  let W : Opens (EuclideanSpace ℝ ι) := ⟨interior (χ ⁻¹' {1}), isOpen_interior⟩
  exact ⟨a', K', M, W, hχ1, (interior_subset.trans (preimage_one_subset_tsupport χ)).trans hχs,
    hT, hK', hM, fun x hx => heq ⟨hx.1, interior_subset hx.2⟩⟩

/-- **A locally Lipschitz uniformly elliptic field agrees near a compact set with a Lipschitz
uniformly elliptic field on the whole space.** Let `a` be uniformly elliptic on `Ω` with
constants `λ, Λ`, with `x ↦ a(x)` locally Lipschitz on `Ω` in the operator norm of its bilinear
forms, and let `S ⊆ Ω` be compact. Then there is a field `a'` on the whole space, uniformly
elliptic there with the same constants and Lipschitz, that agrees with `a` on an open `U` with
`S ⊆ U ⊆ Ω`.

One may take `a' = χ a + (1 - χ) λ I` for a smooth cutoff `χ` equal to one near `S` and supported
in `Ω`. This is the case `T = ℝⁿ` of
`TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter`, applied on a compact
neighbourhood of `S` in `Ω`. -/
theorem UniformlyEllipticOn.exists_lipschitzWith_eqOn [DecidableEq ι] {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x => matrixBilinearForm (a x))
    {S : Set (EuclideanSpace ℝ ι)} (hS : IsCompact S)
    (hSΩ : S ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, ∃ K' : ℝ≥0, ∃ U : Opens (EuclideanSpace ℝ ι),
      S ⊆ U ∧ U ≤ Omega ∧ UniformlyEllipticOn univ a' lam Lam ∧
        LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          EqOn a' a (U : Set (EuclideanSpace ℝ ι)) := by
  -- On a compact neighbourhood `L ⊆ Ω` of `S`, the field is Lipschitz.
  obtain ⟨L, hL, hSL, hLΩ⟩ := exists_compact_between hS Omega.isOpen hSΩ
  obtain ⟨K0, hK0⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hL (hK.mono hLΩ)
  obtain ⟨a', K', -, W, hSW, hWL, ha', hK', -, haa'⟩ :=
    (ha.mono_set hLΩ).exists_lipschitzWith_eqOn_inter (T := univ)
      (U := ⟨interior L, isOpen_interior⟩) hK0 (fun x hx => interior_subset hx.2) hS hSL
  have hWL' : (W : Set (EuclideanSpace ℝ ι)) ⊆ L := fun x hx => interior_subset (hWL hx)
  exact ⟨a', K', W, hSW, fun x hx => hLΩ (hWL' hx), ha', hK',
    fun x hx => haa' ⟨hWL' hx, hx⟩⟩

end PDE

end TauCeti
