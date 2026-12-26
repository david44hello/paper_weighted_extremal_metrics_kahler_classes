/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import WeightedYTD.Library.TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import WeightedYTD.Library.TauCeti.Data.ENat.Monoid
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Diffeomorph.Endomorphism
import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Pulling back almost complex structures along diffeomorphisms

A `Cʳ` diffeomorphism `h : M → N` pulls a `Cⁿ` almost complex structure `J` on `N` back to a
`Cⁿ` structure whenever `n + 1 ≤ r`. Both regularity orders range over `ℕ∞`; continuous
structures and the smooth endpoint are included. This sufficient condition accounts for the
coordinate derivative in the formula; no optimality counterexample is asserted here.

The pulled-back almost complex structure is

`(h^* J)_x = (dh_x)⁻¹ ∘ J_(h x) ∘ dh_x`

on `M` (`TauCeti.ContMDiffAlmostComplexStructure.pullback h J hnr`). The native smooth
pullback is its infinite-order specialization. It is characterized by making every
differential of `h` complex linear, `dh_x ((h^* J)_x v) = J_(h x) (dh_x v)`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_pullback_apply`), that is, `h` is pseudoholomorphic
from `h^* J` to `J` (`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_pullback`). Pulling
back is contravariantly functorial. At the smooth endpoint, it carries structures tamed by,
invariant under, or compatible with a two-form `σ` on `N` to structures with the same relation to
`h^* σ`. These are special cases of the corresponding facts for pullbacks of forms along
arbitrary pseudoholomorphic maps `u`, with injective derivative for tameness, which hold because
`du` intertwines the two structures.

For a symplectomorphism `φ` of `(M, σ)` this gives the structure `φ^* J` that a time-dependent
family of almost complex structures on a mapping torus has to reach after one turn of the seam
`(t + 1, x) ∼ (t, φ x)`.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.pullback h J hnr`: finite-order pullback.
* `TauCeti.SmoothAlmostComplexStructure.pullback h J`: its smooth specialization.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.mfderiv_pullback_apply`: `dh ∘ h^* J = J ∘ dh`.
* `TauCeti.ContMDiffAlmostComplexStructure.eq_pullback_iff`: uniqueness of the structure making
  the differential complex linear.
* `TauCeti.ContMDiffAlmostComplexStructure.pullback_refl`,
  `TauCeti.ContMDiffAlmostComplexStructure.pullback_trans`: contravariant functoriality.
* `TauCeti.ContMDiffAlmostComplexStructure.contMDiff_pullback_family`: fixed-coordinate
  pullback preserves joint `Cⁿ` parameter and base-point regularity.
* `TauCeti.ContMDiffAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff`: so does
  pullback along a family of `Cʳ` diffeomorphisms `h q` such that `h q x` and `(h q)⁻¹ y` are
  jointly `Cʳ` in the parameter and the point.
* `TauCeti.ContMDiffAlmostComplexStructure.ofLE_pullback`,
  `TauCeti.ContMDiffAlmostComplexStructure.pullback_neg`: regularity downgrade and negation.
* The corresponding `TauCeti.SmoothAlmostComplexStructure` theorems are the infinite-order
  specializations of these results.
* `TauCeti.SmoothAlmostComplexStructure.pullback_mul`,
  `TauCeti.SmoothAlmostComplexStructure.pullback_one`: pullback is a right action of the group of
  self-diffeomorphisms.
* `TauCeti.SmoothAlmostComplexStructure.eq_pullback_iff_isPseudoholomorphic`: `h^* J` is the
  only structure for which `h` is pseudoholomorphic into `J`.
* `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_comp_iff`: `h ∘ u` is
  `J`-holomorphic exactly when `u` is `h^* J`-holomorphic.
* `TauCeti.SmoothAlmostComplexStructure.pullback_zpow_pullback_of_semiconj`: a diffeomorphism
  conjugating `φ` to `ψ` intertwines the pullbacks along their powers.
* `TauCeti.SmoothTwoForm.Invariant.mpullback`, `TauCeti.SmoothTwoForm.Tames.mpullback`,
  `TauCeti.SmoothTwoForm.Compatible.mpullback`: invariance, tameness and compatibility pull back
  along pseudoholomorphic maps, with injective derivative for tameness.
* `TauCeti.SmoothTwoForm.Tames.pullback`, `TauCeti.SmoothTwoForm.Invariant.pullback`,
  `TauCeti.SmoothTwoForm.Compatible.pullback`: tameness, invariance and compatibility pass to
  the pullbacks of the form and of the structure.
* `TauCeti.SmoothTwoForm.tames_pullback_symm_iff`: a diffeomorphism preserving `Ω` maps the
  structures tamed by `Ω` onto themselves.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (the action `J ↦ φ^* J` of symplectomorphisms on compatible almost complex
  structures).
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

section Pseudoholomorphic

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {j : SmoothAlmostComplexStructure I' M'} {u : M' → M}

/-- **Invariance pulls back along pseudoholomorphic maps.** If `σ` is invariant under `J` and `u`
is pseudoholomorphic for `j` and `J`, then `u^* σ` is invariant under `j`. -/
theorem Invariant.mpullback (hσ : σ.Invariant J) (hu : ContMDiff I' I ∞ u)
    (hJ : IsPseudoholomorphic j J u) : Invariant (SmoothForm.mpullback u hu σ) j :=
  invariant_iff.2 fun x v w ↦ by
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute,
      (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute, invariant_iff.1 hσ]

end Pseudoholomorphic

end SmoothTwoForm

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' ∞ P]

namespace ContMDiffAlmostComplexStructure

variable {n m r : ℕ∞}

private def pullbackEndomorphism (h : M ≃ₘ^r⟮I, I'⟯ N)
    (J : ContMDiffAlmostComplexStructure I' n N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (mfderiv I I' h x).inverse ∘L J.toEndomorphism (h x) ∘L mfderiv I I' h x

private theorem contMDiff_pullbackEndomorphism_family
    (h : M ≃ₘ^r⟮I, I'⟯ N) (hnr : n + 1 ≤ r)
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    {J : Q → ContMDiffAlmostComplexStructure I' n N}
    (hJ : ContMDiff (IQ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) n
      (fun q : Q × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2
        ((J q.1).toEndomorphism q.2))) :
    ContMDiff (IQ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (pullbackEndomorphism h (J q.1) q.2)) := fun q ↦
  h.contMDiffAt_of_mfderiv_apply_eq (m := (n : ℕ∞ω)) (by exact_mod_cast hnr) (g := id)
    (A := fun q ↦ pullbackEndomorphism h (J q)) (B := fun q ↦ (J q).toEndomorphism)
    (p := q.1) (x := q.2) (.of_forall fun _ _ ↦ (h.isInvertible_mfderiv
      (ENat.coe_ne_zero_of_add_one_le hnr)).self_apply_inverse _) contMDiffAt_id (hJ _)

/-- The pullback `h^* J`, with `(h^* J)_x = (dh_x)⁻¹ ∘ J_(h x) ∘ dh_x`, of a `Cⁿ`
structure along a `Cʳ` diffeomorphism with `n + 1 ≤ r`. -/
def pullback (h : M ≃ₘ^r⟮I, I'⟯ N) (J : ContMDiffAlmostComplexStructure I' n N)
    (hnr : n + 1 ≤ r) : ContMDiffAlmostComplexStructure I n M where
  toEndomorphism := ⟨pullbackEndomorphism h J,
    (contMDiff_pullbackEndomorphism_family h hnr (IQ := I) (J := fun _ : M ↦ J)
      (J.toEndomorphism.contMDiff.comp contMDiff_snd)).comp
        (contMDiff_id.prodMk contMDiff_id)⟩
  square_neg x := by
    ext v
    have hinv := h.isInvertible_mfderiv (x := x) (ENat.coe_ne_zero_of_add_one_le hnr)
    simp [pullbackEndomorphism, hinv.self_apply_inverse, hinv.inverse_apply_self]

variable (h : M ≃ₘ^r⟮I, I'⟯ N) (J : ContMDiffAlmostComplexStructure I' n N)
  (hnr : n + 1 ≤ r)

/-- The differential of the coordinate change intertwines the pulled-back structure. -/
@[simp]
theorem mfderiv_pullback_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I' h x (pullback h J hnr x v) = J (h x) (mfderiv I I' h x v) :=
  (h.isInvertible_mfderiv (ENat.coe_ne_zero_of_add_one_le hnr)).self_apply_inverse _

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- Smooth pullback is the infinite-order specialization of finite-regularity pullback. -/
def pullback (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N) :
    SmoothAlmostComplexStructure I M :=
  (ContMDiffAlmostComplexStructure.pullback h (J.toContMDiff ⊤) (by simp)).toSmooth

variable (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N)

/-- The differentials of `h` are complex linear from `h^* J` to `J`. -/
@[simp]
theorem mfderiv_pullback_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I' h x (pullback h J x v) = J (h x) (mfderiv I I' h x v) := by
  simpa only [pullback, ContMDiffAlmostComplexStructure.toSmooth_apply, toContMDiff_apply]
    using ContMDiffAlmostComplexStructure.mfderiv_pullback_apply h (J.toContMDiff ⊤)
      (by simp) x v

end SmoothAlmostComplexStructure

end TauCeti
