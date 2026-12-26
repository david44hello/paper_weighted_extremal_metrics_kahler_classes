/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import WeightedYTD.Library.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import WeightedYTD.Library.TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Data.Set.UnionLift
import WeightedYTD.Library.TauCeti.Geometry.Manifold.Diffeomorph.Basic
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import WeightedYTD.Library.TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Smooth pullback of differential forms

A `C^(n+1)` map pulls a `C^n` fixed-coefficient differential form back to a `C^n` form.
The relative theorem uses derivatives within the source set, so it applies at boundary and
corner points. No invertibility, finite dimensionality, or completeness is required.

For smooth maps, `SmoothForm.mpullback` bundles this operation as a linear map on smooth forms.
Its underlying rough form is the existing `TauCeti.mpullback`. Restriction to an open subset does
not change the values of a smooth form (`TauCeti.SmoothForm.coe_mpullback_subtype_val_apply`), so
a map pulls one form back to another near a set once its restriction to an open subset does
(`TauCeti.SmoothForm.eventually_mpullback_eq_of_subtype_val_comp_eq`). Pulling back along a map
restricted to an open subset is, at each point of the subset, pulling back along the map itself
(`TauCeti.SmoothForm.coe_mpullback_comp_subtypeVal_apply`).
Pullback commutes with wedge products and wedge powers
(`TauCeti.SmoothForm.mpullback_wedge`, `TauCeti.SmoothForm.mpullback_wedgePow`); for wedge powers
this holds pointwise along any map (`TauCeti.mpullback_wedgePow_apply`).
A product map `Prod.map f g` pulls a form pulled back from either factor back through the
corresponding component (`TauCeti.SmoothForm.mpullback_prodMap_mpullback_fst`,
`TauCeti.SmoothForm.mpullback_prodMap_mpullback_snd`), and so the wedge of two such forms
(`TauCeti.SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd`). On a frame whose first vectors
are tangent to the first factor and whose last vectors are tangent to the second, the wedge of a
form pulled back from each factor is the product of their values
(`TauCeti.SmoothForm.wedge_mpullback_fst_snd_apply_append`). Pullback along a smooth map
with a smooth right inverse, such as a vector bundle projection, is injective. The diffeomorphisms
of `M` preserving a smooth form form a subgroup of the diffeomorphism group, its stabilizer
(`TauCeti.SmoothForm.diffeomorphStabilizer`). Stabilizers are natural under intertwining maps: if
a smooth map `g` satisfies `g ∘ f' = f ∘ g` and `f` preserves `σ`, then `f'` preserves `g^* σ`
(`TauCeti.SmoothForm.mem_diffeomorphStabilizer_mpullback_of_semiconj`). A diffeomorphism in the
stabilizer of a two-form preserves its values on pushed-forward tangent vectors
(`TauCeti.SmoothForm.eval₂_mfderiv_of_mem_diffeomorphStabilizer`,
`TauCeti.SmoothForm.eval₂_mfderiv_left_of_mem_diffeomorphStabilizer`).

Evaluated on `C^m` tangent fields, the pullback of a `C^m` form along a `C^(m+1)` map is a `C^m`
function (`ContMDiffAt.mpullback_form_apply`).

Conversely, regularity descends along a local section: if `s` is a `C^n` local section of `f`
through `x`, a form is `C^m` near `f x` exactly when its pullback along `f` is `C^m` near `x`,
for `m + 1 ≤ n` (`TauCeti.contMDiffAt_mpullback_form_iff_of_section`).

In tangent coordinates, pullback precomposes the form's coordinates with those of Mathlib's
`mfderivWithin`, via `ContinuousAlternatingMap.compContinuousLinearMap`. This expresses
pullback regularity in terms of maps between fixed model fibres. For bundle-valued forms,
the file provides the coordinate identity `inCoordinates_bundleMpullbackWithin`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I 1 M] [IsManifold I' 1 M']
  {k : ℕ} {m n : WithTop ℕ∞} {f : M → M'} {s : Set M} {t : Set M'} {x : M}
  {ω : RoughForm I' M' F k}

/-- Read with the coefficient trivialization of `V'` at `f x` and the tangent trivializations at
`x` and `f x`, a bundle-valued pullback is the form's coordinates precomposed with the
coordinates of `mfderivWithin`. The target tangent trivialization must be valid at `f y`. -/
theorem inCoordinates_bundleMpullbackWithin
    {V' : M' → Type*} [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)]
    [∀ y, TopologicalSpace (V' y)] [TopologicalSpace (TotalSpace F V')]
    [FiberBundle F V'] [VectorBundle ℝ F V']
    (ω : RoughBundleForm I' M' V' k) (f : M → M') (s : Set M) (x y : M)
    (hyT : f y ∈ (trivializationAt E' (TangentSpace I') (f x)).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x y (f x) (f y)
      (bundleMpullbackWithin I I' f s ω y) =
      (ContinuousAlternatingMap.inCoordinates E' F (f x) (f y) (f x) (f y)
        (ω (f y))).compContinuousLinearMap
        (inTangentCoordinates I I' id f (mfderivWithin I I' f s) x y) := by
  have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
    (F₁ := E) (F₂ := E') (F₃ := F) (x₀ := x) (z₀ := f x)
    (ω (f y)) (mfderivWithin I I' f s y) hyT
  have hb : bundleMpullbackWithin I I' f s ω y =
      (ω (f y)).compContinuousLinearMap (mfderivWithin I I' f s y) := by
    ext v
    simp only [bundleMpullbackWithin_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def]
  rw [hb, inTangentCoordinates]
  exact h

namespace RoughForm

/-- In fibre coordinates, pullback precomposes the form's coordinates with the derivative's
coordinates. The target tangent trivialization must be valid at `f y`. -/
theorem inCoordinates_mpullbackWithin (ω : RoughForm I' M' F k) (f : M → M')
    (s : Set M) (x y : M)
    (hy : f y ∈ (trivializationAt E' (TangentSpace I') (f x)).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x y x y (mpullbackWithin I I' f s ω y) =
      (ContinuousAlternatingMap.inCoordinates E' F (f x) (f y) (f x) (f y)
        (ω (f y))).compContinuousLinearMap
          (inTangentCoordinates I I' id f (mfderivWithin I I' f s) x y) := by
  have h := inCoordinates_bundleMpullbackWithin (I := I) (I' := I') (F := F)
    (V' := Trivial M' F) ω f s x y hy
  ext v
  simpa only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) x),
    Bundle.Trivial.eq_trivialization M' F (trivializationAt F (Trivial M' F) (f x)),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_def,
    ContinuousLinearMap.id_apply, inTangentCoordinates, id_eq, mpullbackWithin_apply,
    bundleMpullbackWithin_apply] using congrArg (fun a ↦ a v) h

end RoughForm

/-- A form of regularity `C^m` pulls back to a `C^m` section along a `C^n` map when `m + 1 ≤ n`.
The derivative defining pullback is taken within the unique-differentiability set `s`. -/
theorem _root_.ContMDiffWithinAt.mpullbackWithin_form
    (hω : ContMDiffWithinAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) t (f x))
    (hf : ContMDiffWithinAt I I' n f s x) (hmn : m + 1 ≤ n)
    (hst : MapsTo f s t) (hx : x ∈ s) (hs : UniqueMDiffOn I s) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullbackWithin I I' f s ω y)) s x := by
  have hfm : ContMDiffWithinAt I I' m f s x :=
    hf.of_le ((le_add_of_nonneg_right zero_le_one).trans hmn)
  have hcoeff := (contMDiffWithinAt_continuousAlternatingMap_bundle _).mp hω |>.2
  have hc := hcoeff.comp x hfm hst
  have hd := hf.mfderivWithin_const hmn hx hs
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := E') (G := F) (ι := Fin k) m
  have hp := (hpre.comp_contMDiffWithinAt hd).clm_apply hc
  apply (contMDiffWithinAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffWithinAt_id, hp.congr_of_eventuallyEq_of_mem ?_ hx⟩
  have hmem : f ⁻¹' (trivializationAt E' (TangentSpace I') (f x)).baseSet ∈ 𝓝[s] x :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt E' (TangentSpace I') (f x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f x)))
  filter_upwards [hmem] with y hy
  simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    using ω.inCoordinates_mpullbackWithin (I := I) f s x y hy

/-- Pullback within a unique-differentiability set preserves `C^m` sections when the map is
`C^n` and `m + 1 ≤ n`. -/
theorem _root_.ContMDiffOn.mpullbackWithin_form
    (hω : ContMDiffOn I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) t)
    (hf : ContMDiffOn I I' n f s) (hmn : m + 1 ≤ n)
    (hst : MapsTo f s t) (hs : UniqueMDiffOn I s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullbackWithin I I' f s ω y)) s :=
  fun x hx ↦ (hω _ (hst hx)).mpullbackWithin_form (hf x hx) hmn hst hx hs

/-- Pointwise regularity of the pullback of a form. -/
theorem _root_.ContMDiffAt.mpullback_form
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (f x))
    (hf : ContMDiffAt I I' n f x) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullback I I' f ω y)) x := by
  simpa only [mpullbackWithin_univ, contMDiffWithinAt_univ] using
    ContMDiffWithinAt.mpullbackWithin_form (s := univ) (t := univ)
      hω.contMDiffWithinAt hf.contMDiffWithinAt hmn (mapsTo_univ _ _) (mem_univ x)
      uniqueMDiffOn_univ

/-- Pullback of a fixed-coefficient `C^m` form along a `C^n` map is `C^m` for `m + 1 ≤ n`.
In particular, smooth maps pull smooth forms back to smooth forms. -/
theorem IsSmoothBundleForm.mpullback
    (hω : IsSmoothBundleForm I' F (Trivial M' F) m ω)
    (hf : ContMDiff I I' n f) (hmn : m + 1 ≤ n) :
    IsSmoothBundleForm I F (Trivial M F) m (mpullback I I' f ω) := by
  rw [isSmoothBundleForm_def] at hω ⊢
  exact fun x ↦ (hω (f x)).mpullback_form (hf x) hmn

/-- Pullback of a fixed-coefficient `C^m` form along a `C^(m+1)` map is `C^m`.
This is the form-level interface to the general bundle-section pullback theorem. -/
theorem IsSmoothForm.mpullback (hω : IsSmoothForm I' m ω)
    (hf : ContMDiff I I' (m + 1) f) : IsSmoothForm I m (mpullback I I' f ω) := by
  rw [isSmoothForm_def]
  exact (isSmoothBundleForm_def _ _).mp
    (IsSmoothBundleForm.mpullback ((isSmoothBundleForm_def _ _).mpr hω.contMDiff) hf le_rfl)

namespace SmoothForm

open scoped ContDiff

/-- Pullback along a smooth map, as a linear map on smooth fixed-coefficient forms. -/
def mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) :
    SmoothForm I' M' F k →ₗ[ℝ] SmoothForm I M F k where
  toFun φ := ⟨TauCeti.mpullback (F := F) I I' f φ.val,
    mem_smoothBundleForms.mpr (φ.isSmoothBundleForm.mpullback hf (by simp))⟩
  map_add' φ ψ := Subtype.ext (map_add (TauCeti.mpullback (F := F) I I' f) φ.val ψ.val)
  map_smul' c φ := Subtype.ext (TauCeti.mpullback_smul (F := F) f c φ.val)

/-- The underlying rough form of smooth pullback is rough pullback. -/
@[simp]
theorem coe_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' F k) :
    (mpullback f hf φ).val = TauCeti.mpullback (F := F) I I' f φ.val := (rfl)

/-- Pulling a form back along equal maps gives the same form, whatever the smoothness proofs. -/
theorem mpullback_congr {f g : M → M'} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    (h : f = g) (φ : SmoothForm I' M' F k) : mpullback f hf φ = mpullback g hg φ := by
  subst h
  rfl

/-- Evaluation of smooth pullback on tangent vectors. Simplification also obtains this from
`coe_mpullback` and the rough pullback's application law. -/
theorem mpullback_apply (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F k) (x : M) (v : Fin k → TangentSpace I x) :
    (mpullback f hf φ).val x v = φ.val (f x) (fun i ↦ mfderiv I I' f x (v i)) := by
  rw [coe_mpullback, TauCeti.mpullback_apply]

/-- Evaluation of the smooth pullback of a one-form on a tangent vector `v`: it is the form
evaluated on the image of `v` under the differential. -/
theorem mpullback_apply_one (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 1) (x : M) (v : TangentSpace I x) :
    (mpullback f hf φ).val x ![v] = φ.val (f x) ![mfderiv I I' f x v] := by
  rw [coe_mpullback, TauCeti.mpullback_apply_one]

/-- Evaluation of the smooth pullback of a two-form on a pair of tangent vectors. -/
theorem eval₂_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 2) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂
        (mpullback f hf φ) x v w =
      SmoothBundleForm.eval₂
        φ
        (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := by
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  rw [mpullback_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Pullback by the identity is the identity linear map. -/
@[simp]
theorem mpullback_id :
    mpullback (I := I) (I' := I) (M := M) (F := F) (k := k) id contMDiff_id = LinearMap.id := by
  ext φ : 1
  apply Subtype.ext
  simp only [coe_mpullback, LinearMap.id_apply, TauCeti.mpullback_id]

variable {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] [TopologicalSpace M''] [ChartedSpace H'' M'']
  {I'' : ModelWithCorners ℝ E'' H''} [IsManifold I'' 1 M'']

/-- Pullback reverses composition of smooth maps. -/
theorem mpullback_comp (f : M → M') (g : M' → M'')
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I'' ∞ g) :
    mpullback (F := F) (k := k) (g ∘ f) (hg.comp hf) =
      (mpullback f hf).comp (mpullback g hg) := by
  ext φ : 1
  apply Subtype.ext
  simp only [coe_mpullback, LinearMap.comp_apply]
  exact TauCeti.mpullback_comp (F := F)
    (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) φ.val

/-- Pulling a form back along `g` and then along `f` is pulling it back along `g ∘ f`. -/
theorem mpullback_mpullback (f : M → M') (g : M' → M'') (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I'' ∞ g) (β : SmoothForm I'' M'' F k) :
    mpullback f hf (mpullback g hg β) = mpullback (g ∘ f) (hg.comp hf) β :=
  (LinearMap.congr_fun (mpullback_comp f g hf hg) β).symm

variable {E''' H''' M''' : Type*} [NormedAddCommGroup E'''] [NormedSpace ℝ E''']
  [TopologicalSpace H'''] [TopologicalSpace M'''] [ChartedSpace H''' M''']
  {I''' : ModelWithCorners ℝ E''' H'''} [IsManifold I''' 1 M''']

/-- Pulling a form back along the two sides of a commuting square of smooth maps gives the same
form. -/
theorem mpullback_mpullback_of_comp_eq {f : M → M'} {g : M' → M''} {f' : M → M'''}
    {g' : M''' → M''} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I'' ∞ g)
    (hf' : ContMDiff I I''' ∞ f') (hg' : ContMDiff I''' I'' ∞ g') (hcomp : g ∘ f = g' ∘ f')
    (β : SmoothForm I'' M'' F k) :
    mpullback f hf (mpullback g hg β) = mpullback f' hf' (mpullback g' hg' β) := by
  simp only [mpullback_mpullback, hcomp]

variable {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ}

omit [IsManifold I 1 M] in
/-- Pullback along any map commutes with wedge powers pointwise: at each point, the rough pullback
of `φ ^ m` is the `m`-th wedge power of the value of the pullback of `φ`. No smoothness of the map
is needed. -/
theorem _root_.TauCeti.mpullback_wedgePow_apply (f : M → M') (φ : SmoothForm I' M' ℝ k) (m : ℕ)
    (x : M) :
    TauCeti.mpullback I I' f (φ.wedgePow m).val x =
      (TauCeti.mpullback I I' f φ.val x).wedgePow m := by
  -- At each point, the pullback is precomposition with the differential `df_x`.
  have hx : TauCeti.mpullback I I' f φ.val x =
      (φ.val (f x)).compContinuousLinearMap (mfderiv I I' f x) := by
    ext w
    rw [TauCeti.mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def]
  ext v
  rw [TauCeti.mpullback_apply, wedgePow_apply, hx,
    ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

/-- Smooth real-valued pullback commutes with wedge powers: `f^* (φ ^ m) = (f^* φ) ^ m`. -/
theorem mpullback_wedgePow (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' ℝ k)
    (m : ℕ) : mpullback f hf (φ.wedgePow m) = (mpullback f hf φ).wedgePow m :=
  Subtype.ext (funext fun x ↦ by
    rw [coe_mpullback, TauCeti.mpullback_wedgePow_apply, wedgePow_apply, coe_mpullback])

end SmoothForm

end TauCeti
