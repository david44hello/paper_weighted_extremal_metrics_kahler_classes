/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Defs.Tests
public import WeightedYTD.Proofs.ProductSphere
import WeightedYTD.Library.TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The product of a complex manifold with the projective line

`ProdSphere M` is `M × (ℂ ∪ {∞})` with its structure of a complex manifold modelled on `E × ℂ`, and
`prodForm β` is the sum of the pullbacks of a form `β` on `M` and of the Fubini–Study form.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

/-- The product `M × (ℂ ∪ {∞})`. -/
def ProdSphere (M : Type*) : Type _ := M × OnePoint ℂ

namespace ProdSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

instance : TopologicalSpace (ProdSphere M) := inferInstanceAs (TopologicalSpace (M × OnePoint ℂ))

instance [T2Space M] : T2Space (ProdSphere M) := inferInstanceAs (T2Space (M × OnePoint ℂ))

instance [CompactSpace M] : CompactSpace (ProdSphere M) :=
  inferInstanceAs (CompactSpace (M × OnePoint ℂ))

instance : ChartedSpace (E × ℂ) (ProdSphere M) := prodChartedSpace E M ℂ (OnePoint ℂ)

instance [IsManifold 𝓘(ℂ, E) ∞ M] : IsManifold 𝓘(ℂ, E × ℂ) ∞ (ProdSphere M) := by
  rw [modelWithCornersSelf_prod]
  haveI : IsManifold 𝓘(ℂ, ℂ) ∞ (OnePoint ℂ) := IsManifold.of_le (n := ω) le_top
  exact IsManifold.prod (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, ℂ)) M (OnePoint ℂ)

/-- The projection to `M`. -/
def toM (p : ProdSphere M) : M := p.1

/-- The projection to the projective line. -/
def base (p : ProdSphere M) : OnePoint ℂ := p.2

/-- The point `(x, t)`. -/
def mk (x : M) (t : OnePoint ℂ) : ProdSphere M := (x, t)

theorem mk_toM_base (y : ProdSphere M) : mk (toM y) (base y) = y := rfl

theorem continuous_toM : Continuous (toM : ProdSphere M → M) := continuous_fst

theorem continuous_base : Continuous (base : ProdSphere M → OnePoint ℂ) := continuous_snd

theorem contMDiff_toM : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E) ∞ (toM : ProdSphere M → M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, ℂ)) (M := M) (N := OnePoint ℂ)

theorem contMDiff_base : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ∞ (base : ProdSphere M → OnePoint ℂ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, ℂ)) (M := M) (N := OnePoint ℂ)

theorem contMDiff_mk {V H N : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace H]
    {I : ModelWithCorners ℂ V H} [TopologicalSpace N] [ChartedSpace H N] {f : N → M} {g : N → OnePoint ℂ}
    (hf : ContMDiff I 𝓘(ℂ, E) ∞ f) (hg : ContMDiff I 𝓘(ℂ, ℂ) ∞ g) :
    ContMDiff I 𝓘(ℂ, E × ℂ) ∞ fun p => mk (f p) (g p) := by
  rw [modelWithCornersSelf_prod (E := E) (F := ℂ)]
  exact hf.prodMk hg

theorem contMDiff_toM_real : ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) ∞ (toM : ProdSphere M → M) := by
  simpa only [modelWithCornersSelf_restrictScalars] using contMDiff_toM.restrictScalars ℝ

theorem contMDiff_base_real :
    ContMDiff 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℂ) ∞ (base : ProdSphere M → OnePoint ℂ) := by
  simpa only [modelWithCornersSelf_restrictScalars] using contMDiff_base.restrictScalars ℝ

theorem hasMFDerivAt_toM (y : ProdSphere M) : HasMFDerivAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E)
    (toM : ProdSphere M → M) y (ContinuousLinearMap.fst ℝ E ℂ) := by
  rw [modelWithCornersSelf_prod (E := E) (F := ℂ)]
  exact hasMFDerivAt_fst (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (M := M) (M' := OnePoint ℂ) y

theorem hasMFDerivAt_base (y : ProdSphere M) : HasMFDerivAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℂ)
    (base : ProdSphere M → OnePoint ℂ) y (ContinuousLinearMap.snd ℝ E ℂ) := by
  rw [modelWithCornersSelf_prod (E := E) (F := ℂ)]
  exact hasMFDerivAt_snd (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (M := M) (M' := OnePoint ℂ) y

theorem mfderiv_toM (y : ProdSphere M) (v : E × ℂ) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E) (toM : ProdSphere M → M) y v : E) = v.1 := by
  rw [(hasMFDerivAt_toM y).mfderiv]; rfl

theorem mfderiv_base (y : ProdSphere M) (v : E × ℂ) :
    (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, ℂ) (base : ProdSphere M → OnePoint ℂ) y v : ℂ) = v.2 := by
  rw [(hasMFDerivAt_base y).mfderiv]; rfl

/-- The derivative of a map to the product is given by the derivatives of its components. -/
theorem hasMFDerivAt_mk {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {f : N → M} {g : N → OnePoint ℂ} {y : N} {f' : V →L[ℝ] E}
    {g' : V →L[ℝ] ℂ} (hf : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) f y f')
    (hg : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) g y g') :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E × ℂ) (fun y => mk (f y) (g y)) y (f'.prod g') := by
  rw [modelWithCornersSelf_prod (E := E) (F := ℂ)]
  exact hf.prodMk hg

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

/-! ### The sum of a form on `M` and the Fubini–Study form -/

/-- The sum of the pullbacks of `β` and of the Fubini–Study form. -/
def prodForm (β : SmoothTwoForm 𝓘(ℝ, E) M) : SmoothTwoForm 𝓘(ℝ, E × ℂ) (ProdSphere M) :=
  SmoothForm.mpullback toM contMDiff_toM_real β +
    SmoothForm.mpullback base contMDiff_base_real OnePoint.fubiniStudyForm

theorem mpullback_toM_eval₂ (β : SmoothTwoForm 𝓘(ℝ, E) M) (y : ProdSphere M) (v w : E × ℂ) :
    (SmoothForm.mpullback toM contMDiff_toM_real β).eval₂ y v w = β.eval₂ (toM y) v.1 w.1 :=
  (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans
    (congrArg₂ (fun s t : E => β.eval₂ (toM y) s t) (mfderiv_toM y v) (mfderiv_toM y w))

theorem mpullback_base_eval₂ (β : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) (y : ProdSphere M) (v w : E × ℂ) :
    (SmoothForm.mpullback base contMDiff_base_real β).eval₂ y v w = β.eval₂ (base y) v.2 w.2 :=
  (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans
    (congrArg₂ (fun s t : ℂ => β.eval₂ (base y) s t) (mfderiv_base y v) (mfderiv_base y w))

theorem prodForm_eval₂ (β : SmoothTwoForm 𝓘(ℝ, E) M) (y : ProdSphere M) (v w : E × ℂ) :
    (prodForm β).eval₂ y v w =
      β.eval₂ (toM y) v.1 w.1 + OnePoint.fubiniStudyForm.eval₂ (base y) v.2 w.2 :=
  (SmoothBundleForm.eval₂_add _ _ _ _ _).trans
    (congrArg₂ (· + ·) (mpullback_toM_eval₂ β y v w) (mpullback_base_eval₂ _ y v w))

omit [FiniteDimensional ℂ E] in
private theorem J_apply (x : M) (v : E) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M x v : E) = Complex.I • v :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v

omit [FiniteDimensional ℂ E] in
private theorem invariant_iff' (β : SmoothTwoForm 𝓘(ℝ, E) M) :
    β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ↔
      ∀ x (v w : E), β.eval₂ x (Complex.I • v : E) (Complex.I • w : E) = β.eval₂ x v w :=
  SmoothTwoForm.invariant_iff.trans (forall₃_congr fun x v w =>
    Eq.congr_left (congrArg₂ (fun s t : E => β.eval₂ x s t) (J_apply (E := E) x v) (J_apply (E := E) x w)))

omit [FiniteDimensional ℂ E] in
private theorem tames_iff' (β : SmoothTwoForm 𝓘(ℝ, E) M) :
    β.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) ↔
      ∀ x (v : E), v ≠ 0 → 0 < β.eval₂ x v (Complex.I • v : E) :=
  SmoothTwoForm.tames_iff.trans (forall₃_congr fun x v _ =>
    iff_of_eq (congrArg (fun t : E => 0 < β.eval₂ x v t) (J_apply (E := E) x v)))

private theorem nonneg_of_tames {β : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : β.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M) (v : E) :
    0 ≤ β.eval₂ x v (Complex.I • v : E) := by
  by_cases hv : v = 0
  · subst hv; exact (SmoothBundleForm.eval₂_zero_left β x _).ge
  · exact ((tames_iff' β).1 h x v hv).le

/-- The product form of a Kähler form is Kähler. -/
theorem isKahlerForm_prodForm {β : SmoothTwoForm 𝓘(ℝ, E) M} (hβ : β.IsKahlerForm E) :
    (prodForm β).IsKahlerForm (E × ℂ) := by
  have hσ := OnePoint.compatible_fubiniStudyForm
  refine SmoothTwoForm.isKahlerForm_iff.2 ⟨(hβ.isClosed.mpullback _ _).add
    (OnePoint.isSymplectic_fubiniStudyForm.isClosed.mpullback _ _), ?_, ?_⟩
  · refine (invariant_iff' _).2 fun y v w => ?_
    rw [prodForm_eval₂, prodForm_eval₂]
    exact congrArg₂ (· + ·) ((invariant_iff' β).1 hβ.compatible.invariant _ _ _)
      ((invariant_iff' OnePoint.fubiniStudyForm).1 hσ.invariant _ _ _)
  · refine (tames_iff' _).2 fun y v hv => ?_
    rw [prodForm_eval₂]
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos (nonneg_of_tames hβ.compatible.tames _ _)
        ((tames_iff' OnePoint.fubiniStudyForm).1 hσ.tames _ _ h2)
    · exact add_pos_of_pos_of_nonneg ((tames_iff' β).1 hβ.compatible.tames _ _ h1)
        (nonneg_of_tames hσ.tames _ _)

/-- A product map that preserves `β` and the Fubini–Study form preserves the product form. -/
theorem prodForm_map {β : SmoothTwoForm 𝓘(ℝ, E) M} {f : M → M} {g : OnePoint ℂ → OnePoint ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ x (v w : E), β.eval₂ (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w) =
      β.eval₂ x v w)
    (h2 : ∀ x (v w : ℂ), OnePoint.fubiniStudyForm.eval₂ (g x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x w) = OnePoint.fubiniStudyForm.eval₂ x v w)
    (y : ProdSphere M) (p q : E × ℂ) :
    (prodForm β).eval₂ (mk (f (toM y)) (g (base y)))
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (fun z : ProdSphere M => mk (f (toM z)) (g (base z))) y p)
      (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) (fun z : ProdSphere M => mk (f (toM z)) (g (base z))) y q) =
        (prodForm β).eval₂ y p q := by
  have hd := hasMFDerivAt_mk
    ((hf.mdifferentiableAt (x := toM y) (by simp)).hasMFDerivAt.comp y (hasMFDerivAt_toM y))
    ((hg.mdifferentiableAt (x := base y) (by simp)).hasMFDerivAt.comp y (hasMFDerivAt_base y))
  have hd' : ∀ p : E × ℂ, (mfderiv 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ)
      (fun z : ProdSphere M => mk (f (toM z)) (g (base z))) y p : E × ℂ) =
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (toM y) p.1 : E), (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (base y) p.2 : ℂ)) :=
    fun p => DFunLike.congr_fun hd.mfderiv p
  rw [hd' p, hd' q]
  refine (prodForm_eval₂ _ _ _ _).trans (Eq.trans ?_ (prodForm_eval₂ _ _ _ _).symm)
  exact congrArg₂ (· + ·) (h1 _ _ _) (h2 _ _ _)

end ProdSphere

end WeightedYTD
