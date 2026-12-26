/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import WeightedYTD.Library.TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# The `(p,q)` type of paired wedges of complex-valued alternating forms

Let `J` be a continuous real-linear endomorphism of a real topological vector space `V`. The
derivation `J.alternatingDerivation` that `J` induces on alternating maps on `V` is a derivation
of the paired wedge for every continuous real-bilinear pairing `μ` of the coefficients:
`D_J (φ ∧ ψ) = D_J φ ∧ ψ + φ ∧ D_J ψ`. It has no sign, since `D_J` has degree `0`.

When `μ` is complex-bilinear, the paired wedge is complex-bilinear, so the eigenvalues of `D_J`
add. Since the type `(p,q)` of a form is defined by the eigenvalue `(p - q) * I` of `D_J`, the
paired wedge of forms of types `(p,q)` and `(p',q')` has type `(p + p', q + q')`. For `J² = -1`
it follows that the type-`(P,Q)` component of a paired wedge is the sum of the paired wedges of
the type components of the factors whose types add up to `(P,Q)`.

## Main declarations

* `ContinuousLinearMap.alternatingDerivation_pairedWedge`: the Leibniz rule for the derivation
  induced by `J`.
* `ContinuousAlternatingMap.IsOfType.pairedWedge`: types add under paired wedges with
  complex-bilinear pairings.
* `ContinuousLinearMap.typeProjection_pairedWedge`: the type components of a paired wedge.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 1.2.
-/

public section

noncomputable section

open Complex Function

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {F₁ F₂ F₃ : Type*}
  [AddCommGroup F₁] [Module ℂ F₁] [Module ℝ F₁] [IsScalarTower ℝ ℂ F₁]
  [TopologicalSpace F₁] [IsTopologicalAddGroup F₁] [ContinuousConstSMul ℂ F₁]
  [AddCommGroup F₂] [Module ℂ F₂] [Module ℝ F₂] [IsScalarTower ℝ ℂ F₂]
  [TopologicalSpace F₂] [IsTopologicalAddGroup F₂] [ContinuousConstSMul ℂ F₂]
  [AddCommGroup F₃] [Module ℂ F₃] [Module ℝ F₃] [IsScalarTower ℝ ℂ F₃]
  [TopologicalSpace F₃] [IsTopologicalAddGroup F₃] [ContinuousConstSMul ℂ F₃]
  [ContinuousConstSMul ℝ F₃]
  {k l : ℕ}

namespace ContinuousLinearMap

omit [Module ℂ F₃] [IsScalarTower ℝ ℂ F₃] [ContinuousConstSMul ℂ F₃] in
/-- Applying `J` to one argument at a time of the concatenation of the arguments of `φ` and `ψ`
and summing gives the pairing of `D_J φ` with `ψ` plus the pairing of `φ` with `D_J ψ`. -/
private lemma sum_pairing_update (J : V →L[ℝ] V) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : V [⋀^Fin k]→L[ℝ] F₁) (ψ : V [⋀^Fin l]→L[ℝ] F₂) (w : Fin (k + l) → V) :
    ∑ j, μ (φ fun a ↦ update w j (J (w j)) (Fin.castAdd l a))
        (ψ fun b ↦ update w j (J (w j)) (Fin.natAdd k b)) =
      μ (J.alternatingDerivation φ fun a ↦ w (Fin.castAdd l a)) (ψ fun b ↦ w (Fin.natAdd k b)) +
        μ (φ fun a ↦ w (Fin.castAdd l a))
          (J.alternatingDerivation ψ fun b ↦ w (Fin.natAdd k b)) := by
  rw [Fin.sum_univ_add, alternatingDerivation_apply, alternatingDerivation_apply, map_sum,
    _root_.sum_apply, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [update_comp_eq_of_injective' w (Fin.castAdd_injective k l),
      update_comp_eq_of_forall_ne' w _ fun b h ↦ by simp [Fin.ext_iff] at h; omega]
  · rw [update_comp_eq_of_injective' w (Fin.natAdd_injective l k),
      update_comp_eq_of_forall_ne' w _ fun a h ↦ by simp [Fin.ext_iff] at h; omega]

/-- The derivation induced by an endomorphism `J` is a derivation of the paired wedge:
`D_J (φ ∧ ψ) = D_J φ ∧ ψ + φ ∧ D_J ψ`. -/
theorem alternatingDerivation_pairedWedge (J : V →L[ℝ] V) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (uncurry fun x y ↦ μ x y)) (φ : V [⋀^Fin k]→L[ℝ] F₁)
    (ψ : V [⋀^Fin l]→L[ℝ] F₂) :
    J.alternatingDerivation (ContinuousAlternatingMap.pairedWedge μ hμ φ ψ) =
      ContinuousAlternatingMap.pairedWedge μ hμ (J.alternatingDerivation φ) ψ +
        ContinuousAlternatingMap.pairedWedge μ hμ φ (J.alternatingDerivation ψ) := by
  ext v
  rw [alternatingDerivation_apply, add_apply]
  simp only [ContinuousAlternatingMap.pairedWedge_apply, ← smul_add, ← Finset.sum_add_distrib]
  rw [← Finset.smul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [← Finset.smul_sum, ← sum_pairing_update J μ φ ψ fun m ↦ v (σ m), ← Equiv.sum_comp σ]
  simp only [update_apply, EmbeddingLike.apply_eq_iff_eq]

end ContinuousLinearMap

namespace ContinuousAlternatingMap

variable {μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃} {hμ : Continuous (uncurry fun x y ↦ μ x y)} {J : V →L[ℝ] V}
  {φ : V [⋀^Fin k]→L[ℝ] F₁} {ψ : V [⋀^Fin l]→L[ℝ] F₂}
  {p q p' q' : ℕ}

/-- For a complex-bilinear pairing, the paired wedge of forms of types `(p,q)` and `(p',q')` has
type `(p + p', q + q')`. -/
theorem IsOfType.pairedWedge (hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b)
    (hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b) (hφ : φ.IsOfType J p q)
    (hψ : ψ.IsOfType J p' q') : (pairedWedge μ hμ φ ψ).IsOfType J (p + p') (q + q') :=
  isOfType_iff.2 ⟨by rw [← hφ.add_eq, ← hψ.add_eq]; ring, by
    rw [ContinuousLinearMap.alternatingDerivation_pairedWedge, hφ.alternatingDerivation_eq,
      hψ.alternatingDerivation_eq,
      pairedWedge_smul_left_of_map_smul μ hμ (hμ₁ _), pairedWedge_smul_right_of_map_smul μ hμ
        (hμ₂ _), ← add_smul]
    congr 1
    push_cast
    ring⟩

end ContinuousAlternatingMap

