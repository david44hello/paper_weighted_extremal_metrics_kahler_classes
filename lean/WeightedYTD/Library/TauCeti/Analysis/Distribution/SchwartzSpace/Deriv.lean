/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Shortened copy of the module TauCeti.Analysis.Distribution.SchwartzSpace.Deriv of https://github.com/TauCetiProject/TauCeti at commit 8da081f38942: declarations that are not needed here are left out, imports and a few lines are adapted.
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import WeightedYTD.Library.TauCeti.Analysis.Distribution.TemperateGrowth
import WeightedYTD.Library.TauCeti.Analysis.Normed.Operator.Basic
import WeightedYTD.Library.TauCeti.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.Holder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-!
# Directional differentiation and linear maps on Schwartz space

Directional derivatives of a Schwartz function commute, since its second derivative is symmetric,
and they commute with translation (`SchwartzMap.lineDerivOp_compSubConstCLM`) and with
multiplication by a constant from any normed field acting on the values, provided this action
commutes with real scalar multiplication (`SchwartzMap.lineDerivOp_smul`).
Near a point where a Schwartz function is constant, its line derivatives vanish
(`SchwartzMap.lineDerivOp_eventuallyEq_zero`).
For a Schwartz function valued in a finite `L^p` product, such as Euclidean space, taking a
coordinate commutes with differentiation along any direction
(`SchwartzMap.fderiv_apply_eq_lineDerivOp_apply`).
On the plane `ℂ`, the Laplacian is the sum of the second derivatives along `1` and `I`.
On `𝓢(ℝ, F)`, the `m`-th power of `SchwartzMap.derivCLM` is the `m`-th iterated derivative
(`SchwartzMap.coe_derivCLM_pow`).
A directional derivative raises the order of differentiation in the Schwartz seminorms by one,
`p_{k,n}(∂_v f) ≤ ‖v‖ p_{k,n+1}(f)` (`SchwartzMap.seminorm_lineDerivOp_le`), and an iterated one
`∂^{v} f` along `v : Fin m → V` raises it by `m` (`SchwartzMap.seminorm_iteratedLineDerivOp_le`).

Applying a continuous real- or complex-linear map to the values of a Schwartz function commutes
with directional differentiation, and hence with the Laplacian. In particular, real and imaginary
parts, and the embedding of real-valued functions into complex Schwartz space, commute with
differentiation, and complex conjugation commutes with the Laplacian
(`SchwartzMap.laplacian_conjCLM`).

Pairing with a function `g` of temperate growth through a continuous bilinear map `B` satisfies
the Leibniz rule `∂_v B(f, g) = B(f, ∂_v g) + B(∂_v f, g)` (`SchwartzMap.lineDerivOp_bilinLeftCLM`).
For multiplication by `g` it reads `∂_v (g f) = (∂_v g) f + g ∂_v f`, and for a continuous
real-linear `L` with values in a normed field over `ℝ`, such as `ℝ` or `ℂ`, it reads
`∂_v (L f) = L ∂_v f + L v f`, with iterate
`∂_v^(k+1) (L f) = L ∂_v^(k+1) f + (k + 1) L v ∂_v^k f`; when `f` vanishes outside
`closedBall 0 t`, this bounds at each point `x`
`‖∂_v^(k+1) (L f) (x)‖ ≤ t ‖L‖ ‖∂_v^(k+1) f (x)‖ + (k + 1) ‖L‖ ‖v‖ ‖∂_v^k f (x)‖`
(`SchwartzMap.norm_iterate_lineDerivOp_smulLeftCLM_clm_le_of_support_subset_closedBall`). On the
Fourier side, multiplying a symbol by `2πi ⟪h, ξ⟫` differentiates its kernel along `h`, so these
identities control the derivatives of the symbol of a differentiated kernel.

The real or complex inner pairing satisfies directional integration by parts
(`SchwartzMap.integral_inner_lineDerivOp_right_eq_neg_left`), with sign `(-1)^k` after
transferring `k` derivatives (`SchwartzMap.integral_inner_iterate_lineDerivOp_right_eq`).
Integrating by parts along an orthonormal basis gives Green's identity
`∫ B(f, Δg) = -∑ᵢ ∫ B(∂_{bᵢ} f, ∂_{bᵢ} g)` for a continuous bilinear map `B`
(`SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum`). For the inner product this reads
`∫ ⟪f, Δf⟫ = -∑ᵢ ‖∂_{bᵢ} f‖₂²` (`SchwartzMap.integral_inner_laplacian_right_self_eq_neg_sum`),
and for the shifted Laplacian `-Δ + c` it is the energy identity
`∫ ⟪f, (-Δ + c) f⟫ = ∑ᵢ ‖∂_{bᵢ} f‖₂² + c ‖f‖₂²`
(`SchwartzMap.integral_inner_neg_laplacian_add_smul_self`). Integrating by parts `k` times along
directions `m : Fin k → E` moves the derivatives to the other side in reverse order, with the sign
`(-1) ^ k`: `∫ L (∂^{m} f) g = (-1) ^ k ∫ L f (∂^{m ∘ rev} g)`
(`SchwartzMap.integral_bilinear_iteratedLineDerivOp_left_eq_neg_one_pow_smul_right`).
-/

public section

namespace SchwartzMap

open scoped SchwartzMap LineDeriv

variable {𝕜 V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

section RCLike

variable [RCLike 𝕜] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

/-- Directional differentiation commutes with a continuous linear map on the values of a
Schwartz function. -/
@[simp]
theorem lineDerivOp_postcompCLM (φ : 𝓢(V, F)) (L : F →L[𝕜] G) (v : V) :
    ∂_{v} (φ.postcompCLM L) = (∂_{v} φ).postcompCLM L := by
  ext x
  -- `L` is differentiated as a real-linear map.
  have h := (L.restrictScalars ℝ).fderiv_comp_left (φ.differentiableAt (x := x))
  simpa only [lineDerivOp_apply_eq_fderiv, coe_postcompCLM, postcompCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply] using congr($h v)

end RCLike

/-- Directional differentiation commutes with multiplication by a constant `c` from any normed
field `R` acting on the values, provided this action commutes with real scalar multiplication
(`SMulCommClass ℝ R F`). Mathlib's `LineDeriv.lineDerivOp_smul` covers only `RCLike` scalars on
Schwartz space. -/
@[simp]
protected theorem lineDerivOp_smul {R : Type*} [NormedField R] [NormedSpace R F]
    [SMulCommClass ℝ R F] (f : 𝓢(V, F)) (c : R) (v : V) : ∂_{v} (c • f) = c • ∂_{v} f := by
  ext x
  simp [lineDerivOp_apply_eq_fderiv, fderiv_const_smul f.differentiableAt]

variable [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

/-- **The Leibniz rule for a continuous bilinear map with a function of temperate growth**:
`∂_v B(f, g) = B(f, ∂_v g) + B(∂_v f, g)`, where `∂_v g` is `x ↦ Dg(x) v`. -/
theorem lineDerivOp_bilinLeftCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (f : 𝓢(V, E)) (B : E →L[𝕜] F →L[𝕜] G) {g : V → F}
    (hg : g.HasTemperateGrowth) (v : V) :
    ∂_{v} (bilinLeftCLM B hg f) =
      bilinLeftCLM B (hg.fderiv_apply v) f + bilinLeftCLM B hg (∂_{v} f) := by
  ext x
  -- `B` is differentiated as a real-bilinear map.
  have hB : ⇑(bilinLeftCLM B hg f) = fun y ↦ B.bilinearRestrictScalars ℝ ℝ (f y) (g y) := by
    simp only [bilinLeftCLM_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
        ContinuousLinearMap.coe_restrictScalars']
  rw [lineDerivOp_apply_eq_fderiv, hB, (B.bilinearRestrictScalars ℝ ℝ).fderiv_of_bilinear
    f.differentiableAt (hg.1.differentiable (by simp) x)]
  simp [lineDerivOp_apply_eq_fderiv]

/-- **The Leibniz rule for multiplication by a function of temperate growth**:
`∂_v (g f) = (∂_v g) f + g ∂_v f`, where `∂_v g` is `x ↦ Dg(x) v`. -/
theorem lineDerivOp_smulLeftCLM (f : 𝓢(V, F)) {g : V → 𝕜} (hg : g.HasTemperateGrowth) (v : V) :
    ∂_{v} (smulLeftCLM F g f) =
      smulLeftCLM F (fun x ↦ fderiv ℝ g x v) f + smulLeftCLM F g (∂_{v} f) := by
  rw [TauCeti.smulLeftCLM_eq_bilinLeftCLM hg,
    TauCeti.smulLeftCLM_eq_bilinLeftCLM (hg.fderiv_apply v),
    lineDerivOp_bilinLeftCLM]

/-- **The Leibniz rule for multiplication by a linear function**:
`∂_v (L f) = L ∂_v f + L v f` for a continuous real-linear map `L : V →L[ℝ] 𝕜`. -/
theorem lineDerivOp_smulLeftCLM_clm (f : 𝓢(V, F)) (L : V →L[ℝ] 𝕜) (v : V) :
    ∂_{v} (smulLeftCLM F L f) = smulLeftCLM F L (∂_{v} f) + L v • f := by
  rw [lineDerivOp_smulLeftCLM f L.hasTemperateGrowth, add_comm]
  simp

/-- **The iterated Leibniz rule for multiplication by a linear function**:
`∂_v^(k+1) (L f) = L ∂_v^(k+1) f + (k + 1) L v ∂_v^k f` for a continuous real-linear map
`L : V →L[ℝ] 𝕜`. -/
theorem iterate_lineDerivOp_smulLeftCLM_clm (f : 𝓢(V, F)) (L : V →L[ℝ] 𝕜) (v : V) (k : ℕ) :
    (∂_{v})^[k + 1] (smulLeftCLM F L f) =
      smulLeftCLM F L ((∂_{v})^[k + 1] f) + ((k + 1) * L v) • (∂_{v})^[k] f := by
  induction k with
  | zero => simpa using lineDerivOp_smulLeftCLM_clm f L v
  | succ k ih =>
    calc (∂_{v})^[k + 1 + 1] (smulLeftCLM F L f)
        = ∂_{v} (smulLeftCLM F L ((∂_{v})^[k + 1] f) + ((k + 1) * L v) • (∂_{v})^[k] f) := by
          rw [Function.iterate_succ_apply' _ _ (smulLeftCLM F L f), ih]
      _ = smulLeftCLM F L ((∂_{v})^[k + 1 + 1] f) + ((↑(k + 1) + 1) * L v) • (∂_{v})^[k + 1] f := by
          rw [LineDeriv.lineDerivOp_add, SchwartzMap.lineDerivOp_smul, lineDerivOp_smulLeftCLM_clm]
          simp only [Function.iterate_succ_apply']
          rw [add_assoc, ← add_smul]
          congr 2
          push_cast
          ring

/-- At each point `x`, for `f` supported in `Metric.closedBall 0 t`, the iterated Leibniz rule
bounds the `(k + 1)`-st directional derivative of `L f` along `v` by
`‖∂_v^(k+1) (L f) (x)‖ ≤ t * ‖L‖ * ‖∂_v^(k+1) f (x)‖ + (k + 1) * ‖L‖ * ‖v‖ * ‖∂_v^k f (x)‖`. -/
theorem norm_iterate_lineDerivOp_smulLeftCLM_clm_le_of_support_subset_closedBall (f : 𝓢(V, F))
    (L : V →L[ℝ] 𝕜) {t : ℝ} (hf : Function.support f ⊆ Metric.closedBall 0 t) (v : V) (k : ℕ)
    (x : V) :
    ‖(∂_{v})^[k + 1] (smulLeftCLM F L f) x‖ ≤
      t * ‖L‖ * ‖(∂_{v})^[k + 1] f x‖ + (k + 1) * ‖L‖ * ‖v‖ * ‖(∂_{v})^[k] f x‖ := by
  have hsupp : Function.support ((∂_{v})^[k + 1] f : 𝓢(V, F)) ⊆ Metric.closedBall 0 t :=
    (subset_tsupport _).trans <|
      (LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp (k + 1) v f ▸
        tsupport_iteratedLineDerivOp_subset _ f).trans <|
        closure_minimal hf Metric.isClosed_closedBall
  rw [iterate_lineDerivOp_smulLeftCLM_clm, add_apply, smul_apply,
    smulLeftCLM_apply_apply L.hasTemperateGrowth]
  refine (norm_add_le _ _).trans
    (add_le_add (L.norm_apply_smul_le_of_support_subset_closedBall hsupp x) ?_)
  -- The scalar `k + 1`, cast into `𝕜`, is the image of the real `k + 1` and keeps its norm.
  have hk : ‖((k : 𝕜) + 1)‖ = k + 1 := by
    simpa only [Nat.cast_succ, map_add, map_natCast, map_one] using
      (norm_algebraMap' 𝕜 ((k + 1 : ℕ) : ℝ)).trans (Real.norm_natCast (k + 1))
  rw [norm_smul, norm_mul, hk, mul_assoc ((k : ℝ) + 1) ‖L‖ ‖v‖]
  gcongr
  exact L.le_opNorm v

end SchwartzMap
