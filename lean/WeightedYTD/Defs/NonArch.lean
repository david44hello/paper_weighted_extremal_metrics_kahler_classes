/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import WeightedYTD.Inputs.Reduction

/-!
# Non-Archimedean potentials and measures

A divisorial point of `M^NA` is a component of the central fibre of a model. The space `M^NA` is compact,
the divisorial points are dense in it, and the piecewise linear functions are dense in the continuous
functions (Mesquita-Piccione). So a function on `M^NA` that is piecewise linear or plurisubharmonic is
given by its values at divisorial points, and a Radon probability measure is a positive normalized linear
functional on the piecewise linear functions. This is how both are written here.

The models carry the action of `ℂ^*`, but no action of the torus.
-/

@[expose] public section

noncomputable section

open Module TauCeti Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace WeightedYTD

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {r : ℕ}

variable (E M) in
/-- A divisorial point: the valuation `b_i⁻¹ ord_{E_i}` of a component `E_i` of the central fibre of a
model. -/
structure DivPoint where
  /-- The model. -/
  Z : SncModel E M
  /-- The component. -/
  i : Z.ι

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The points of the component `E_i` that lie on no other component. -/
def regularPart (i : 𝒴.ι) : Set 𝒴.Y := {y | y ∈ 𝒴.comp i ∧ ∀ j, j ≠ i → y ∉ 𝒴.comp j}

/-- A potential of the vertical divisor `∑ d_i E_i`: a function `g` such that `g + ∑ d_i log |z_i|` is
smooth near the central fibre. -/
def divPotential (d : 𝒴.ι → ℝ) : 𝒴.Y → ℝ :=
  Classical.epsilon fun g => ∃ θ, 𝒴.IsPotential 0 θ g d

/-- A closed form in the class of the vertical divisor `∑ d_i E_i`. -/
def divForm (d : 𝒴.ι → ℝ) : SmoothTwoForm 𝓘(ℝ, E × ℂ) 𝒴.Y :=
  Classical.epsilon fun θ => 𝒴.IsDivisorForm θ d

/-- The modulus of the Jacobian of the map to `M × ℂ`, `y ↦ (toM y, τ(y))`, in a chart at `q` and a chart
at the image. It vanishes along `E_i` to the order of the relative canonical divisor. -/
def jacobian (q y : 𝒴.Y) : ℝ :=
  ‖(fderiv ℂ (fun w : E × ℂ => ((chartAt E (𝒴.toM q) (𝒴.toM ((𝒴.chart q).symm w)),
    coordZero (𝒴.base ((𝒴.chart q).symm w))) : E × ℂ)) (𝒴.chart q y)).det‖

end SncModel

namespace DivPoint

variable (v : DivPoint E M)

/-- The multiplicity `b_i` of the component. -/
def mult : ℕ := v.Z.mult v.i

/-- The value at a divisorial point of a function `g` on `M × ℂ^*`, written in the coordinate `l = 1/τ`:
the growth of `g` against `s = -log |τ|` at the general point of the component. The growth at special
points can be larger or smaller, so the supremum is taken over the points of an open set that is dense in
the component, and then the infimum over all such sets. For a potential of a divisor `D` this is `b_i⁻¹`
times the coefficient of the pullback of `D`. For a plurisubharmonic function it is `-b_i⁻¹` times the
generic Lelong number. -/
def value (g : M → ℂ → EReal) : EReal :=
  ⨅ (O : Set v.Z.Y) (_ : IsOpen O) (_ : v.Z.regularPart v.i ⊆ closure (O ∩ v.Z.regularPart v.i)),
    ⨆ q ∈ O ∩ v.Z.regularPart v.i,
      limsup (fun y => g (v.Z.toM y) (coordInfty (v.Z.base y)) /
        (Real.log ‖coordInfty (v.Z.base y)‖ : EReal)) (𝓝[{y | ¬v.Z.Central y}] q)

/-- The log discrepancy `A(v) = (1 + ord K_{Z / M × ℙ¹}) / b_i - 1`, normalized to be `0` for the central
fibre of the product. -/
def logDisc : ℝ :=
  (v.mult : ℝ)⁻¹ - 1 + (⨆ q ∈ v.Z.regularPart v.i,
    limsup (fun y => ((-Real.log (v.Z.jacobian q y) /
      Real.log ‖coordInfty (v.Z.base y)‖ : ℝ) : EReal)) (𝓝[{y | ¬v.Z.Central y}] q)).toReal

end DivPoint

namespace SncModel

variable (𝒴 : SncModel E M)

/-- The vertex of the dual complex that belongs to the component `E_i`. -/
def vertex (i : 𝒴.ι) : DivPoint E M := ⟨𝒴, i⟩

/-- The model function `f_D` of the vertical divisor `D = ∑ d_i E_i`. -/
def modelFun (d : 𝒴.ι → ℝ) (v : DivPoint E M) : ℝ :=
  (v.value fun x l => (𝒴.divPotential d (𝒴.point x l) : EReal)).toReal

/-- The coefficients of the divisor `K_{𝒴 / M × ℙ¹} + 𝒴_{0,red} - 𝒴_0`. -/
def logCanonical (i : 𝒴.ι) : ℝ := 𝒴.mult i * (𝒴.vertex i).logDisc

/-- Barycentric interpolation of a function from the vertices of the dual complex of `𝒴`: the model
function with the same values at the vertices. -/
def interpolate (h : DivPoint E M → ℝ) : DivPoint E M → ℝ :=
  𝒴.modelFun fun i => 𝒴.mult i * h (𝒴.vertex i)

end SncModel

variable (E M) in
/-- The space of piecewise linear functions, spanned by the model functions. -/
def PLFun : Submodule ℝ (DivPoint E M → ℝ) :=
  Submodule.span ℝ {f | ∃ (𝒴 : SncModel E M) (d : 𝒴.ι → ℝ), f = 𝒴.modelFun d}

variable (E M) in
/-- A Radon probability measure on `M^NA`, as a functional on piecewise linear functions. -/
structure NAMeasure where
  /-- The integral of piecewise linear functions. -/
  toFun : PLFun E M →ₗ[ℝ] ℝ
  mono : ∀ f g : PLFun E M, (∀ v, f.1 v ≤ g.1 v) → toFun f ≤ toFun g
  mass : ∀ f : PLFun E M, (∀ v, f.1 v = 1) → toFun f = 1

/-- The entropy `∫ A dμ`, the supremum of the integrals of the model functions `A ∘ p_𝒴`. -/
def NAMeasure.entropy (μ : NAMeasure E M) : EReal :=
  ⨆ 𝒴 : SncModel E M, (μ.toFun ⟨𝒴.modelFun 𝒴.logCanonical, Submodule.subset_span ⟨𝒴, _, rfl⟩⟩ : EReal)

namespace KahlerTorus

variable (D : KahlerTorus E M r)

/-- A Kähler potential on `M^NA`: the model function of `∑ d_i E_i - c 𝒴_0`, where the class
`α + ∑ d_i E_i` contains the Kähler form `Ω`. -/
structure NAKahler where
  /-- The model. -/
  Z : SncModel E M
  /-- The Kähler form. -/
  Ω : SmoothTwoForm 𝓘(ℝ, E × ℂ) Z.Y
  kahler : Ω.IsKahlerForm (E × ℂ)
  /-- The potential of `Ω`. -/
  pot : Z.Y → ℝ
  /-- The coefficients of the divisor. -/
  d : Z.ι → ℝ
  isPotential : Z.IsPotential D.ω₀ Ω pot d
  /-- The multiple of the central fibre that is subtracted. -/
  c : ℝ

namespace NAKahler

variable {D} (f : D.NAKahler)

/-- The function on divisorial points. -/
def toFun (v : DivPoint E M) : ℝ := f.Z.modelFun f.d v - f.c

/-- The energy `(α + D)^{n+1} / ((n+1) V)`. -/
def energy : ℝ := ((finrank ℂ E + 1 : ℝ) * D.vol)⁻¹ * intPow f.Ω (fun _ => 1) - f.c

/-- The integral of a function `h` against the Monge–Ampère measure
`V⁻¹ ∑ b_i ((α + D)^n · E_i) δ_{v_i}`. -/
def integralMA (h : DivPoint E M → ℝ) : ℝ :=
  D.vol⁻¹ * ∑ i, f.Z.mult i * intMixed f.Ω (f.Z.divForm (Pi.single i 1)) * h (f.Z.vertex i)

/-- The twisted energy `V⁻¹ (K_M, 0) · (α, f)^n`. The class `K_M` is represented by `-Ric(ω)/(2π)`, and
`-n K_M · α^{n-1} / V = R / (4π)`. -/
def twist [T2Space M] : ℝ :=
  D.vol⁻¹ * intMixed f.Ω (SmoothForm.mpullback f.Z.toM f.Z.toM_contMDiff_real
    (-(2 * Real.pi)⁻¹ • D.kahler.ricciForm)) + f.c * (D.scalAverage / (4 * Real.pi))

theorem toFun_mem (f : D.NAKahler) (h1 : (fun _ => 1) ∈ PLFun E M) : f.toFun ∈ PLFun E M := by
  have h2 : f.toFun = f.Z.modelFun f.d - f.c • fun _ => 1 := by
    ext v; simp [toFun]
  rw [h2]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨f.Z, f.d, rfl⟩) (Submodule.smul_mem _ _ h1)

end NAKahler

/-- The Kähler potentials `f j` decrease to `φ` at every divisorial point. -/
def NAApproximates (f : ℕ → D.NAKahler) (φ : DivPoint E M → ℝ) : Prop :=
  (∀ v, Antitone fun j => (f j).toFun v) ∧ ∀ v, Tendsto (fun j => (f j).toFun v) atTop (𝓝 (φ v))

/-- A plurisubharmonic function of finite energy on `M^NA`: a decreasing limit of Kähler potentials such
that the energies of the Kähler potentials above it are bounded below. -/
structure NAFin where
  /-- The values at divisorial points. -/
  toFun : DivPoint E M → ℝ
  exists_approximates : ∃ f, D.NAApproximates f toFun
  bddBelow : BddBelow {e : ℝ | ∃ f : D.NAKahler, (∀ v, toFun v ≤ f.toFun v) ∧ e = f.energy}

namespace NAFin

variable {D} (φ : D.NAFin)

/-- The energy, the infimum of the energies of the Kähler potentials above `φ`. -/
def energy : ℝ := sInf {e : ℝ | ∃ f : D.NAKahler, (∀ v, φ.toFun v ≤ f.toFun v) ∧ e = f.energy}

/-- The integral of `φ` against a measure, the infimum of the integrals of the Kähler potentials above
`φ`. The value of the functional at a function outside `PLFun` does not occur. -/
def integral (μ : NAMeasure E M) : EReal :=
  ⨅ (f : D.NAKahler) (_ : ∀ v, φ.toFun v ≤ f.toFun v) (h : f.toFun ∈ PLFun E M),
    (μ.toFun ⟨f.toFun, h⟩ : EReal)

/-- `μ` is the Monge–Ampère measure of `φ`, the weak limit of the measures of Kähler potentials that
decrease to `φ`. -/
def IsMA (μ : NAMeasure E M) : Prop :=
  ∀ f, D.NAApproximates f φ.toFun → ∀ h : PLFun E M,
    Tendsto (fun j => (f j).integralMA h.1) atTop (𝓝 (μ.toFun h))

/-- `t` is the twisted energy `V⁻¹ (K_M, 0) · (α, φ)^n`. -/
def IsTwist [T2Space M] (t : ℝ) : Prop :=
  ∀ f, D.NAApproximates f φ.toFun → Tendsto (fun j => (f j).twist) atTop (𝓝 t)

/-- `m` is the value at `φ` of the non-Archimedean Mabuchi functional: the entropy of the Monge–Ampère
measure, plus `R/(4π)` times the energy, plus the twisted energy. -/
def IsMabuchi [T2Space M] (m : ℝ) : Prop :=
  ∃ μ t, φ.IsMA μ ∧ φ.IsTwist t ∧
    (m : EReal) = μ.entropy + ((D.scalAverage / (4 * Real.pi) * φ.energy + t : ℝ) : EReal)

/-- The supremum of `φ`. -/
def sup : ℝ := ⨆ v, φ.toFun v

end NAFin

/-- The dual energy `E^∨(μ) = sup_φ (E(φ) - ∫ φ dμ)`. -/
def dualEnergy (μ : NAMeasure E M) : EReal := ⨆ φ : D.NAFin, ((φ.energy : EReal) - φ.integral μ)

/-- The functional `J(μ, φ) = E^∨(μ) - E(φ) + ∫ φ dμ`. -/
def naJ (μ : NAMeasure E M) (φ : D.NAFin) : EReal :=
  D.dualEnergy μ - (φ.energy : EReal) + φ.integral μ

/-- Strong convergence of potentials of finite energy. -/
def NAStrong (ψ : ℕ → D.NAFin) (φ : D.NAFin) : Prop :=
  (∀ v, Tendsto (fun j => (ψ j).toFun v) atTop (𝓝 (φ.toFun v))) ∧
    Tendsto (fun j => (ψ j).energy) atTop (𝓝 φ.energy)

/-- `ψ` is the envelope of the function `f`, the largest potential below `f`. -/
def IsNAEnvelope (ψ : D.NAFin) (f : DivPoint E M → ℝ) : Prop :=
  (∀ v, ψ.toFun v ≤ f v) ∧ ∀ h : D.NAFin, (∀ v, h.toFun v ≤ f v) → ∀ v, h.toFun v ≤ ψ.toFun v

section Rays

variable [T2Space M] [CompactSpace M]

/-- The point `x` of `𝓔^{1,T}` is the function `f` with values in `[-∞, ∞)`: smooth potentials decrease
to `f` pointwise and converge to `x`. -/
def RepresentsE (x : D.FinPot) (f : M → EReal) : Prop :=
  ∃ u : ℕ → D.Pot, (∀ y, Antitone fun j => (u j).1 y) ∧
    (∀ y, Tendsto (fun j => ((u j).1 y : EReal)) atTop (𝓝 (f y))) ∧
    Tendsto (fun j => D.toFin (u j)) atTop (𝓝 x)

/-- `φ` is the non-Archimedean potential `U^NA` of a ray: its value at a component is `-b_i⁻¹` times the
generic Lelong number of the function `U_{-log |τ|}(x)`. -/
def IsNAOf (U : ℝ → D.FinPot) (φ : D.NAFin) : Prop :=
  ∃ u : ℝ → M → EReal, (∀ s, 0 < s → D.RepresentsE (U s) (u s)) ∧
    ∀ v : DivPoint E M, (φ.toFun v : EReal) = v.value fun x l => u (Real.log ‖l‖) x

end Rays

end KahlerTorus

end WeightedYTD
