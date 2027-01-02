/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
public import Alpha.SpaceAndTime.TimeAndSpace.TravellingField
import PhyslibAlpha.SpaceAndTime.Space.FieldLineCurvature
import Alpha.ClassicalMechanics.ChargedParticle.CanonicalMomentum
import Alpha.ClassicalMechanics.ChargedParticle.UniformMagneticField
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# Alfvén waves of any amplitude

Waves that travel along a uniform field are exact solutions at any amplitude.

## i. Overview

In an ideal fluid with the uniform density `ρ` and a velocity without divergence, the velocity `u`
and the magnetic field `B` combine into the two Elsässer fields `z± = u ± B / √(μ₀ ρ)`. They satisfy
`∂z±/∂t + (z∓ ⬝ ∇) z± = -∇(p + B² / (2 μ₀)) / ρ`. Each field is carried by the other one, and the
two fields interact only where both vary.

If one of the two fields is a constant `c` and the total pressure `p + B² / (2 μ₀)` is constant, the
other field moves with the velocity `c` without change of form. The disturbance may have any
amplitude and any shape, provided that the magnetic field has no divergence. With a uniform field
`B₀` far from the disturbance and the fluid at rest there, `c` is the Alfvén velocity
`∓B₀ / √(μ₀ ρ)`, and the disturbance moves along the field lines.

The pressure in such a wave differs from place to place unless the strength of the magnetic field is
uniform. The wave is a solution for an incompressible fluid, in which the pressure is determined by
the motion. If the strength of the magnetic field is uniform, it is also an exact solution for an
ideal gas.

## ii. Key results

- `FluidDynamics.MagnetohydrodynamicFlow.IsIncompressible` : The equations for an incompressible
  ideal fluid.
- `FluidDynamics.elsasserField` : The Elsässer fields.
- `FluidDynamics.MagnetohydrodynamicFlow.IsIncompressible.elsasser_equation` : The equations for
  the Elsässer fields.
- `FluidDynamics.isIncompressible_alfvenWaveFlow` : The travelling wave of any amplitude.
- `FluidDynamics.elsasserField_alfvenWave` : One of the Elsässer fields of the wave is constant.
- `FluidDynamics.isIdeal_alfvenWaveFlow` : The wave in an ideal gas.

## iii. Table of contents

- A. The equations
- B. The Elsässer fields
- C. Travelling waves

## iv. References

* W. M. Elsasser, The hydromagnetic equations. [ref: elsasser_1950]
* D. Biskamp, Magnetohydrodynamic Turbulence. [ref: biskamp_2003]
-/

@[expose] public section

namespace FluidDynamics

open TimeAndSpace

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The equations

-/

/-- The equations of an incompressible ideal fluid with the uniform mass density `ρ`. They are the
balance laws of mass and momentum and the equations of the field in a perfectly conducting fluid,
for a velocity without divergence. -/
structure MagnetohydrodynamicFlow.IsIncompressible (𝓕 : FreeSpace) (ρ : ℝ)
    (M : MagnetohydrodynamicFlow) : Prop extends
    M.SatisfiesBalanceLaws 𝓕, M.IsPerfectlyConducting where
  /-- The mass density is uniform. -/
  density_eq : ∀ t x, M.rho t x = ρ
  /-- The velocity has no divergence. -/
  div_velocity : ∀ t x, (∇ ⬝ M.velocity t) x = 0

/-- The magnetic force is the sum of the tension and minus the gradient of the magnetic
pressure. -/
private lemma lorentz_eq {𝓕 : FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)}
    (hB : Differentiable ℝ B) {x : Space} (hJ : (∇ ⨯ B) x = 𝓕.μ₀ • J x) (i : Fin 3) :
    𝓕.μ₀ * (J x ⨯ₑ₃ B x) i =
      ∑ j, B x j * ∂[j] (fun x => B x i) x - ∂[i] (fun x => ⟪B x, B x⟫_ℝ / 2) x := by
  rw [← curl_cross_self_apply (hB x), hJ, cross_smul_left, PiLp.smul_apply, smul_eq_mul]

/-!

## B. The Elsässer fields

-/

/-- The field `u + σ B / √(μ₀ ρ)`. The two Elsässer fields have `σ = 1` and `σ = -1`. -/
noncomputable def elsasserField (𝓕 : FreeSpace) (ρ σ : ℝ) (u B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := u + (σ / √(𝓕.μ₀ * ρ)) • B

variable {𝓕 : FreeSpace} {ρ σ : ℝ} {M : MagnetohydrodynamicFlow}

/-- The time derivative of a linear combination `f + a g` of two scalar functions. -/
private lemma time_deriv_add_const_mul {f g : Time → ℝ} {t : Time} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (a : ℝ) :
    ∂ₜ (fun t => f t + a * g t) t = ∂ₜ f t + a * ∂ₜ g t := by
  simp only [Time.deriv_eq]
  rw [fderiv_fun_add hf (hg.const_mul _), fderiv_const_mul hg]
  rfl

/-- The space derivative of a linear combination `f + a g` of two scalar functions. -/
private lemma deriv_add_const_mul {f g : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : ℝ) (j : Fin 3) :
    ∂[j] (fun x => f x + a * g x) x = ∂[j] f x + a * ∂[j] g x := by
  simp only [Space.deriv_eq]
  rw [fderiv_fun_add hf (hg.const_mul _), fderiv_const_mul hg]
  rfl

/-- The magnetic pressure is differentiable. -/
private lemma differentiableAt_inner_self_div_two {B : Space → EuclideanSpace ℝ (Fin 3)}
    {x : Space} (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun x => ⟪B x, B x⟫_ℝ / 2) x := by
  simp only [div_eq_inv_mul]
  exact (hB.inner ℝ hB).const_mul _

/-- Each Elsässer field is carried by the other one: the material derivative of `z±` along the flow
with the velocity `z∓` is minus the gradient of the total pressure `M.pressure +
    B² / (2 μ₀)` divided by the
density. -/
lemma MagnetohydrodynamicFlow.IsIncompressible.elsasser_equation (h : M.IsIncompressible 𝓕 ρ)
    (hρ : 0 < ρ)
    (hσ : σ ^ 2 = 1) (t : Time) (x : Space) (i : Fin 3) :
    FluidFlow.materialDerivative 3 ⟨fun _ _ => ρ, fun t x => elsasserField 𝓕 ρ (-σ)
      (M.velocity t x) (M.magneticField t x)⟩
        (fun t x => elsasserField 𝓕 ρ σ (M.velocity t x) (M.magneticField t x) i) t x =
      -(ρ⁻¹ * ∂[i] (fun x => M.pressure t x +
        𝓕.μ₀⁻¹ * (⟪M.magneticField t x, M.magneticField t x⟫_ℝ / 2)) x) := by
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hB := h.isMagnetoquasistatic.differentiable_magneticField
  have hμ := 𝓕.μ₀_pos
  set a := (√(𝓕.μ₀ * ρ))⁻¹ with ha
  have ha2 : a ^ 2 = 𝓕.μ₀⁻¹ * ρ⁻¹ := by
    rw [ha, inv_pow, Real.sq_sqrt (mul_pos hμ hρ).le, mul_inv]
  have hut := differentiable_fixedPosition hu x
  have hux := differentiable_fixedTime hu t
  have hBt := differentiable_fixedPosition hB x
  have hBx := differentiable_fixedTime hB t
  have huit : DifferentiableAt ℝ (fun t => M.velocity t x i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t (hut t)
  have hBit : DifferentiableAt ℝ (fun t => M.magneticField t x i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t (hBt t)
  have huix : DifferentiableAt ℝ (fun x => M.velocity t x i) x := by fun_prop
  have hBix : DifferentiableAt ℝ (fun x => M.magneticField t x i) x := by fun_prop
  have h1 := time_deriv_add_const_mul huit hBit (σ * a)
  have h2 (j : Fin 3) := deriv_add_const_mul huix hBix (σ * a) j
  have h3 := deriv_add_const_mul (differentiable_fixedTime hp t x)
    (differentiableAt_inner_self_div_two (hBx x)) 𝓕.μ₀⁻¹ i
  have hmom := h.momentum_apply t x i
  rw [h.density_eq] at hmom
  have hlor := lorentz_eq (𝓕 := 𝓕) hBx (h.isMagnetoquasistatic.ampere t x) i
  have hind := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i)
    (h.induction t x)
  simp only [curl_cross_apply hux hBx, h.div_magneticField, h.div_velocity, mul_zero, sub_zero,
    zero_add, ← Time.deriv_euclid hBt] at hind
  simp only [FluidFlow.materialDerivative_apply, Fin.sum_univ_three] at hmom hind hlor
  have hz (τ : ℝ) (t : Time) (x : Space) (j : Fin 3) :
      elsasserField 𝓕 ρ τ (M.velocity t x) (M.magneticField t x) j = M.velocity t x j + τ * a *
        M.magneticField t x j := by
    rw [ha, ← div_eq_mul_inv]
    rfl
  rw [FluidFlow.materialDerivative_apply]
  simp only [hz, h1, h2, h3, Fin.sum_univ_three]
  have h4 : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  have h5 : 𝓕.μ₀ * 𝓕.μ₀⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
  have h6 : (M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x) i = 𝓕.μ₀⁻¹ *
      (𝓕.μ₀ * (M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x) i) := by
    rw [← mul_assoc, mul_comm 𝓕.μ₀⁻¹, h5, one_mul]
  rw [h6, hlor] at hmom
  have h7 : ∀ c : ℝ, σ * a * (σ * a) * c = 𝓕.μ₀⁻¹ * ρ⁻¹ * c := fun c => by
    rw [← ha2]
    linear_combination a ^ 2 * c * hσ
  linear_combination ρ⁻¹ * hmom + σ * a * hind - (∂ₜ (fun t => M.velocity t x i) t +
      M.velocity t x 0 * ∂[0] (fun x => M.velocity t x i) x + M.velocity t x 1 *
        ∂[1] (fun x => M.velocity t x i) x +
      M.velocity t x 2 * ∂[2] (fun x => M.velocity t x i) x) * h4 -
    h7 (M.magneticField t x 0 * ∂[0] (fun x => M.magneticField t x i) x + M.magneticField t x 1 *
      ∂[1] (fun x => M.magneticField t x i) x +
      M.magneticField t x 2 * ∂[2] (fun x => M.magneticField t x i) x)

/-!

## C. Travelling waves

-/

/-- The magnetic field `√(μ₀ ρ) b` with the shape `b`, carried with the velocity `c`. -/
noncomputable def alfvenWaveField (𝓕 : FreeSpace) (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) : MagneticField :=
  fun t x => √(𝓕.μ₀ * ρ) • travellingField c b t x

/-- The velocity `c + σ b` of the fluid with the shape `b` of the disturbance, carried with the
velocity `c`. -/
noncomputable def alfvenWaveVelocity (σ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  c + σ • travellingField c b t x

/-- The pressure for which the sum of the pressure and the magnetic pressure is the constant
`P`. -/
noncomputable def alfvenWavePressure (𝓕 : FreeSpace) (ρ P : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) : ℝ :=
  P - 𝓕.μ₀⁻¹ * (⟪alfvenWaveField 𝓕 ρ c b t x, alfvenWaveField 𝓕 ρ c b t x⟫_ℝ / 2)

/-- In the travelling wave the Elsässer field with the sign opposite to `σ` is the constant `c`. The
other one is `c + 2 σ b` with the travelling shape `b`. -/
lemma elsasserField_alfvenWave (hρ : 0 < ρ) (σ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) :
    elsasserField 𝓕 ρ (-σ) (alfvenWaveVelocity σ c b t x) (alfvenWaveField 𝓕 ρ c b t x) = c ∧
      elsasserField 𝓕 ρ σ (alfvenWaveVelocity σ c b t x) (alfvenWaveField 𝓕 ρ c b t x) =
        c + (2 * σ) • travellingField c b t x := by
  have hg : √(𝓕.μ₀ * ρ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos 𝓕.μ₀_pos hρ)).ne'
  simp only [elsasserField, alfvenWaveVelocity, alfvenWaveField, smul_smul, div_mul_cancel₀ _ hg]
  constructor <;> module

variable {P : ℝ} {c : EuclideanSpace ℝ (Fin 3)} {b : Space → EuclideanSpace ℝ (Fin 3)}

/-- The time derivative of a field that travels with the velocity `c` is `-(c ⬝ ∇) b`, for each
component. -/
private lemma travelling_component (hb : Differentiable ℝ b) (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => travellingField c b t x i) t =
      -∑ j, c j * ∂[j] (fun x => travellingField c b t x i) x :=
  time_deriv_travellingField c (f := fun x => b x i) (by fun_prop) t x

/-- A constant factor can be taken out of the derivative of the travelling field in the position. -/
private lemma deriv_const_mul_travelling (hb : Differentiable ℝ b) (g : ℝ) (t : Time) (x : Space)
    (i j : Fin 3) : ∂[j] (fun x => g * travellingField c b t x i) x =
      g * ∂[j] (fun x => travellingField c b t x i) x := by
  have h := differentiable_fixedTime (differentiable_travellingField c hb) t
  have h1 : DifferentiableAt ℝ (fun x => travellingField c b t x i) x := by fun_prop
  simp only [Space.deriv_eq]
  rw [fderiv_const_mul h1]
  rfl

/-- A constant factor can be taken out of the time derivative of the travelling field. -/
private lemma time_deriv_const_mul_travelling (hb : Differentiable ℝ b) (g : ℝ) (t : Time)
    (x : Space) (i : Fin 3) : ∂ₜ (fun t => g * travellingField c b t x i) t =
      g * ∂ₜ (fun t => travellingField c b t x i) t := by
  have h1 : DifferentiableAt ℝ (fun t => travellingField c b t x i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t
      (differentiable_fixedPosition (differentiable_travellingField c hb) x t)
  simp only [Time.deriv_eq]
  rw [fderiv_const_mul h1]
  rfl

/-- A field without divergence that travels with a constant velocity has no divergence, written as a
sum of derivatives. -/
private lemma sum_deriv_travelling (hb : Differentiable ℝ b) (hdiv : ∀ x, (∇ ⬝ b) x = 0) (t : Time)
    (x : Space) : ∑ i, ∂[i] (fun x => travellingField c b t x i) x = 0 := by
  have h (i : Fin 3) : ∂[i] (fun x => travellingField c b t x i) x =
      ∂[i] (fun x => b x i) (-(t.val • c) +ᵥ x) :=
    deriv_travellingField c (f := fun x => b x i) (by fun_prop) t x i
  simp only [h]
  exact hdiv _

/-- An additive constant does not change the derivative. -/
private lemma deriv_const_add {f : Space → ℝ} (a : ℝ) (x : Space) (j : Fin 3) :
    ∂[j] (fun x => a + f x) x = ∂[j] f x := by
  simp only [Space.deriv_eq, fderiv_const_add]

/-- The field of the travelling wave is differentiable in time and space. -/
private lemma differentiable_alfvenWaveField (hb : Differentiable ℝ b) :
    Differentiable ℝ ↿(alfvenWaveField 𝓕 ρ c b) :=
  (differentiable_travellingField c hb).fun_const_smul (√(𝓕.μ₀ * ρ))

/-- The velocity in the travelling wave is differentiable in time and space. -/
private lemma differentiable_alfvenWaveVelocity (hb : Differentiable ℝ b) :
    Differentiable ℝ ↿(alfvenWaveVelocity σ c b) :=
  ((differentiable_travellingField c hb).fun_const_smul σ).const_add c

/-- The pressure in the travelling wave is differentiable in time and space. -/
private lemma differentiable_alfvenWavePressure (hb : Differentiable ℝ b) :
    Differentiable ℝ ↿(alfvenWavePressure 𝓕 ρ P c b) := by
  have hB := differentiable_alfvenWaveField (𝓕 := 𝓕) (ρ := ρ) (c := c) hb
  have h1 : Differentiable ℝ fun q : Time × Space =>
      ⟪alfvenWaveField 𝓕 ρ c b q.1 q.2, alfvenWaveField 𝓕 ρ c b q.1 q.2⟫_ℝ := hB.inner ℝ hB
  have h2 : Differentiable ℝ fun q : Time × Space => P - 𝓕.μ₀⁻¹ *
      (⟪alfvenWaveField 𝓕 ρ c b q.1 q.2, alfvenWaveField 𝓕 ρ c b q.1 q.2⟫_ℝ / 2) := by fun_prop
  exact h2

/-- The field and the velocity of the travelling wave have no divergence if the shape has none. -/
private lemma div_alfvenWave (hb : Differentiable ℝ b) (hdiv : ∀ x, (∇ ⬝ b) x = 0) (t : Time)
    (x : Space) : (∇ ⬝ alfvenWaveField 𝓕 ρ c b t) x = 0 ∧
      (∇ ⬝ alfvenWaveVelocity σ c b t) x = 0 := by
  have hB (i : Fin 3) (x : Space) :
      alfvenWaveField 𝓕 ρ c b t x i = √(𝓕.μ₀ * ρ) * travellingField c b t x i := rfl
  have hu (i : Fin 3) (x : Space) :
      alfvenWaveVelocity σ c b t x i = c i + σ * travellingField c b t x i := rfl
  constructor <;>
  simp only [Space.div, hB, hu, deriv_const_add, deriv_const_mul_travelling hb, ← Finset.mul_sum,
    sum_deriv_travelling hb hdiv, mul_zero]

/-- The gradient of the pressure in the travelling wave is opposite to that of the magnetic
pressure. -/
private lemma deriv_alfvenWavePressure (hb : Differentiable ℝ b) (t : Time) (x : Space)
    (i : Fin 3) : ∂[i] (alfvenWavePressure 𝓕 ρ P c b t) x = -(𝓕.μ₀⁻¹ * ∂[i] (fun x =>
      ⟪alfvenWaveField 𝓕 ρ c b t x, alfvenWaveField 𝓕 ρ c b t x⟫_ℝ / 2) x) := by
  have hq := differentiableAt_inner_self_div_two
    (differentiable_fixedTime (differentiable_alfvenWaveField (𝓕 := 𝓕) (ρ := ρ) (c := c) hb) t x)
  have h1 := ((hq.hasFDerivAt.const_mul 𝓕.μ₀⁻¹).const_sub P).fderiv
  simp only [Space.deriv_eq]
  exact congrArg (fun L => L (basis i)) h1

/-- The conducting fluid with the uniform density `ρ` in which the magnetic field `√(μ₀ ρ) b` is
carried with the velocity `c`. The fluid has the velocity `c + σ b`, and `P` is the sum of the
pressure and the magnetic pressure. The electric field follows from Ohm's law. -/
noncomputable def alfvenWaveFlow (𝓕 : FreeSpace) (ρ σ P : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) : MagnetohydrodynamicFlow where
  rho := fun _ _ => ρ
  velocity := alfvenWaveVelocity σ c b
  pressure := alfvenWavePressure 𝓕 ρ P c b
  electricField := fun t x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x)
  magneticField := alfvenWaveField 𝓕 ρ c b

/-- A magnetic field of any shape and amplitude without divergence moves through an incompressible
fluid without change of form. The velocity is `c + σ b` with `σ = 1` or `σ = -1`. -/
lemma isIncompressible_alfvenWaveFlow (hρ : 0 < ρ) (hσ : σ ^ 2 = 1) (hb : Differentiable ℝ b)
    (hdiv : ∀ x, (∇ ⬝ b) x = 0) : (alfvenWaveFlow 𝓕 ρ σ P c b).IsIncompressible 𝓕 ρ := by
  have hμ := 𝓕.μ₀_pos
  have hg : √(𝓕.μ₀ * ρ) ^ 2 = 𝓕.μ₀ * ρ := Real.sq_sqrt (mul_pos hμ hρ).le
  set g := √(𝓕.μ₀ * ρ)
  have hB' := differentiable_alfvenWaveField (𝓕 := 𝓕) (ρ := ρ) (c := c) hb
  have hu' := differentiable_alfvenWaveVelocity (σ := σ) (c := c) hb
  have hBd := differentiable_fixedTime hB'
  have hud := differentiable_fixedTime hu'
  have hB (i : Fin 3) (t : Time) (x : Space) :
      alfvenWaveField 𝓕 ρ c b t x i = g * travellingField c b t x i := rfl
  have hu (i : Fin 3) (t : Time) (x : Space) :
      alfvenWaveVelocity σ c b t x i = c i + σ * travellingField c b t x i := rfl
  have hdiv' := div_alfvenWave (𝓕 := 𝓕) (ρ := ρ) (σ := σ) (c := c) hb hdiv
  have hdB (t : Time) (x : Space) := (hdiv' t x).1
  have hdu (t : Time) (x : Space) := (hdiv' t x).2
  have hampere (t : Time) (x : Space) : (∇ ⨯ alfvenWaveField 𝓕 ρ c b t) x =
      𝓕.μ₀ • (𝓕.μ₀⁻¹ • ∇ ⨯ alfvenWaveField 𝓕 ρ c b t) x := by
    rw [Pi.smul_apply, smul_inv_smul₀ hμ.ne']
  have hE' : Differentiable ℝ
      ↿(fun t x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x)) := by
    have h1 := (differentiable_fun_cross hu' hB').neg
    exact h1
  have hfaraday (t : Time) (x : Space) : ∂ₜ (fun t => alfvenWaveField 𝓕 ρ c b t x) t =
      -(∇ ⨯ fun x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x)) x := by
    have hc : (∇ ⨯ fun x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x)) x =
        -(∇ ⨯ fun x => alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x) x :=
      congrFun (curl_neg _ (differentiable_fun_cross (hud t) (hBd t))) x
    rw [hc, neg_neg]
    ext i
    rw [← Time.deriv_euclid (differentiable_fixedPosition hB' x), curl_cross_apply (hud t) (hBd t),
      hdB, hdu]
    simp only [hB, hu, deriv_const_add, deriv_const_mul_travelling hb,
      time_deriv_const_mul_travelling hb, travelling_component hb, Fin.sum_univ_three]
    ring
  have hcontinuity (t : Time) (x : Space) :
      ∂ₜ (fun _ : Time => ρ) t + (∇ ⬝ fun x => ρ • alfvenWaveVelocity σ c b t x) x = 0 := by
    have h1 := congrFun (div_smul _ ρ (hud t)) x
    rw [Pi.smul_apply, hdu, smul_zero] at h1
    have h2 : ∂ₜ (fun _ : Time => ρ) t = 0 := by simp [Time.deriv_eq]
    rw [h2, zero_add]
    exact h1
  have hmomentum (t : Time) (x : Space) (i : Fin 3) :
      ρ * FluidFlow.materialDerivative 3 ⟨fun _ _ => ρ, alfvenWaveVelocity σ c b⟩
          (fun t x => alfvenWaveVelocity σ c b t x i) t x =
        ((𝓕.μ₀⁻¹ • ∇ ⨯ alfvenWaveField 𝓕 ρ c b t) x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x) i -
          ∂[i] (alfvenWavePressure 𝓕 ρ P c b t) x := by
    have hlor := lorentz_eq (hBd t) (hampere t x) i
    have htime : ∂ₜ (fun t => c i + σ * travellingField c b t x i) t =
        σ * ∂ₜ (fun t => travellingField c b t x i) t := by
      rw [← time_deriv_const_mul_travelling hb]
      simp only [Time.deriv_eq, fderiv_const_add]
    rw [deriv_alfvenWavePressure hb]
    simp only [FluidFlow.materialDerivative_apply, hu, hB, htime, deriv_const_add,
      deriv_const_mul_travelling hb, travelling_component hb, Fin.sum_univ_three] at hlor ⊢
    have hμ' : 𝓕.μ₀ * 𝓕.μ₀⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
    set w := travellingField c b t
    set S := w x 0 * ∂[0] (fun x => w x i) x + w x 1 * ∂[1] (fun x => w x i) x +
      w x 2 * ∂[2] (fun x => w x i) x
    linear_combination ρ * S * hσ - 𝓕.μ₀⁻¹ * hlor - 𝓕.μ₀⁻¹ * S * hg - (ρ * S -
      ((𝓕.μ₀⁻¹ • ∇ ⨯ alfvenWaveField 𝓕 ρ c b t) x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x) i) * hμ'
  exact
    { toSatisfiesBalanceLaws := .of_momentum_apply hfaraday hdB hcontinuity hmomentum
        (differentiable_const ρ) (differentiable_alfvenWavePressure hb) hu' hE' hB'
      ohm := fun t x => neg_add_cancel _
      density_eq := fun _ _ => rfl
      div_velocity := hdu }

/-- If the strength of the magnetic field is uniform, the pressure is uniform and the travelling
wave is also a solution for an ideal gas with any adiabatic exponent. -/
lemma isIdeal_alfvenWaveFlow (hρ : 0 < ρ) (hσ : σ ^ 2 = 1) (hb : Differentiable ℝ b)
    (hdiv : ∀ x, (∇ ⬝ b) x = 0) {K : ℝ} (hK : ∀ x, ⟪b x, b x⟫_ℝ = K) (γ : ℝ) :
    (alfvenWaveFlow 𝓕 ρ σ P c b).IsIdeal 𝓕 γ := by
  have h := isIncompressible_alfvenWaveFlow (𝓕 := 𝓕) (P := P) (c := c) hρ hσ hb hdiv
  have hp : (alfvenWaveFlow 𝓕 ρ σ P c b).pressure = fun _ _ =>
      P - 𝓕.μ₀⁻¹ * (𝓕.μ₀ * ρ * K / 2) := by
    funext t x
    simp only [alfvenWaveFlow]
    rw [alfvenWavePressure, alfvenWaveField, real_inner_smul_left, real_inner_smul_right,
      travellingField, hK, ← mul_assoc, Real.mul_self_sqrt (mul_pos 𝓕.μ₀_pos hρ).le]
  refine { toSatisfiesBalanceLaws := h.toSatisfiesBalanceLaws, ohm := h.ohm, adiabatic := ?_ }
  intro t x
  rw [h.div_velocity, mul_zero, add_zero, hp]
  simp [FluidFlow.materialDerivative_apply, Time.deriv_eq, Space.deriv_eq]

end FluidDynamics
