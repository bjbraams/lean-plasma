/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.FluidDynamics.FluidFlow.Momentum
public import PhyslibAlpha.FluidDynamics.FluidFlow.AdiabaticLaw
public import Alpha.FluidDynamics.Magnetohydrodynamics.Induction
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# Magnetohydrodynamics

The equations of a conducting fluid and the evolution of its magnetic field.

## i. Overview

Magnetohydrodynamics describes a plasma as a conducting fluid. A `MagnetohydrodynamicFlow` consists
of the mass density `ρ` and the velocity `u` of a `FluidDynamics.FluidFlow 3` of Physlib, the scalar
pressure `p`, the electric field `E` and the magnetic field `B`. The current density
`J = ∇ ⨯ B / μ₀` is defined by Ampère's law without the displacement current.

The equations are divided into groups, because most results need only some of them.

- A perfectly conducting fluid has Ohm's law `E + u ⨯ B = 0`, together with Faraday's law and
  `∇ ⬝ B = 0`. The motion of the magnetic field with the fluid follows from these.
- The balance laws are Faraday's law, `∇ ⬝ B = 0`, the continuity equation and the equation of
  motion `ρ Du/Dt = J ⨯ B - ∇p`. The conservation of momentum follows from these for every form of
  Ohm's law.
- Ideal magnetohydrodynamics has both groups and the adiabatic law.

The magnetic field of a perfectly conducting fluid is carried by the fluid. The quotient `B / ρ`
changes along the motion of the fluid in the same way as a material line element,
`d(B / ρ)/dt = (B / ρ) ⬝ ∇u`.

## ii. Key results

- `FluidDynamics.MagnetohydrodynamicFlow` : The fields of a conducting fluid.
- `FluidDynamics.MagnetohydrodynamicFlow.IsPerfectlyConducting` : The equations of the
  electromagnetic field in a perfectly conducting fluid.
- `FluidDynamics.MagnetohydrodynamicFlow.SatisfiesBalanceLaws` : The balance laws of mass and
  momentum.
- `FluidDynamics.MagnetohydrodynamicFlow.IsIdeal` : The equations of ideal magnetohydrodynamics.
- `FluidDynamics.MagnetohydrodynamicFlow.IsPerfectlyConducting.materialDerivative_magneticField` :
  The evolution of the magnetic field along the motion of the fluid.
- `materialDerivative_magneticField_div_density`, in the same namespace : The field `B / ρ` is
  carried by the fluid.

## iii. Table of contents

- A. The fields and the equations
- B. The equations in components
- C. The evolution of the magnetic field

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace FluidDynamics

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The fields and the equations

-/

/-- The density, velocity and pressure of a conducting fluid together with the electric field and
the magnetic field. -/
structure MagnetohydrodynamicFlow extends FluidFlow 3 where
  /-- The pressure field. -/
  pressure : Time → Space → ℝ
  /-- The electric field. -/
  electricField : ElectricField
  /-- The magnetic field. -/
  magneticField : MagneticField

namespace MagnetohydrodynamicFlow

/-- The current density `∇ ⨯ B / μ₀` of Ampère's law without the displacement current. -/
noncomputable def currentDensity (𝓕 : FreeSpace) (M : MagnetohydrodynamicFlow) : CurrentDensity :=
  fun t => 𝓕.μ₀⁻¹ • ∇ ⨯ M.magneticField t

/-- The electromagnetic field in a perfectly conducting fluid. It satisfies Faraday's law,
`∇ ⬝ B = 0` and Ohm's law without resistivity. -/
structure IsPerfectlyConducting (M : MagnetohydrodynamicFlow) : Prop where
  /-- Faraday's law `∂B/∂t = -∇ ⨯ E`. -/
  faraday : ∀ t x, ∂ₜ (fun t => M.magneticField t x) t = -(∇ ⨯ M.electricField t) x
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ M.magneticField t) x = 0
  /-- The electric field vanishes in the frame of the fluid. -/
  ohm : ∀ t x, M.electricField t x + M.velocity t x ⨯ₑ₃ M.magneticField t x = 0
  /-- The velocity is differentiable in time and space. -/
  differentiable_velocity : Differentiable ℝ ↿M.velocity
  /-- The electric field is differentiable in time and space. -/
  differentiable_electricField : Differentiable ℝ ↿M.electricField
  /-- The magnetic field is differentiable in time and space. -/
  differentiable_magneticField : Differentiable ℝ ↿M.magneticField

/-- The balance laws of mass and momentum of a conducting fluid, with Faraday's law and
`∇ ⬝ B = 0`. They hold for every form of Ohm's law. -/
structure SatisfiesBalanceLaws (𝓕 : FreeSpace) (M : MagnetohydrodynamicFlow) : Prop where
  /-- Faraday's law `∂B/∂t = -∇ ⨯ E`. -/
  faraday : ∀ t x, ∂ₜ (fun t => M.magneticField t x) t = -(∇ ⨯ M.electricField t) x
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ M.magneticField t) x = 0
  /-- The continuity equation `∂ρ/∂t + ∇ ⬝ (ρ u) = 0`. -/
  continuity : ∀ t x, FluidFlow.continuityResidual 3 M.toFluidFlow t x = 0
  /-- The equation of motion `ρ Du/Dt = J ⨯ B - ∇p`. -/
  momentum : ∀ t x, M.rho t x • FluidFlow.materialAcceleration 3 M.toFluidFlow t x =
    M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x - ∇ (M.pressure t) x
  /-- The mass density is differentiable in time and space. -/
  differentiable_density : Differentiable ℝ ↿M.rho
  /-- The pressure is differentiable in time and space. -/
  differentiable_pressure : Differentiable ℝ ↿M.pressure
  /-- The velocity is differentiable in time and space. -/
  differentiable_velocity : Differentiable ℝ ↿M.velocity
  /-- The electric field is differentiable in time and space. -/
  differentiable_electricField : Differentiable ℝ ↿M.electricField
  /-- The magnetic field is differentiable in time and space. -/
  differentiable_magneticField : Differentiable ℝ ↿M.magneticField

/-- The equations of ideal magnetohydrodynamics with the adiabatic exponent `γ`. They are the
balance laws of mass and momentum, the equations of the field in a perfectly conducting fluid and
the adiabatic law. -/
structure IsIdeal (𝓕 : FreeSpace) (γ : ℝ) (M : MagnetohydrodynamicFlow) : Prop extends
    M.SatisfiesBalanceLaws 𝓕, M.IsPerfectlyConducting where
  /-- The adiabatic law `Dp/Dt + γ p ∇ ⬝ u = 0`. -/
  adiabatic : ∀ t x, FluidFlow.materialDerivative 3 M.toFluidFlow M.pressure t x +
    γ * M.pressure t x * (∇ ⬝ M.velocity t) x = 0

variable {𝓕 : FreeSpace} {M : MagnetohydrodynamicFlow}

/-- Ampère's law without the displacement current, `∇ ⨯ B = μ₀ J`. -/
lemma curl_magneticField (𝓕 : FreeSpace) (M : MagnetohydrodynamicFlow) (t : Time) (x : Space) :
    (∇ ⨯ M.magneticField t) x = 𝓕.μ₀ • M.currentDensity 𝓕 t x := by
  rw [currentDensity, Pi.smul_apply, smul_inv_smul₀ 𝓕.μ₀_ne_zero]

/-!

## B. The equations in components

-/

namespace SatisfiesBalanceLaws

/-- The fields and the current density satisfy the magnetoquasistatic equations. -/
lemma isMagnetoquasistatic (h : M.SatisfiesBalanceLaws 𝓕) :
    IsMagnetoquasistatic 𝓕 M.electricField M.magneticField (M.currentDensity 𝓕) where
  faraday := h.faraday
  ampere := M.curl_magneticField 𝓕
  div_magneticField := h.div_magneticField
  differentiable_electricField := h.differentiable_electricField
  differentiable_magneticField := h.differentiable_magneticField

/-- The equation of motion in components, `ρ Du_i/Dt = (J ⨯ B)_i - ∂p/∂x_i`. -/
lemma momentum_apply (h : M.SatisfiesBalanceLaws 𝓕) (t : Time) (x : Space) (i : Fin 3) :
    M.rho t x * FluidFlow.materialDerivative 3 M.toFluidFlow (fun t x => M.velocity t x i) t x =
      (M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x) i - ∂[i] (M.pressure t) x := by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (h.momentum t x)
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Space.grad_apply] at h1
  rwa [FluidFlow.materialAcceleration_apply h.differentiable_velocity] at h1

/-- The balance laws from the equation of motion in components. -/
lemma of_momentum_apply
    (hfar : ∀ t x, ∂ₜ (fun t => M.magneticField t x) t = -(∇ ⨯ M.electricField t) x)
    (hdiv : ∀ t x, (∇ ⬝ M.magneticField t) x = 0)
    (hc : ∀ t x, FluidFlow.continuityResidual 3 M.toFluidFlow t x = 0)
    (hm : ∀ t x i,
      M.rho t x * FluidFlow.materialDerivative 3 M.toFluidFlow (fun t x => M.velocity t x i) t x =
        (M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x) i - ∂[i] (M.pressure t) x)
    (hρ : Differentiable ℝ ↿M.rho) (hp : Differentiable ℝ ↿M.pressure)
    (hu : Differentiable ℝ ↿M.velocity) (hE : Differentiable ℝ ↿M.electricField)
    (hB : Differentiable ℝ ↿M.magneticField) : M.SatisfiesBalanceLaws 𝓕 where
  faraday := hfar
  div_magneticField := hdiv
  continuity := hc
  momentum t x := by
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Space.grad_apply]
    rw [FluidFlow.materialAcceleration_apply hu]
    exact hm t x i
  differentiable_density := hρ
  differentiable_pressure := hp
  differentiable_velocity := hu
  differentiable_electricField := hE
  differentiable_magneticField := hB

end SatisfiesBalanceLaws

/-!

## C. The evolution of the magnetic field

-/

namespace IsPerfectlyConducting

/-- The induction equation of a perfectly conducting fluid, `∂B/∂t = ∇ ⨯ (u ⨯ B)`. -/
lemma induction (h : M.IsPerfectlyConducting) (t : Time) (x : Space) :
    ∂ₜ (fun t => M.magneticField t x) t =
      (∇ ⨯ fun x => M.velocity t x ⨯ₑ₃ M.magneticField t x) x := by
  have hu := differentiable_fixedTime h.differentiable_velocity t
  have hB := differentiable_fixedTime h.differentiable_magneticField t
  have hE : M.electricField t = -fun x => M.velocity t x ⨯ₑ₃ M.magneticField t x :=
    funext fun x => eq_neg_of_add_eq_zero_left (h.ohm t x)
  rw [h.faraday, hE, curl_neg _ (differentiable_fun_cross hu hB), Pi.neg_apply, neg_neg]

/-- The rate of change of the magnetic field along the motion of the fluid,
`dB/dt = (M.magneticField ⬝ ∇) M.velocity - M.magneticField (∇ ⬝ M.velocity)`. -/
lemma materialDerivative_magneticField (h : M.IsPerfectlyConducting) (t : Time)
    (x : Space) (i : Fin 3) :
    FluidFlow.materialDerivative 3 M.toFluidFlow (fun t x => M.magneticField t x i) t x =
      ∑ j, M.magneticField t x j * ∂[j] (fun x => M.velocity t x i) x - M.magneticField t x i *
        (∇ ⬝ M.velocity t) x := by
  have hu := h.differentiable_velocity
  have hB := h.differentiable_magneticField
  have hut := differentiable_fixedTime hu t
  have hBt := differentiable_fixedTime hB t
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i)
    (h.induction t x)
  simp only [curl_cross_apply hut hBt, h.div_magneticField, mul_zero, zero_sub] at h1
  rw [FluidFlow.materialDerivative_apply, Time.deriv_euclid (differentiable_fixedPosition hB x), h1]
  ring

/-- The quotient of the magnetic field and the mass density changes along the motion of the fluid
like a material line element, `d(M.magneticField / M.rho)/dt = (M.magneticField / M.rho) ⬝
    ∇M.velocity`. -/
lemma materialDerivative_magneticField_div_density (h : M.IsPerfectlyConducting)
    (hρ : Differentiable ℝ ↿M.rho)
    (hc : ∀ t x, FluidFlow.continuityResidual 3 M.toFluidFlow t x = 0) {t : Time} {x : Space}
    (hρ0 : M.rho t x ≠ 0) (i : Fin 3) :
    FluidFlow.materialDerivative 3 M.toFluidFlow (fun t x => M.magneticField t x i * (M.rho t x)⁻¹)
      t x =
      ∑ j, M.magneticField t x j * (M.rho t x)⁻¹ * ∂[j] (fun x => M.velocity t x i) x := by
  have hu := h.differentiable_velocity
  have hB := h.differentiable_magneticField
  have hBi : Differentiable ℝ ↿(fun t x => M.magneticField t x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hB
  have hρt := differentiable_fixedPosition hρ x t
  have hρx := differentiable_fixedTime hρ t x
  rw [FluidFlow.materialDerivative_mul (h := fun t x => (M.rho t x)⁻¹)
    (differentiable_fixedPosition hBi x t) (differentiable_fixedTime hBi t x) (hρt.fun_inv hρ0)
    (hρx.fun_inv hρ0), FluidFlow.materialDerivative_comp (hasDerivAt_inv hρ0) hρt hρx,
    FluidFlow.materialDerivative_rho (fluid := M.toFluidFlow) hρx (differentiable_fixedTime hu t x)
      (hc t x),
    h.materialDerivative_magneticField]
  have h2 : ∑ j, M.magneticField t x j * (M.rho t x)⁻¹ * ∂[j] (fun x => M.velocity t x i) x =
      (M.rho t x)⁻¹ * ∑ j, M.magneticField t x j * ∂[j] (fun x => M.velocity t x i) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  field_simp
  ring

end IsPerfectlyConducting

end MagnetohydrodynamicFlow

end FluidDynamics
