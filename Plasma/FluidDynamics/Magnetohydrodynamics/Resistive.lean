/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.FluidDynamics.CauchyFlow.Inviscid
public import Physlib.FluidDynamics.CauchyFlow.Momentum
public import Plasma.FluidDynamics.Magnetohydrodynamics.Basic
import Plasma.SpaceAndTime.Time.DerivativeIdentities
import Plasma.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# Resistive magnetohydrodynamics

A conducting fluid with resistivity and its heating by the current.

## i. Overview

A plasma with the resistivity `η` satisfies Ohm's law `E + u ⨯ B = η J` in the frame of the moving
fluid. The current heats the fluid at the rate `η J²` per unit volume, and the pressure then obeys
`dp/dt + γ p ∇ ⬝ u = (γ - 1) η J²`. The other equations are those of ideal magnetohydrodynamics,
which is the case `η = 0`.

The fluid is a Cauchy flow in the sense of Physlib. The magnetic force may be described as a body
force on an inviscid fluid, or as part of the stress of a fluid without body forces. Both
descriptions satisfy the momentum equation of a Cauchy flow.

The energy density is the sum `ρ u² / 2 + p / (γ - 1) + B² / (2 μ₀)` of the kinetic, the internal
and the magnetic energy. The flux of energy is the sum of the flux of kinetic energy
`(ρ u² / 2) u`, the flux of enthalpy `γ / (γ - 1) p u` and the Poynting vector `E ⨯ B / μ₀`. The
total energy is conserved for every resistivity, since the magnetic energy that is lost by the
resistivity appears as internal energy.

## ii. Key results

- `FluidDynamics.IsResistiveMHD` : The equations of resistive magnetohydrodynamics.
- `FluidDynamics.isResistiveMHD_zero_iff` : The ideal case.
- `FluidDynamics.IsResistiveMHD.convectiveCauchyMomentumEquation_lorentz` : The fluid as an inviscid
  Cauchy flow with the magnetic body force.
- `FluidDynamics.IsResistiveMHD.convectiveCauchyMomentumEquation_stress` : The fluid as a Cauchy
  flow with the magnetic stress.
- `FluidDynamics.IsResistiveMHD.internalEnergy_balance` : The balance of internal energy.
- `FluidDynamics.IsResistiveMHD.energy_conservation` : The conservation of energy.

## iii. Table of contents

- A. The equations
- B. The fluid as a Cauchy flow
- C. The balance of energy

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* D. Biskamp, Magnetic Reconnection in Plasmas. [ref: biskamp_2000]
-/

@[expose] public section

namespace FluidDynamics

open Plasma

open Electromagnetism.ThreeDimension

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The equations

-/

/-- The equations of magnetohydrodynamics with the resistivity `η` for a fluid with the mass
density `ρ` and the velocity `u` of `fluid`, the pressure `p` and the adiabatic exponent `γ`, in the
fields `E` and `B` with the current density `J`. -/
structure IsResistiveMHD (𝓕 : FreeSpace) (γ η : ℝ) (fluid : FluidFlow 3) (p : Time → Space → ℝ)
    (E : ElectricField) (B : MagneticField) (J : CurrentDensity) : Prop where
  /-- Faraday's law and Ampère's law without the displacement current. -/
  lowFrequency : IsLowFrequencyEvolution 𝓕 E B J
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ B t) x = 0
  /-- The continuity equation `∂ρ/∂t + ∇ ⬝ (ρ u) = 0`. -/
  continuity : ∀ t x, FluidFlow.continuityResidual 3 fluid t x = 0
  /-- The equation of motion `ρ Du/Dt = J ⨯ B - ∇p`. -/
  momentum : ∀ t x, fluid.rho t x • FluidFlow.materialAcceleration 3 fluid t x =
    J t x ⨯ₑ₃ B t x - ∇ (p t) x
  /-- Ohm's law in the frame of the fluid. -/
  ohm : ∀ t x, E t x + fluid.velocity t x ⨯ₑ₃ B t x = η • J t x
  /-- The equation for the pressure with the heat that is produced by the current,
  `Dp/Dt + γ p ∇ ⬝ u = (γ - 1) η J²`. -/
  pressure : ∀ t x,
    FluidFlow.materialDerivative 3 fluid p t x + γ * p t x * (∇ ⬝ fluid.velocity t) x =
      (γ - 1) * (η * ⟪J t x, J t x⟫_ℝ)
  /-- The mass density is differentiable in time and space. -/
  differentiable_density : Differentiable ℝ ↿fluid.rho
  /-- The pressure is differentiable in time and space. -/
  differentiable_pressure : Differentiable ℝ ↿p
  /-- The velocity is differentiable in time and space. -/
  differentiable_velocity : Differentiable ℝ ↿fluid.velocity

variable {𝓕 : FreeSpace} {γ η : ℝ} {ρ p : Time → Space → ℝ}
  {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {E : ElectricField} {B : MagneticField}
  {J : CurrentDensity}

/-- Resistive magnetohydrodynamics without resistivity is ideal magnetohydrodynamics. -/
lemma isResistiveMHD_zero_iff :
    IsResistiveMHD 𝓕 γ 0 ⟨ρ, u⟩ p E B J ↔ IsIdealMHD 𝓕 γ ⟨ρ, u⟩ p E B J := by
  constructor
  · intro h
    exact ⟨h.lowFrequency, h.div_magneticField, h.continuity, h.momentum,
      fun t x => by rw [h.ohm, zero_smul], fun t x => by rw [h.pressure, zero_mul, mul_zero],
      h.differentiable_density, h.differentiable_pressure, h.differentiable_velocity⟩
  · intro h
    exact ⟨h.lowFrequency, h.div_magneticField, h.continuity, h.momentum,
      fun t x => by rw [h.ohm, zero_smul], fun t x => by rw [h.adiabatic, zero_mul, mul_zero],
      h.differentiable_density, h.differentiable_pressure, h.differentiable_velocity⟩

/-!

## B. The fluid as a Cauchy flow

-/

/-- The fluid as a Cauchy flow with the stress `-p I` and the magnetic force `J ⨯ B / ρ` per unit
mass. -/
noncomputable def lorentzCauchyFlow (ρ p : Time → Space → ℝ)
    (u : Time → Space → EuclideanSpace ℝ (Fin 3)) (B : MagneticField) (J : CurrentDensity) :
    CauchyFlow 3 where
  rho := ρ
  velocity := u
  stress := fun t x => -(p t x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  specificBodyForce := fun t x => (ρ t x)⁻¹ • (J t x ⨯ₑ₃ B t x)

/-- The fluid as a Cauchy flow without body forces, where the stress contains the magnetic
stress. -/
noncomputable def magneticCauchyFlow (𝓕 : FreeSpace) (ρ p : Time → Space → ℝ)
    (u : Time → Space → EuclideanSpace ℝ (Fin 3)) (B : MagneticField) : CauchyFlow 3 where
  rho := ρ
  velocity := u
  stress := fun t x => -mhdStress 𝓕 (p t x) (B t x)
  specificBodyForce := fun _ _ => 0

/-- The Cauchy flow with the magnetic body force is inviscid. -/
lemma isInviscid_lorentzCauchyFlow :
    CauchyFlow.IsInviscid 3 (lorentzCauchyFlow ρ p u B J) p := fun _ _ => rfl

namespace IsResistiveMHD

/-- The continuity equation in components. -/
lemma continuity_apply (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (t : Time) (x : Space) :
    ∂ₜ (fun t => ρ t x) t + (∇ ⬝ fun x => ρ t x • u t x) x = 0 :=
  h.continuity t x

/-- The equation of motion in components, `ρ Du_i/Dt = (J ⨯ B)_i - ∂p/∂x_i`. -/
lemma momentum_apply (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (t : Time) (x : Space)
    (i : Fin 3) :
    ρ t x * convectiveDeriv u (fun t x => u t x i) t x = (J t x ⨯ₑ₃ B t x) i - ∂[i] (p t) x := by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (h.momentum t x)
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Space.grad_apply] at h1
  rwa [materialAcceleration_apply h.differentiable_velocity] at h1

/-- The equation for the pressure with the convective derivative. -/
lemma pressure_apply (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (t : Time) (x : Space) :
    convectiveDeriv u p t x + γ * p t x * (∇ ⬝ u t) x = (γ - 1) * (η * ⟪J t x, J t x⟫_ℝ) := by
  have h1 := h.pressure t x
  rwa [materialDerivative_eq_convectiveDeriv] at h1

/-- The fluid with the magnetic body force satisfies the continuity equation of a Cauchy flow. -/
lemma classicalContinuityEquation (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) :
    FluidFlow.ClassicalContinuityEquation 3 (lorentzCauchyFlow ρ p u B J).toFluidFlow :=
  fun t x _ _ => h.continuity t x

/-- The fluid with the magnetic body force satisfies the momentum equation of a Cauchy flow. -/
lemma convectiveCauchyMomentumEquation_lorentz (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J)
    (hρ : ∀ t x, ρ t x ≠ 0) :
    CauchyFlow.ConvectiveCauchyMomentumEquation 3 (lorentzCauchyFlow ρ p u B J) := by
  have hu := h.differentiable_velocity
  intro t x
  ext i
  rw [CauchyFlow.matrixDiv_stress_eq_neg_grad_pressure_of_is_inviscid 3 _ p
    isInviscid_lorentzCauchyFlow]
  simp only [lorentzCauchyFlow, smul_inv_smul₀ (hρ t x), PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, Pi.neg_apply, PiLp.neg_apply, grad_apply,
    materialAcceleration_apply hu, h.momentum_apply]
  ring

/-- The fluid with the magnetic stress satisfies the momentum equation of a Cauchy flow. -/
lemma convectiveCauchyMomentumEquation_stress (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) :
    CauchyFlow.ConvectiveCauchyMomentumEquation 3 (magneticCauchyFlow 𝓕 ρ p u B) := by
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hB := h.lowFrequency.differentiable_magneticField
  intro t x
  ext i
  have h1 (j : Fin 3) : ∂[j] (fun x => (-mhdStress 𝓕 (p t x) (B t x)) i j) x =
      -∂[j] (fun x => mhdStress 𝓕 (p t x) (B t x) i j) x := by
    simp only [Matrix.neg_apply, Space.deriv_eq, fderiv_fun_neg, _root_.neg_apply]
  simp only [magneticCauchyFlow, smul_zero, add_zero, PiLp.smul_apply, smul_eq_mul,
    materialAcceleration_apply hu, h.momentum_apply, matrixDiv_apply, h1, Finset.sum_neg_distrib]
  rw [sum_deriv_mhdStress (differentiable_fixedTime hp t) (differentiable_fixedTime hB t)
      (h.div_magneticField t x) (h.lowFrequency.ampere t x)]
  ring

/-!

## C. The balance of energy

-/

/-- The work done by the electric field on the current is the sum of the heat produced by the
resistivity and the work done by the magnetic force on the fluid. -/
lemma inner_current_electricField (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (t : Time) (x : Space) :
    ⟪J t x, E t x⟫_ℝ = η * ⟪J t x, J t x⟫_ℝ + ⟪u t x, J t x ⨯ₑ₃ B t x⟫_ℝ := by
  have h1 : E t x = η • J t x - u t x ⨯ₑ₃ B t x := eq_sub_of_add_eq (h.ohm t x)
  rw [h1, inner_sub_right, real_inner_smul_right]
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The balance of kinetic energy. The fluid gains kinetic energy by the work of the magnetic force
and of the pressure gradient. -/
lemma kineticEnergy_balance (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (t : Time) (x : Space) :
    ∂ₜ (fun t => ρ t x * (⟪u t x, u t x⟫_ℝ / 2)) t +
        ∑ j, ∂[j] (fun x => ρ t x * (⟪u t x, u t x⟫_ℝ / 2) * u t x j) x =
      ⟪u t x, J t x ⨯ₑ₃ B t x⟫_ℝ - ∑ j, u t x j * ∂[j] (p t) x := by
  have hρ := h.differentiable_density
  have hu := h.differentiable_velocity
  have hut := differentiable_fixedPosition hu x
  have hux := differentiable_fixedTime hu t
  have hwt : DifferentiableAt ℝ (fun t => ⟪u t x, u t x⟫_ℝ / 2) t := by
    simp only [div_eq_inv_mul]
    exact ((hut t).inner ℝ (hut t)).const_mul _
  have hwx : DifferentiableAt ℝ (fun x => ⟪u t x, u t x⟫_ℝ / 2) x := by
    simp only [div_eq_inv_mul]
    exact ((hux x).inner ℝ (hux x)).const_mul _
  rw [deriv_time_mul_add_sum_deriv (w := fun t x => ⟪u t x, u t x⟫_ℝ / 2)
    (differentiable_fixedPosition hρ x t) (differentiable_fixedTime hρ t x) hwt hwx (hux x)
    (h.continuity_apply t x)]
  have h1 : ∂ₜ (fun t => ⟪u t x, u t x⟫_ℝ / 2) t = ∑ j, u t x j * ∂ₜ (fun t => u t x j) t := by
    simp only [div_eq_inv_mul]
    rw [Time.deriv_eq, fderiv_const_mul ((hut t).inner ℝ (hut t)), _root_.smul_apply,
      ← Time.deriv_eq, Time.deriv_inner (hut t) (hut t)]
    simp only [inner_eq_three, Time.deriv_euclid hut, Fin.sum_univ_three, smul_eq_mul]
    ring
  have h2 := h.momentum_apply t x
  simp only [convectiveDeriv, Fin.sum_univ_three] at h2
  simp only [convectiveDeriv, h1, deriv_inner_self_div_two (hux x)]
  simp only [inner_eq_three, Fin.sum_univ_three]
  linear_combination u t x 0 * h2 0 + u t x 1 * h2 1 + u t x 2 * h2 2

/-- The balance of the internal energy `p / (γ - 1)`. The fluid is heated by the current at the rate
`η J²`, and it gives internal energy to the motion by expansion. -/
lemma internalEnergy_balance (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (hγ : γ ≠ 1) (t : Time)
    (x : Space) :
    ∂ₜ (fun t => p t x / (γ - 1)) t + (∇ ⬝ fun x => (γ / (γ - 1) * p t x) • u t x) x =
      η * ⟪J t x, J t x⟫_ℝ + ∑ j, u t x j * ∂[j] (p t) x := by
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hγ' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hpt := differentiable_fixedPosition hp x t
  have hpx := differentiable_fixedTime hp t x
  have h1 : ∂ₜ (fun t => p t x / (γ - 1)) t = (γ - 1)⁻¹ * ∂ₜ (fun t => p t x) t := by
    simp only [div_eq_inv_mul]
    rw [Time.deriv_eq, fderiv_const_mul hpt, _root_.smul_apply, ← Time.deriv_eq, smul_eq_mul]
  have h2 (j : Fin 3) : ∂[j] (fun x => γ / (γ - 1) * p t x) x = γ / (γ - 1) * ∂[j] (p t) x := by
    rw [Space.deriv_eq, fderiv_const_mul hpx, _root_.smul_apply, ← Space.deriv_eq, smul_eq_mul]
  rw [h1, div_smul_velocity (n := fun t x => γ / (γ - 1) * p t x) (hpx.const_mul _)
    (differentiable_fixedTime hu t x)]
  have h3 := h.pressure_apply t x
  simp only [convectiveDeriv, Fin.sum_univ_three] at h3
  simp only [h2, Fin.sum_univ_three]
  field_simp
  linear_combination h3

/-- The balance of the magnetic energy `B² / (2 μ₀)`. -/
lemma magneticEnergy_balance (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (t : Time) (x : Space) :
    ∂ₜ (fun t => (2 * 𝓕.μ₀)⁻¹ * ⟪B t x, B t x⟫_ℝ) t + (∇ ⬝ poyntingVector 𝓕 E B t) x =
      -⟪J t x, E t x⟫_ℝ := by
  have hE := h.lowFrequency.differentiable_electricField
  have hB := h.lowFrequency.differentiable_magneticField
  have hBt := differentiable_fixedPosition hB x
  have hBx := differentiable_fixedTime hB t
  have hEx := differentiable_fixedTime hE t
  have hμ := 𝓕.μ₀_ne_zero
  have h1 : ∂ₜ (fun t => (2 * 𝓕.μ₀)⁻¹ * ⟪B t x, B t x⟫_ℝ) t =
      𝓕.μ₀⁻¹ * ⟪B t x, ∂ₜ (fun t => B t x) t⟫_ℝ := by
    rw [Time.deriv_eq, fderiv_const_mul ((hBt t).inner ℝ (hBt t)), _root_.smul_apply,
      ← Time.deriv_eq, Time.deriv_inner (hBt t) (hBt t), real_inner_comm (B t x), smul_eq_mul,
      mul_inv]
    ring
  have h2 : (∇ ⬝ poyntingVector 𝓕 E B t) x =
      𝓕.μ₀⁻¹ * (⟪B t x, (∇ ⨯ E t) x⟫_ℝ - ⟪E t x, (∇ ⨯ B t) x⟫_ℝ) := by
    rw [← div_cross _ _ hEx hBx, ← smul_eq_mul]
    exact congrFun (div_smul _ _ (differentiable_fun_cross hEx hBx)) x
  rw [h1, h2, h.lowFrequency.faraday, h.lowFrequency.ampere, inner_neg_right,
    real_inner_smul_right, real_inner_comm (E t x) (J t x)]
  field_simp
  ring

/-- The conservation of energy. The energy density is the sum of the kinetic, the internal and the
magnetic energy, and the flux is the sum of the fluxes of kinetic energy and enthalpy and the
Poynting vector. The resistivity does not change the total energy. -/
lemma energy_conservation (h : IsResistiveMHD 𝓕 γ η ⟨ρ, u⟩ p E B J) (hγ : γ ≠ 1) (t : Time)
    (x : Space) :
    ∂ₜ (fun t => ρ t x * (⟪u t x, u t x⟫_ℝ / 2) + p t x / (γ - 1) +
        (2 * 𝓕.μ₀)⁻¹ * ⟪B t x, B t x⟫_ℝ) t +
      (∇ ⬝ fun x => (ρ t x * (⟪u t x, u t x⟫_ℝ / 2) + γ / (γ - 1) * p t x) • u t x +
        poyntingVector 𝓕 E B t x) x = 0 := by
  have hρ := h.differentiable_density
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hE := h.lowFrequency.differentiable_electricField
  have hB := h.lowFrequency.differentiable_magneticField
  have hρt := differentiable_fixedPosition hρ x
  have hρx := differentiable_fixedTime hρ t
  have hpt := differentiable_fixedPosition hp x
  have hpx := differentiable_fixedTime hp t
  have hut := differentiable_fixedPosition hu x
  have hux := differentiable_fixedTime hu t
  have hBt := differentiable_fixedPosition hB x
  have hk (x : Space) : Differentiable ℝ fun t => ρ t x * (⟪u t x, u t x⟫_ℝ / 2) := by
    simp only [div_eq_inv_mul]
    have hux := differentiable_fixedPosition hu x
    exact fun t => (differentiable_fixedPosition hρ x t).fun_mul
      (((hux t).inner ℝ (hux t)).const_mul _)
  have hkx : Differentiable ℝ fun x => ρ t x * (⟪u t x, u t x⟫_ℝ / 2) := by
    simp only [div_eq_inv_mul]
    exact fun x => (hρx x).fun_mul (((hux x).inner ℝ (hux x)).const_mul _)
  have hi : Differentiable ℝ fun t => p t x / (γ - 1) := by
    simp only [div_eq_inv_mul]
    exact fun t => (hpt t).const_mul _
  have hm : Differentiable ℝ fun t => (2 * 𝓕.μ₀)⁻¹ * ⟪B t x, B t x⟫_ℝ := fun t =>
    ((hBt t).inner ℝ (hBt t)).const_mul _
  have hS : Differentiable ℝ (poyntingVector 𝓕 E B t) :=
    (differentiable_fun_cross (differentiable_fixedTime hE t) (differentiable_fixedTime hB t)
      ).fun_const_smul _
  have h1 : ∂ₜ (fun t => ρ t x * (⟪u t x, u t x⟫_ℝ / 2) + p t x / (γ - 1) +
      (2 * 𝓕.μ₀)⁻¹ * ⟪B t x, B t x⟫_ℝ) t = ∂ₜ (fun t => ρ t x * (⟪u t x, u t x⟫_ℝ / 2)) t +
        ∂ₜ (fun t => p t x / (γ - 1)) t + ∂ₜ (fun t => (2 * 𝓕.μ₀)⁻¹ * ⟪B t x, B t x⟫_ℝ) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_add ((hk x t).fun_add (hi t)) (hm t), fderiv_fun_add (hk x t) (hi t)]
    rfl
  have h2 : (∇ ⬝ fun x => (ρ t x * (⟪u t x, u t x⟫_ℝ / 2) + γ / (γ - 1) * p t x) • u t x +
      poyntingVector 𝓕 E B t x) x =
        ∑ j, ∂[j] (fun x => ρ t x * (⟪u t x, u t x⟫_ℝ / 2) * u t x j) x +
          (∇ ⬝ fun x => (γ / (γ - 1) * p t x) • u t x) x + (∇ ⬝ poyntingVector 𝓕 E B t) x := by
    have h3 : (fun x => (ρ t x * (⟪u t x, u t x⟫_ℝ / 2) + γ / (γ - 1) * p t x) • u t x +
        poyntingVector 𝓕 E B t x) = (((fun x => (ρ t x * (⟪u t x, u t x⟫_ℝ / 2)) • u t x) +
          fun x => (γ / (γ - 1) * p t x) • u t x) + poyntingVector 𝓕 E B t) := by
      funext x
      simp only [Pi.add_apply, add_smul]
    have hf1 := hkx.fun_smul hux
    have hf2 := (hpx.const_mul (γ / (γ - 1))).fun_smul hux
    rw [h3, div_add _ _ (hf1.add hf2) hS, div_add _ _ hf1 hf2]
    rfl
  rw [h1, h2]
  linear_combination h.kineticEnergy_balance t x + h.internalEnergy_balance hγ t x +
    h.magneticEnergy_balance t x - h.inner_current_electricField t x

end IsResistiveMHD

end FluidDynamics
