/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
public import Alpha.Electromagnetism.ThreeDimension.Energy
import PhyslibAlpha.SpaceAndTime.Space.FieldLineCurvature
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# Resistive magnetohydrodynamics

A conducting fluid with resistivity and its heating by the current.

## i. Overview

A plasma with the resistivity `η` satisfies Ohm's law `E + u ⨯ B = η J` in the frame of the moving
fluid. The current heats the fluid at the rate `η J²` per unit volume, and the pressure then obeys
`dp/dt + γ p ∇ ⬝ u = (γ - 1) η J²`. The other equations are those of ideal magnetohydrodynamics,
which is the case `η = 0`.

The energy density is the sum `ρ u² / 2 + p / (γ - 1) + B² / (2 μ₀)` of the kinetic, the internal
and the magnetic energy. The flux of energy is the sum of the flux of kinetic energy
`(ρ u² / 2) u`, the flux of enthalpy `γ / (γ - 1) p u` and the Poynting vector `E ⨯ B / μ₀`. The
total energy is conserved for every resistivity, since the magnetic energy that is lost by the
resistivity appears as internal energy.

## ii. Key results

- `FluidDynamics.MagnetohydrodynamicFlow.IsResistive` : The equations of resistive
  magnetohydrodynamics.
- `FluidDynamics.MagnetohydrodynamicFlow.isResistive_zero_iff` : The ideal case.
- `FluidDynamics.MagnetohydrodynamicFlow.SatisfiesBalanceLaws.kineticEnergy_balance` : The balance
  of kinetic energy, for every form of Ohm's law.
- `FluidDynamics.MagnetohydrodynamicFlow.IsResistive.internalEnergy_balance` : The balance of
  internal energy.
- `FluidDynamics.MagnetohydrodynamicFlow.IsResistive.energy_conservation` : The conservation of
  energy.

## iii. Table of contents

- A. The equations
- B. The balance of kinetic and magnetic energy
- C. The balance of internal energy and the conservation of energy

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* D. Biskamp, Magnetic Reconnection in Plasmas. [ref: biskamp_2000]
-/

@[expose] public section

namespace FluidDynamics.MagnetohydrodynamicFlow

open Electromagnetism.ThreeDimension

open TimeAndSpace

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The equations

-/

/-- The equations of magnetohydrodynamics with the resistivity `η` and the adiabatic exponent `γ`.
They are the balance laws of mass and momentum, Ohm's law and the equation for the pressure. -/
structure IsResistive (𝓕 : FreeSpace) (γ η : ℝ) (M : MagnetohydrodynamicFlow) : Prop extends
    M.SatisfiesBalanceLaws 𝓕 where
  /-- Ohm's law in the frame of the fluid. -/
  ohm : ∀ t x, M.electricField t x + M.velocity t x ⨯ₑ₃ M.magneticField t x =
    η • M.currentDensity 𝓕 t x
  /-- The equation for the pressure with the heat that is produced by the current,
  `Dp/Dt + γ p ∇ ⬝ u = (γ - 1) η J²`. -/
  pressure_equation : ∀ t x, FluidFlow.materialDerivative 3 M.toFluidFlow M.pressure t x +
    γ * M.pressure t x * (∇ ⬝ M.velocity t) x =
      (γ - 1) * (η * ⟪M.currentDensity 𝓕 t x, M.currentDensity 𝓕 t x⟫_ℝ)

variable {𝓕 : FreeSpace} {γ η : ℝ} {M : MagnetohydrodynamicFlow}

/-- Resistive magnetohydrodynamics without resistivity is ideal magnetohydrodynamics. -/
lemma isResistive_zero_iff : M.IsResistive 𝓕 γ 0 ↔ M.IsIdeal 𝓕 γ := by
  constructor
  · intro h
    exact { h with
      ohm := fun t x => by rw [h.ohm, zero_smul]
      adiabatic := fun t x => by rw [h.pressure_equation, zero_mul, mul_zero] }
  · intro h
    exact { h with
      ohm := fun t x => by rw [h.ohm, zero_smul]
      pressure_equation := fun t x => by rw [h.adiabatic, zero_mul, mul_zero] }

/-!

## B. The balance of kinetic and magnetic energy

-/

namespace SatisfiesBalanceLaws

/-- The balance of kinetic energy. The fluid gains kinetic energy by the work of the magnetic force
and of the pressure gradient. -/
lemma kineticEnergy_balance (h : M.SatisfiesBalanceLaws 𝓕) (t : Time) (x : Space) :
    ∂ₜ (fun t => M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2)) t +
        ∑ j, ∂[j] (fun x => M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) * M.velocity t x
          j) x =
      ⟪M.velocity t x, M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x⟫_ℝ - ∑ j, M.velocity t x j *
        ∂[j] (M.pressure t) x := by
  have hρ := h.differentiable_density
  have hu := h.differentiable_velocity
  have hut := differentiable_fixedPosition hu x
  have hux := differentiable_fixedTime hu t
  have hwt : DifferentiableAt ℝ (fun t => ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) t := by
    simp only [div_eq_inv_mul]
    exact ((hut t).inner ℝ (hut t)).const_mul _
  have hwx : DifferentiableAt ℝ (fun x => ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) x := by
    simp only [div_eq_inv_mul]
    exact ((hux x).inner ℝ (hux x)).const_mul _
  rw [FluidFlow.deriv_rho_mul_add_sum_deriv (fluid := M.toFluidFlow)
    (w := fun t x => ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) (differentiable_fixedPosition hρ x t)
    (differentiable_fixedTime hρ t x) hwt hwx (hux x) (h.continuity t x)]
  have h1 : ∂ₜ (fun t => ⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) t = ∑ j, M.velocity t x j *
      ∂ₜ (fun t => M.velocity t x j) t := by
    simp only [div_eq_inv_mul]
    rw [Time.deriv_eq, fderiv_const_mul ((hut t).inner ℝ (hut t)), _root_.smul_apply,
      ← Time.deriv_eq, Time.deriv_inner (hut t) (hut t)]
    simp only [inner_eq_three, Time.deriv_euclid hut, Fin.sum_univ_three, smul_eq_mul]
    ring
  have h2 := h.momentum_apply t x
  simp only [FluidFlow.materialDerivative_apply, Fin.sum_univ_three] at h2
  simp only [FluidFlow.materialDerivative_apply, h1, deriv_inner_self_div_two (hux x)]
  simp only [inner_eq_three, Fin.sum_univ_three]
  linear_combination M.velocity t x 0 * h2 0 + M.velocity t x 1 * h2 1 + M.velocity t x 2 * h2 2

/-- The balance of the magnetic energy `B² / (2 μ₀)`. -/
lemma magneticEnergy_balance (h : M.SatisfiesBalanceLaws 𝓕) (t : Time) (x : Space) :
    ∂ₜ (fun t => (2 * 𝓕.μ₀)⁻¹ * ⟪M.magneticField t x, M.magneticField t x⟫_ℝ) t +
      (∇ ⬝ poyntingVector 𝓕 M.electricField M.magneticField t) x =
      -⟪M.currentDensity 𝓕 t x, M.electricField t x⟫_ℝ := by
  have hE := h.isMagnetoquasistatic.differentiable_electricField
  have hB := h.isMagnetoquasistatic.differentiable_magneticField
  have hBt := differentiable_fixedPosition hB x
  have hBx := differentiable_fixedTime hB t
  have hEx := differentiable_fixedTime hE t
  have hμ := 𝓕.μ₀_ne_zero
  have h1 : ∂ₜ (fun t => (2 * 𝓕.μ₀)⁻¹ * ⟪M.magneticField t x, M.magneticField t x⟫_ℝ) t =
      𝓕.μ₀⁻¹ * ⟪M.magneticField t x, ∂ₜ (fun t => M.magneticField t x) t⟫_ℝ := by
    rw [Time.deriv_eq, fderiv_const_mul ((hBt t).inner ℝ (hBt t)), _root_.smul_apply,
      ← Time.deriv_eq, Time.deriv_inner (hBt t) (hBt t), real_inner_comm (M.magneticField t x),
        smul_eq_mul,
      mul_inv]
    ring
  have h2 : (∇ ⬝ poyntingVector 𝓕 M.electricField M.magneticField t) x =
      𝓕.μ₀⁻¹ * (⟪M.magneticField t x, (∇ ⨯ M.electricField t) x⟫_ℝ - ⟪M.electricField t x,
        (∇ ⨯ M.magneticField t) x⟫_ℝ) := by
    rw [← div_cross _ _ hEx hBx, ← smul_eq_mul]
    exact congrFun (div_smul _ _ (differentiable_fun_cross hEx hBx)) x
  rw [h1, h2, h.isMagnetoquasistatic.faraday, h.isMagnetoquasistatic.ampere, inner_neg_right,
    real_inner_smul_right, real_inner_comm (M.electricField t x) (M.currentDensity 𝓕 t x)]
  field_simp
  ring

end SatisfiesBalanceLaws

/-!

## C. The balance of internal energy and the conservation of energy

-/

namespace IsResistive

/-- The work done by the electric field on the current is the sum of the heat produced by the
resistivity and the work done by the magnetic force on the fluid. -/
lemma inner_current_electricField (h : M.IsResistive 𝓕 γ η) (t : Time) (x : Space) :
    ⟪M.currentDensity 𝓕 t x, M.electricField t x⟫_ℝ = η * ⟪M.currentDensity 𝓕 t x, M.currentDensity
      𝓕 t x⟫_ℝ + ⟪M.velocity t x, M.currentDensity 𝓕 t x ⨯ₑ₃ M.magneticField t x⟫_ℝ := by
  have h1 : M.electricField t x = η • M.currentDensity 𝓕 t x - M.velocity t x ⨯ₑ₃ M.magneticField t
      x := eq_sub_of_add_eq (h.ohm t x)
  rw [h1, inner_sub_right, real_inner_smul_right]
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The balance of the internal energy `M.pressure / (γ - 1)`. The fluid is heated by the current at
the rate
`η J²`, and it gives internal energy to the motion by expansion. -/
lemma internalEnergy_balance (h : M.IsResistive 𝓕 γ η) (hγ : γ ≠ 1) (t : Time)
    (x : Space) :
    ∂ₜ (fun t => M.pressure t x / (γ - 1)) t + (∇ ⬝ fun x => (γ / (γ - 1) * M.pressure t x) •
      M.velocity t x) x =
      η * ⟪M.currentDensity 𝓕 t x, M.currentDensity 𝓕 t x⟫_ℝ + ∑ j, M.velocity t x j *
        ∂[j] (M.pressure t) x := by
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hγ' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hpt := differentiable_fixedPosition hp x t
  have hpx := differentiable_fixedTime hp t x
  have h1 : ∂ₜ (fun t => M.pressure t x / (γ - 1)) t = (γ - 1)⁻¹ * ∂ₜ (fun t => M.pressure t x)
      t := by
    simp only [div_eq_inv_mul]
    rw [Time.deriv_eq, fderiv_const_mul hpt, _root_.smul_apply, ← Time.deriv_eq, smul_eq_mul]
  have h2 (j : Fin 3) : ∂[j] (fun x => γ / (γ - 1) * M.pressure t x) x = γ / (γ - 1) *
      ∂[j] (M.pressure t) x := by
    rw [Space.deriv_eq, fderiv_const_mul hpx, _root_.smul_apply, ← Space.deriv_eq, smul_eq_mul]
  rw [h1, FluidFlow.div_smul_velocity (fluid := M.toFluidFlow) (n := fun t x => γ / (γ - 1) *
      M.pressure t x)
    (hpx.const_mul _) (differentiable_fixedTime hu t x)]
  have h3 := h.pressure_equation t x
  simp only [FluidFlow.materialDerivative_apply, Fin.sum_univ_three] at h3
  simp only [h2, Fin.sum_univ_three]
  field_simp
  linear_combination h3

/-- The conservation of energy. The energy density is the sum of the kinetic, the internal and the
magnetic energy, and the flux is the sum of the fluxes of kinetic energy and enthalpy and the
Poynting vector. The resistivity does not change the total energy. -/
lemma energy_conservation (h : M.IsResistive 𝓕 γ η) (hγ : γ ≠ 1) (t : Time)
    (x : Space) :
    ∂ₜ (fun t => M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) + M.pressure t x / (γ - 1) +
        (2 * 𝓕.μ₀)⁻¹ * ⟪M.magneticField t x, M.magneticField t x⟫_ℝ) t +
      (∇ ⬝ fun x => (M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) + γ / (γ - 1) *
        M.pressure t x) • M.velocity t x +
        poyntingVector 𝓕 M.electricField M.magneticField t x) x = 0 := by
  have hρ := h.differentiable_density
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hE := h.isMagnetoquasistatic.differentiable_electricField
  have hB := h.isMagnetoquasistatic.differentiable_magneticField
  have hρt := differentiable_fixedPosition hρ x
  have hρx := differentiable_fixedTime hρ t
  have hpt := differentiable_fixedPosition hp x
  have hpx := differentiable_fixedTime hp t
  have hut := differentiable_fixedPosition hu x
  have hux := differentiable_fixedTime hu t
  have hBt := differentiable_fixedPosition hB x
  have hk (x : Space) : Differentiable ℝ fun t => M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ /
      2) := by
    simp only [div_eq_inv_mul]
    have hux := differentiable_fixedPosition hu x
    exact fun t => (differentiable_fixedPosition hρ x t).fun_mul
      (((hux t).inner ℝ (hux t)).const_mul _)
  have hkx : Differentiable ℝ fun x => M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) := by
    simp only [div_eq_inv_mul]
    exact fun x => (hρx x).fun_mul (((hux x).inner ℝ (hux x)).const_mul _)
  have hi : Differentiable ℝ fun t => M.pressure t x / (γ - 1) := by
    simp only [div_eq_inv_mul]
    exact fun t => (hpt t).const_mul _
  have hm : Differentiable ℝ fun t => (2 * 𝓕.μ₀)⁻¹ * ⟪M.magneticField t x, M.magneticField t
      x⟫_ℝ := fun t =>
    ((hBt t).inner ℝ (hBt t)).const_mul _
  have hS : Differentiable ℝ (poyntingVector 𝓕 M.electricField M.magneticField t) :=
    (differentiable_fun_cross (differentiable_fixedTime hE t) (differentiable_fixedTime hB t)
      ).fun_const_smul _
  have h1 : ∂ₜ (fun t => M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) + M.pressure t x /
      (γ - 1) +
      (2 * 𝓕.μ₀)⁻¹ * ⟪M.magneticField t x, M.magneticField t x⟫_ℝ) t = ∂ₜ (fun t => M.rho t x *
        (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2)) t +
        ∂ₜ (fun t => M.pressure t x / (γ - 1)) t + ∂ₜ (fun t => (2 * 𝓕.μ₀)⁻¹ *
          ⟪M.magneticField t x, M.magneticField t x⟫_ℝ) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_add ((hk x t).fun_add (hi t)) (hm t), fderiv_fun_add (hk x t) (hi t)]
    rfl
  have h2 : (∇ ⬝ fun x => (M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) + γ / (γ - 1) *
      M.pressure t x) • M.velocity t x +
      poyntingVector 𝓕 M.electricField M.magneticField t x) x =
        ∑ j, ∂[j] (fun x => M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) * M.velocity t x
          j) x +
          (∇ ⬝ fun x => (γ / (γ - 1) * M.pressure t x) • M.velocity t x) x +
            (∇ ⬝ poyntingVector 𝓕 M.electricField M.magneticField t) x := by
    have h3 : (fun x => (M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2) + γ / (γ - 1) *
      M.pressure t x) • M.velocity t x +
        poyntingVector 𝓕 M.electricField M.magneticField t x) =
          (((fun x => (M.rho t x * (⟪M.velocity t x, M.velocity t x⟫_ℝ / 2)) • M.velocity t x) +
          fun x => (γ / (γ - 1) * M.pressure t x) • M.velocity t x) + poyntingVector 𝓕
            M.electricField M.magneticField t) := by
      funext x
      simp only [Pi.add_apply, add_smul]
    have hf1 := hkx.fun_smul hux
    have hf2 := (hpx.const_mul (γ / (γ - 1))).fun_smul hux
    rw [h3, div_add _ _ (hf1.add hf2) hS, div_add _ _ hf1 hf2]
    rfl
  rw [h1, h2]
  linear_combination h.kineticEnergy_balance t x + h.internalEnergy_balance hγ t x +
    h.magneticEnergy_balance t x - h.inner_current_electricField t x

end IsResistive

end FluidDynamics.MagnetohydrodynamicFlow
