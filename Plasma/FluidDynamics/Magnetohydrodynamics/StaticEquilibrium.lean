/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Electromagnetism.ThreeDimension.Energy
public import Plasma.FluidDynamics.Magnetohydrodynamics.Basic
import Plasma.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# Static equilibrium of a conducting fluid

The balance between the magnetic force and the pressure gradient in a plasma at rest.

## i. Overview

A plasma at rest is in equilibrium if the magnetic force balances the gradient of the pressure,
`J ⨯ B = ∇p`. The current density satisfies Ampère's law without displacement current, and the
magnetic field has no divergence. The pressure is constant along the magnetic field and along the
current. The balance of forces holds in the region of the plasma. Currents outside this region, for
example in coils, contribute to the magnetic field and need no force balance here.

Static equilibria are the solutions of ideal magnetohydrodynamics in which the fluid is at rest.
If the fluid is at rest at all times, the fields and the pressure at each time are a static
equilibrium. Conversely a static equilibrium, with any differentiable density and without electric
field, is a solution of ideal magnetohydrodynamics that does not depend on time, for every
adiabatic exponent.

## ii. Key results

- `FluidDynamics.IsStaticEquilibriumOn` : The static equilibrium of a plasma in a region.
- `FluidDynamics.IsStaticEquilibrium` : The static equilibrium of a plasma that fills all of space.
- `FluidDynamics.IsStaticEquilibriumOn.inner_magneticField_grad` : The pressure is constant along
  the field.
- `FluidDynamics.IsStaticEquilibriumOn.inner_currentDensity_grad` : The pressure is constant along
  the current.
- `FluidDynamics.IsIdealMHD.isStaticEquilibrium` : A solution of ideal magnetohydrodynamics with the
  fluid at rest is a static equilibrium at each time.
- `FluidDynamics.IsStaticEquilibrium.isIdealMHD` : A static equilibrium is a solution of ideal
  magnetohydrodynamics.

## iii. Table of contents

- A. The equations of equilibrium
- B. Equilibria as solutions of ideal magnetohydrodynamics

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace FluidDynamics

open Time Space InnerProductSpace Electromagnetism Matrix TimeAndSpace

/-!

## A. The equations of equilibrium

-/

/-- The magnetic field `B`, the current density `J` and the pressure `p` are a static equilibrium of
a plasma in the open region `Ω`. Maxwell's equations hold everywhere. The balance of forces holds in
`Ω` only, so that currents may flow in coils outside the plasma. -/
structure IsStaticEquilibriumOn (𝓕 : FreeSpace) (B J : Space → EuclideanSpace ℝ (Fin 3))
    (p : Space → ℝ) (Ω : Set Space) : Prop where
  /-- The region of the plasma is open. -/
  isOpen : IsOpen Ω
  /-- The magnetic field is differentiable. -/
  differentiable_magneticField : Differentiable ℝ B
  /-- The pressure is differentiable in the plasma. -/
  differentiableAt_pressure : ∀ x ∈ Ω, DifferentiableAt ℝ p x
  /-- The magnetic field has no divergence. -/
  div_eq_zero : ∀ x, (∇ ⬝ B) x = 0
  /-- Ampère's law without displacement current. -/
  ampere : ∀ x, (∇ ⨯ B) x = 𝓕.μ₀ • J x
  /-- The magnetic force balances the pressure gradient in the plasma. -/
  force_balance : ∀ x ∈ Ω, J x ⨯ₑ₃ B x = (∇ p) x

/-- The static equilibrium of a plasma that fills all of space, without external coils. -/
abbrev IsStaticEquilibrium (𝓕 : FreeSpace) (B J : Space → EuclideanSpace ℝ (Fin 3))
    (p : Space → ℝ) : Prop := IsStaticEquilibriumOn 𝓕 B J p Set.univ

namespace IsStaticEquilibriumOn

variable {𝓕 : FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ} {Ω : Set Space}

/-- An equilibrium in a region is an equilibrium in each open part of the region. -/
lemma mono (h : IsStaticEquilibriumOn 𝓕 B J p Ω) {Ω' : Set Space} (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω) : IsStaticEquilibriumOn 𝓕 B J p Ω' where
  isOpen := hΩ'
  differentiable_magneticField := h.differentiable_magneticField
  differentiableAt_pressure x hx := h.differentiableAt_pressure x (hsub hx)
  div_eq_zero := h.div_eq_zero
  ampere := h.ampere
  force_balance x hx := h.force_balance x (hsub hx)

/-- The pressure gradient is perpendicular to the magnetic field. -/
lemma inner_magneticField_grad (h : IsStaticEquilibriumOn 𝓕 B J p Ω) {x : Space} (hx : x ∈ Ω) :
    ⟪B x, (∇ p) x⟫_ℝ = 0 := by
  rw [← h.force_balance x hx, real_inner_comm, inner_cross_right_self]

/-- The pressure gradient is perpendicular to the current density. -/
lemma inner_currentDensity_grad (h : IsStaticEquilibriumOn 𝓕 B J p Ω) {x : Space} (hx : x ∈ Ω) :
    ⟪J x, (∇ p) x⟫_ℝ = 0 := by
  rw [← h.force_balance x hx, real_inner_comm, inner_cross_left_self]

/-- The force balance in terms of the magnetic field, `(∇ ⨯ B) ⨯ B = μ₀ ∇p`. -/
lemma curl_cross_eq (h : IsStaticEquilibriumOn 𝓕 B J p Ω) {x : Space} (hx : x ∈ Ω) :
    (∇ ⨯ B) x ⨯ₑ₃ B x = 𝓕.μ₀ • (∇ p) x := by
  rw [h.ampere, cross_smul_left, h.force_balance x hx]

end IsStaticEquilibriumOn

/-!

## B. Equilibria as solutions of ideal magnetohydrodynamics

-/

variable {𝓕 : FreeSpace}

/-- If a solution of ideal magnetohydrodynamics has the fluid at rest at all times, then the
magnetic field, the current density and the pressure at each time `t` are a static equilibrium. -/
lemma IsIdealMHD.isStaticEquilibrium {γ : ℝ} {ρ p : Time → Space → ℝ} {E : ElectricField}
    {B : MagneticField} {J : CurrentDensity} (h : IsIdealMHD 𝓕 γ ⟨ρ, fun _ _ => 0⟩ p E B J)
    (t : Time) : IsStaticEquilibrium 𝓕 (B t) (J t) (p t) where
  isOpen := isOpen_univ
  differentiable_magneticField :=
    differentiable_fixedTime h.lowFrequency.differentiable_magneticField t
  differentiableAt_pressure x _ := differentiable_fixedTime h.differentiable_pressure t x
  div_eq_zero := h.div_magneticField t
  ampere := h.lowFrequency.ampere t
  force_balance x _ := by
    have h1 := h.momentum t x
    rw [FluidFlow.materialAcceleration_rest, smul_zero] at h1
    exact sub_eq_zero.mp h1.symm

/-- A static equilibrium of a plasma that fills all of space is a solution of ideal
magnetohydrodynamics that does not depend on time, with the fluid at rest, any differentiable
density `ρ`, no electric field and any adiabatic exponent `γ`. -/
lemma IsStaticEquilibrium.isIdealMHD {B J : Space → EuclideanSpace ℝ (Fin 3)} {p ρ : Space → ℝ}
    (h : IsStaticEquilibrium 𝓕 B J p) (hρ : Differentiable ℝ ρ) (γ : ℝ) :
    IsIdealMHD 𝓕 γ ⟨fun _ => ρ, fun _ _ => 0⟩ (fun _ => p) (fun _ _ => 0) (fun _ => B)
      (fun _ => J) where
  lowFrequency :=
    { faraday t x := by simp [Time.deriv_eq]
      ampere _ := h.ampere
      differentiable_electricField := differentiable_const _
      differentiable_magneticField := h.differentiable_magneticField.comp differentiable_snd }
  div_magneticField _ := h.div_eq_zero
  continuity t x := by simp [FluidFlow.continuityResidual, Time.deriv_eq]
  momentum t x := by
    rw [FluidFlow.materialAcceleration_rest, smul_zero, h.force_balance x (Set.mem_univ x),
      sub_self]
  ohm t x := by simp
  adiabatic t x := by simp [FluidFlow.materialDerivative, Time.deriv_eq]
  differentiable_density := hρ.comp differentiable_snd
  differentiable_pressure := by
    have hp : Differentiable ℝ p := fun x => h.differentiableAt_pressure x (Set.mem_univ x)
    exact hp.comp differentiable_snd
  differentiable_velocity := differentiable_const _

end FluidDynamics
