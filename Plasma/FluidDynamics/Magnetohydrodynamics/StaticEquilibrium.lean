/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Electromagnetism.ThreeDimension.Energy
/-!

# Static equilibrium of a conducting fluid

The balance between the magnetic force and the pressure gradient in a plasma at rest.

## i. Overview

A plasma at rest is in equilibrium if the magnetic force balances the gradient of the pressure,
`J ⨯ B = ∇p`. The current density satisfies Ampère's law without displacement current, and the
magnetic field has no divergence. The pressure is constant along the magnetic field and along the
current. The balance of forces holds in the region of the plasma. Currents outside this region, for
example in coils, contribute to the magnetic field and need no force balance here.

## ii. Key results

- `FluidDynamics.IsStaticEquilibriumOn` : The static equilibrium of a plasma in a region.
- `FluidDynamics.IsStaticEquilibrium` : The static equilibrium of a plasma that fills all of space.
- `FluidDynamics.IsStaticEquilibriumOn.inner_magneticField_grad` : The pressure is constant along
  the field.
- `FluidDynamics.IsStaticEquilibriumOn.inner_currentDensity_grad` : The pressure is constant along
  the current.

## iii. Table of contents

- A. The equations of equilibrium

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace FluidDynamics

open Space InnerProductSpace Electromagnetism Matrix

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

end FluidDynamics
