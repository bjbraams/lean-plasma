/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.ElectromagneticField.Energy
/-!

# Static equilibrium of a conducting fluid

## i. Overview

A plasma at rest is in equilibrium if the magnetic force balances the gradient of the pressure,
`J ⨯ B = ∇p`. The current density satisfies Ampère's law without displacement current, and the
magnetic field has no divergence. The pressure is constant along the magnetic field and along the
current.

## ii. Key results

- `Plasma.IsStaticEquilibrium` : The equations of a static equilibrium.
- `Plasma.IsStaticEquilibrium.inner_magneticField_grad` : The pressure is constant along the field.
- `Plasma.IsStaticEquilibrium.inner_currentDensity_grad` : The pressure is constant along the
  current.

## iii. Table of contents

- A. The equations of equilibrium

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The equations of equilibrium

-/

/-- The magnetic field `B`, the current density `J` and the pressure `p` are a static equilibrium.
-/
structure IsStaticEquilibrium (𝓕 : FreeSpace) (B J : Space → EuclideanSpace ℝ (Fin 3))
    (p : Space → ℝ) : Prop where
  /-- The magnetic field has no divergence. -/
  div_eq_zero : ∀ x, (∇ ⬝ B) x = 0
  /-- Ampère's law without displacement current. -/
  ampere : ∀ x, (∇ ⨯ B) x = 𝓕.μ₀ • J x
  /-- The magnetic force balances the pressure gradient. -/
  force_balance : ∀ x, J x ⨯ₑ₃ B x = (∇ p) x

namespace IsStaticEquilibrium

variable {𝓕 : FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}

/-- The pressure gradient is perpendicular to the magnetic field. -/
lemma inner_magneticField_grad (h : IsStaticEquilibrium 𝓕 B J p) (x : Space) :
    ⟪B x, (∇ p) x⟫_ℝ = 0 := by
  rw [← h.force_balance, real_inner_comm, inner_cross_right_self]

/-- The pressure gradient is perpendicular to the current density. -/
lemma inner_currentDensity_grad (h : IsStaticEquilibrium 𝓕 B J p) (x : Space) :
    ⟪J x, (∇ p) x⟫_ℝ = 0 := by
  rw [← h.force_balance, real_inner_comm, inner_cross_left_self]

/-- The force balance in terms of the magnetic field, `(∇ ⨯ B) ⨯ B = μ₀ ∇p`. -/
lemma curl_cross_eq (h : IsStaticEquilibrium 𝓕 B J p) (x : Space) :
    (∇ ⨯ B) x ⨯ₑ₃ B x = 𝓕.μ₀ • (∇ p) x := by
  rw [h.ampere, cross_smul_left, h.force_balance]

end IsStaticEquilibrium

end Plasma
