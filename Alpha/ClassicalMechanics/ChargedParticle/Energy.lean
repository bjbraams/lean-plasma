/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Energy
/-!

# The bound on the speed in a static electric potential

The energy of a charged particle bounds its speed if the potential energy has a lower bound.

## i. Overview

In a magnetic field and a static electric potential the sum of the kinetic and the potential energy
is constant. If the potential energy is at least `U` everywhere, the kinetic energy is at most the
energy less `U`, which bounds the speed at all times. This adds to the results on the energy in
`PhyslibAlpha.ClassicalMechanics.ChargedParticle.Energy`.

## ii. Key results

- `ChargedParticle.IsSolution.norm_velocity_le` : The bound on the speed.

## iii. Table of contents

- A. The bound on the speed

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.9.1,
  equation (3.9.6) on page 66, for the energy in static fields.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism

namespace ChargedParticle.IsSolution

variable {S : ChargedParticle} {B : MagneticField} {φ : Space → ℝ} {x : Time → Space}

/-!

## A. The bound on the speed

-/

/-- In a static electric potential the speed is bounded by the energy if the potential energy has
the lower bound `U`. -/
lemma norm_velocity_le (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : S.IsSolution (fun _ => -∇ φ) B x) {U : ℝ}
    (hU : ∀ x, U ≤ S.charge * φ x) (t₀ t : Time) :
    ‖∂ₜᵥ x t‖ ≤ √(2 * (S.kineticEnergy (∂ₜᵥ x t₀) + S.charge * φ (x t₀) - U) / S.mass) := by
  have hm := S.mass_pos
  have h1 := h.energy_conserved hφ t t₀
  have h2 := hU (x t)
  rw [energy, energy, kineticEnergy, potentialEnergy, potentialEnergy] at h1
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hm]
  linarith

end ChargedParticle.IsSolution

end ClassicalMechanics
