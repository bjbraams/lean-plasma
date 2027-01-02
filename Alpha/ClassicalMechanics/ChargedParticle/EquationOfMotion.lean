/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.EquationOfMotion
/-!

# The equation of motion as mass times acceleration

The product of the mass and the acceleration is the Lorentz force.

## i. Overview

`PhyslibAlpha.ClassicalMechanics.ChargedParticle.EquationOfMotion` states the equation of motion of
a charged particle with the momentum and gives the acceleration. This module adds the form
`m dv/dt = q (E + v ⨯ B)`.

## ii. Key results

- `ChargedParticle.IsSolution.mass_smul_deriv_derivVec` : Mass times acceleration is the Lorentz
  force.

## iii. Table of contents

- A. Mass times acceleration

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

open Time Electromagnetism

namespace ChargedParticle

/-!

## A. Mass times acceleration

-/

/-- Along a solution of the equation of motion the product of the mass and the acceleration is the
Lorentz force. -/
lemma IsSolution.mass_smul_deriv_derivVec {S : ChargedParticle} {E : ElectricField}
    {B : MagneticField} {x : Time → Space} (h : S.IsSolution E B x) (t : Time) :
    S.mass • ∂ₜ (∂ₜᵥ x) t = S.lorentzForce E B t (x t) (∂ₜᵥ x t) := by
  rw [← h.equationOfMotion, S.deriv_momentum h.differentiable_velocity]

end ChargedParticle

end ClassicalMechanics
