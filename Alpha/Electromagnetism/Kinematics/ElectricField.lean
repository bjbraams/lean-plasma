/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Kinematics.ElectricField
import Physlib.Electromagnetism.Kinematics.VectorPotential
/-!

# The electric field of static potentials

The electric field `-∇ φ` of a static scalar potential and a static vector potential.

## i. Overview

Static potentials `φ` and `A` give the static electric field `E = -∇ φ`, because the vector
potential does not change in time. Current Physlib states this as
`ElectromagneticPotential.ofStaticPotentials_electricField`, which the pinned version lacks. This
module is a copy of that lemma with the same name. It is to be deleted when the pinned Physlib
contains it.

## ii. Key results

- `Electromagnetism.ElectromagneticPotential.ofStaticPotentials_electricField` : The electric field
  of static potentials.

## iii. Table of contents

- A. Static potentials

## iv. References

* None.
-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

open Space

/-!

## A. Static potentials

-/

/-- Static potentials `φ` and `A` produce the static electric field `E = -∇φ`. -/
@[simp]
lemma ofStaticPotentials_electricField {d} (c : SpeedOfLight) (φ : Space d → ℝ)
    (A : Space d → EuclideanSpace ℝ (Fin d)) :
    (ofStaticPotentials c φ A).electricField c = fun _ x => - ∇ φ x := by
  funext t x
  rw [electricField_eq, ofStaticPotentials_scalarPotential, ofStaticPotentials_vectorPotential]
  simp

end ElectromagneticPotential

end Electromagnetism
