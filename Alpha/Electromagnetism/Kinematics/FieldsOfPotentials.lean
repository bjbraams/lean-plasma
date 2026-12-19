/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
/-!

# The fields of a scalar and a vector potential

The electric and the magnetic field in terms of the potentials in three dimensions.

## i. Overview

The electric and magnetic fields are given by potentials as `E = -∇ φ - ∂A/∂t` and `B = ∇ ⨯ A`. The
definitions do not contain the speed of light. They agree with the fields of the electromagnetic
potential of Physlib that has the components `φ` and `A`.

## ii. Key results

- `Electromagnetism.electricFieldOfPotentials` : The electric field.
- `Electromagnetism.magneticFieldOfPotential` : The magnetic field.
- `Electromagnetism.ofPotentials_electricField_eq`,
  `Electromagnetism.ofPotentials_magneticField_eq` : The agreement with Physlib.

## iii. Table of contents

- A. Fields from potentials

## iv. References

* None.
-/

@[expose] public section

namespace Electromagnetism

open Time Space

/-!

## A. Fields from potentials

-/

/-- The electric field `-∇ φ - ∂A/∂t` of the scalar potential `φ` and the vector potential `A`. This
is the electric field of the electromagnetic potential of Physlib with these components, see
`Electromagnetism.ofPotentials_electricField_eq`. The speed of light does not occur in it. -/
noncomputable def electricFieldOfPotentials (φ : Time → Space → ℝ)
    (A : Time → Space → EuclideanSpace ℝ (Fin 3)) : ElectricField :=
  fun t x => -(∇ (φ t) x) - ∂ₜ (fun t => A t x) t

/-- The magnetic field `∇ ⨯ A` of the vector potential `A`, see
`Electromagnetism.ofPotentials_magneticField_eq`. -/
noncomputable def magneticFieldOfPotential (A : Time → Space → EuclideanSpace ℝ (Fin 3)) :
    MagneticField := fun t x => (∇ ⨯ (A t)) x

/-- The electric field of the electromagnetic potential with the components `φ` and `A`. -/
lemma ofPotentials_electricField_eq (c : SpeedOfLight) (φ : Time → Space → ℝ)
    (A : Time → Space → EuclideanSpace ℝ (Fin 3)) :
    (ElectromagneticPotential.ofPotentials c φ A).electricField c =
      electricFieldOfPotentials φ A := by
  rw [ElectromagneticPotential.electricField_eq,
    ElectromagneticPotential.ofPotentials_scalarPotential,
    ElectromagneticPotential.ofPotentials_vectorPotential]
  rfl

/-- The magnetic field of the electromagnetic potential with the components `φ` and `A`. -/
lemma ofPotentials_magneticField_eq (c : SpeedOfLight) (φ : Time → Space → ℝ)
    (A : Time → Space → EuclideanSpace ℝ (Fin 3)) :
    (ElectromagneticPotential.ofPotentials c φ A).magneticField c =
      magneticFieldOfPotential A := by
  rw [ElectromagneticPotential.magneticField_eq,
    ElectromagneticPotential.ofPotentials_vectorPotential]
  rfl

end Electromagnetism
