/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# Plasma species

The mass and the charge of the particles of a plasma species.

## i. Overview

A plasma consists of several species of charged particles, for example electrons, deuterons and
tritons. A species is specified here by the mass and the charge of one particle. The density and
the temperature describe the state of the plasma and are supplied separately where needed.

The charge carries its sign, so that electrons have negative charge. Neutral particles are allowed.
Results that require a nonzero charge state this as a hypothesis.

A species has no position or velocity. It also describes a single particle, whose motion is a path
in space that satisfies Newton's equation. Mass and charge are real numbers in a coherent system of
units, and the results on electric and magnetic forces use the SI form of the equations.

## ii. Key results

- `Plasma.Species` : A species of particles, given by mass and charge.
- `Plasma.Species.chargeConjugate` : The species with the same mass and the opposite charge.

## iii. Table of contents

- A. The definition of a species
- B. Reversal of the charge

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

/-!

## A. The definition of a species

-/

/-- A species of particles in a plasma, given by the mass and the signed charge of one particle
in a coherent system of units. It also describes a single particle of this kind. -/
@[ext]
structure Species where
  /-- The mass of one particle. -/
  mass : ℝ
  /-- The charge of one particle, including its sign. -/
  charge : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass

namespace Species

variable (s : Species)

/-- The mass of a particle is not zero. -/
@[simp]
lemma mass_ne_zero : s.mass ≠ 0 := s.mass_pos.ne'

/-- The mass of a particle is not negative. -/
@[simp]
lemma mass_nonneg : 0 ≤ s.mass := s.mass_pos.le

/-!

## B. Reversal of the charge

-/

/-- The species with the same mass and the opposite charge. The charge conjugate of the electron has
the mass and the charge of the positron. -/
def chargeConjugate : Species where
  mass := s.mass
  charge := -s.charge
  mass_pos := s.mass_pos

/-- Reversal of the charge does not change the mass. -/
@[simp]
lemma chargeConjugate_mass : s.chargeConjugate.mass = s.mass := rfl

/-- The charge of the conjugate species is the opposite charge. -/
@[simp]
lemma chargeConjugate_charge : s.chargeConjugate.charge = -s.charge := rfl

/-- Reversal of the charge twice gives the original species. -/
@[simp]
lemma chargeConjugate_chargeConjugate : s.chargeConjugate.chargeConjugate = s := by
  ext <;> simp

end Species

end Plasma
