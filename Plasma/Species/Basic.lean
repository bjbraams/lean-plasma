/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# Plasma species

## i. Overview

A plasma consists of several species of charged particles, for example electrons, deuterons and
tritons. A species is specified here by the mass and the charge of one particle. The density and
the temperature describe the state of the plasma and are supplied separately where needed.

The charge carries its sign, so that electrons have negative charge. Neutral particles are allowed.
Results that require a nonzero charge state this as a hypothesis.

## ii. Key results

- `Plasma.Species` : A species of particles, given by mass and charge.
- `Plasma.Species.conjugate` : The species with the same mass and the opposite charge.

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
in a chosen but arbitrary system of units. -/
@[ext]
structure Species where
  /-- The mass of one particle. -/
  mass : ℝ
  /-- The charge of one particle, including its sign. -/
  charge : ℝ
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

/-- The species with the same mass and the opposite charge. -/
def conjugate : Species where
  mass := s.mass
  charge := -s.charge
  mass_pos := s.mass_pos

/-- Reversal of the charge does not change the mass. -/
@[simp]
lemma conjugate_mass : s.conjugate.mass = s.mass := rfl

/-- The charge of the conjugate species is the opposite charge. -/
@[simp]
lemma conjugate_charge : s.conjugate.charge = -s.charge := rfl

/-- Reversal of the charge twice gives the original species. -/
@[simp]
lemma conjugate_conjugate : s.conjugate.conjugate = s := by
  ext <;> simp

end Species

end Plasma
