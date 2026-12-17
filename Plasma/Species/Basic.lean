/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ClassicalMechanics.ChargedParticle.Basic
/-!

# Plasma species

The mass and the charge of the particles of a plasma species.

## i. Overview

A plasma consists of several species of charged particles, for example electrons, deuterons and
tritons. A species is specified here by the mass and the charge of one particle, so it is the same
object as a charged particle, `ClassicalMechanics.ChargedParticle`. The density and the temperature
describe the state of the plasma and are supplied separately where needed.

The charge carries its sign, so that electrons have negative charge. Neutral particles are allowed.
Results that require a nonzero charge state this as a hypothesis.

The name `Plasma.Species` is an abbreviation. The mechanics of a single particle, among them the
Lorentz force, the equation of motion and the charge conjugate, is stated for
`ClassicalMechanics.ChargedParticle` and applies to a species directly. The properties of a species
in a plasma, such as the thermal speed and the plasma frequency, are declared in the namespace
`Plasma.Species`.

## ii. Key results

- `Plasma.Species` : A species of particles, given by mass and charge.

## iii. Table of contents

- A. The definition of a species

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

/-!

## A. The definition of a species

-/

/-- A species of particles in a plasma, given by the mass and the signed charge of one particle in a
coherent system of units. It is a charged particle, `ClassicalMechanics.ChargedParticle`. -/
abbrev Species := ClassicalMechanics.ChargedParticle

end Plasma
