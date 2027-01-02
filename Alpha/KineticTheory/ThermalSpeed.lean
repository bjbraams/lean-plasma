/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.ThermalSpeed
public import PhyslibAlpha.Thermodynamics.Temperature.OfEnergy
/-!

# The thermal speed in energy units

The thermal speed at the temperature of a given energy.

## i. Overview

In plasma physics a temperature is usually given as the energy `W = k_B T`. This module expresses
the thermal speed by this energy.

## ii. Key results

- `KineticTheory.thermalSpeed_ofEnergy_sq` : The squared thermal speed is `2 W / m`.

## iii. Table of contents

- A. The thermal speed in energy units

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 29.
  [ref: beresnyak_2023]
-/

@[expose] public section

namespace KineticTheory

variable {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
include hm

/-!

## A. The thermal speed in energy units

-/

/-- The squared thermal speed at the temperature of the energy `W` is `2 W / m`. -/
lemma thermalSpeed_ofEnergy_sq {W : ℝ} (hW : 0 ≤ W) :
    thermalSpeed m kB (Temperature.ofEnergy kB W hW) ^ 2 = 2 * W / m := by
  rw [thermalSpeed_sq hm, mul_assoc, Temperature.kB_mul_ofEnergy]

end KineticTheory
