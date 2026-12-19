/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.Gyrofrequency
public import Alpha.KineticTheory.ThermalSpeed
public import Alpha.ClassicalMechanics.ChargedParticle.Basic
/-!

# The thermal gyroradius of a plasma species

The gyroradius of a particle that moves across the magnetic field at the thermal speed.

## i. Overview

A charged particle with the speed `v⊥` across a uniform magnetic field `B` gyrates on a circle of
radius `v⊥ / |Ω|`, where `Ω = q B / m` is the gyrofrequency. At the thermal speed
`v_T = √(2 k_B T / m)` this is the thermal gyroradius `√(2 m k_B T) / |q B|`, the length scale of
the gyration of the particles of a species at the temperature `T`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.thermalGyroradius` : The gyroradius at the thermal speed.
- `ClassicalMechanics.ChargedParticle.thermalGyroradius_sq` : Its square is `2 m k_B T / (q B)²`.

## iii. Table of contents

- A. The thermal gyroradius

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.1,
  pages 22 to 25, for the gyroradius. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle KineticTheory

namespace ClassicalMechanics.ChargedParticle

variable (s : ChargedParticle) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The thermal gyroradius

-/

/-- The gyroradius of a particle whose perpendicular speed is the thermal speed. -/
noncomputable def thermalGyroradius (B : ℝ) : ℝ := s.gyroradius B (thermalSpeed s.mass kB T)

/-- The squared thermal gyroradius is `2 m k_B T / (q B)²`. -/
lemma thermalGyroradius_sq (B : ℝ) :
    s.thermalGyroradius kB T B ^ 2 = 2 * s.mass * (kB * T) / (s.charge * B) ^ 2 := by
  rw [thermalGyroradius, gyroradius, div_pow, sq_abs, thermalSpeed_sq s.mass_pos, gyrofrequency]
  field_simp [s.mass_ne_zero]

end ClassicalMechanics.ChargedParticle
