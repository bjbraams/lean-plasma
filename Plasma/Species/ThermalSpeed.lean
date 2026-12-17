/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
public import Plasma.Thermodynamics.Temperature.OfEnergy
public import Plasma.ClassicalMechanics.ChargedParticle.Gyrofrequency
/-!

# The thermal speed of a plasma species

The most probable speed and the root mean square speed at a given temperature.

## i. Overview

The thermal speed used here is `√(2 k_B T / m)`. It is the most probable speed of a Maxwellian
distribution, and its square is the squared velocity scale in the exponent. Another common
convention omits the factor two. Temperature is absolute temperature and the Boltzmann constant is
an explicit argument, as elsewhere in Physlib.

## ii. Key results

- `Plasma.Species.thermalSpeed` : The thermal speed `√(2 k_B T / m)`.
- `Plasma.Species.rmsVelocityComponent` : The root mean square `√(k_B T / m)` of one component of
  the velocity.
- `Plasma.Species.thermalGyroradius` : The gyroradius at the thermal speed.
- `Plasma.Species.thermalSpeed_ofEnergy_sq` : The squared thermal speed at the temperature of an
  energy `W` is `2 W / m`.

## iii. Table of contents

- A. The thermal speed
- B. The convention without the factor two
- C. The thermal gyroradius
- D. The thermal speed in energy units

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the
  characteristic parameters of a plasma. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 29. The thermal
  velocity there is the speed `√(k_B T / m)`, called `rmsVelocityComponent` here.
  [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

namespace Species

variable (s : Species) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The thermal speed

-/

/-- The thermal speed `√(2 k_B T / m)` of a species at temperature `T`. -/
noncomputable def thermalSpeed : ℝ := √(2 * kB * T / s.mass)

/-- The thermal speed is not negative. -/
lemma thermalSpeed_nonneg : 0 ≤ s.thermalSpeed kB T := Real.sqrt_nonneg _

/-- The squared thermal speed is `2 k_B T / m`. -/
lemma thermalSpeed_sq : s.thermalSpeed kB T ^ 2 = 2 * kB * T / s.mass :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg zero_le_two kB.val_nonneg) T.val.2)
    s.mass_nonneg)

/-- The thermal speed at positive temperature is positive. -/
lemma thermalSpeed_pos (hT : 0 < (T : ℝ)) : 0 < s.thermalSpeed kB T :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos two_pos kB.val_pos) hT) s.mass_pos)

/-- The kinetic energy at the thermal speed is `k_B T`. -/
lemma half_mass_mul_thermalSpeed_sq :
    s.mass * s.thermalSpeed kB T ^ 2 / 2 = kB * T := by
  rw [thermalSpeed_sq]
  field_simp [s.mass_ne_zero]

/-!

## B. The convention without the factor two

-/

/-- The root mean square `√(k_B T / m)` of one component of the velocity in a Maxwellian
distribution of a species at temperature `T`. -/
noncomputable def rmsVelocityComponent : ℝ := √(kB * T / s.mass)

/-- The two conventions for the thermal speed differ by a factor `√2`. -/
lemma thermalSpeed_eq_sqrt_two_mul :
    s.thermalSpeed kB T = √2 * s.rmsVelocityComponent kB T := by
  rw [thermalSpeed, rmsVelocityComponent, ← Real.sqrt_mul zero_le_two]
  congr 1
  ring

/-!

## C. The thermal gyroradius

-/

/-- The gyroradius of a particle whose perpendicular speed is the thermal speed. -/
noncomputable def thermalGyroradius (B : ℝ) : ℝ := s.gyroradius B (s.thermalSpeed kB T)

/-- The squared thermal gyroradius is `2 m k_B T / (q B)²`. -/
lemma thermalGyroradius_sq (B : ℝ) :
    s.thermalGyroradius kB T B ^ 2 = 2 * s.mass * (kB * T) / (s.charge * B) ^ 2 := by
  rw [thermalGyroradius, gyroradius, div_pow, sq_abs, thermalSpeed_sq, gyrofrequency]
  field_simp [s.mass_ne_zero]

/-!

## D. The thermal speed in energy units

-/

/-- The squared thermal speed at the temperature of the energy `W` is `2 W / m`. -/
lemma thermalSpeed_ofEnergy_sq {W : ℝ} (hW : 0 ≤ W) :
    s.thermalSpeed kB (Temperature.ofEnergy kB W hW) ^ 2 = 2 * W / s.mass := by
  rw [thermalSpeed_sq, mul_assoc, Temperature.kB_mul_ofEnergy]

end Species

end Plasma
