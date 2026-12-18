/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
public import Plasma.Thermodynamics.Temperature.OfEnergy
/-!

# The thermal speed

The most probable speed and the root mean square velocity component of particles of mass `m` at
the temperature `T`.

## i. Overview

The thermal speed used here is `√(2 k_B T / m)`. It is the most probable speed of a Maxwellian
distribution, and its square is the squared velocity scale in the exponent. Another common
convention omits the factor two. Temperature is absolute temperature and the Boltzmann constant is
an explicit argument, as elsewhere in Physlib.

The mass `m` is a real number. The definitions make sense for every `m`, and the lemmas assume
`0 < m` where they need it.

## ii. Key results

- `Plasma.KineticTheory.thermalSpeed` : The thermal speed `√(2 k_B T / m)`.
- `Plasma.KineticTheory.mass_mul_thermalSpeed_sq_div_two` : The kinetic energy at the thermal speed
  is `k_B T`.
- `Plasma.KineticTheory.rmsVelocityComponent` : The root mean square `√(k_B T / m)` of one
  component of the velocity.
- `Plasma.KineticTheory.thermalSpeed_ofEnergy_sq` : The squared thermal speed at the temperature
  of an energy `W` is `2 W / m`.

## iii. Table of contents

- A. The thermal speed
- B. The convention without the factor two
- C. The thermal speed in energy units

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 29](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=30),
  which is page 30 of the PDF. The thermal velocity there is the speed `√(k_B T / m)`, called
  `rmsVelocityComponent` here. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

namespace KineticTheory

variable (m : ℝ) (hm : 0 < m) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The thermal speed

-/

/-- The thermal speed `v_T = √(2 k_B T / m)` of particles of mass `m` at the temperature `T`. It
is the most probable speed in a Maxwellian distribution. -/
noncomputable def thermalSpeed : ℝ := √(2 * kB * T / m)

/-- The thermal speed is not negative. -/
lemma thermalSpeed_nonneg : 0 ≤ thermalSpeed m kB T := Real.sqrt_nonneg _

section Positive

variable {m}
include hm

/-- The squared thermal speed is `2 k_B T / m`. -/
lemma thermalSpeed_sq : thermalSpeed m kB T ^ 2 = 2 * kB * T / m :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg zero_le_two kB.val_nonneg) T.val.2) hm.le)

/-- The thermal speed at positive temperature is positive. -/
lemma thermalSpeed_pos (hT : 0 < (T : ℝ)) : 0 < thermalSpeed m kB T :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos two_pos kB.val_pos) hT) hm)

/-- The kinetic energy `m v_T² / 2` of a particle of mass `m` at the thermal speed `v_T` is
`k_B T`. -/
lemma mass_mul_thermalSpeed_sq_div_two : m * thermalSpeed m kB T ^ 2 / 2 = kB * T := by
  rw [thermalSpeed_sq hm]
  field_simp [hm.ne']

end Positive

/-!

## B. The convention without the factor two

-/

/-- The root mean square `√(k_B T / m)` of one component of the velocity in a Maxwellian
distribution of particles of mass `m` at the temperature `T`. -/
noncomputable def rmsVelocityComponent : ℝ := √(kB * T / m)

/-- The two conventions for the thermal speed differ by a factor `√2`. -/
lemma thermalSpeed_eq_sqrt_two_mul :
    thermalSpeed m kB T = √2 * rmsVelocityComponent m kB T := by
  rw [thermalSpeed, rmsVelocityComponent, ← Real.sqrt_mul zero_le_two]
  congr 1
  ring

/-!

## C. The thermal speed in energy units

-/

variable {m}
include hm

/-- The squared thermal speed at the temperature of the energy `W` is `2 W / m`. -/
lemma thermalSpeed_ofEnergy_sq {W : ℝ} (hW : 0 ≤ W) :
    thermalSpeed m kB (Temperature.ofEnergy kB W hW) ^ 2 = 2 * W / m := by
  rw [thermalSpeed_sq hm, mul_assoc, Temperature.kB_mul_ofEnergy]

end KineticTheory

end Plasma
