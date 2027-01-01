/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.ThermalGyroradius
public import Alpha.Plasma.InertialLength
/-!

# The plasma beta

The ratio of the plasma pressure to the magnetic pressure.

## i. Overview

The plasma beta is the ratio of the pressure of a plasma to the magnetic pressure `B² / (2 μ₀)`. It
measures how well a magnetic field confines the plasma, and it determines whether the plasma
changes the field appreciably. The pressure `p`, the field strength `B` and the permeability `μ₀`
of the free space `𝓕` are in SI units, and the plasma beta is dimensionless.

## ii. Key results

- `Plasma.plasmaBeta` : The ratio of pressure to magnetic pressure.
- `Plasma.plasmaBeta_eq_div_magneticPressure` : The plasma beta as a quotient of pressures.
- `Plasma.thermalGyroradius_div_inertialLength_sq` : The squared ratio of the thermal gyroradius to
  the inertial length is the plasma beta of a species.

## iii. Table of contents

- A. The definition
- B. The ratio of the gyroradius to the inertial length

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 6.2, equation (6.2.10) on page 196.
  [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 29, for the ratio
  of thermal to magnetic energy in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism

/-!

## A. The definition

-/

/-- The plasma beta `2 μ₀ p / B²`, the ratio of the pressure `p` to the magnetic pressure in a
field of strength `B`. -/
noncomputable def plasmaBeta (𝓕 : FreeSpace) (p B : ℝ) : ℝ := 2 * 𝓕.μ₀ * p / B ^ 2

/-- The plasma beta is the pressure divided by the magnetic pressure `B² / (2 μ₀)`. -/
lemma plasmaBeta_eq_div_magneticPressure (𝓕 : FreeSpace) (p B : ℝ) :
    plasmaBeta 𝓕 p B = p / (B ^ 2 / (2 * 𝓕.μ₀)) := by
  rw [plasmaBeta, div_div_eq_mul_div, mul_comm p]

/-!

## B. The ratio of the gyroradius to the inertial length

-/

/-- The squared ratio of the thermal gyroradius to the inertial length is the plasma beta formed
with the pressure of the species. -/
lemma thermalGyroradius_div_inertialLength_sq (S : PlasmaSpecies) (𝓕 : FreeSpace)
    (kB : BoltzmannConstant) (T : Temperature) {B : ℝ} :
    (S.thermalGyroradius kB T B / S.inertialLength 𝓕) ^ 2 =
      plasmaBeta 𝓕 (S.numberDensity * (kB * T)) B := by
  have hμ := 𝓕.μ₀_ne_zero
  have hm := S.mass_ne_zero
  have hn := S.numberDensity_pos.ne'
  have hq := S.charge_ne_zero
  rw [div_pow, ClassicalMechanics.ChargedParticle.thermalGyroradius_sq, S.inertialLength_sq,
    plasmaBeta]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · field_simp

end Plasma
