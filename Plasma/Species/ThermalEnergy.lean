/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Units.WithDim.Energy
public import Plasma.Species.ThermalSpeed
/-!

# Temperature in energy units

The conversion between temperatures and energies in electron volts.

## i. Overview

In plasma physics the symbol `T` often stands for the energy `k_B T`, and its value is quoted in
electron volts. The formal development uses absolute temperature and displays the Boltzmann
constant. This module converts an energy into the temperature at which it equals `k_B T`, and gives
the size of one electron volt in kelvin.

## ii. Key results

- `Plasma.temperatureOfEnergy` : The temperature at which `k_B T` equals a given energy.
- `Plasma.electronVolt_temperature_bounds` : One electron volt corresponds to a temperature between
  11604 and 11605 kelvin.

## iii. Table of contents

- A. The temperature of an energy
- B. The thermal speed in energy units
- C. The electron volt

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 15, for the temperature
  associated with one electron volt. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

/-!

## A. The temperature of an energy

-/

/-- The temperature at which `k_B T` equals the energy `W`, which must not be negative. -/
noncomputable def temperatureOfEnergy (kB : BoltzmannConstant) (W : ℝ) (hW : 0 ≤ W) :
    Temperature := Temperature.ofRealNonneg (W / kB) (div_nonneg hW kB.val_nonneg)

/-- The value of the temperature of an energy. -/
lemma temperatureOfEnergy_coe (kB : BoltzmannConstant) {W : ℝ} (hW : 0 ≤ W) :
    (temperatureOfEnergy kB W hW : ℝ) = W / kB := rfl

/-- The product of the Boltzmann constant and the temperature of an energy is that energy. -/
@[simp]
lemma kB_mul_temperatureOfEnergy (kB : BoltzmannConstant) {W : ℝ} (hW : 0 ≤ W) :
    kB * (temperatureOfEnergy kB W hW : ℝ) = W := by
  rw [temperatureOfEnergy_coe, mul_div_cancel₀ _ kB.val_pos.ne']

/-- The temperature of a positive energy is positive. -/
lemma temperatureOfEnergy_pos (kB : BoltzmannConstant) {W : ℝ} (hW : 0 < W) :
    0 < (temperatureOfEnergy kB W hW.le : ℝ) := div_pos hW kB.val_pos

/-- Every temperature is the temperature of its thermal energy `k_B T`. -/
lemma temperatureOfEnergy_kB_mul (kB : BoltzmannConstant) (T : Temperature) :
    (temperatureOfEnergy kB (kB * T) (mul_nonneg kB.val_nonneg T.val.2) : ℝ) = T := by
  rw [temperatureOfEnergy_coe, mul_div_cancel_left₀ _ kB.val_pos.ne']

/-!

## B. The thermal speed in energy units

-/

/-- The squared thermal speed at the temperature of the energy `W` is `2 W / m`. -/
lemma Species.thermalSpeed_temperatureOfEnergy_sq (s : Species) (kB : BoltzmannConstant) {W : ℝ}
    (hW : 0 ≤ W) : s.thermalSpeed kB (temperatureOfEnergy kB W hW) ^ 2 = 2 * W / s.mass := by
  rw [thermalSpeed_sq, mul_assoc, kB_mul_temperatureOfEnergy]

/-!

## C. The electron volt

-/

open LTMCTUnitChoices

/-- The value of one electron volt in joule. -/
noncomputable def electronVoltSI : ℝ := (DimEnergy.electronVolt.1 SI).val

/-- One electron volt is `1.602176634 × 10⁻¹⁹` joule. -/
lemma electronVoltSI_eq : electronVoltSI = 1.602176634e-19 :=
  congrArg WithDim.val (CarriesDimension.toDimensionful_apply_self SI _)

/-- One electron volt is not negative. -/
lemma electronVoltSI_nonneg : 0 ≤ electronVoltSI := by
  rw [electronVoltSI_eq]
  norm_num

/-- In SI units the energy of one electron volt is `k_B T` at a temperature between 11604 and 11605
kelvin. -/
lemma electronVolt_temperature_bounds :
    11604 < (temperatureOfEnergy (boltzmannConstant SI) electronVoltSI electronVoltSI_nonneg : ℝ) ∧
      (temperatureOfEnergy (boltzmannConstant SI) electronVoltSI electronVoltSI_nonneg : ℝ) <
        11605 := by
  have hk : ((boltzmannConstant SI).val : ℝ) = 1.380649e-23 := by rw [boltzmannConstant_in_SI]
  rw [temperatureOfEnergy_coe, hk, electronVoltSI_eq]
  constructor <;> norm_num

end Plasma
