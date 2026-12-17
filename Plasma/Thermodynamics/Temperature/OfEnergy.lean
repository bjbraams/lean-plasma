/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
public import Plasma.Units.WithDim.Energy
/-!

# Temperature in energy units

The conversion between temperatures and energies, and the temperature of one electron volt.

## i. Overview

In plasma physics the symbol `T` often stands for the energy `k_B T`, and its value is quoted in
electron volts. The formal development uses absolute temperature and displays the Boltzmann
constant. This module converts an energy into the temperature at which it equals `k_B T`, and gives
the size of one electron volt in kelvin.

## ii. Key results

- `Temperature.ofEnergy` : The temperature at which `k_B T` equals a given energy.
- `Temperature.ofEnergy_electronVolt_bounds` : One electron volt corresponds to a temperature
  between 11604 and 11605 kelvin.

## iii. Table of contents

- A. The temperature of an energy
- B. The temperature of one electron volt

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 15, for the temperature
  associated with one electron volt. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Temperature

/-!

## A. The temperature of an energy

-/

/-- The temperature at which `k_B T` equals the energy `W`, which must not be negative. -/
noncomputable def ofEnergy (kB : BoltzmannConstant) (W : ℝ) (hW : 0 ≤ W) : Temperature :=
  ofRealNonneg (W / kB) (div_nonneg hW kB.val_nonneg)

/-- The value of the temperature of an energy. -/
lemma ofEnergy_coe (kB : BoltzmannConstant) {W : ℝ} (hW : 0 ≤ W) :
    (ofEnergy kB W hW : ℝ) = W / kB := rfl

/-- The product of the Boltzmann constant and the temperature of an energy is that energy. -/
@[simp]
lemma kB_mul_ofEnergy (kB : BoltzmannConstant) {W : ℝ} (hW : 0 ≤ W) :
    kB * (ofEnergy kB W hW : ℝ) = W := by
  rw [ofEnergy_coe, mul_div_cancel₀ _ kB.val_pos.ne']

/-- The temperature of a positive energy is positive. -/
lemma ofEnergy_pos (kB : BoltzmannConstant) {W : ℝ} (hW : 0 < W) :
    0 < (ofEnergy kB W hW.le : ℝ) := div_pos hW kB.val_pos

/-- Every temperature is the temperature of its thermal energy `k_B T`. -/
lemma ofEnergy_kB_mul (kB : BoltzmannConstant) (T : Temperature) :
    (ofEnergy kB (kB * T) (mul_nonneg kB.val_nonneg T.val.2) : ℝ) = T := by
  rw [ofEnergy_coe, mul_div_cancel_left₀ _ kB.val_pos.ne']

/-!

## B. The temperature of one electron volt

-/

open LTMCTUnitChoices DimEnergy

/-- In SI units the energy of one electron volt is `k_B T` at a temperature between 11604 and 11605
kelvin. -/
lemma ofEnergy_electronVolt_bounds :
    11604 < (ofEnergy (boltzmannConstant SI) electronVoltSI electronVoltSI_nonneg : ℝ) ∧
      (ofEnergy (boltzmannConstant SI) electronVoltSI electronVoltSI_nonneg : ℝ) < 11605 := by
  have hk : ((boltzmannConstant SI).val : ℝ) = 1.380649e-23 := by rw [boltzmannConstant_in_SI]
  rw [ofEnergy_coe, hk, electronVoltSI_eq]
  constructor <;> norm_num

end Temperature
