/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Units.WithDim.Energy
/-!

# The electron volt in SI units

The value of one electron volt in joule.

## i. Overview

Plasma physics quotes energies and temperatures in electron volts. Physlib defines the electron
volt `DimEnergy.electronVolt` as a dimensionful energy. This module gives its value in the SI
system of units as a real number, the energy in joule.

## ii. Key results

- `DimEnergy.electronVoltSI` : The value of one electron volt in joule.
- `DimEnergy.electronVoltSI_eq` : One electron volt is `1.602176634 × 10⁻¹⁹` joule.

## iii. Table of contents

- A. The electron volt in joule

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 15, for the value of
  one electron volt. [ref: beresnyak_2023]
-/

@[expose] public section

namespace DimEnergy

open LTMCTUnitChoices

/-!

## A. The electron volt in joule

-/

/-- The value of one electron volt in joule. -/
noncomputable def electronVoltSI : ℝ := (electronVolt.1 SI).val

/-- One electron volt is `1.602176634 × 10⁻¹⁹` joule. -/
lemma electronVoltSI_eq : electronVoltSI = 1.602176634e-19 :=
  congrArg WithDim.val (CarriesDimension.toDimensionful_apply_self SI _)

/-- One electron volt is not negative. -/
lemma electronVoltSI_nonneg : 0 ≤ electronVoltSI := by
  rw [electronVoltSI_eq]
  norm_num

end DimEnergy
