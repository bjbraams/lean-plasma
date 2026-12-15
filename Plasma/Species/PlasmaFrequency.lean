/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Plasma.Species.ThermalSpeed
/-!

# The plasma frequency and the characteristic lengths of a plasma

## i. Overview

The electrons of a plasma that are displaced from a neutralizing background oscillate at the plasma
frequency `√(n q² / (ε₀ m))`. Together with the thermal speed and the speed of light this frequency
determines the Debye length, over which charges are screened, and the inertial length or skin
depth, over which electromagnetic fields are screened. This module defines these quantities for one
species of number density `n` and proves the relations between them.

The plasma beta of a species is the ratio of its pressure to the magnetic pressure `B² / (2 μ₀)`.

## ii. Key results

- `Plasma.Species.plasmaFrequency` : The plasma frequency.
- `Plasma.Species.debyeLength` : The Debye length.
- `Plasma.Species.inertialLength` : The inertial length `c / ω_p`.
- `Plasma.plasmaBeta` : The ratio of pressure to magnetic pressure.
- `Plasma.Species.debyeLength_mul_plasmaFrequency` : The product of the Debye length and the plasma
  frequency is the root mean square thermal speed.
- `Plasma.Species.thermalGyroradius_div_inertialLength_sq` : The squared ratio of the thermal
  gyroradius to the inertial length is the plasma beta.

## iii. Table of contents

- A. The plasma frequency
- B. The Debye length
- C. The inertial length
- D. The plasma beta

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the
  characteristic parameters of a plasma. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace Plasma

open Electromagnetism

namespace Species

variable (s : Species) (𝓕 : FreeSpace) (kB : BoltzmannConstant) (T : Temperature) {n B : ℝ}

/-!

## A. The plasma frequency

-/

/-- The plasma frequency `√(n q² / (ε₀ m))` of a species of number density `n`. -/
noncomputable def plasmaFrequency (n : ℝ) : ℝ := √(n * s.charge ^ 2 / (𝓕.ε₀ * s.mass))

/-- The squared plasma frequency is `n q² / (ε₀ m)`. -/
lemma plasmaFrequency_sq (hn : 0 ≤ n) :
    s.plasmaFrequency 𝓕 n ^ 2 = n * s.charge ^ 2 / (𝓕.ε₀ * s.mass) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hn (sq_nonneg _))
    (mul_nonneg 𝓕.ε₀_nonneg s.mass_nonneg))

/-- The plasma frequency of a charged species of positive density is positive. -/
lemma plasmaFrequency_pos (hq : s.charge ≠ 0) (hn : 0 < n) : 0 < s.plasmaFrequency 𝓕 n :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hn (by positivity))
    (mul_pos 𝓕.ε₀_pos s.mass_pos))

/-- The plasma frequency does not depend on the sign of the charge. -/
@[simp]
lemma plasmaFrequency_conjugate (n : ℝ) :
    s.conjugate.plasmaFrequency 𝓕 n = s.plasmaFrequency 𝓕 n := by
  simp [plasmaFrequency]

/-!

## B. The Debye length

-/

/-- The Debye length `√(ε₀ k_B T / (n q²))` of a species of number density `n` at
temperature `T`. -/
noncomputable def debyeLength (n : ℝ) : ℝ := √(𝓕.ε₀ * (kB * T) / (n * s.charge ^ 2))

/-- A thermal particle travels a Debye length, up to a factor of order one, in the inverse plasma
frequency. -/
lemma debyeLength_mul_plasmaFrequency (hq : s.charge ≠ 0) (hn : 0 < n) :
    s.debyeLength 𝓕 kB T n * s.plasmaFrequency 𝓕 n = s.thermalSpeedRMS kB T := by
  have hT : 0 ≤ (kB : ℝ) * T := mul_nonneg kB.val_nonneg T.val.2
  have hε := 𝓕.ε₀_pos
  rw [debyeLength, plasmaFrequency, thermalSpeedRMS, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [s.mass_ne_zero]

/-!

## C. The inertial length

-/

/-- The inertial length or skin depth `c / ω_p` of a species of number density `n`. -/
noncomputable def inertialLength (n : ℝ) : ℝ := 𝓕.c / s.plasmaFrequency 𝓕 n

/-- The squared inertial length is `m / (μ₀ n q²)`. -/
lemma inertialLength_sq (hn : 0 ≤ n) :
    s.inertialLength 𝓕 n ^ 2 = s.mass / (𝓕.μ₀ * (n * s.charge ^ 2)) := by
  rw [inertialLength, div_pow, plasmaFrequency_sq _ _ hn, FreeSpace.c_sq, one_div,
    div_div_eq_mul_div, inv_mul_eq_div, mul_div_mul_left _ _ 𝓕.ε₀_ne_zero, div_div]

end Species

/-!

## D. The plasma beta

-/

/-- The plasma beta `2 μ₀ p / B²`, the ratio of the pressure `p` to the magnetic pressure in a
field of strength `B`. -/
noncomputable def plasmaBeta (𝓕 : FreeSpace) (p B : ℝ) : ℝ := 2 * 𝓕.μ₀ * p / B ^ 2

/-- The plasma beta is the pressure divided by the magnetic pressure `B² / (2 μ₀)`. -/
lemma plasmaBeta_eq_div_magneticPressure (𝓕 : FreeSpace) (p B : ℝ) :
    plasmaBeta 𝓕 p B = p / (B ^ 2 / (2 * 𝓕.μ₀)) := by
  rw [plasmaBeta, div_div_eq_mul_div, mul_comm p]

namespace Species

variable (s : Species) (𝓕 : FreeSpace) (kB : BoltzmannConstant) (T : Temperature) {n B : ℝ}

/-- The squared ratio of the thermal gyroradius to the inertial length is the plasma beta formed
with the pressure `n k_B T` of the species. -/
lemma thermalGyroradius_div_inertialLength_sq (hq : s.charge ≠ 0) (hn : 0 < n) :
    (s.thermalGyroradius kB T B / s.inertialLength 𝓕 n) ^ 2 =
      plasmaBeta 𝓕 (n * (kB * T)) B := by
  have hμ := 𝓕.μ₀_ne_zero
  have hm := s.mass_ne_zero
  rw [div_pow, thermalGyroradius_sq, inertialLength_sq _ _ hn.le, plasmaBeta]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · field_simp

end Species

end Plasma
