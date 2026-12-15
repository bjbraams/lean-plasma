/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Plasma.Species.Basic
/-!

# The gyrofrequency of a plasma species

## i. Overview

A particle of charge `q` and mass `m` in a uniform magnetic field of strength `B` rotates about the
field with angular frequency `q B / m`. The gyrofrequency defined here carries the sign of the
charge. The rotation takes place through the angle `-Ω t` about the direction of the magnetic
field, so that positive particles rotate clockwise when the field points towards the observer.
This is proved in `Plasma.ParticleMotion.UniformField`.

## ii. Key results

- `Plasma.Species.gyrofrequency` : The signed gyrofrequency `q B / m`.
- `Plasma.Species.gyroperiod` : The period `2 π / |Ω|`.
- `Plasma.Species.gyroradius` : The radius `v / |Ω|` of the orbit at perpendicular speed `v`.

## iii. Table of contents

- A. The gyrofrequency
- B. The gyroperiod
- C. The gyroradius

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on particle
  motion in uniform fields. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace Plasma

namespace Species

variable (s : Species)

/-!

## A. The gyrofrequency

-/

/-- The gyrofrequency `q B / m` of a species in a magnetic field of strength `B`. It has the sign
of the charge when `B` is positive. -/
noncomputable def gyrofrequency (B : ℝ) : ℝ := s.charge * B / s.mass

/-- The gyrofrequency is `q B / m`. -/
lemma gyrofrequency_eq (B : ℝ) : s.gyrofrequency B = s.charge * B / s.mass := rfl

/-- The gyrofrequency vanishes without a magnetic field. -/
@[simp]
lemma gyrofrequency_zero : s.gyrofrequency 0 = 0 := by simp [gyrofrequency]

/-- The gyrofrequency changes sign with the magnetic field. -/
@[simp]
lemma gyrofrequency_neg (B : ℝ) : s.gyrofrequency (-B) = -s.gyrofrequency B := by
  simp [gyrofrequency, neg_div]

/-- The gyrofrequency changes sign with the charge. -/
@[simp]
lemma gyrofrequency_conjugate (B : ℝ) : s.conjugate.gyrofrequency B = -s.gyrofrequency B := by
  simp [gyrofrequency, neg_div]

/-- A charged particle in a nonzero magnetic field has a nonzero gyrofrequency. -/
lemma gyrofrequency_ne_zero {B : ℝ} (hq : s.charge ≠ 0) (hB : B ≠ 0) :
    s.gyrofrequency B ≠ 0 :=
  div_ne_zero (mul_ne_zero hq hB) s.mass_ne_zero

/-- The gyrofrequency of a positive charge is positive if `B` is positive. -/
lemma gyrofrequency_pos {B : ℝ} (hq : 0 < s.charge) (hB : 0 < B) : 0 < s.gyrofrequency B :=
  div_pos (mul_pos hq hB) s.mass_pos

/-- The gyrofrequency of a negative charge is negative if `B` is positive. -/
lemma gyrofrequency_neg_of_charge_neg {B : ℝ} (hq : s.charge < 0) (hB : 0 < B) :
    s.gyrofrequency B < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq hB) s.mass_pos

/-- The product of mass and gyrofrequency is `q B`. -/
lemma mass_mul_gyrofrequency (B : ℝ) : s.mass * s.gyrofrequency B = s.charge * B := by
  rw [gyrofrequency, mul_div_cancel₀ _ s.mass_ne_zero]

/-!

## B. The gyroperiod

-/

/-- The period `2 π / |Ω|` of the rotation about a magnetic field of strength `B`. -/
noncomputable def gyroperiod (B : ℝ) : ℝ := 2 * Real.pi / |s.gyrofrequency B|

/-- The gyroperiod of a charged particle in a nonzero magnetic field is positive. -/
lemma gyroperiod_pos {B : ℝ} (hq : s.charge ≠ 0) (hB : B ≠ 0) : 0 < s.gyroperiod B :=
  div_pos (by positivity) (abs_pos.mpr (s.gyrofrequency_ne_zero hq hB))

/-!

## C. The gyroradius

-/

/-- The gyroradius `v / |Ω|` of a particle with speed `v` perpendicular to a magnetic field of
strength `B`. -/
noncomputable def gyroradius (B v : ℝ) : ℝ := v / |s.gyrofrequency B|

/-- The gyroradius is not negative. -/
lemma gyroradius_nonneg (B : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ s.gyroradius B v :=
  div_nonneg hv (abs_nonneg _)

/-- The gyroradius in terms of the perpendicular momentum `m v`. -/
lemma gyroradius_eq_momentum_div (B v : ℝ) :
    s.gyroradius B v = s.mass * v / (|s.charge| * |B|) := by
  rw [gyroradius, gyrofrequency, abs_div, abs_mul, abs_of_pos s.mass_pos, div_div_eq_mul_div,
    mul_comm v]

end Species

end Plasma
