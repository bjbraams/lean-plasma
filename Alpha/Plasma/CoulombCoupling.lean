/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DebyeLength
/-!

# The coupling parameter of a plasma

The strength of the Coulomb interaction of neighbouring particles.

## i. Overview

The coupling parameter of a species is the ratio of the Coulomb energy of neighbouring particles to
the thermal energy. In a plasma with weak coupling the particles move almost freely, and collective
effects dominate over collisions. Weak coupling means that a cube with side equal to the Debye
length contains many particles. This module gives the exact relation between the two numbers.

## ii. Key results

- `PlasmaSpecies.debyeNumber` : The number of particles in a Debye cube.
- `PlasmaSpecies.coulombCoupling` : The coupling parameter.
- `PlasmaSpecies.debyeNumber_sq_mul_coupling_cube` : The relation between the two.

## iii. Table of contents

- A. The coupling parameter

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the number
  of particles in a Debye cube. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace PlasmaSpecies

open Electromagnetism

variable (S : PlasmaSpecies) (𝓕 : FreeSpace) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The coupling parameter

-/

/-- The number `n λ_D³` of particles in a cube with side equal to the Debye length. -/
noncomputable def debyeNumber : ℝ := S.numberDensity * S.debyeLength 𝓕 kB T ^ 3

/-- The ratio of the Coulomb energy of two particles at distance `d` to the thermal energy
`k_B T`. -/
noncomputable def coulombCoupling (d : ℝ) : ℝ :=
  S.charge ^ 2 / (4 * Real.pi * 𝓕.ε₀ * d) / (kB * T)

/-- For particles with mean distance `d`, that is at density `1 / d³`, the product of the squared
number of particles in a Debye cube and the cube of `4 π` times the coupling parameter is one. The
number of particles is therefore large if and only if the coupling is weak. -/
lemma debyeNumber_sq_mul_coupling_cube {d : ℝ} (hd : 0 < d) (hn : S.numberDensity = (d ^ 3)⁻¹)
    (hT : 0 < (T : ℝ)) :
    S.debyeNumber 𝓕 kB T ^ 2 * (4 * Real.pi * S.coulombCoupling 𝓕 kB T d) ^ 3 = 1 := by
  have hε := 𝓕.ε₀_pos
  have hπ := Real.pi_ne_zero
  have hq := S.charge_ne_zero
  have hkT : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hN : S.debyeNumber 𝓕 kB T ^ 2 =
      S.numberDensity ^ 2 * (S.debyeLength 𝓕 kB T ^ 2) ^ 3 := by
    rw [debyeNumber]
    ring
  rw [hN, debyeLength_sq, coulombCoupling, hn]
  generalize (kB : ℝ) * T = τ at hkT
  field_simp

end PlasmaSpecies
