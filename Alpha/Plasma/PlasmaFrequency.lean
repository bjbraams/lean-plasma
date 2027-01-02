/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import PhyslibAlpha.Plasma.Basic
public import Physlib.Units.WithDim.Basic
/-!

# The plasma frequency

The frequency at which the charged particles of a plasma oscillate about a neutralizing background.

## i. Overview

Consider particles of charge `q`, mass `m` and number density `n` in a neutralizing background at
rest. If a slab of the particles is displaced by `ξ` along its normal, the charges on its two faces
produce the electric field `-n q ξ / ε₀` in the slab. The force on a particle is `-(n q² / ε₀) ξ`,
which is that of a harmonic oscillator with the spring constant `n q² / ε₀`. Its angular frequency
is the plasma frequency `√(n q² / (ε₀ m))`.

This module defines the plasma frequency of a `PlasmaSpecies`. It is a copy of the module of
PhyslibAlpha without `plasmaOscillator`, the harmonic oscillator of the slab. The module of that
oscillator in Physlib cannot be loaded together with `TauCeti.Analysis.Calculus.Gradient`.

## ii. Key results

- `PlasmaSpecies.plasmaFrequency` : The plasma frequency.

## iii. Table of contents

- A. The plasma frequency
- B. Dimensional correctness

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 2.3, equation (2.3.6) on page 11, for the plasma frequency of a
  species. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 28, for the plasma
  frequency in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace PlasmaSpecies

open ClassicalMechanics Electromagnetism

variable (S : PlasmaSpecies) (𝓕 : FreeSpace)

/-!

## A. The plasma frequency

-/

/-- The plasma frequency `√(n q² / (ε₀ m))` of a species with charge `q`, mass `m` and
number density `n`. It is an angular frequency. -/
noncomputable def plasmaFrequency : ℝ := √(S.numberDensity * S.charge ^ 2 / (𝓕.ε₀ * S.mass))

/-- The square of the plasma frequency is proportional to the number density and the squared charge,
and inversely proportional to the mass of the particles. -/
lemma plasmaFrequency_sq :
    S.plasmaFrequency 𝓕 ^ 2 = S.numberDensity * S.charge ^ 2 / (𝓕.ε₀ * S.mass) :=
  Real.sq_sqrt (div_nonneg S.numberDensity_mul_charge_sq_pos.le
    (mul_nonneg 𝓕.ε₀_nonneg S.mass_nonneg))

/-- The plasma frequency is positive. -/
lemma plasmaFrequency_pos : 0 < S.plasmaFrequency 𝓕 :=
  Real.sqrt_pos.mpr (div_pos S.numberDensity_mul_charge_sq_pos (mul_pos 𝓕.ε₀_pos S.mass_pos))

/-- The plasma frequency does not depend on the sign of the charge. -/
@[simp]
lemma plasmaFrequency_chargeConjugate :
    S.chargeConjugate.plasmaFrequency 𝓕 = S.plasmaFrequency 𝓕 := by
  simp [plasmaFrequency]

/-!

## B. Dimensional correctness

-/

open Dimension WithDim

/-- The relation `ω_p² = n q² / (ε₀ m)` of `plasmaFrequency_sq`, for quantities that carry their
dimensions. -/
def PlasmaFrequencySqEq (ω : WithDim T𝓭⁻¹ ℝ) (n : WithDim (L𝓭⁻¹ ^ 3) ℝ) (q : WithDim C𝓭 ℝ)
    (ε₀ : WithDim (C𝓭 ^ 2 * T𝓭 ^ 2 * M𝓭⁻¹ * L𝓭⁻¹ ^ 3) ℝ) (m : WithDim M𝓭 ℝ) : Prop :=
  ω * ω = cast (n * (q * q) / (ε₀ * m))

/-- The formula for the squared plasma frequency is dimensionally correct. -/
lemma plasmaFrequencySqEq_isDimensionallyCorrect : IsDimensionallyCorrect PlasmaFrequencySqEq := by
  simp [funext_iff, PlasmaFrequencySqEq]

end PlasmaSpecies
