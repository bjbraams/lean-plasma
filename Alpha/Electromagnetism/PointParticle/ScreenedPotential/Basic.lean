/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Electromagnetism.PointParticle.ScreenedPotential.Basic
public import Physlib.SpaceAndTime.Space.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
/-!

# The integral of the screened potential

The integral over space of the screened potential of a point charge.

## i. Overview

The screened potential `Q exp (-k r) / (4 π ε₀ r)` of a point charge `Q` has the integral
`Q / (ε₀ k²)` over space. In a medium with the charge density `-ε₀ k² φ` the total charge of the
response is therefore `-Q`, so that the point charge is shielded completely.

## ii. Key results

- `Electromagnetism.integral_screenedPotential` : The integral over space.

## iii. Table of contents

- A. The integral over space

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Section 2.2 on
  page 7, equation (2.2.9), for the potential.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace Electromagnetism

open MeasureTheory

variable {𝓕 : FreeSpace} {Q k : ℝ}

/-!

## A. The integral over space

-/

/-- The integral of the screened potential over space is the charge divided by the vacuum
permittivity and the squared screening wavenumber. -/
lemma integral_screenedPotential (hk : 0 < k) :
    ∫ x : Space, screenedPotential 𝓕 Q k ‖x‖ = Q / (𝓕.ε₀ * k ^ 2) := by
  have hε := 𝓕.ε₀_ne_zero
  have hπ := Real.pi_ne_zero
  have hint : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(k * r)) = 1 / k ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := k) two_pos hk
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h
    norm_num at h
    rw [one_div, ← h]
  have hpt (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) : r ^ 2 • screenedPotential 𝓕 Q k r =
      Q / (4 * Real.pi * 𝓕.ε₀) * (r * Real.exp (-(k * r))) := by
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    rw [screenedPotential, smul_eq_mul]
    field_simp
  rw [integral_fun_norm_addHaar volume (screenedPotential 𝓕 Q k), Space.finrank_eq_dim,
    setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hint,
    Space.volume_metricBall_three_real]
  simp only [one_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

end Electromagnetism
