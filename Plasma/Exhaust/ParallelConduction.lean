/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# Heat conduction along open magnetic field lines

The temperature profile in a field line that conducts heat to a target.

## i. Overview

In the edge of a magnetic confinement device heat flows along open field lines to a material target.
In a collisional plasma the parallel heat flux is `q = -κ₀ T^(5/2) dT/dl`, where `l` is the
distance along the field line. If there are no sources or losses of heat between the upstream
position and the target, `q` is constant, and the temperatures at the two ends are related by
`T_u^(7/2) - T_t^(7/2) = 7 q L / (2 κ₀)`. The strong temperature dependence makes the upstream
temperature insensitive to the heat flux.

## ii. Key results

- `Plasma.parallelConduction_two_point` : The relation between the upstream and target
  temperatures.

## iii. Table of contents

- A. The two-point relation

## iv. References

* None.
-/

@[expose] public section

namespace Plasma

/-!

## A. The two-point relation

-/

/-- The relation between the temperatures at the two ends of a field line of length `L` that carries
the constant heat flux `q` by conduction. The distance `l` is measured from the upstream position
towards the target, and `T'` is the derivative of the temperature `T` with respect to `l`. -/
lemma parallelConduction_two_point {T T' : ℝ → ℝ} {κ₀ q L : ℝ} (hκ : 0 < κ₀) (hL : 0 ≤ L)
    (hpos : ∀ l ∈ Set.Icc 0 L, 0 < T l) (hT : ∀ l ∈ Set.Icc 0 L, HasDerivAt T (T' l) l)
    (hq : ∀ l ∈ Set.Icc 0 L, q = -κ₀ * T l ^ (5 / 2 : ℝ) * T' l) :
    T 0 ^ (7 / 2 : ℝ) - T L ^ (7 / 2 : ℝ) = 7 * q * L / (2 * κ₀) := by
  have hderiv (l : ℝ) (hl : l ∈ Set.Icc 0 L) :
      HasDerivAt (fun l => T l ^ (7 / 2 : ℝ) + 7 * q / (2 * κ₀) * l) 0 l := by
    have h := ((hT l hl).rpow_const (p := 7 / 2) (Or.inl (hpos l hl).ne')).add
      ((hasDerivAt_id l).const_mul (7 * q / (2 * κ₀)))
    refine h.congr_deriv ?_
    have hexp : (7 / 2 : ℝ) - 1 = 5 / 2 := by norm_num
    rw [hexp, hq l hl]
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun l hl => (hderiv l hl).continuousAt.continuousWithinAt)
    (fun l hl => (hderiv l (Set.Ico_subset_Icc_self hl)).hasDerivWithinAt) L
    (Set.right_mem_Icc.mpr hL)
  simp only [mul_zero, add_zero] at hconst
  rw [← hconst]
  ring

end Plasma
