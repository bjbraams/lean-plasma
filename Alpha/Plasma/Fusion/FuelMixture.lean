/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
/-!

# The composition of a fusion plasma

The effective charge of the ions and the dilution of the fuel by other ions.

## i. Overview

A plasma is neutral, so that the electron density is `∑ i, Z i n i`, where `Z i` is the charge
number and `n i` the number density of the ions of species `i`. The effective charge
`Z_eff = ∑ i, (Z i)² n i / n_e` measures the content of impurities and determines the radiation by
electron-ion collisions. It is at least one.

At fixed electron density helium ash and impurities displace fuel ions.

The densities are numbers per unit volume, and the charge numbers are positive real numbers, since
the mean charge number of an incompletely ionized impurity need not be an integer.

## ii. Key results

- `Plasma.electronDensity`, `Plasma.effectiveCharge` : The electron density and the effective
  charge.
- `Plasma.one_le_effectiveCharge` : The effective charge is at least one.
- `Plasma.fuel_fraction_eq` : The dilution of hydrogenic fuel by other ions.

## iii. Table of contents

- A. The effective charge
- B. Fuel dilution

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy, equations (3.40) and (3.41) on page 56, for the
  neutrality and the effective charge. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

/-!

## A. The effective charge

-/

variable {ι : Type} [Fintype ι]

/-- The electron density of a neutral plasma with ions of charge number `Z i` and number density
`n i`. -/
def electronDensity (Z n : ι → ℝ) : ℝ := ∑ i, Z i * n i

/-- The effective charge of the ions with charge number `Z i` and number density `n i`. -/
noncomputable def effectiveCharge (Z n : ι → ℝ) : ℝ :=
  (∑ i, Z i ^ 2 * n i) / electronDensity Z n

/-- The effective charge is at least one, since every ion has at least the charge number one. -/
lemma one_le_effectiveCharge {Z n : ι → ℝ} (hZ : ∀ i, 1 ≤ Z i) (hn : ∀ i, 0 ≤ n i)
    (he : 0 < electronDensity Z n) : 1 ≤ effectiveCharge Z n := by
  rw [effectiveCharge, one_le_div he, electronDensity]
  refine Finset.sum_le_sum fun i _ => ?_
  have hZi := hZ i
  have hni := hn i
  have h : 0 ≤ Z i * n i := mul_nonneg (zero_le_one.trans hZi) hni
  nlinarith

/-!

## B. Fuel dilution

-/

/-- The dilution of the fuel. In a neutral plasma of hydrogenic fuel ions with density `nf` and
other ions with charge number `Z i` and density `n i`, the ratio of `nf` to the electron density
`ne` is one minus the sum of `Z i * (n i / ne)` over the other species. -/
lemma fuel_fraction_eq {Z n : ι → ℝ} {nf ne : ℝ} (hne : ne ≠ 0)
    (hneutral : ne = nf + ∑ i, Z i * n i) :
    nf / ne = 1 - ∑ i, Z i * (n i / ne) := by
  have h : ∑ i, Z i * (n i / ne) = (∑ i, Z i * n i) / ne := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  rw [h, eq_sub_iff_add_eq, ← add_div, ← hneutral, div_self hne]

end Plasma
