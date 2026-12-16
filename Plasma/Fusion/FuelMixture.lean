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

# The composition of a fusion fuel

The mixture that maximizes the fusion rate and the dilution of the fuel by impurities.

## i. Overview

The rate of fusion reactions per unit volume between two species with number densities `n₁` and
`n₂` is `n₁ n₂ ⟨σv⟩`, where `⟨σv⟩` is the reactivity. At fixed total fuel density an equal
mixture maximizes the rate.

A plasma is neutral, so that the electron density is `∑ i, Z i n i`. At fixed electron density
helium ash and impurities displace fuel ions. The effective charge
`Z_eff = ∑ i, (Z i)² n i / n_e` measures the content of impurities and determines the radiation by
electron-ion collisions. It is at least one.

## ii. Key results

- `Plasma.mul_le_sq_div_four`, `Plasma.mul_eq_sq_div_four_iff` : An equal mixture maximizes the
  reaction rate.
- `Plasma.electronDensity`, `Plasma.effectiveCharge` : The electron density and the effective
  charge.
- `Plasma.one_le_effectiveCharge` : The effective charge is at least one.
- `Plasma.fuel_fraction_eq` : The dilution of hydrogenic fuel by other ions.

## iii. Table of contents

- A. The optimal fuel mixture
- B. The effective charge
- C. Fuel dilution

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 45, for the fusion power
  densities, which are proportional to the product of two densities. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

/-!

## A. The optimal fuel mixture

-/

/-- The product of the densities of two fuel species is at most a quarter of the squared total fuel
density. -/
lemma mul_le_sq_div_four (n₁ n₂ : ℝ) : n₁ * n₂ ≤ (n₁ + n₂) ^ 2 / 4 := by
  linarith [sq_nonneg (n₁ - n₂), sq (n₁ - n₂), sq (n₁ + n₂)]

/-- The reaction rate at fixed total fuel density is maximal only for an equal mixture. -/
lemma mul_eq_sq_div_four_iff (n₁ n₂ : ℝ) : n₁ * n₂ = (n₁ + n₂) ^ 2 / 4 ↔ n₁ = n₂ := by
  rw [← sub_eq_zero (a := n₁), ← sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-!

## B. The effective charge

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

## C. Fuel dilution

-/

/-- The density `nf` of hydrogenic fuel ions relative to the electron density is reduced by the
charge number of each other ion species times its concentration `n i / n_e`. -/
lemma fuel_fraction_eq {Z n : ι → ℝ} {nf ne : ℝ} (hne : ne ≠ 0)
    (hneutral : ne = nf + electronDensity Z n) :
    nf / ne = 1 - ∑ i, Z i * (n i / ne) := by
  have h : ∑ i, Z i * (n i / ne) = electronDensity Z n / ne := by
    rw [electronDensity, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  rw [h, eq_sub_iff_add_eq, ← add_div, ← hneutral, div_self hne]

end Plasma
