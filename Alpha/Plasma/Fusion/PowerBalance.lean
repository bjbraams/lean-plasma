/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Fusion.FuelMixture
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!

# The power balance of a plasma with several species

The balance of heating, exchange and losses for the energy of all species.

## i. Overview

The thermal energy density of a plasma is the sum of `3 n T / 2` over the electrons and the ions,
where the temperatures are in units of energy. Each species gains energy from its sources and
loses energy by transport and radiation. Collisions exchange energy between the species. What one
species gains in such an exchange the other species loses, so that the exchange does not appear in
the balance of the total energy.

A hot plasma that is transparent to radiation loses energy by bremsstrahlung of the electrons in
the field of the ions. The loss per unit volume is `C Z_eff n_e² √T_e`, with the effective charge
`Z_eff` and a coefficient `C` that contains a Gaunt factor. Relativistic corrections, line
radiation and synchrotron radiation are not included.

## ii. Key results

- `Plasma.thermalEnergyDensity`, `Plasma.thermalEnergyContent` : The thermal energy of a plasma.
- `Plasma.IsPowerBalance.hasDerivAt_sum` : The exchange of energy between species cancels in the
  balance of the total energy.
- `Plasma.bremsstrahlungPower_eq_sum` : The contributions of the ion species to bremsstrahlung.

## iii. Table of contents

- A. The thermal energy
- B. The exchange of energy between species
- C. Bremsstrahlung

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy, on the power balance. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

open MeasureTheory

variable {ι : Type} [Fintype ι]

/-!

## A. The thermal energy

-/

/-- The thermal energy density `3/2 ∑ n T` of species with number densities `n` and temperatures `T`
in units of energy. The electrons are one of the species. -/
noncomputable def thermalEnergyDensity (n T : ι → ℝ) : ℝ := 3 / 2 * ∑ i, n i * T i

/-- The thermal energy of a plasma with density and temperature profiles on a space with a volume
measure. -/
noncomputable def thermalEnergyContent {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (n T : X → ι → ℝ) : ℝ := ∫ x, thermalEnergyDensity (n x) (T x) ∂μ

/-- The thermal energy density at equal temperatures is `3/2` times the product of the total
particle density and the temperature. -/
lemma thermalEnergyDensity_const (n : ι → ℝ) (T : ℝ) :
    thermalEnergyDensity n (fun _ => T) = 3 / 2 * (∑ i, n i) * T := by
  rw [thermalEnergyDensity, ← Finset.sum_mul, mul_assoc]

/-!

## B. The exchange of energy between species

-/

/-- The energies `W i` of the species change by the net powers `P i` from external sources and
losses and by the powers `Q i j` that species `i` receives from species `j` in collisions. The
exchange conserves energy, `Q i j = -Q j i`. -/
structure IsPowerBalance (W : ℝ → ι → ℝ) (P : ℝ → ι → ℝ) (Q : ℝ → ι → ι → ℝ) : Prop where
  /-- The energy equation of each species. -/
  hasDerivAt : ∀ t i, HasDerivAt (fun t => W t i) (P t i + ∑ j, Q t i j) t
  /-- The energy gained by one species is lost by the other. -/
  exchange : ∀ t i j, Q t i j = -Q t j i

/-- The exchange of energy between species does not change the total energy. -/
lemma IsPowerBalance.hasDerivAt_sum {W P : ℝ → ι → ℝ} {Q : ℝ → ι → ι → ℝ}
    (h : IsPowerBalance W P Q) (t : ℝ) :
    HasDerivAt (fun t => ∑ i, W t i) (∑ i, P t i) t := by
  refine (HasDerivAt.fun_sum fun i _ => h.hasDerivAt t i).congr_deriv ?_
  have h1 : ∑ i, ∑ j, Q t i j = -∑ i, ∑ j, Q t i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h.exchange t j i
  rw [Finset.sum_add_distrib]
  linarith

/-!

## C. Bremsstrahlung

-/

/-- The power density `C Z_eff n_e² √T_e` of nonrelativistic bremsstrahlung from a transparent
plasma. The coefficient `C` contains the Gaunt factor. -/
noncomputable def bremsstrahlungPower (C Zeff ne Te : ℝ) : ℝ := C * Zeff * ne ^ 2 * √Te

/-- Each ion species contributes to bremsstrahlung in proportion to its density and the square of
its charge number. -/
lemma bremsstrahlungPower_eq_sum (C Te : ℝ) {Z n : ι → ℝ} (he : electronDensity Z n ≠ 0) :
    bremsstrahlungPower C (effectiveCharge Z n) (electronDensity Z n) Te =
      ∑ i, C * electronDensity Z n * (Z i ^ 2 * n i) * √Te := by
  rw [bremsstrahlungPower, effectiveCharge, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp

end Plasma
