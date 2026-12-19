/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Fusion.FuelMixture
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
/-!

# Burning, fuelling and exhaust

The balance of particles for the fuel and the helium ash.

## i. Overview

The densities of the species in a burning plasma change by injection, by the fusion reactions and
by the loss of particles to the exhaust. For the species `i` with the residence time `τ_i`

`dn_i/dt = S_i + ν_i R - n_i / τ_i`,

where `R` is the number of reactions per unit volume and time and `ν_i` is the number of particles
of the species that a reaction produces. For deuterium, tritium and alpha particles the numbers are
`-1`, `-1` and `1`. The neutrons leave the plasma.

A quantity that each reaction conserves, such as the charge, changes only by injection and exhaust.
If the electrons are supplied and removed together with the ions, the plasma stays neutral. The
number of fuel ions plus twice the number of alpha particles is also conserved by the reaction. In a
steady state without injection of helium the density of the ash is `R τ_α`.

## ii. Key results

- `Plasma.IsFuelCycle` : The equations for the densities.
- `Plasma.IsFuelCycle.hasDerivAt_sum` : The balance of a quantity that the reactions conserve.
- `Plasma.IsFuelCycle.neutral` : The plasma stays neutral.
- `Plasma.IsFuelCycle.ash_density` : The density of the ash in a steady state.
- `Plasma.IsFuelCycle.burnup_fraction` : The fraction of the injected tritium that burns.

## iii. Table of contents

- A. The equations
- B. Conservation laws
- C. Deuterium and tritium

## iv. References

* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
-/

@[expose] public section

namespace Plasma

variable {ι : Type} [Fintype ι]

/-!

## A. The equations

-/

/-- The densities `n` change by the injection `S`, by the reactions with the rate `R` and the
numbers `ν` of particles produced in each reaction, and by the exhaust with the residence
times `τ`. -/
def IsFuelCycle (ν τ : ι → ℝ) (S : ℝ → ι → ℝ) (R : ℝ → ℝ) (n : ℝ → ι → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun t => n t i) (S t i + ν i * R t - n t i / τ i) t

namespace IsFuelCycle

variable {ν τ : ι → ℝ} {S : ℝ → ι → ℝ} {R : ℝ → ℝ} {n : ℝ → ι → ℝ}

/-!

## B. Conservation laws

-/

/-- If each reaction conserves the quantity that a particle of the species `i` carries in the
amount `a i`, then the total changes only by the injection and the exhaust. -/
lemma hasDerivAt_sum (h : IsFuelCycle ν τ S R n) {a : ι → ℝ} (ha : ∑ i, a i * ν i = 0) (t : ℝ) :
    HasDerivAt (fun t => ∑ i, a i * n t i) (∑ i, a i * (S t i - n t i / τ i)) t := by
  refine (HasDerivAt.fun_sum fun i _ => (h t i).const_mul (a i)).congr_deriv ?_
  have h1 (i : ι) : a i * (S t i + ν i * R t - n t i / τ i) =
      a i * (S t i - n t i / τ i) + a i * ν i * R t := by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ha, zero_mul, add_zero]

/-- If the electrons are injected and removed together with the charge of the ions, then the plasma
stays neutral. -/
lemma neutral (h : IsFuelCycle ν τ S R n) {Z : ι → ℝ} (hZ : ∑ i, Z i * ν i = 0) {ne : ℝ → ℝ}
    (hne : ∀ t, HasDerivAt ne (∑ i, Z i * (S t i - n t i / τ i)) t)
    (h₀ : ne 0 = electronDensity Z (n 0)) (t : ℝ) : ne t = electronDensity Z (n t) := by
  have h1 (t : ℝ) := (hne t).fun_sub (h.hasDerivAt_sum hZ t)
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv.trans (sub_self _)) t 0
  simp only [electronDensity] at h₀ ⊢
  linarith

/-!

## C. Deuterium and tritium

-/

/-- The numbers of deuterium ions, tritium ions and alpha particles that one reaction produces. -/
def deuteriumTritiumYield : Fin 3 → ℝ := ![-1, -1, 1]

/-- The charge numbers of deuterium, tritium and helium. -/
def deuteriumTritiumCharge : Fin 3 → ℝ := ![1, 1, 2]

/-- The reaction of deuterium with tritium conserves the charge of the ions. -/
lemma sum_charge_mul_yield : ∑ i, deuteriumTritiumCharge i * deuteriumTritiumYield i = 0 := by
  simp [deuteriumTritiumCharge, deuteriumTritiumYield, Fin.sum_univ_three]
  norm_num

/-- The density of the ions of all species changes by the injection, the loss of one particle in
each reaction and the exhaust. -/
lemma hasDerivAt_ion_density {τ : Fin 3 → ℝ} {S n : ℝ → Fin 3 → ℝ}
    (h : IsFuelCycle deuteriumTritiumYield τ S R n) (t : ℝ) :
    HasDerivAt (fun t => ∑ i, n t i) ((∑ i, (S t i - n t i / τ i)) - R t) t := by
  refine (HasDerivAt.fun_sum fun i _ => h t i).congr_deriv ?_
  simp only [Fin.sum_univ_three, deuteriumTritiumYield, Matrix.cons_val]
  ring

/-- In a steady state without injection of helium the density of the ash is the product of the
reaction rate and the residence time of the alpha particles. -/
lemma ash_density {τ : Fin 3 → ℝ} {S n : ℝ → Fin 3 → ℝ}
    (h : IsFuelCycle deuteriumTritiumYield τ S R n) {t : ℝ} (hτ : τ 2 ≠ 0) (hS : S t 2 = 0)
    (hsteady : deriv (fun t => n t 2) t = 0) : n t 2 = R t * τ 2 := by
  have h1 := (h t 2).deriv.symm.trans hsteady
  simp only [hS, deuteriumTritiumYield, Matrix.cons_val] at h1
  field_simp at h1
  linarith

/-- In a steady state the fraction of the injected tritium that burns is `x / (1 + x)`, where
`x = R τ_T / n_T` is the ratio of the rates of burning and of exhaust. -/
lemma burnup_fraction {τ : Fin 3 → ℝ} {S n : ℝ → Fin 3 → ℝ}
    (h : IsFuelCycle deuteriumTritiumYield τ S R n) {t : ℝ} (hτ : 0 < τ 1) (hn : 0 < n t 1)
    (hR : 0 ≤ R t) (hsteady : deriv (fun t => n t 1) t = 0) :
    R t / S t 1 = R t * τ 1 / n t 1 / (1 + R t * τ 1 / n t 1) := by
  have h1 := (h t 1).deriv.symm.trans hsteady
  simp only [deuteriumTritiumYield, Matrix.cons_val] at h1
  have h2 : S t 1 = R t + n t 1 / τ 1 := by linarith
  have h3 : 0 < R t * τ 1 + n t 1 := by positivity
  have h4 : 0 < n t 1 + R t * τ 1 := by positivity
  rw [h2]
  field_simp
  ring

end IsFuelCycle

end Plasma
