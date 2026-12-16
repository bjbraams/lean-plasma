/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!

# The transfer of energy between modes

Energy goes to larger and to smaller scales together, as in a flow in two dimensions.

## i. Overview

The Hasegawa–Mima equation conserves the energy and the enstrophy. Each is a sum over the Fourier
modes, and the enstrophy of a mode with the energy `E` is `a E`, where `a = 1 + k²` for the wave
number `k`. The same holds, with `a = k²`, for an incompressible flow in two dimensions.

Three modes with `a < b < c` exchange the energies `δ₁`, `δ₂` and `δ₃`. The two conditions

`δ₁ + δ₂ + δ₃ = 0` and `a δ₁ + b δ₂ + c δ₃ = 0`

determine the ratios. The mode in the middle gives energy to both other modes or takes energy from
both. The fraction `(c - b) / (c - a)` of its energy goes to the mode with the longest wave and the
rest to the mode with the shortest wave. The energies are not negative, and this bounds each
transfer.

For any number of modes the energy of the modes with `a ≥ A` is at most the enstrophy divided by
`A`. These are restrictions on the possible transfers. They do not show that there is a cascade,
which depends on the spectrum, the sources and the dissipation.

## ii. Key results

- `Plasma.threeMode_transfer` : The ratios of the transfers.
- `Plasma.threeMode_gain_le` : The bounds for the gain of the outer modes.
- `Plasma.threeMode_middle_gain_le` : The bound for the gain of the middle mode.
- `Plasma.sum_energy_le_enstrophy_div` : The bound for the energy of the short waves.

## iii. Table of contents

- A. Three modes
- B. Any number of modes

## iv. References

* R. Fjørtoft, On the changes in the spectral distribution of kinetic energy for twodimensional,
  nondivergent flow, Tellus 5 (1953) 225–230. [ref: fjortoft_1953]
* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

variable {a b c : ℝ}

/-!

## A. Three modes

-/

/-- The changes of the energies of three modes that conserve the energy and the enstrophy. The outer
modes take fixed positive fractions of the energy that the middle mode loses. -/
lemma threeMode_transfer {δ₁ δ₂ δ₃ : ℝ} (hac : a ≠ c) :
    (δ₁ + δ₂ + δ₃ = 0 ∧ a * δ₁ + b * δ₂ + c * δ₃ = 0) ↔
      δ₁ = (c - b) / (c - a) * -δ₂ ∧ δ₃ = (b - a) / (c - a) * -δ₂ := by
  have h : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp
      linear_combination c * h1 - h2
    · field_simp
      linear_combination h2 - a * h1
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- The enstrophy that the middle mode loses goes to the outer modes in the ratio
`a (c - b) : c (b - a)`. -/
lemma threeMode_enstrophy_ratio {δ₁ δ₂ δ₃ : ℝ} (hac : a ≠ c) (h : δ₁ + δ₂ + δ₃ = 0)
    (h' : a * δ₁ + b * δ₂ + c * δ₃ = 0) :
    c * (b - a) * (a * δ₁) = a * (c - b) * (c * δ₃) := by
  obtain ⟨h1, h2⟩ := (threeMode_transfer hac).mp ⟨h, h'⟩
  rw [h1, h2]
  ring

/-- The energy that an outer mode gains is at most a fixed fraction of the initial energy of the
middle mode. Here `E` and `E'` are the energies before and after the transfer. -/
lemma threeMode_gain_le {E₁ E₂ E₃ E₁' E₂' E₃' : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c)
    (hE₂' : 0 ≤ E₂') (h : E₁' + E₂' + E₃' = E₁ + E₂ + E₃)
    (h' : a * E₁' + b * E₂' + c * E₃' = a * E₁ + b * E₂ + c * E₃) :
    E₁' - E₁ ≤ (c - b) / (c - a) * E₂ ∧ E₃' - E₃ ≤ (b - a) / (c - a) * E₂ := by
  obtain ⟨h1, h2⟩ := (threeMode_transfer (b := b) (δ₁ := E₁' - E₁) (δ₂ := E₂' - E₂)
    (δ₃ := E₃' - E₃) hac.ne).mp ⟨by linarith, by linarith⟩
  have h3 : 0 ≤ (c - b) / (c - a) := div_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (b - a) / (c - a) := div_nonneg (by linarith) (by linarith)
  rw [h1, h2]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) h3, mul_le_mul_of_nonneg_left (by linarith) h4⟩

/-- The energy that the middle mode gains is limited by the initial energy of each outer mode. -/
lemma threeMode_middle_gain_le {E₁ E₂ E₃ E₁' E₂' E₃' : ℝ} (hab : a < b) (hbc : b < c)
    (hE₁' : 0 ≤ E₁') (hE₃' : 0 ≤ E₃') (h : E₁' + E₂' + E₃' = E₁ + E₂ + E₃)
    (h' : a * E₁' + b * E₂' + c * E₃' = a * E₁ + b * E₂ + c * E₃) :
    E₂' - E₂ ≤ min ((c - a) / (c - b) * E₁) ((c - a) / (b - a) * E₃) := by
  have hac := hab.trans hbc
  obtain ⟨h1, h2⟩ := (threeMode_transfer (b := b) (δ₁ := E₁' - E₁) (δ₂ := E₂' - E₂)
    (δ₃ := E₃' - E₃) hac.ne).mp ⟨by linarith, by linarith⟩
  have h3 : 0 < c - b := by linarith
  have h4 : 0 < b - a := by linarith
  have h5 : 0 < c - a := by linarith
  refine le_min ?_ ?_
  · have h6 : E₂' - E₂ = (c - a) / (c - b) * (E₁ - E₁') := by
      have : E₁ - E₁' = (c - b) / (c - a) * (E₂' - E₂) := by linarith
      rw [this]
      field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h6 : E₂' - E₂ = (c - a) / (b - a) * (E₃ - E₃') := by
      have : E₃ - E₃' = (b - a) / (c - a) * (E₂' - E₂) := by linarith
      rw [this]
      field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-!

## B. Any number of modes

-/

/-- The energy of the modes with `a ≥ A` is at most the total enstrophy divided by `A`. Since the
enstrophy is constant, this bounds the energy that can go to short waves at any time. -/
lemma sum_energy_le_enstrophy_div {ι : Type*} (s : Finset ι) {E a : ι → ℝ} {A : ℝ} (hA : 0 < A)
    (hE : ∀ i ∈ s, 0 ≤ E i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s with A ≤ a i, E i ≤ (∑ i ∈ s, a i * E i) / A := by
  rw [le_div_iff₀ hA, Finset.sum_mul]
  calc ∑ i ∈ s with A ≤ a i, E i * A ≤ ∑ i ∈ s with A ≤ a i, a i * E i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hi.2 (hE i hi.1)
    _ ≤ ∑ i ∈ s, a i * E i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i hi _ => mul_nonneg (ha i hi) (hE i hi)

end Plasma
