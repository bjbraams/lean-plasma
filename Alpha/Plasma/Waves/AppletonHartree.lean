/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Waves.ColdPlasma
/-!

# The Appleton–Hartree formula

The refractive index of a cold magnetized plasma at high frequency.

## i. Overview

For waves of high frequency the ions do not move and only the electrons respond. The refractive
index of a cold magnetized plasma then depends on three numbers, the ratio `X = ω_p² / ω²`, the
ratio `Y = Ω / ω` of the gyrofrequency to the frequency and the angle `θ` between the wavevector and
the magnetic field. The solution of the dispersion relation is the formula of Appleton and Hartree.

The formula holds away from `X = 1`, where the wave frequency is the plasma frequency, and from the
gyroresonance `Y² = 1`.

## ii. Key results

- `Plasma.electronPermittivity` : The permittivity in terms of `X` and `Y`.
- `Plasma.appletonHartree` : The formula of Appleton and Hartree for the squared refractive index.

## iii. Table of contents

- A. The permittivity of the electrons
- B. The formula of Appleton and Hartree

## iv. References

* T. H. Stix, Waves in Plasmas, on waves in a cold plasma. [ref: stix_1992]
* D. R. Hartree, The propagation of electromagnetic waves in a refracting medium in a magnetic
  field. [ref: hartree_1931]
* E. V. Appleton, Wireless studies of the ionosphere. [ref: appleton_1932]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 52, for the refractive
  index of electron waves along the magnetic field. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Electromagnetism

/-!

## A. The permittivity of the electrons

-/

/-- The permittivity of a cold plasma with one moving species in terms of `X = ω_p² / ω²` and
`Y = Ω / ω`. -/
noncomputable def electronPermittivity (X Y : ℝ) : ColdPermittivity where
  R := 1 - X / (1 + Y)
  L := 1 - X / (1 - Y)
  P := 1 - X

/-- The permittivity of a cold plasma with one moving species depends only on the ratios
`ω_p² / ω²` and `Ω / ω`. -/
lemma coldPermittivity_unique (𝓕 : FreeSpace) (s : ChargedParticle) (n B : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    coldPermittivity 𝓕 (fun _ : Unit => s) (fun _ => n) B ω =
      electronPermittivity (s.plasmaFrequency 𝓕 n ^ 2 / ω ^ 2) (s.gyrofrequency B / ω) := by
  have h₁ : ω * (ω + s.gyrofrequency B) = ω ^ 2 * (1 + s.gyrofrequency B / ω) := by field_simp
  have h₂ : ω * (ω - s.gyrofrequency B) = ω ^ 2 * (1 - s.gyrofrequency B / ω) := by field_simp
  simp only [coldPermittivity, electronPermittivity, Finset.univ_unique, Finset.sum_singleton, h₁,
    h₂, div_div]

/-!

## B. The formula of Appleton and Hartree

-/

/-- The formula of Appleton and Hartree. A number `x ≠ 1` is a squared refractive index at angle `θ`
if and only if it is given by the formula with one of the two signs of the square root. -/
theorem appletonHartree {X Y x θ : ℝ} (hX₀ : X ≠ 0) (hX₁ : X ≠ 1) (hY : Y ^ 2 ≠ 1) (hx : x ≠ 1) :
    (electronPermittivity X Y).coeffA θ * x ^ 2 - (electronPermittivity X Y).coeffB θ * x +
        (electronPermittivity X Y).coeffC = 0 ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        x = 1 - 2 * X * (1 - X) / (2 * (1 - X) - Y ^ 2 * Real.sin θ ^ 2 +
          σ * √(Y ^ 4 * Real.sin θ ^ 4 + 4 * (1 - X) ^ 2 * Y ^ 2 * Real.cos θ ^ 2)) := by
  have hX : 1 - X ≠ 0 := sub_ne_zero.mpr hX₁.symm
  have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hY₁ : 1 + Y ≠ 0 := fun h => hY (by rw [eq_neg_of_add_eq_zero_right h]; norm_num)
  have hY₂ : 1 - Y ≠ 0 := fun h => hY (by rw [← sub_eq_zero.mp h]; norm_num)
  set g := √(Y ^ 4 * Real.sin θ ^ 4 + 4 * (1 - X) ^ 2 * Y ^ 2 * Real.cos θ ^ 2) with hg
  have hg2 : g ^ 2 = Y ^ 4 * Real.sin θ ^ 4 + 4 * (1 - X) ^ 2 * Y ^ 2 * Real.cos θ ^ 2 :=
    Real.sq_sqrt (by positivity)
  set b := 2 * (1 - X) - Y ^ 2 * Real.sin θ ^ 2 with hb
  set Q := (electronPermittivity X Y).coeffA θ * x ^ 2 - (electronPermittivity X Y).coeffB θ * x +
    (electronPermittivity X Y).coeffC with hQ
  have hN : 2 * X * (1 - X) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hX₀) hX
  have key : (2 * X * (1 - X) / (1 - x) - b) ^ 2 - g ^ 2 =
      4 * (1 - X) * ((1 + Y) * (1 - Y)) / (1 - x) ^ 2 * Q := by
    have hs : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by rw [← Real.sin_sq]; ring
    rw [hg2, hb, hQ, hs]
    simp only [ColdPermittivity.coeffA, ColdPermittivity.coeffB, ColdPermittivity.coeffC,
      ColdPermittivity.S, electronPermittivity, Real.sin_sq]
    field_simp
    ring
  have hc : 4 * (1 - X) * ((1 + Y) * (1 - Y)) / (1 - x) ^ 2 ≠ 0 := by positivity
  have h1 : Q = 0 ↔ (2 * X * (1 - X) / (1 - x) - b) ^ 2 = g ^ 2 := by
    rw [← sub_eq_zero (b := g ^ 2), key, mul_eq_zero, or_iff_right hc]
  have h2 (σ : ℝ) : 2 * X * (1 - X) / (1 - x) - b = σ * g ↔
      x = 1 - 2 * X * (1 - X) / (b + σ * g) := by
    rw [sub_eq_iff_eq_add']
    constructor
    · intro h
      rw [← h, div_div_cancel₀ hN]
      ring
    · intro h
      have h' : 1 - x = 2 * X * (1 - X) / (b + σ * g) := by rw [eq_sub_iff_add_eq] at h; linarith
      rw [h', div_div_cancel₀ hN]
  rw [h1, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, (h2 1).mp (by rw [h, one_mul])⟩
    · exact ⟨-1, Or.inr rfl, (h2 (-1)).mp (by rw [h, neg_one_mul])⟩
  · rintro ⟨σ, rfl | rfl, h⟩
    · exact Or.inl (by rw [(h2 1).mpr h, one_mul])
    · exact Or.inr (by rw [(h2 (-1)).mpr h, neg_one_mul])

/-- The value `x = 1` is excluded in the formula of Appleton and Hartree without loss of solutions.
It satisfies the dispersion relation only if `X = 0` or `X = 1`. -/
lemma electronPermittivity_dispersion_one {X Y θ : ℝ} (hY₁ : 1 + Y ≠ 0) (hY₂ : 1 - Y ≠ 0) :
    (electronPermittivity X Y).coeffA θ - (electronPermittivity X Y).coeffB θ +
      (electronPermittivity X Y).coeffC = X ^ 2 * (1 - X) / ((1 + Y) * (1 - Y)) := by
  simp only [ColdPermittivity.coeffA, ColdPermittivity.coeffB, ColdPermittivity.coeffC,
    ColdPermittivity.S, electronPermittivity, Real.sin_sq]
  field_simp
  ring

end Plasma
