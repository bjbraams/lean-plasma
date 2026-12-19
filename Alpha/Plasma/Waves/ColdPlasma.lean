/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Species.PlasmaFrequency
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-!

# Plane waves in a cold magnetized plasma

The dispersion relation of plane waves with the permittivity elements `S`, `D` and `P`.

## i. Overview

Waves in a plasma whose thermal motion is negligible are described by the relative permittivity
tensor with the elements `S`, `D` and `P`, for a magnetic field along the third coordinate axis and
fields that vary as `exp (i (k ⬝ x - ω t))`. Here `S = (R + L) / 2` and `D = (R - L) / 2`, where `R`
and `L` belong to the two circular polarizations and `P` to the electric field along the magnetic
field. The refractive index `N = c k / ω` has magnitude `N` and makes an angle `θ` with the magnetic
field, and it is taken in the plane of the first and third axes.

A plane wave exists if the linear system for the electric field has a nonzero solution. The
determinant of this system is a quadratic polynomial in `N ^ 2`. At real parameters its discriminant
is a sum of two squares, so that both solutions for `N ^ 2` are real. In a lossless cold plasma
a plane wave at real frequency therefore either propagates or is evanescent.

## ii. Key results

- `Plasma.ColdPermittivity` : The elements `R`, `L` and `P` of the permittivity tensor.
- `Plasma.coldPermittivity` : The elements for a given plasma.
- `Plasma.ColdPermittivity.exists_polarization_iff` : A nonzero electric field exists exactly on the
  dispersion relation.
- `Plasma.ColdPermittivity.discriminant_eq` : The discriminant as a sum of two squares.
- `Plasma.ColdPermittivity.im_eq_zero_of_dispersion` : The squared refractive index is real.
- `Plasma.ColdPermittivity.dispersion_parallel` : Propagation along the magnetic field.
- `Plasma.ColdPermittivity.dispersion_perpendicular` : Propagation across the magnetic field.

## iii. Table of contents

- A. The permittivity
- B. The wave equation
- C. The dispersion relation
- D. The squared refractive index is real
- E. Propagation along and across the magnetic field

## iv. References

* T. H. Stix, Waves in Plasmas, on the cold-plasma dispersion relation. [ref: stix_1992]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Electromagnetism Complex

/-!

## A. The permittivity

-/

/-- The elements of the relative permittivity tensor of a cold plasma in a uniform magnetic
field. -/
structure ColdPermittivity where
  /-- The element for the circular polarization in which electrons gyrate. -/
  R : ℝ
  /-- The element for the circular polarization in which positive ions gyrate. -/
  L : ℝ
  /-- The element for an electric field along the magnetic field. -/
  P : ℝ

/-- The permittivity elements at frequency `ω` of a plasma with species `s i` of number density
`n i` in a magnetic field of strength `B`. The frequency must differ from zero and from the
gyrofrequencies. -/
noncomputable def coldPermittivity {ι : Type} [Fintype ι] (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (n : ι → ℝ) (B ω : ℝ) : ColdPermittivity where
  R := 1 - ∑ i, (s i).plasmaFrequency 𝓕 (n i) ^ 2 / (ω * (ω + (s i).gyrofrequency B))
  L := 1 - ∑ i, (s i).plasmaFrequency 𝓕 (n i) ^ 2 / (ω * (ω - (s i).gyrofrequency B))
  P := 1 - ∑ i, (s i).plasmaFrequency 𝓕 (n i) ^ 2 / ω ^ 2

/-- Reversal of the magnetic field interchanges the two circular polarizations. -/
lemma coldPermittivity_neg {ι : Type} [Fintype ι] (𝓕 : FreeSpace) (s : ι → ChargedParticle)
    (n : ι → ℝ) (B ω : ℝ) : coldPermittivity 𝓕 s n (-B) ω =
      { R := (coldPermittivity 𝓕 s n B ω).L
        L := (coldPermittivity 𝓕 s n B ω).R
        P := (coldPermittivity 𝓕 s n B ω).P } := by
  simp [coldPermittivity, sub_eq_add_neg]

namespace ColdPermittivity

variable (K : ColdPermittivity)

/-- Half the sum of the elements for the two circular polarizations. -/
noncomputable def S : ℝ := (K.R + K.L) / 2

/-- Half the difference of the elements for the two circular polarizations. -/
noncomputable def D : ℝ := (K.R - K.L) / 2

/-!

## B. The wave equation

-/

/-- The matrix of the wave equation `N (N ⬝ E) - N² E + K E = 0` for the electric field, where the
refractive index vector is `N (sin θ, 0, cos θ)`. -/
noncomputable def waveMatrix (N θ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![K.S - N ^ 2 * cos θ ^ 2, -I * K.D, N ^ 2 * sin θ * cos θ;
    I * K.D, K.S - N ^ 2, 0;
    N ^ 2 * sin θ * cos θ, 0, K.P - N ^ 2 * sin θ ^ 2]

/-!

## C. The dispersion relation

-/

/-- The coefficient of `N ^ 4` in the dispersion relation at angle `θ`. -/
noncomputable def coeffA (θ : ℝ) : ℝ := K.S * Real.sin θ ^ 2 + K.P * Real.cos θ ^ 2

/-- Minus the coefficient of `N ^ 2` in the dispersion relation at angle `θ`. -/
noncomputable def coeffB (θ : ℝ) : ℝ :=
  K.R * K.L * Real.sin θ ^ 2 + K.P * K.S * (1 + Real.cos θ ^ 2)

/-- The constant term in the dispersion relation. -/
noncomputable def coeffC : ℝ := K.P * K.R * K.L

/-- The product of the elements for the two circular polarizations is `S² - D²`. -/
lemma R_mul_L : K.R * K.L = K.S ^ 2 - K.D ^ 2 := by
  rw [S, D]
  ring

/-- The determinant of the wave equation is a quadratic polynomial in `N ^ 2`. -/
lemma det_waveMatrix (N : ℂ) (θ : ℝ) :
    (K.waveMatrix N θ).det =
      K.coeffA θ * (N ^ 2) ^ 2 - K.coeffB θ * N ^ 2 + K.coeffC := by
  have htrig : sin (θ : ℂ) ^ 2 = 1 - cos (θ : ℂ) ^ 2 := by
    rw [← sin_sq_add_cos_sq (θ : ℂ)]
    ring
  have hRL : (K.R : ℂ) * K.L = K.S ^ 2 - K.D ^ 2 := by exact_mod_cast K.R_mul_L
  have hC : (K.coeffC : ℂ) = K.P * (K.S ^ 2 - K.D ^ 2) := by
    rw [← hRL, coeffC]
    push_cast
    ring
  have hB : (K.coeffB θ : ℂ) = (K.S ^ 2 - K.D ^ 2) * (1 - cos (θ : ℂ) ^ 2) +
      K.P * K.S * (1 + cos (θ : ℂ) ^ 2) := by
    rw [← hRL, ← htrig, coeffB]
    push_cast
    ring
  have hA : (K.coeffA θ : ℂ) = K.S * (1 - cos (θ : ℂ) ^ 2) + K.P * cos (θ : ℂ) ^ 2 := by
    rw [← htrig, coeffA]
    push_cast
    ring
  rw [waveMatrix, Matrix.det_fin_three, hA, hB, hC]
  simp only [Matrix.of_apply, Matrix.cons_val]
  linear_combination (K.D ^ 2 * (K.P - N ^ 2 * sin (θ : ℂ) ^ 2)) * I_sq +
    (N ^ 2 * K.D ^ 2 - N ^ 2 * (K.S - N ^ 2 * cos (θ : ℂ) ^ 2) * (K.S - N ^ 2) -
      N ^ 4 * cos (θ : ℂ) ^ 2 * (K.S - N ^ 2)) * htrig

/-- The wave equation has a nonzero solution for the electric field exactly when the refractive
index satisfies the dispersion relation. -/
lemma exists_polarization_iff (N : ℂ) (θ : ℝ) :
    (∃ E : Fin 3 → ℂ, E ≠ 0 ∧ (K.waveMatrix N θ).mulVec E = 0) ↔
      K.coeffA θ * (N ^ 2) ^ 2 - K.coeffB θ * N ^ 2 + K.coeffC = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff, det_waveMatrix]

/-!

## D. The squared refractive index is real

-/

/-- The discriminant of the dispersion relation is a sum of two squares. -/
lemma discriminant_eq (θ : ℝ) :
    K.coeffB θ ^ 2 - 4 * K.coeffA θ * K.coeffC =
      ((K.R * K.L - K.P * K.S) * Real.sin θ ^ 2) ^ 2 + (2 * K.P * K.D * Real.cos θ) ^ 2 := by
  have htrig : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  rw [coeffA, coeffB, coeffC, mul_assoc K.P K.R K.L, R_mul_L, htrig]
  ring

/-- The squared refractive index of a plane wave in a lossless cold plasma at real frequency is
real, unless the dispersion relation degenerates. -/
lemma im_eq_zero_of_dispersion {θ : ℝ} (hA : K.coeffA θ ≠ 0) {X : ℂ}
    (h : K.coeffA θ * X ^ 2 - K.coeffB θ * X + K.coeffC = 0) : X.im = 0 := by
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_re, add_im, sub_im, mul_im,
    zero_im, zero_mul, sub_zero, add_zero] at hre him
  by_contra hX
  have hsum : 2 * K.coeffA θ * X.re = K.coeffB θ := by
    apply mul_right_cancel₀ hX
    linear_combination him
  have hdisc : K.coeffB θ ^ 2 - 4 * K.coeffA θ * K.coeffC =
      -(2 * K.coeffA θ * X.im) ^ 2 := by
    rw [← hsum] at hre ⊢
    linear_combination -4 * K.coeffA θ * hre
  have hpos : 0 < (2 * K.coeffA θ * X.im) ^ 2 := by positivity
  rw [discriminant_eq] at hdisc
  nlinarith [sq_nonneg ((K.R * K.L - K.P * K.S) * Real.sin θ ^ 2),
    sq_nonneg (2 * K.P * K.D * Real.cos θ)]

/-!

## E. Propagation along and across the magnetic field

-/

/-- Along the magnetic field the dispersion relation consists of the plasma oscillation `P = 0` and
the two circularly polarized waves. -/
lemma dispersion_parallel (X : ℝ) :
    K.coeffA 0 * X ^ 2 - K.coeffB 0 * X + K.coeffC = 0 ↔
      K.P = 0 ∨ X = K.R ∨ X = K.L := by
  have h : K.coeffA 0 * X ^ 2 - K.coeffB 0 * X + K.coeffC =
      K.P * ((X - K.R) * (X - K.L)) := by
    simp only [coeffA, coeffB, coeffC, S, Real.sin_zero, Real.cos_zero]
    ring
  rw [h, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Across the magnetic field the dispersion relation consists of the ordinary wave, with the
electric field along the magnetic field, and the extraordinary wave. -/
lemma dispersion_perpendicular (hS : K.S ≠ 0) (X : ℝ) :
    K.coeffA (Real.pi / 2) * X ^ 2 - K.coeffB (Real.pi / 2) * X + K.coeffC = 0 ↔
      X = K.P ∨ X = K.R * K.L / K.S := by
  have h : K.coeffA (Real.pi / 2) * X ^ 2 - K.coeffB (Real.pi / 2) * X + K.coeffC =
      (X - K.P) * (X * K.S - K.R * K.L) := by
    simp only [coeffA, coeffB, coeffC, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_div_iff hS]

end ColdPermittivity

end Plasma
