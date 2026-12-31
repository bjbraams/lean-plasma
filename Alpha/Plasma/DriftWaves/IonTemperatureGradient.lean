/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
/-!

# A fluid model of the ion temperature gradient mode

The growth of a toroidal drift wave that is driven by the ion temperature gradient.

## i. Overview

The model describes a wave of small amplitude with the frequency `ω` at one position in a torus. All
amplitudes are relative to the background: `φ` is the potential in units of `T_i / e`, and `n`, `u`
and `T` are the perturbations of the ion density, the parallel velocity and the ion temperature. The
equations are

- `ω n = ω_n φ - ω_D p + k u`, the continuity equation,
- `ω u = k c² p`, the parallel momentum equation,
- `ω T - ω_T φ = (2 / 3) (ω n - ω_n φ)`, the adiabatic law for the temperature,
- `n = τ φ`, the response of electrons in equilibrium along the field, with `τ = T_i / T_e`.

Here `p = φ + n + T` is the perturbation of the potential and the pressure that drives the flow, `k`
is the parallel wave number and `c² = T_i / m_i`. The frequencies `ω_n` and `ω_T` are proportional
to the gradients of the density and the temperature, and `ω_D` is proportional to the curvature of
the field. Where the curvature is unfavorable, `ω_D` has the same sign as `ω_n` and `ω_T`.

The closure leaves out the heat flux in the curved field, the gyroradius, Landau damping and
collisions. The threshold belongs to this closure, and a kinetic theory gives a different value.

With `A = ω_T - (2 / 3) ω_n` the dispersion relation is

`τ ω³ = ω_n ω² + (k² c² - ω_D ω) ((1 + 5 τ / 3) ω + A)`.

For `k = 0` it is a quadratic equation, and the mode is unstable exactly if

`(ω_n - (1 + 5 τ / 3) ω_D)² < 4 τ ω_D A`.

For `k = 0` instability requires `ω_D A > 0`: the curvature is the drive, and the temperature
gradient must exceed a threshold. For `k ≠ 0` the dispersion relation also has growing solutions
without curvature, the slab branch of the mode. They are not treated here.

## ii. Key results

- `Plasma.IsIonTemperatureGradientMode` : The equations.
- `Plasma.exists_ionTemperatureGradientMode_iff` : The dispersion relation.
- `Plasma.exists_unstable_iff` : The threshold for zero parallel wave number.
- `Plasma.not_unstable_of_no_drive` : No instability without unfavorable curvature for zero parallel
  wave number.
- `Plasma.exists_unstable_flat_density_iff` : The critical gradient for a flat density.

## iii. Table of contents

- A. The equations
- B. The dispersion relation
- C. The threshold

## iv. References

* W. Horton, Drift waves and transport. [ref: horton_1999]
* W. Horton, Turbulent Transport in Magnetized Plasmas. [ref: horton_2018]
-/

@[expose] public section

namespace Plasma

/-!

## A. The equations

-/

/-- The linear equations for the amplitudes of the ion temperature gradient mode. -/
structure IsIonTemperatureGradientMode (ωn ωT ωD τ k csq : ℝ) (ω φ n u T : ℂ) : Prop where
  /-- The continuity equation. -/
  continuity : ω * n = ωn * φ - ωD * (φ + n + T) + k * u
  /-- The parallel momentum equation. -/
  momentum : ω * u = k * csq * (φ + n + T)
  /-- The adiabatic law for the temperature. -/
  temperature : ω * T - ωT * φ = 2 / 3 * (ω * n - ωn * φ)
  /-- The response of the electrons, with quasineutrality. -/
  quasineutrality : n = τ * φ

/-!

## B. The dispersion relation

-/

/-- The difference of the two sides of the dispersion relation. -/
noncomputable def temperatureGradientDispersion (ωn ωT ωD τ k csq : ℝ) (ω : ℂ) : ℂ :=
  τ * ω ^ 3 - (ωn * ω ^ 2 +
    (k ^ 2 * csq - ωD * ω) * ((1 + 5 * τ / 3) * ω + (ωT - 2 / 3 * ωn)))

variable {ωn ωT ωD τ k csq : ℝ} {ω : ℂ}

/-- A mode with the frequency `ω ≠ 0` and a potential different from zero exists if and only if `ω`
satisfies the dispersion relation. -/
lemma exists_ionTemperatureGradientMode_iff (hω : ω ≠ 0) {φ : ℂ} (hφ : φ ≠ 0) :
    (∃ n u T, IsIonTemperatureGradientMode ωn ωT ωD τ k csq ω φ n u T) ↔
      temperatureGradientDispersion ωn ωT ωD τ k csq ω = 0 := by
  rw [temperatureGradientDispersion]
  constructor
  · rintro ⟨n, u, T, h⟩
    refine mul_right_cancel₀ hφ ?_
    have h1 := h.continuity
    have h2 := h.temperature
    have h3 := h.momentum
    rw [h.quasineutrality] at h1 h2 h3
    linear_combination ω ^ 2 * h1 + k * ω * h3 + (k ^ 2 * csq - ωD * ω) * h2
  · intro h
    have h4 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
    set T : ℂ := (2 / 3 * τ + (ωT - 2 / 3 * ωn) / ω) * φ with hT
    refine ⟨τ * φ, k * csq * (φ + τ * φ + T) / ω, T, ?_, ?_, ?_, rfl⟩
    · refine mul_left_cancel₀ h4 ?_
      rw [hT]
      field_simp
      linear_combination 3 * h
    · field_simp
    · rw [hT]
      field_simp
      ring

/-- For zero parallel wave number the dispersion relation is a quadratic equation for `ω ≠ 0`. -/
lemma temperatureGradientDispersion_zero_iff (hω : ω ≠ 0) :
    temperatureGradientDispersion ωn ωT ωD τ 0 csq ω = 0 ↔
      τ * ω ^ 2 - (ωn - (1 + 5 * τ / 3) * ωD) * ω + ωD * (ωT - 2 / 3 * ωn) = 0 := by
  have h : temperatureGradientDispersion ωn ωT ωD τ 0 csq ω =
      ω * (τ * ω ^ 2 - (ωn - (1 + 5 * τ / 3) * ωD) * ω + ωD * (ωT - 2 / 3 * ωn)) := by
    rw [temperatureGradientDispersion]
    push_cast
    ring
  rw [h, mul_eq_zero, or_iff_right hω]

/-!

## C. The threshold

-/

/-- A quadratic equation with real coefficients has a root with positive imaginary part exactly if
its discriminant is negative. -/
private lemma exists_im_pos_iff {a b c : ℝ} (ha : 0 < a) :
    (∃ z : ℂ, 0 < z.im ∧ a * z ^ 2 - b * z + c = 0) ↔ b ^ 2 < 4 * a * c := by
  constructor
  · rintro ⟨z, hz, h⟩
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [pow_two] at h1 h2
    have h3 : z.im * (2 * a * z.re - b) = 0 := by linarith
    have h4 : b = 2 * a * z.re := by linarith [(mul_eq_zero.mp h3).resolve_left hz.ne']
    have h5 : a * c = a ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
      rw [h4] at h1
      linear_combination a * h1
    have h6 : 0 < a ^ 2 * z.im ^ 2 := by positivity
    rw [h4]
    nlinarith
  · intro h
    have hd : 0 < 4 * a * c - b ^ 2 := by linarith
    obtain ⟨y, hy, h1⟩ : ∃ y, 0 < y ∧ y ^ 2 = 4 * a * c - b ^ 2 :=
      ⟨√(4 * a * c - b ^ 2), Real.sqrt_pos.mpr hd, Real.sq_sqrt hd.le⟩
    refine ⟨⟨b / (2 * a), y / (2 * a)⟩, by positivity, ?_⟩
    apply Complex.ext
    · simp [pow_two]
      field_simp
      linear_combination -h1
    · simp [pow_two]
      field_simp
      ring

/-- For zero parallel wave number there is a growing mode exactly if
`(ω_n - (1 + 5 τ / 3) ω_D)² < 4 τ ω_D (ω_T - (2 / 3) ω_n)`. -/
lemma exists_unstable_iff (hτ : 0 < τ) {φ : ℂ} (hφ : φ ≠ 0) :
    (∃ ω n u T, 0 < ω.im ∧ IsIonTemperatureGradientMode ωn ωT ωD τ 0 csq ω φ n u T) ↔
      (ωn - (1 + 5 * τ / 3) * ωD) ^ 2 < 4 * τ * (ωD * (ωT - 2 / 3 * ωn)) := by
  rw [← exists_im_pos_iff hτ]
  have key {ω : ℂ} (hω : 0 < ω.im) :
      (∃ n u T, IsIonTemperatureGradientMode ωn ωT ωD τ 0 csq ω φ n u T) ↔
        τ * ω ^ 2 - ((ωn - (1 + 5 * τ / 3) * ωD : ℝ) : ℂ) * ω +
          ((ωD * (ωT - 2 / 3 * ωn) : ℝ) : ℂ) = 0 := by
    have hω0 : ω ≠ 0 := by
      rintro rfl
      simp at hω
    rw [exists_ionTemperatureGradientMode_iff hω0 hφ, temperatureGradientDispersion_zero_iff hω0]
    push_cast
    rfl
  constructor
  · rintro ⟨ω, n, u, T, hω, h⟩
    exact ⟨ω, hω, (key hω).mp ⟨n, u, T, h⟩⟩
  · rintro ⟨ω, hω, h⟩
    obtain ⟨n, u, T, h1⟩ := (key hω).mpr h
    exact ⟨ω, n, u, T, hω, h1⟩

/-- Without curvature, or with a curvature and a temperature gradient in opposite directions, there
is no growing mode with zero parallel wave number. -/
lemma not_unstable_of_no_drive (hτ : 0 < τ) {φ : ℂ} (hφ : φ ≠ 0)
    (h : ωD * (ωT - 2 / 3 * ωn) ≤ 0) :
    ¬ ∃ ω n u T, 0 < ω.im ∧ IsIonTemperatureGradientMode ωn ωT ωD τ 0 csq ω φ n u T := by
  rw [exists_unstable_iff hτ hφ, not_lt]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (sq_nonneg _)

/-- For a flat density and unfavorable curvature the mode with zero parallel wave number grows
exactly if `ω_T` exceeds `(1 + 5 τ / 3)² ω_D / (4 τ)`. The critical gradient is proportional to the
curvature. -/
lemma exists_unstable_flat_density_iff (hτ : 0 < τ) (hD : 0 < ωD) {φ : ℂ} (hφ : φ ≠ 0) :
    (∃ ω n u T, 0 < ω.im ∧ IsIonTemperatureGradientMode 0 ωT ωD τ 0 csq ω φ n u T) ↔
      (1 + 5 * τ / 3) ^ 2 / (4 * τ) * ωD < ωT := by
  have h3 : (1 + 5 * τ / 3) ^ 2 / (4 * τ) * ωD < ωT ↔
      (1 + 5 * τ / 3) ^ 2 * ωD < ωT * (4 * τ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have h1 : (0 - (1 + 5 * τ / 3) * ωD) ^ 2 = ωD * ((1 + 5 * τ / 3) ^ 2 * ωD) := by ring
  have h2 : 4 * τ * (ωD * (ωT - 2 / 3 * 0)) = ωD * (ωT * (4 * τ)) := by ring
  rw [exists_unstable_iff hτ hφ, h3, h1, h2, mul_lt_mul_iff_right₀ hD]

end Plasma
