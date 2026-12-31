/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.PeriodicPlane.Wave
public import Alpha.Plasma.DriftWaves.HasegawaWakatani
import Mathlib.Analysis.Complex.Polynomial.Basic
/-!

# The resistive drift-wave instability

Parallel resistivity makes drift waves grow.

## i. Overview

A plane wave `φ = Re (a exp (s t + i (k x + l y)))`, `n = Re (b exp (s t + i (k x + l y)))` with the
same wave numbers for the potential and the density is an exact solution of the
Hasegawa–Wakatani equations if the amplitudes satisfy two linear equations, because the nonlinear
terms vanish. With `K² = k² + l²` the condition for amplitudes different from zero is

`K² s² + α (σ + K²) s + i α κ l = 0`.

The number `σ ≥ 0` is the square of the ratio of the unit of length and the ion sound gyroradius.

The frequency is `ω = i s`. If `α > 0` and `κ l ≠ 0`, then one of the two roots has a positive real
part. The wave grows for each value of the parallel conductivity, since the potential lags
behind the density.

For large `α` and `l ≠ 0` the growing root tends to `-i κ l / (σ + K²)`, the frequency of a wave of
the Hasegawa–Mima equation, and the density follows the potential, `n = σ φ`. For zonal modes with
`l = 0` the response of the electrons along the magnetic field is different, and the equations in
this form do not describe it.

## ii. Key results

- `Plasma.isHasegawaWakatani_complexWave_iff` : The linear equations for the amplitudes.
- `Plasma.isHasegawaWakatani_wave_iff` : The dispersion relation.
- `Plasma.exists_growing_wave` : A growing wave.
- `Plasma.norm_adiabatic_frequency_sub_le` : The limit of large parallel conductivity.
- `Plasma.norm_density_sub_potential_le` : The response of the density in this limit.

## iii. Table of contents

- A. The dispersion relation
- B. Growth
- C. The limit of large parallel conductivity

## iv. References

* M. Wakatani and A. Hasegawa, A collisional drift wave description of plasma edge turbulence.
  [ref: wakatani_hasegawa_1984]
* W. Horton, Drift waves and transport. [ref: horton_1999]
-/

@[expose] public section

namespace Plasma

open Complex PeriodicPlane

variable {σ α κ : ℝ} {k l : ℤ} {s a b : ℂ}

/-!

## A. The dispersion relation

-/

/-- A pair of waves satisfies the Hasegawa–Wakatani equations if and only if the amplitudes `a` of
the potential and `b` of the density satisfy two linear equations. -/
lemma isHasegawaWakatani_complexWave_iff (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0) :
    IsHasegawaWakatani σ α κ (complexWave k l s a) (complexWave k l s b) ↔
      -((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * s * a = α * (σ * a - b) ∧
        s * b = α * (σ * a - b) - κ * (l * I * a) := by
  have h1 : dt (laplacian (complexWave k l s a)) +
      bracket (complexWave k l s a) (laplacian (complexWave k l s a)) -
        α • (σ • complexWave k l s a - complexWave k l s b) =
      complexWave k l s (-((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * s * a - α * (σ * a - b)) := by
    rw [laplacian_complexWave, ← complexWave_smul, bracket_complexWave, dt_complexWave, add_zero,
      ← complexWave_smul, ← complexWave_sub, ← complexWave_smul, ← complexWave_sub]
    congr 1
    push_cast
    ring
  have h2 : dt (complexWave k l s b) + bracket (complexWave k l s a) (complexWave k l s b) -
        (α • (σ • complexWave k l s a - complexWave k l s b) - κ • dy (complexWave k l s a)) =
      complexWave k l s (s * b - (α * (σ * a - b) - κ * (l * I * a))) := by
    rw [bracket_complexWave, dt_complexWave, dy_complexWave, add_zero,
      ← complexWave_smul, ← complexWave_sub, ← complexWave_smul, ← complexWave_smul,
      ← complexWave_sub, ← complexWave_sub]
  constructor
  · intro h
    have h3 := sub_eq_zero.mpr h.vorticity
    have h4 := sub_eq_zero.mpr h.density
    rw [h1, complexWave_eq_zero_iff _ _ hkl] at h3
    rw [h2, complexWave_eq_zero_iff _ _ hkl] at h4
    exact ⟨sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩
  · rintro ⟨h3, h4⟩
    constructor
    · rw [← sub_eq_zero, h1, complexWave_eq_zero_iff _ _ hkl, h3, sub_self]
    · rw [← sub_eq_zero, h2, complexWave_eq_zero_iff _ _ hkl, h4, sub_self]

/-- The polynomial `K² s² + α (σ + K²) s + i α κ l` in the growth rate `s`, where `K²` is the square
of the wave number. -/
noncomputable def resistiveDispersion (σ α κ : ℝ) (k l : ℤ) (s : ℂ) : ℂ :=
  ((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * s ^ 2 + α * (σ + ((k : ℂ) ^ 2 + (l : ℂ) ^ 2)) * s + I * α * κ * l

/-- The amplitude of the density for a given amplitude of the potential. -/
noncomputable def densityAmplitude (σ α : ℝ) (k l : ℤ) (s a : ℂ) : ℂ :=
  (σ + ((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * s / α) * a

/-- Waves with the amplitude `a ≠ 0` of the potential exist exactly for the roots of the dispersion
polynomial, and the amplitude of the density is then determined. -/
lemma isHasegawaWakatani_wave_iff (hα : α ≠ 0) (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0)
    (ha : a ≠ 0) : IsHasegawaWakatani σ α κ (complexWave k l s a) (complexWave k l s b) ↔
      resistiveDispersion σ α κ k l s = 0 ∧ b = densityAmplitude σ α k l s a := by
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα
  rw [isHasegawaWakatani_complexWave_iff hkl, densityAmplitude, resistiveDispersion]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = (σ + ((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * s / α) * a := by
      field_simp
      linear_combination h1
    refine ⟨mul_right_cancel₀ ha ?_, hb⟩
    linear_combination α * h2 - (α + s) * h1
  · rintro ⟨h1, rfl⟩
    constructor
    · field_simp
      ring
    · field_simp
      linear_combination h1

/-!

## B. Growth

-/

/-- The dispersion polynomial divided by the square of the wave number. -/
private lemma resistiveDispersion_eq_zero_iff (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0) (s : ℂ) :
    resistiveDispersion σ α κ k l s = 0 ↔
      s ^ 2 + (α * (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) : ℝ) * s +
        I * (α * κ * l / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) : ℝ) = 0 := by
  have hK : ((k : ℂ) ^ 2 + (l : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hkl
  have h : resistiveDispersion σ α κ k l s = ((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * (s ^ 2 +
      (α * (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) : ℝ) * s +
        I * (α * κ * l / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) : ℝ)) := by
    rw [resistiveDispersion]
    push_cast
    field_simp
  rw [h, mul_eq_zero, or_iff_right hK]

/-- For a positive parallel conductivity, a density gradient and a wave number `l ≠ 0` the
dispersion polynomial has a root with positive real part. -/
lemma exists_growing_root (hσ : 0 ≤ σ) (hα : 0 < α) (hκ : κ ≠ 0) (hl : l ≠ 0) (k : ℤ) :
    ∃ s : ℂ, 0 < s.re ∧ resistiveDispersion σ α κ k l s = 0 := by
  have hl' : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hK : 0 < (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := by positivity
  set A := α * (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) with hA
  set C := α * κ * l / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) with hC
  have hA0 : 0 < A := by positivity
  have hC0 : C ≠ 0 := by positivity
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((A : ℂ) ^ 2 / 4 - I * C) two_pos
  have hre : r.re ^ 2 - r.im ^ 2 = A ^ 2 / 4 := by
    have h := congrArg Complex.re hr
    simp [pow_two] at h
    linarith
  have him : 2 * (r.re * r.im) = -C := by
    have h := congrArg Complex.im hr
    simp [pow_two] at h
    linarith
  have him0 : r.im ≠ 0 := by
    intro h
    rw [h] at him
    exact hC0 (by linarith)
  have hlarge : A / 2 < |r.re| := by
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [sq_abs]
    nlinarith [sq_pos_of_ne_zero him0]
  have hroot (r : ℂ) (hr : r ^ 2 = (A : ℂ) ^ 2 / 4 - I * C) :
      resistiveDispersion σ α κ k l (r - (A / 2 : ℝ)) = 0 := by
    rw [resistiveDispersion_eq_zero_iff hK.ne', ← hA, ← hC]
    push_cast
    linear_combination hr
  rcases le_total 0 r.re with h | h
  · refine ⟨r - (A / 2 : ℝ), ?_, hroot r hr⟩
    rw [abs_of_nonneg h] at hlarge
    rw [sub_re, ofReal_re]
    linarith
  · refine ⟨-r - (A / 2 : ℝ), ?_, hroot (-r) (by rw [neg_sq, hr])⟩
    rw [abs_of_nonpos h] at hlarge
    rw [sub_re, neg_re, ofReal_re]
    linarith

/-- The Hasegawa–Wakatani equations have an exponentially growing wave for each wave number `k` and
each `l ≠ 0` if the parallel conductivity is positive and the density has a gradient. -/
lemma exists_growing_wave (hσ : 0 ≤ σ) (hα : 0 < α) (hκ : κ ≠ 0) (hl : l ≠ 0) (k : ℤ) :
    ∃ s b : ℂ, 0 < s.re ∧
      IsHasegawaWakatani σ α κ (complexWave k l s 1) (complexWave k l s b) := by
  have hl' : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  obtain ⟨s, hs, h⟩ := exists_growing_root hσ hα hκ hl k
  exact ⟨s, densityAmplitude σ α k l s 1, hs,
    (isHasegawaWakatani_wave_iff hα.ne' (by positivity) one_ne_zero).mpr ⟨h, rfl⟩⟩

/-!

## C. The limit of large parallel conductivity

-/

/-- A root that does not decay is at most as large as the frequency `κ l / (σ + K²)`. -/
lemma norm_root_le (hσ : 0 ≤ σ) (hα : 0 < α) (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0)
    (hs : 0 ≤ s.re)
    (h : resistiveDispersion σ α κ k l s = 0) :
    ‖s‖ ≤ |κ * l| / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) := by
  have hK : 0 < (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) hkl.symm
  rw [resistiveDispersion_eq_zero_iff hkl] at h
  set A := α * (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) with hA
  set C := α * κ * l / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) with hC
  have hA0 : 0 < A := by positivity
  have h1 : ‖s‖ * ‖s + A‖ = |C| := by
    have h2 : s * (s + A) = -(I * C) := by linear_combination h
    rw [← norm_mul, h2, norm_neg, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  have h3 : A ≤ ‖s + A‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, ofReal_re]
    linarith
  have h4 : ‖s‖ * A ≤ |C| := h1 ▸ mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have h5 : |C| = α * |κ * l| / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) := by
    rw [hC, abs_div, abs_of_pos hK, mul_assoc, abs_mul, abs_of_pos hα]
  rw [h5, hA] at h4
  rw [le_div_iff₀ (by positivity)]
  field_simp at h4
  rwa [mul_comm (l : ℝ)] at h4

/-- For large parallel conductivity a root that does not decay is close to `-i κ l / (σ + K²)`, the
value for a wave of the Hasegawa–Mima equation. The growth rate tends to zero at least as fast as `1
/ α`. -/
lemma norm_adiabatic_frequency_sub_le (hσ : 0 ≤ σ) (hα : 0 < α)
    (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0)
    (hs : 0 ≤ s.re) (h : resistiveDispersion σ α κ k l s = 0) :
    ‖s - -(I * (κ * l / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) : ℝ))‖ ≤
      ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) *
        (|κ * l| / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2))) ^ 2 / α := by
  have hK : 0 < (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) hkl.symm
  have h1 := norm_root_le hσ hα hkl hs h
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  have hK' : ((σ : ℂ) + ((k : ℂ) ^ 2 + (l : ℂ) ^ 2)) ≠ 0 := by
    have h2 : (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) ≠ 0 := by positivity
    exact_mod_cast h2
  have h3 : s - -(I * (κ * l / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) : ℝ)) =
      (-(((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) / α) : ℝ) * s ^ 2 := by
    rw [resistiveDispersion] at h
    push_cast
    field_simp
    linear_combination h
  rw [h3, norm_mul, norm_real, norm_neg, norm_pow, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) / α *
        (|κ * l| / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2))) ^ 2 := by gcongr
    _ = _ := by ring

/-- For large parallel conductivity the density of a wave that does not decay follows the
potential, `n = σ φ`. -/
lemma norm_density_sub_potential_le (hσ : 0 ≤ σ) (hα : 0 < α)
    (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0)
    (hs : 0 ≤ s.re) (h : resistiveDispersion σ α κ k l s = 0) (a : ℂ) :
    ‖densityAmplitude σ α k l s a - σ * a‖ ≤ ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) *
      (|κ * l| / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2))) / α * ‖a‖ := by
  have hK : 0 < (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) hkl.symm
  have h1 := norm_root_le hσ hα hkl hs h
  have h2 : densityAmplitude σ α k l s a - σ * a =
      (((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / α : ℝ) * s * a := by
    rw [densityAmplitude]
    push_cast
    ring
  rw [h2, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / α *
        (|κ * l| / (σ + ((k : ℝ) ^ 2 + (l : ℝ) ^ 2))) * ‖a‖ := by gcongr
    _ = _ := by ring

end Plasma
