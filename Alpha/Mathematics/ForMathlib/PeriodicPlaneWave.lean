/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.PeriodicPlane
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!

# Plane waves with a complex amplitude and a complex frequency

Derivatives of plane waves multiply the complex amplitude.

## i. Overview

For integers `k` and `l` and complex numbers `a` and `s` the function
`Re (a exp (s t + i (k x + l y)))` is smooth and has the period `2 π` in `x` and `y`. The
derivatives with respect to `t`, `x` and `y` multiply the amplitude `a` by `s`, `i k` and `i l`.
Linear equations with constant coefficients for such waves are therefore algebraic equations for the
amplitudes.

## ii. Key results

- `PeriodicPlane.complexWave` : The wave.
- `PeriodicPlane.dt_complexWave`, `PeriodicPlane.dx_complexWave`,
  `PeriodicPlane.dy_complexWave` : The derivatives.
- `PeriodicPlane.bracket_complexWave` : The bracket of two waves with the same wave numbers and
  amplitudes in a real ratio is zero.
- `PeriodicPlane.complexWave_eq_zero_iff` : A wave is zero if and only if its amplitude is zero.

## iii. Table of contents

- A. Complex plane waves

## iv. References

* None.
-/

@[expose] public section

open Complex

namespace PeriodicPlane

/-!

## A. Complex plane waves

-/

variable (k l : ℤ) (s a b : ℂ)

/-- The wave `Re (a exp (s t + i (k x + l y)))`. -/
noncomputable def complexWave : PeriodicPlane :=
  ⟨fun q => Real.exp (s.re * q.1) * (a.re * Real.cos (s.im * q.1 + k * q.2.1 + l * q.2.2) -
      a.im * Real.sin (s.im * q.1 + k * q.2.1 + l * q.2.2)), by fun_prop, fun t x y => by
    have h : s.im * t + k * (x + 2 * Real.pi) + l * y =
        s.im * t + k * x + l * y + k * (2 * Real.pi) := by ring
    simp only [h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi], fun t x y => by
    have h : s.im * t + k * x + l * (y + 2 * Real.pi) =
        s.im * t + k * x + l * y + l * (2 * Real.pi) := by ring
    simp only [h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]⟩

/-- The value of the complex wave. -/
lemma complexWave_apply (t x y : ℝ) : complexWave k l s a (t, x, y) =
    Real.exp (s.re * t) * (a.re * Real.cos (s.im * t + k * x + l * y) -
      a.im * Real.sin (s.im * t + k * x + l * y)) := rfl

/-- The wave is the real part of a complex exponential. -/
lemma complexWave_eq_re (t x y : ℝ) :
    complexWave k l s a (t, x, y) = (a * exp (s * t + (k * x + l * y : ℝ) * I)).re := by
  rw [complexWave_apply, mul_re, exp_re, exp_im]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, mul_one,
    add_zero, add_im, mul_im, zero_add]
  rw [add_assoc (s.im * t)]
  ring

/-- The derivative with respect to time multiplies the amplitude by `s`. -/
lemma dt_complexWave : dt (complexWave k l s a) = complexWave k l s (s * a) := by
  ext ⟨t, x, y⟩
  refine (hasDerivAt_dt _ t x y).unique ?_
  have h1 : HasDerivAt (fun t => s.im * t + k * x + l * y) s.im t := by
    simpa using (((hasDerivAt_id t).const_mul s.im).add_const (k * x)).add_const (l * y)
  have h2 : HasDerivAt (fun t => s.re * t) s.re t := by
    simpa using (hasDerivAt_id t).const_mul s.re
  refine (h2.exp.fun_mul ((h1.cos.const_mul a.re).fun_sub (h1.sin.const_mul a.im))).congr_deriv ?_
  rw [complexWave_apply, mul_re, mul_im]
  ring

/-- The derivative with respect to `x` multiplies the amplitude by `i k`. -/
lemma dx_complexWave : dx (complexWave k l s a) = complexWave k l s (k * I * a) := by
  ext ⟨t, x, y⟩
  refine (hasDerivAt_dx _ t x y).unique ?_
  have h1 : HasDerivAt (fun x => s.im * t + k * x + l * y) k x := by
    simpa using (((hasDerivAt_id x).const_mul (k : ℝ)).const_add (s.im * t)).add_const (l * y)
  refine (((h1.cos.const_mul a.re).fun_sub (h1.sin.const_mul a.im)).const_mul
    (Real.exp (s.re * t))).congr_deriv ?_
  rw [complexWave_apply]
  simp only [neg_mul, mul_neg, mul_re, intCast_re, I_re, mul_zero, intCast_im, I_im, mul_one,
    sub_self, zero_mul, mul_im, add_zero, zero_sub, zero_add, mul_eq_mul_left_iff, Real.exp_ne_zero,
    or_false]
  ring

/-- The derivative with respect to `y` multiplies the amplitude by `i l`. -/
lemma dy_complexWave : dy (complexWave k l s a) = complexWave k l s (l * I * a) := by
  ext ⟨t, x, y⟩
  refine (hasDerivAt_dy _ t x y).unique ?_
  have h1 : HasDerivAt (fun y => s.im * t + k * x + l * y) l y := by
    simpa using ((hasDerivAt_id y).const_mul (l : ℝ)).const_add (s.im * t + k * x)
  refine (((h1.cos.const_mul a.re).fun_sub (h1.sin.const_mul a.im)).const_mul
    (Real.exp (s.re * t))).congr_deriv ?_
  rw [complexWave_apply]
  simp only [neg_mul, mul_neg, mul_re, intCast_re, I_re, mul_zero, intCast_im, I_im, mul_one,
    sub_self, zero_mul, mul_im, add_zero, zero_sub, zero_add, mul_eq_mul_left_iff, Real.exp_ne_zero,
    or_false]
  ring

/-- The sum of two waves with the same wave numbers and the same frequency. -/
lemma complexWave_add :
    complexWave k l s (a + b) = complexWave k l s a + complexWave k l s b := by
  ext ⟨t, x, y⟩
  simp only [add_apply, complexWave_apply, add_re, add_im]
  ring

/-- The product of a wave with a real number. -/
lemma complexWave_smul (c : ℝ) :
    complexWave k l s (c * a) = c • complexWave k l s a := by
  ext ⟨t, x, y⟩
  simp only [smul_apply, complexWave_apply, re_ofReal_mul, im_ofReal_mul]
  ring

/-- The difference of two waves with the same wave numbers and the same frequency. -/
lemma complexWave_sub :
    complexWave k l s (a - b) = complexWave k l s a - complexWave k l s b := by
  ext ⟨t, x, y⟩
  simp only [sub_apply, complexWave_apply, sub_re, sub_im]
  ring

/-- A wave is an eigenfunction of the Laplace operator. -/
lemma laplacian_complexWave :
    laplacian (complexWave k l s a) = -((k : ℝ) ^ 2 + (l : ℝ) ^ 2) • complexWave k l s a := by
  rw [laplacian, dx_complexWave, dx_complexWave, dy_complexWave, dy_complexWave,
    ← complexWave_add, ← complexWave_smul]
  congr 1
  push_cast
  linear_combination ((k : ℂ) ^ 2 * a + (l : ℂ) ^ 2 * a) * I_sq

/-- The bracket of two waves with the same wave numbers is zero. -/
lemma bracket_complexWave : bracket (complexWave k l s a) (complexWave k l s b) = 0 := by
  have hx (a : ℂ) : dx (complexWave k l s a) = (k : ℝ) • complexWave k l s (I * a) := by
    rw [dx_complexWave, ← complexWave_smul]
    push_cast
    rw [mul_assoc]
  have hy (a : ℂ) : dy (complexWave k l s a) = (l : ℝ) • complexWave k l s (I * a) := by
    rw [dy_complexWave, ← complexWave_smul]
    push_cast
    rw [mul_assoc]
  rw [bracket, hx, hy, hx, hy]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (k : ℝ), sub_self]

/-- A wave with wave numbers that are not both zero is zero if and only if its amplitude is
zero. -/
lemma complexWave_eq_zero_iff {k l : ℤ} (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0) :
    complexWave k l s a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hre : a.re = 0 := by
      have h1 := complexWave_apply k l s a 0 0 0
      simpa [h] using h1.symm
    have him : a.im = 0 := by
      set c := Real.pi / 2 / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)
      have h1 := complexWave_apply k l s a 0 (c * k) (c * l)
      have h2 : s.im * 0 + (k : ℝ) * (c * k) + l * (c * l) = Real.pi / 2 := by
        have : c * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) = Real.pi / 2 := div_mul_cancel₀ _ hkl
        linear_combination this
      rw [h2, h] at h1
      simpa using h1.symm
    exact Complex.ext hre him
  · rintro rfl
    ext ⟨t, x, y⟩
    simp [complexWave_apply]

end PeriodicPlane
