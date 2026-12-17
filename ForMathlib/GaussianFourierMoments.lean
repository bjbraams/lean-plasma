/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# Fourier integrals of a Gaussian function with polynomial factors

Fourier integrals of `exp (-β x²)`, `x exp (-β x²)` and `x² exp (-β x²)`.

## i. Overview

For `β > 0` the Fourier integrals of `exp (-β x²)`, `x exp (-β x²)` and `x² exp (-β x²)` are the
product of `√(π / β) exp (-a² / (4 β))` and a polynomial in the frequency `a`. Products of a
Gaussian function and a power of `1 + |x|` are integrable.

## ii. Key results

- `integrable_one_add_abs_pow_mul_exp_neg_mul_sq` : The integrability.
- `integral_cexp_mul_gaussian`, `integral_mul_cexp_mul_gaussian`,
  `integral_sq_mul_cexp_mul_gaussian` : The Fourier integrals.

## iii. Table of contents

- A. Fourier integrals with polynomial factors

## iv. References

* None.
-/

public section

open Complex MeasureTheory Filter

/-!

## A. Fourier integrals with polynomial factors

-/

/-- A Gaussian function dominates every power of `1 + |x|`. -/
lemma exists_one_add_abs_pow_mul_exp_neg_mul_sq_le {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, (1 + |x|) ^ N * Real.exp (-β * x ^ 2) ≤ C * Real.exp (-(β / 2) * x ^ 2) := by
  refine ⟨N.factorial * Real.exp (1 + 1 / (2 * β)), fun x => ?_⟩
  have h1 : (1 + |x|) ^ N ≤ N.factorial * Real.exp (1 + |x|) := by
    have h := Real.pow_div_factorial_le_exp (1 + |x|) (by positivity) N
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have h2 : |x| ≤ 1 / (2 * β) + β / 2 * x ^ 2 := by
    have h : 0 ≤ β / 2 * (|x| - 1 / β) ^ 2 := by positivity
    have he : β / 2 * (|x| - 1 / β) ^ 2 = β / 2 * x ^ 2 - |x| + 1 / (2 * β) := by
      rw [← sq_abs x]
      field_simp
      ring
    linarith
  calc (1 + |x|) ^ N * Real.exp (-β * x ^ 2)
      ≤ N.factorial * Real.exp (1 + |x|) * Real.exp (-β * x ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = N.factorial * Real.exp (1 + |x| + -β * x ^ 2) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ N.factorial * Real.exp (1 + 1 / (2 * β) + -(β / 2) * x ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith
    _ = _ := by rw [Real.exp_add _ (-(β / 2) * x ^ 2), mul_assoc]

/-- The product of a Gaussian function and a power of `1 + |x|` is integrable. -/
lemma integrable_one_add_abs_pow_mul_exp_neg_mul_sq {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    Integrable fun x : ℝ => (1 + |x|) ^ N * Real.exp (-β * x ^ 2) := by
  obtain ⟨C, hC⟩ := exists_one_add_abs_pow_mul_exp_neg_mul_sq_le hβ N
  have hc : Continuous fun x : ℝ => (1 + |x|) ^ N * Real.exp (-β * x ^ 2) := by fun_prop
  refine ((integrable_exp_neg_mul_sq (half_pos hβ)).const_mul C).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC x

/-- The product of a continuous function that is bounded by a power of `1 + |x|` and a Gaussian
function is integrable. -/
lemma integrable_mul_exp_neg_mul_sq_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {β : ℝ} (hβ : 0 < β) {g : ℝ → E} (hg : Continuous g) {C : ℝ}
    {N : ℕ} (hC : ∀ x, ‖g x‖ ≤ C * (1 + |x|) ^ N) :
    Integrable fun x : ℝ => Real.exp (-β * x ^ 2) • g x := by
  refine ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq hβ N).const_mul C).mono'
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-β * x ^ 2) • g x).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  nlinarith [hC x, Real.exp_pos (-β * x ^ 2)]

/-- The product of a power of `x`, the phase `exp (i a x)` and the Gaussian function `exp (-β x²)`
is integrable. -/
private lemma integrable_pow_mul_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a : ℝ) (n : ℕ) :
    Integrable fun x : ℝ => (x : ℂ) ^ n * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)) := by
  have h := integrable_mul_exp_neg_mul_sq_of_le hβ (C := 1) (N := n)
    (g := fun x : ℝ => (x : ℂ) ^ n * exp (I * a * x)) (by fun_prop) fun x => ?_
  · refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [real_smul]
    ring
  · have he : I * a * x = ((a * x : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he, norm_mul, norm_exp_ofReal_mul_I, mul_one, one_mul, norm_pow, norm_real,
      Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) (by linarith) n

/-- The integrand of the Fourier integral of a Gaussian function is integrable. -/
lemma integrable_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Integrable fun x : ℝ => exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ) := by
  simpa using integrable_pow_mul_cexp_mul_gaussian hβ a 0

/-- The integrand of the Fourier integral of `x exp (-β x²)` is integrable. -/
lemma integrable_mul_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Integrable fun x : ℝ => (x : ℂ) * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)) := by
  simpa using integrable_pow_mul_cexp_mul_gaussian hβ a 1

/-- The integrand of the Fourier integral of `x² exp (-β x²)` is integrable. -/
lemma integrable_sq_mul_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Integrable fun x : ℝ => (x : ℂ) ^ 2 * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)) :=
  integrable_pow_mul_cexp_mul_gaussian hβ a 2

/-- The Fourier integral of a Gaussian function. -/
lemma integral_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    ∫ x : ℝ, exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ) =
      (√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) : ℝ) := by
  have h := fourierIntegral_gaussian (b := (β : ℂ)) (by simpa using hβ) (a : ℂ)
  have hs : (Real.pi / β : ℂ) ^ (1 / 2 : ℂ) = (√(Real.pi / β) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    norm_num
  rw [hs] at h
  push_cast
  rw [← h]

/-- The derivative of `exp (i a x) exp (-β x²)` is the function itself times `i a - 2 β x`. -/
private lemma hasDerivAt_cexp_mul_gaussian (β a x : ℝ) :
    HasDerivAt (fun x : ℝ => exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ))
      ((I * a - 2 * β * x) * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ))) x := by
  have h1 : HasDerivAt (fun x : ℝ => exp (I * a * x)) (exp (I * a * x) * (I * a)) x := by
    have h := ((hasDerivAt_id x).ofReal_comp.const_mul (I * a)).cexp
    simpa using h
  have h2 : HasDerivAt (fun x : ℝ => (Real.exp (-β * x ^ 2) : ℂ))
      ((Real.exp (-β * x ^ 2) * (-β * (2 * x)) : ℝ) : ℂ) x := by
    have h := ((hasDerivAt_pow 2 x).const_mul (-β)).exp.ofReal_comp
    simpa using h
  refine (h1.fun_mul h2).congr_deriv ?_
  push_cast
  ring

/-- The Fourier integral of `x exp (-β x²)`. -/
lemma integral_mul_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    ∫ x : ℝ, (x : ℂ) * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)) =
      I * a / (2 * β) * (√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) : ℝ) := by
  have h0 := integrable_cexp_mul_gaussian hβ a
  have h1 := integrable_mul_cexp_mul_gaussian hβ a
  have he (x : ℝ) : (I * a - 2 * β * x) * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)) =
      I * a * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)) -
        2 * β * (x * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ))) := by ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_cexp_mul_gaussian β a)
    (((h0.const_mul (I * a)).sub (h1.const_mul (2 * β : ℂ))).congr
      (Eventually.of_forall fun x => (he x).symm)) h0
  simp only [he] at hz
  rw [integral_sub (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_cexp_mul_gaussian hβ] at hz
  have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  generalize ((√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) : ℝ) : ℂ) = J at hz ⊢
  generalize (∫ x : ℝ, (x : ℂ) * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ))) = K at hz ⊢
  field_simp
  linear_combination -hz

/-- The Fourier integral of `x² exp (-β x²)`. -/
lemma integral_sq_mul_cexp_mul_gaussian {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    ∫ x : ℝ, (x : ℂ) ^ 2 * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)) =
      (1 / (2 * β) - a ^ 2 / (4 * β ^ 2)) *
        (√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) : ℝ) := by
  have h0 := integrable_cexp_mul_gaussian hβ a
  have h1 := integrable_mul_cexp_mul_gaussian hβ a
  have h2 := integrable_sq_mul_cexp_mul_gaussian hβ a
  have hd (x : ℝ) : HasDerivAt
      (fun x : ℝ => (x : ℂ) * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)))
      (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ) +
        I * a * (x * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ))) -
        2 * β * ((x : ℂ) ^ 2 * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ)))) x := by
    refine ((hasDerivAt_id x).ofReal_comp.fun_mul
      (hasDerivAt_cexp_mul_gaussian β a x)).congr_deriv ?_
    simp only [id, ofReal_one]
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((h0.add (h1.const_mul (I * a))).sub (h2.const_mul (2 * β : ℂ))) h1
  rw [integral_sub (by exact h0.add (h1.const_mul _)) (h2.const_mul _),
    integral_add h0 (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_cexp_mul_gaussian hβ, integral_mul_cexp_mul_gaussian hβ] at hz
  have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  generalize ((√(Real.pi / β) * Real.exp (-a ^ 2 / (4 * β)) : ℝ) : ℂ) = J at hz ⊢
  generalize (∫ x : ℝ, (x : ℂ) ^ 2 * (exp (I * a * x) * (Real.exp (-β * x ^ 2) : ℂ))) = K at hz ⊢
  field_simp at hz ⊢
  linear_combination -2 * hz + 2 * a ^ 2 * J * I_sq
