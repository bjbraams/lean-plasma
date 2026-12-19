/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
/-!

# The plasma dispersion function in terms of the squared argument

The function `1 + z Z(z)` as a function of `z²` on the upper half-plane.

## i. Overview

For `0 < im z` the function `1 + z Z(z)` is the integral of `t² / (t² - z²)` with the weight
`exp (-t²) / √π`. The function depends on `z²` only, and it maps the values of `z²` in the upper
half-plane to the upper half-plane.

## ii. Key results

- `one_add_mul_plasmaDispersion_eq_integral` : The integral.
- `exists_im_one_add_mul_plasmaDispersion` : The imaginary part is a nonnegative multiple of that of
  `z²`.

## iii. Table of contents

- A. The function of the squared argument

## iv. References

* None.
-/

public section

open Complex MeasureTheory

open scoped Real

/-!

## A. The function of the squared argument

-/

/-- A real number is different from a number in the open upper half-plane. -/
private lemma ofReal_ne {z : ℂ} (hz : 0 < z.im) (t : ℝ) : (t : ℂ) - z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp only [sub_im, ofReal_im, zero_im] at h1
  linarith

/-- The sum of a real number and a number in the open upper half-plane is not zero. -/
private lemma ofReal_add_ne {z : ℂ} (hz : 0 < z.im) (t : ℝ) : (t : ℂ) + z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp only [add_im, ofReal_im, zero_im] at h1
  linarith

/-- The function `t exp (-t²) / (t - z)` is integrable for `z` in the open upper half-plane. -/
private lemma integrable_mul_gaussian_div_sub {z : ℂ} (hz : 0 < z.im) :
    Integrable fun t : ℝ => t * exp (-(t : ℂ) ^ 2) / (t - z) := by
  have hg : Integrable fun t : ℝ => exp (-(t : ℂ) ^ 2) := by
    have h := (integrable_exp_neg_mul_sq one_pos).ofReal (𝕜 := ℂ)
    refine h.congr (.of_forall fun t => ?_)
    simp
  refine (hg.add ((integrable_gaussian_div_sub hz).const_mul z)).congr (.of_forall fun t => ?_)
  have := ofReal_ne hz t
  simp only [Pi.add_apply]
  field_simp
  ring

/-- The symmetric part of the integrand of the Cauchy integral. -/
private lemma symmetric_eq {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    (t : ℂ) ^ 2 / ((t : ℂ) ^ 2 - z ^ 2) * exp (-(t : ℂ) ^ 2) =
      (t * exp (-(t : ℂ) ^ 2) / (t - z) +
        ((-t : ℝ) : ℂ) * exp (-((-t : ℝ) : ℂ) ^ 2) / ((-t : ℝ) - z)) / 2 := by
  have h2 := ofReal_ne hz t
  have h3 := ofReal_add_ne hz t
  have h4 : (-(t : ℂ)) - z ≠ 0 := fun h => h3 (by linear_combination -h)
  have h5 : (t : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h3 h2
  simp only [ofReal_neg, neg_sq]
  field_simp
  ring

/-- The symmetric integrand of `1 + z Z(z)` is integrable. -/
lemma integrable_sq_mul_gaussian_div {z : ℂ} (hz : 0 < z.im) :
    Integrable fun t : ℝ => (t : ℂ) ^ 2 / ((t : ℂ) ^ 2 - z ^ 2) * exp (-(t : ℂ) ^ 2) := by
  have h1 := integrable_mul_gaussian_div_sub hz
  exact ((h1.add h1.comp_neg).div_const 2).congr (.of_forall fun t => (symmetric_eq hz t).symm)

/-- The function `1 + z Z(z)` in the upper half-plane as an integral that depends on `z²`. -/
lemma one_add_mul_plasmaDispersion_eq_integral {z : ℂ} (hz : 0 < z.im) :
    1 + z * plasmaDispersion z = ((√π : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (t : ℂ) ^ 2 / ((t : ℂ) ^ 2 - z ^ 2) * exp (-(t : ℂ) ^ 2) := by
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 := integrable_mul_gaussian_div_sub hz
  have h2 := integral_mul_gaussian_div_sub hz
  have h3 : ∫ t : ℝ, (t : ℂ) ^ 2 / ((t : ℂ) ^ 2 - z ^ 2) * exp (-(t : ℂ) ^ 2) =
      ∫ t : ℝ, t * exp (-(t : ℂ) ^ 2) / (t - z) := by
    have h4 := integral_neg_eq_self (μ := volume)
      (fun t : ℝ => (t : ℂ) * exp (-(t : ℂ) ^ 2) / (t - z))
    have h5 := integral_add h1 h1.comp_neg
    rw [h4] at h5
    have h6 : ∫ t : ℝ, (t : ℂ) ^ 2 / ((t : ℂ) ^ 2 - z ^ 2) * exp (-(t : ℂ) ^ 2) =
        ∫ t : ℝ, (t * exp (-(t : ℂ) ^ 2) / (t - z) +
          ((-t : ℝ) : ℂ) * exp (-((-t : ℝ) : ℂ) ^ 2) / ((-t : ℝ) - z)) / 2 :=
      integral_congr_ae (.of_forall fun t => symmetric_eq hz t)
    rw [h6, integral_div, h5]
    ring
  rw [h3, h2, plasmaDispersion_eq_integral hz]
  field_simp

/-- The imaginary part of `1 + z Z(z)` is a nonnegative multiple of the imaginary part of `z²`. -/
lemma exists_im_one_add_mul_plasmaDispersion {z : ℂ} (hz : 0 < z.im) :
    ∃ c : ℝ, 0 ≤ c ∧ (1 + z * plasmaDispersion z).im = c * (z ^ 2).im := by
  refine ⟨(√π)⁻¹ * ∫ t : ℝ, t ^ 2 / normSq ((t : ℂ) ^ 2 - z ^ 2) * Real.exp (-t ^ 2), ?_, ?_⟩
  · refine mul_nonneg (by positivity) (integral_nonneg fun t => ?_)
    exact mul_nonneg (div_nonneg (sq_nonneg t) (normSq_nonneg _)) (Real.exp_pos _).le
  · rw [one_add_mul_plasmaDispersion_eq_integral hz, ← ofReal_inv, im_ofReal_mul, mul_assoc,
      ← integral_mul_const]
    congr 1
    refine (integral_im (integrable_sq_mul_gaussian_div hz)).symm.trans ?_
    refine integral_congr_ae (.of_forall fun t => ?_)
    have h1 : exp (-(t : ℂ) ^ 2) = ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    change ((t : ℂ) ^ 2 / ((t : ℂ) ^ 2 - z ^ 2) * exp (-(t : ℂ) ^ 2)).im = _
    rw [h1, im_mul_ofReal, h2, div_im, ofReal_re, ofReal_im, sub_im, ofReal_im]
    simp only [← h2]
    generalize normSq ((t : ℂ) ^ 2 - z ^ 2) = q
    ring

end
