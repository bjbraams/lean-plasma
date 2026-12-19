/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!

# The power series of the plasma dispersion function and Gaussian moments

The coefficients of the series and a recurrence for Gaussian Cauchy integrals.

## i. Overview

The power series of the plasma dispersion function `Z` at zero has the coefficients `c 0 = i √π`,
`c 1 = -2` and `c (n + 2) = -2 c n / (n + 2)`. The integrals `∫ t ^ n exp (-t²) / (t - z) dt` for
`z` outside the real line satisfy a recurrence in `n` that reduces them to `Z z`.

## ii. Key results

- `iteratedDeriv_plasmaDispersion` : The recurrence for the derivatives.
- `hasSum_plasmaDispersion` : The power series at zero.
- `integral_pow_succ_mul_gaussian_div_sub` : The recurrence for the moments.

## iii. Table of contents

- A. The power series
- B. Moments

## iv. References

* [B. D. Fried and S. D. Conte, *The Plasma Dispersion Function*][friedconte1961]
* [A. Beresnyak, *NRL Plasma Formulary*][beresnyak2023], page 30
-/

public section

open Complex MeasureTheory Filter Topology

open scoped Real

/-!

## A. The power series

-/

/-- The coefficients of the power series of the plasma dispersion function at zero. -/
noncomputable def plasmaDispersionCoeff : ℕ → ℂ
  | 0 => I * (√π : ℝ)
  | 1 => -2
  | n + 2 => -2 * plasmaDispersionCoeff n / (n + 2)

/-- The coefficient of degree zero. -/
@[simp]
lemma plasmaDispersionCoeff_zero : plasmaDispersionCoeff 0 = I * (√π : ℝ) := by
  rw [plasmaDispersionCoeff]

/-- The coefficient of degree one. -/
@[simp]
lemma plasmaDispersionCoeff_one : plasmaDispersionCoeff 1 = -2 := by
  rw [plasmaDispersionCoeff]

/-- The recursion for the coefficients. -/
lemma plasmaDispersionCoeff_add_two (n : ℕ) :
    plasmaDispersionCoeff (n + 2) = -2 * plasmaDispersionCoeff n / (n + 2) := by
  rw [plasmaDispersionCoeff]

/-- The coefficients of the even powers are those of `i √π exp (-z²)`. -/
lemma plasmaDispersionCoeff_two_mul (m : ℕ) :
    plasmaDispersionCoeff (2 * m) = I * (√π : ℝ) * (-1) ^ m / m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h3 : 2 * (m : ℂ) + 2 ≠ 0 := by
      rw [← mul_add_one]
      exact mul_ne_zero two_ne_zero h1
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, plasmaDispersionCoeff_add_two, ih,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The recurrence for the derivatives of the plasma dispersion function. -/
lemma iteratedDeriv_plasmaDispersion (n : ℕ) (z : ℂ) :
    iteratedDeriv (n + 2) plasmaDispersion z = -2 * (z * iteratedDeriv (n + 1) plasmaDispersion z +
      (n + 1) * iteratedDeriv n plasmaDispersion z) := by
  have hs (m : ℕ) (w : ℂ) : HasDerivAt (iteratedDeriv m plasmaDispersion)
      (iteratedDeriv (m + 1) plasmaDispersion w) w := by
    rw [iteratedDeriv_succ]
    exact (differentiable_plasmaDispersion.contDiff.differentiable_iteratedDeriv m
      (WithTop.coe_lt_top _) w).hasDerivAt
  induction n generalizing z with
  | zero =>
    have h1 : iteratedDeriv 1 plasmaDispersion = fun z => -2 * (1 + z * plasmaDispersion z) := by
      rw [iteratedDeriv_one]
      exact funext fun w => (hasDerivAt_plasmaDispersion w).deriv
    have h2 := ((((hasDerivAt_id z).fun_mul (hs 0 z)).const_add 1).const_mul (-2))
    simp only [id, iteratedDeriv_zero, zero_add] at h2
    rw [← h1] at h2
    rw [(hs 1 z).unique h2, iteratedDeriv_zero]
    push_cast
    ring
  | succ n ih =>
    have h2 := (((hasDerivAt_id z).fun_mul (hs (n + 1) z)).fun_add
      ((hs n z).const_mul ((n : ℂ) + 1))).const_mul (-2)
    have h3 := (hs (n + 2) z).unique (h2.congr_of_eventuallyEq (Eventually.of_forall ih))
    rw [h3]
    simp only [id]
    push_cast
    ring

/-- The power series of the plasma dispersion function at zero. -/
lemma hasSum_plasmaDispersion (z : ℂ) :
    HasSum (fun n => plasmaDispersionCoeff n * z ^ n) (plasmaDispersion z) := by
  have hcoeff (n : ℕ) : ((n.factorial : ℂ))⁻¹ * iteratedDeriv n plasmaDispersion 0 =
      plasmaDispersionCoeff n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp [iteratedDeriv_one, (hasDerivAt_plasmaDispersion 0).deriv]
    | more n ih _ =>
      have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
      have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      rw [iteratedDeriv_plasmaDispersion, plasmaDispersionCoeff_add_two, ← ih,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [show (n : ℂ) + 1 + 1 = n + 2 by ring]
      field_simp
      ring
  refine (hasSum_taylorSeries_of_entire differentiable_plasmaDispersion 0 z).congr_fun
    fun n => ?_
  rw [sub_zero, ← hcoeff, smul_eq_mul, smul_eq_mul]
  ring

/-!

## B. Moments

-/

/-- The product of a power and a Gaussian function is integrable. -/
lemma integrable_pow_mul_gaussian (n : ℕ) :
    Integrable fun t : ℝ => (t : ℂ) ^ n * exp (-(t : ℂ) ^ 2) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq one_pos (s := n)
    (neg_one_lt_zero.trans_le n.cast_nonneg)).ofReal (𝕜 := ℂ)
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp

/-- The function `t ^ n exp (-t²) / (t - z)` is integrable if `z` is not real. -/
lemma integrable_pow_mul_gaussian_div_sub {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    Integrable fun t : ℝ => (t : ℂ) ^ n * exp (-(t : ℂ) ^ 2) / (t - z) := by
  have him (t : ℝ) : |z.im| ≤ ‖(t : ℂ) - z‖ := by
    have h := abs_im_le_norm ((t : ℂ) - z)
    rwa [sub_im, ofReal_im, zero_sub, abs_neg] at h
  have hne (t : ℝ) : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp ((abs_pos.mpr hz).trans_le (him t))
  have hc : Continuous fun t : ℝ => ((t : ℂ) - z)⁻¹ := Continuous.inv₀ (by fun_prop) hne
  refine (integrable_pow_mul_gaussian n).mul_bdd (c := |z.im|⁻¹) hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr hz) (him t)

/-- The recurrence for the moments `∫ t ^ n exp (-t²) / (t - z) dt`, where `z` is not real. -/
lemma integral_pow_succ_mul_gaussian_div_sub {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∫ t : ℝ, (t : ℂ) ^ (n + 1) * exp (-(t : ℂ) ^ 2) / (t - z) =
      z * (∫ t : ℝ, (t : ℂ) ^ n * exp (-(t : ℂ) ^ 2) / (t - z)) +
        ∫ t : ℝ, (t : ℂ) ^ n * exp (-(t : ℂ) ^ 2) := by
  rw [← integral_const_mul, ← integral_add
    ((integrable_pow_mul_gaussian_div_sub hz n).const_mul z) (integrable_pow_mul_gaussian n)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h : (t : ℂ) - z ≠ 0 := fun h => hz (by simpa using congrArg im h)
  field_simp
  ring
