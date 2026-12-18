/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import ForMathlib.SoninePolynomial
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!

# Sonine moments of a velocity distribution

The expansion coefficients of a distribution in Sonine polynomials.

## i. Overview

A distribution function that is close to a Maxwellian is expanded in Sonine polynomials of the
squared speed. Let the velocity `v` be measured in units of the thermal speed, so that the
Maxwellian is proportional to `exp(-|v|²)`. For the part of the distribution function with angular
degree `ℓ` the polynomials have the parameter `ℓ + 1/2`. They are orthogonal over
three-dimensional velocity space with the weight `|v|^(2ℓ) exp(-|v|²)`.

The result follows from the orthogonality on the half-line with the weight `x^(ℓ+1/2) exp(-x)`,
where `x = |v|²` is the kinetic energy in units of the temperature. For isotropic functions, with
`ℓ = 0`, the polynomials of degree zero and one are `1` and `3/2 - |v|²`. Their moments are the
density and the deviation of the temperature. For `ℓ = 1` the polynomials `1` and `5/2 - |v|²` give
the mean velocity and the conductive heat flux.

## ii. Key results

- `Plasma.KineticTheory.integral_sonine_radial` : The change of variables from energy to speed.
- `Plasma.KineticTheory.integral_sonine_mul_of_ne` : The orthogonality over velocity space.
- `Plasma.KineticTheory.integral_sonine_sq` : The normalization.

## iii. Table of contents

- A. The radial integrals
- B. The integrals over velocity space

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* R. Balescu, Transport Processes in Plasmas, volume 1. [ref: balescu_1988]
-/

@[expose] public section

namespace Plasma

namespace KineticTheory

open MeasureTheory Set

/-!

## A. The radial integrals

-/

/-- An integral over the speed with the weight `y^(2ℓ+2) exp(-y²)` is half of the integral over the
energy `x = y²` with the weight `x^(ℓ+1/2) exp(-x)`. -/
lemma integral_sonine_radial (ℓ : ℕ) (g : ℝ → ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * ℓ + 2) * (Real.exp (-y ^ 2) * g (y ^ 2)) =
      1 / 2 * ∫ x in Ioi (0 : ℝ), x ^ ((ℓ : ℝ) + 1 / 2) * Real.exp (-x) * g x := by
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun x => x ^ ((ℓ : ℝ) + 1 / 2) * Real.exp (-x) * g x)
    (p := 2) two_pos, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have h1 : (y ^ 2) ^ ((ℓ : ℝ) + 1 / 2) = y ^ (2 * ℓ + 1) := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h2 : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [smul_eq_mul, Real.rpow_ofNat, h1, h2, Real.rpow_one]
  ring

/-!

## B. The integrals over velocity space

-/

/-- The integral over velocity space of a function of the speed with angular degree `ℓ`. -/
private lemma integral_sonine_space (ℓ : ℕ) (g : ℝ → ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ (2 * ℓ) * (Real.exp (-‖v‖ ^ 2) * g (‖v‖ ^ 2)) =
      2 * Real.pi * ∫ x in Ioi (0 : ℝ), x ^ ((ℓ : ℝ) + 1 / 2) * Real.exp (-x) * g x := by
  have hV : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  rw [integral_fun_norm_addHaar volume fun y => y ^ (2 * ℓ) * (Real.exp (-y ^ 2) * g (y ^ 2))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul,
    nsmul_eq_mul, hV]
  have h : ∫ y in Ioi (0 : ℝ), y ^ 2 * (y ^ (2 * ℓ) * (Real.exp (-y ^ 2) * g (y ^ 2))) =
      1 / 2 * ∫ x in Ioi (0 : ℝ), x ^ ((ℓ : ℝ) + 1 / 2) * Real.exp (-x) * g x := by
    rw [← integral_sonine_radial]
    congr 1
    funext y
    ring
  rw [h]
  push_cast
  ring

/-- Sonine polynomials of different degrees in the squared speed are orthogonal with the weight
`|v|^(2ℓ) exp(-|v|²)` over velocity space. -/
lemma integral_sonine_mul_of_ne (ℓ : ℕ) {n m : ℕ} (h : n ≠ m) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ (2 * ℓ) * (Real.exp (-‖v‖ ^ 2) *
      ((soninePolynomial (ℓ + 1 / 2) n).eval (‖v‖ ^ 2) *
        (soninePolynomial (ℓ + 1 / 2) m).eval (‖v‖ ^ 2))) = 0 := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  rw [integral_sonine_space ℓ fun x => (soninePolynomial (ℓ + 1 / 2) n).eval x *
    (soninePolynomial (ℓ + 1 / 2) m).eval x, integral_soninePolynomial_mul_of_ne (by linarith) h,
    mul_zero]

/-- The normalization of the Sonine polynomials over velocity space. -/
lemma integral_sonine_sq (ℓ n : ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ (2 * ℓ) * (Real.exp (-‖v‖ ^ 2) *
      (soninePolynomial (ℓ + 1 / 2) n).eval (‖v‖ ^ 2) ^ 2) =
        2 * Real.pi * (Real.Gamma (n + ℓ + 3 / 2) / n.factorial) := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  rw [integral_sonine_space ℓ fun x => (soninePolynomial (ℓ + 1 / 2) n).eval x ^ 2,
    integral_soninePolynomial_sq (by linarith)]
  rw [show (n : ℝ) + (ℓ + 1 / 2) + 1 = n + ℓ + 3 / 2 by ring]

end KineticTheory

end Plasma
