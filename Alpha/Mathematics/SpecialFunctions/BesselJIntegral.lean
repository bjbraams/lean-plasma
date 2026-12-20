/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.BesselJ
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Bessel.I
import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import Mathlib.Analysis.Analytic.IsolatedZeros
/-!

# Integral representation of the Bessel function `J₀`

The mean of a plane wave over a circle is `J₀`.

## i. Overview

The mean over a circle of a plane wave is a value of the Bessel function `J₀`,
`∫_{-π}^{π} exp (i x cos θ) dθ = 2 π J₀(x)`. The proof continues the corresponding formula for the
modified Bessel function `I₀` from real to imaginary arguments. Both sides are entire functions.

## ii. Key results

- `Complex.integral_exp_mul_cos` : The integral of `exp (z cos θ)` for complex `z`.
- `Real.integral_cexp_mul_cos` : The integral representation of `J₀`.
- `Real.integral_cexp_mul_cos_sub` : The same for a shifted angle.

## iii. Table of contents

- A. Integrals of the exponential of a cosine

## iv. References

* None.
-/

public section

open MeasureTheory Filter Topology

namespace Complex

/-!

## A. Integrals of the exponential of a cosine

-/

/-- The integral of `exp (z cos θ)` over a period is an entire function of `z`. -/
private lemma differentiable_integral_exp_mul_cos :
    Differentiable ℂ fun z : ℂ => ∫ θ in -Real.pi..Real.pi, exp (z * Real.cos θ) := by
  intro z₀
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (θ : ℝ) => exp (z * Real.cos θ))
    (F' := fun (z : ℂ) (θ : ℝ) => exp (z * Real.cos θ) * Real.cos θ)
    (bound := fun _ => Real.exp (‖z₀‖ + 1)) (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ ?_
      ?_).2.differentiableAt
  · exact Eventually.of_forall fun z =>
      (by fun_prop : Continuous fun θ : ℝ => exp (z * Real.cos θ)).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun θ : ℝ => exp (z₀ * Real.cos θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ =>
      exp (z₀ * Real.cos θ) * Real.cos θ).aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ z hz => ?_
    have h1 : ‖(Real.cos θ : ℂ)‖ ≤ 1 := by
      rw [norm_real]
      exact Real.abs_cos_le_one θ
    have h2 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h3 := norm_le_norm_add_norm_sub' z z₀
      have h4 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      linarith
    have h5 : ‖exp (z * Real.cos θ)‖ ≤ Real.exp (‖z₀‖ + 1) := by
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      nlinarith [norm_nonneg z, norm_nonneg (Real.cos θ : ℂ)]
    rw [norm_mul]
    nlinarith [norm_nonneg (exp (z * Real.cos θ)), norm_nonneg (Real.cos θ : ℂ)]
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun θ _ z _ => ?_
    simpa using ((hasDerivAt_id z).mul_const (Real.cos θ : ℂ)).cexp

/-- The integral of `exp (z cos θ)` over a period in terms of a hypergeometric function. -/
lemma integral_exp_mul_cos (z : ℂ) :
    ∫ θ in -Real.pi..Real.pi, exp (z * Real.cos θ) =
      2 * Real.pi * regularizedHGFun 0 {1} ((z / 2) ^ 2) := by
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => ∫ θ in -Real.pi..Real.pi, exp (z * Real.cos θ))
      Set.univ := fun z _ => differentiable_integral_exp_mul_cos.analyticAt z
  have hG : AnalyticOnNhd ℂ
      (fun z : ℂ => 2 * Real.pi * regularizedHGFun 0 {1} ((z / 2) ^ 2)) Set.univ := by
    refine fun z _ => Differentiable.analyticAt (fun z => ?_) z
    exact ((analyticAt_regularizedHGFun_zero _).differentiableAt.comp z
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (z / 2) ^ 2) z)).const_mul _
  have hreal (x : ℝ) : ∫ θ in -Real.pi..Real.pi, exp (x * Real.cos θ) =
      2 * Real.pi * regularizedHGFun 0 {1} (((x : ℂ) / 2) ^ 2) := by
    have h1 := Real.integral_exp_mul_cos_mul_cexp x 0
    simp only [Int.cast_zero, zero_mul, exp_zero, mul_one, Int.natAbs_zero, Nat.cast_zero] at h1
    have h2 : (regularizedHGFun 0 {1} (((x : ℂ) / 2) ^ 2)).im = 0 := by
      have h3 := regularizedHGFun_zero_singleton_ofReal_im 1 ((x / 2) ^ 2)
      push_cast at h3
      exact h3
    have h4 : (Real.besselI 0 x : ℂ) = regularizedHGFun 0 {1} (((x : ℂ) / 2) ^ 2) := by
      rw [Real.besselI_def]
      apply Complex.ext <;> simp [h2]
    rw [← h4, ← h1]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    push_cast
    rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∫ θ in -Real.pi..Real.pi, exp (z * Real.cos θ) =
      2 * Real.pi * regularizedHGFun 0 {1} ((z / 2) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    exact h1.frequently (Eventually.of_forall hreal).frequently
  exact congrFun (hF.eq_of_frequently_eq hG hfreq) z

end Complex

namespace Real

open Complex

/-- The Bessel function `J₀` is the mean of a plane wave over a circle. -/
lemma integral_cexp_mul_cos (x : ℝ) :
    ∫ θ in -π..π, cexp (x * Real.cos θ * I) = 2 * π * besselJZero x := by
  have h1 := Complex.integral_exp_mul_cos (x * I)
  have h2 : ((x : ℂ) * I / 2) ^ 2 = ((-(x / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (x : ℂ) ^ 2 / 4 * I_sq
  rw [h2, ← ofReal_besselJZero] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  ring

/-- The mean of a plane wave over a circle does not depend on the direction of the wave. -/
lemma integral_cexp_mul_cos_sub (x α : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, cexp (x * Real.cos (θ - α) * I) = 2 * π * besselJZero x := by
  have hper : Function.Periodic (fun θ : ℝ => cexp (x * Real.cos θ * I)) (2 * π) := by
    intro θ
    simp only [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun θ : ℝ => cexp (x * Real.cos θ * I)) α,
    ← integral_cexp_mul_cos x]
  have h := hper.intervalIntegral_add_eq (0 - α) (-π)
  rw [show (0 : ℝ) - α + 2 * π = 2 * π - α by ring, show -π + 2 * π = π by ring] at h
  exact h

end Real
