/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
/-!

# Averages over a magnetic surface

The mean of a function over a magnetic surface with the volume element as weight.

## i. Overview

A magnetic surface is described by a poloidal angle `θ` and a toroidal angle `ζ`. With the Jacobian
`J(θ, ζ)` of the coordinates the surface average of a function is `⟨f⟩ = ∬ f J dθ dζ / ∬ J dθ dζ`.
The denominator is the derivative of the enclosed volume with respect to the label of the surface.

In straight-field-line coordinates the derivative along the magnetic field is
`B ⬝ ∇f = J⁻¹ (∂_ζ f + ι ∂_θ f)`. Its surface average vanishes for a periodic function `f`.

## ii. Key results

- `Plasma.surfaceAverage` : The surface average.
- `Plasma.parallelGradient` : The derivative along the magnetic field.
- `Plasma.surfaceAverage_parallelGradient` : Its surface average vanishes.

## iii. Table of contents

- A. The surface average
- B. The derivative along the field

## iv. References

* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_etal_1991]
-/

@[expose] public section

namespace Plasma

open MeasureTheory

/-!

## A. The surface average

-/

/-- The integral of a function of two angles over one period of each. -/
noncomputable def angleIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ζ in (0 : ℝ)..2 * Real.pi, f θ ζ

/-- The average over a surface with the Jacobian `J`. -/
noncomputable def surfaceAverage (J f : ℝ → ℝ → ℝ) : ℝ :=
  angleIntegral (fun θ ζ => f θ ζ * J θ ζ) / angleIntegral J

/-- The average of a constant is the constant. -/
lemma surfaceAverage_const {J : ℝ → ℝ → ℝ} (hJ : angleIntegral J ≠ 0) (c : ℝ) :
    surfaceAverage J (fun _ _ => c) = c := by
  rw [surfaceAverage, div_eq_iff hJ]
  simp only [angleIntegral, intervalIntegral.integral_const_mul]

/-- A constant factor moves out of the average. -/
lemma surfaceAverage_const_mul (J f : ℝ → ℝ → ℝ) (c : ℝ) :
    surfaceAverage J (fun θ ζ => c * f θ ζ) = c * surfaceAverage J f := by
  simp only [surfaceAverage, angleIntegral, mul_assoc, intervalIntegral.integral_const_mul,
    mul_div_assoc]

/-!

## B. The derivative along the field

-/

/-- The derivative `J⁻¹ (∂_ζ f + ι ∂_θ f)` along the magnetic field with the rotational transform
`ι`. -/
noncomputable def parallelGradient (ι : ℝ) (J f : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  (J θ ζ)⁻¹ * (deriv (f θ) ζ + ι * deriv (fun θ => f θ ζ) θ)

/-- The surface average of the derivative along the magnetic field of a periodic function is
zero. -/
lemma surfaceAverage_parallelGradient {J f : ℝ → ℝ → ℝ} (ι : ℝ) (hJ : ∀ θ ζ, J θ ζ ≠ 0)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hθ : ∀ θ ζ, f (θ + 2 * Real.pi) ζ = f θ ζ)
    (hζ : ∀ θ ζ, f θ (ζ + 2 * Real.pi) = f θ ζ) :
    surfaceAverage J (parallelGradient ι J f) = 0 := by
  have hd := hf.differentiable one_ne_zero
  have hc1 : Continuous (Function.uncurry fun θ ζ => deriv (fun θ => f θ ζ) θ) :=
    (contDiff_deriv_fst (n := 0) (by simpa using hf)).continuous
  have hc2 : Continuous (Function.uncurry fun θ ζ => deriv (f θ) ζ) :=
    (contDiff_deriv_snd (n := 0) (by simpa using hf)).continuous
  have hin (θ : ℝ) : ∫ ζ in (0 : ℝ)..2 * Real.pi, deriv (f θ) ζ = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun ζ _ => (hasDerivAt_snd_of_uncurry hd θ ζ).differentiableAt)
      ((hc2.comp (by fun_prop : Continuous fun ζ : ℝ => (θ, ζ))).intervalIntegrable _ _)]
    have h := hζ θ 0
    rw [zero_add] at h
    rw [h, sub_self]
  have hout (ζ : ℝ) : ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (fun θ => f θ ζ) θ = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (f := fun θ => f θ ζ)
      (fun θ _ => (hasDerivAt_fst_of_uncurry hd θ ζ).differentiableAt)
      ((hc1.comp (by fun_prop : Continuous fun θ : ℝ => (θ, ζ))).intervalIntegrable _ _)]
    have h := hθ 0 ζ
    rw [zero_add] at h
    rw [h, sub_self]
  have hswap : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ζ in (0 : ℝ)..2 * Real.pi,
      deriv (fun θ => f θ ζ) θ = 0 := by
    rw [intervalIntegral_intervalIntegral_swap]
    · simp only [hout, intervalIntegral.integral_zero]
    · exact (hc1.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [surfaceAverage, div_eq_zero_iff]
  left
  have h1 (θ ζ : ℝ) : parallelGradient ι J f θ ζ * J θ ζ =
      deriv (f θ) ζ + ι * deriv (fun θ => f θ ζ) θ := by
    rw [parallelGradient]
    field_simp [hJ θ ζ]
  simp only [angleIntegral, h1]
  have h2 (θ : ℝ) : ∫ ζ in (0 : ℝ)..2 * Real.pi, (deriv (f θ) ζ + ι * deriv (fun θ => f θ ζ) θ) =
      ι * ∫ ζ in (0 : ℝ)..2 * Real.pi, deriv (fun θ => f θ ζ) θ := by
    have k1 : Continuous fun ζ => deriv (fun θ => f θ ζ) θ :=
      hc1.comp (by fun_prop : Continuous fun ζ : ℝ => (θ, ζ))
    have k2 : Continuous fun ζ => deriv (f θ) ζ :=
      hc2.comp (by fun_prop : Continuous fun ζ : ℝ => (θ, ζ))
    rw [intervalIntegral.integral_add (k2.intervalIntegrable _ _)
      ((k1.const_mul ι).intervalIntegrable _ _), hin, zero_add,
      intervalIntegral.integral_const_mul]
  simp only [h2, intervalIntegral.integral_const_mul, hswap, mul_zero]

end Plasma
