/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.UniformMagneticField
public import Alpha.Mathematics.SpecialFunctions.BesselJIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-!

# The gyroaverage of a plane wave

The mean of a plane wave over the gyration circle is a Bessel function.

## i. Overview

In a uniform magnetic field a particle moves on a circle about its gyrocenter `X`. The gyroradius is
`ρ = v⊥ / Ω`. The gyroaverage of a function of position is its mean over this circle. The
gyroaverage of a plane wave with wave vector `k` is the value of the wave at the gyrocenter,
multiplied by `J₀(k⊥ ρ)`. Here `k⊥` is the length of the component of `k` perpendicular to the
magnetic field, and `J₀` is a Bessel function. The motion along the magnetic field is not included
in the average.

## ii. Key results

- `ClassicalMechanics.gyroaverage` : The mean over a circle perpendicular to the magnetic field.
- `ClassicalMechanics.gyroaverage_planeWave` : The gyroaverage of a plane wave.

## iii. Table of contents

- A. The gyroaverage

## iv. References

* A. J. Brizard and T. S. Hahm, Foundations of nonlinear gyrokinetic theory.
  [ref: brizard_hahm_2007]
-/

@[expose] public section

namespace ClassicalMechanics

open Complex InnerProductSpace MeasureTheory

/-!

## A. The gyroaverage

-/

/-- The mean of the function `f` over the circle with center `X` and radius `ρ` in the plane with
the orthonormal basis `e₁`, `e₂`. -/
noncomputable def gyroaverage (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (X : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
    f (X + (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂)

/-- The gyroaverage of a constant is the constant. -/
lemma gyroaverage_const (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (c : ℂ)
    (X : EuclideanSpace ℝ (Fin 3)) : gyroaverage e₁ e₂ ρ (fun _ => c) X = c := by
  have h : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [gyroaverage, intervalIntegral.integral_const, sub_zero, real_smul]
  push_cast
  rw [inv_mul_cancel_left₀ h]

/-- The gyroaverage multiplies a plane wave with wave vector `k` by `J₀(k⊥ ρ)`, where `k⊥` is the
length of the component of `k` in the plane of the gyration. -/
lemma gyroaverage_planeWave (e₁ e₂ k X : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    gyroaverage e₁ e₂ ρ (fun x => cexp (⟪k, x⟫_ℝ * I)) X =
      Real.besselJZero (√(⟪k, e₁⟫_ℝ ^ 2 + ⟪k, e₂⟫_ℝ ^ 2) * ρ) * cexp (⟪k, X⟫_ℝ * I) := by
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set z : ℂ := ⟨⟪k, e₁⟫_ℝ, ⟪k, e₂⟫_ℝ⟩ with hz
  have hnorm : √(⟪k, e₁⟫_ℝ ^ 2 + ⟪k, e₂⟫_ℝ ^ 2) = ‖z‖ := by
    rw [norm_eq_sqrt_sq_add_sq]
  have h1 : ⟪k, e₁⟫_ℝ = ‖z‖ * Real.cos (arg z) := (norm_mul_cos_arg z).symm
  have h2 : ⟪k, e₂⟫_ℝ = ‖z‖ * Real.sin (arg z) := (norm_mul_sin_arg z).symm
  have h3 (θ : ℝ) : cexp (⟪k, X + (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂⟫_ℝ * I) =
      cexp (((‖z‖ * ρ : ℝ) : ℂ) * Real.cos (θ - arg z) * I) * cexp (⟪k, X⟫_ℝ * I) := by
    rw [← exp_add, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      h1, h2, Real.cos_sub]
    congr 1
    push_cast
    ring
  rw [gyroaverage, hnorm]
  simp only [h3]
  rw [intervalIntegral.integral_mul_const, Real.integral_cexp_mul_cos_sub]
  field_simp

end ClassicalMechanics
