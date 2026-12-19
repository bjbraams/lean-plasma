/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.PeriodicPlaneTruncation
public import Alpha.Plasma.DriftWaves.HasegawaMima
/-!

# Truncations of the Hasegawa–Mima equation

A finite set of Fourier modes keeps the conserved energy and enstrophy.

## i. Overview

In a numerical solution of the Hasegawa–Mima equation the potential has a finite number of Fourier
modes, with the wave numbers in a finite set `Λ`. The nonlinear term creates modes outside `Λ`, and
these are removed by the truncation `P`. The equation for the potential `φ = P φ` is

`∂w/∂t + P [φ, w] - κ ∂φ/∂y = 0`, `w = Δφ - σ φ`.

The number `σ` is the square of the ratio of the unit of length and the ion sound gyroradius.

The energy and the enstrophy are both invariants of the truncated equation. The reason is that the
truncation is symmetric for the integral over the plane. The functions `φ` and `w` have no modes
outside `Λ`, so the integrals of `φ P [φ, w]` and `w P [φ, w]` are those of `φ [φ, w]` and
`w [φ, w]`, which are zero.

## ii. Key results

- `Plasma.IsTruncatedHasegawaMima` : The truncated equation.
- `Plasma.IsTruncatedHasegawaMima.energy_eq` : The conservation of energy.
- `Plasma.IsTruncatedHasegawaMima.enstrophy_eq` : The conservation of enstrophy.
- `Plasma.isTruncatedHasegawaMima_wave` : A plane wave with wave numbers in `Λ` is a solution.

## iii. Table of contents

- A. The truncated equation
- B. The invariants
- C. Plane waves

## iv. References

* A. Hasegawa and K. Mima, Pseudo-three-dimensional turbulence in magnetized nonuniform plasma.
  [ref: hasegawa_mima_1978]
-/

@[expose] public section

namespace Plasma

open PeriodicPlane

variable {σ κ : ℝ} {φ : PeriodicPlane} {Λ : Finset (ℤ × ℤ)}

/-!

## A. The truncated equation

-/

/-- The Hasegawa–Mima equation truncated to the Fourier modes with wave numbers in `Λ`. -/
structure IsTruncatedHasegawaMima (Λ : Finset (ℤ × ℤ)) (σ κ : ℝ) (φ : PeriodicPlane) : Prop where
  /-- The potential has no modes outside `Λ`. -/
  truncation_eq : truncation Λ φ = φ
  /-- The evolution equation, with the truncation of the nonlinear term. -/
  evolution : dt (generalizedVorticity σ φ) +
    truncation Λ (bracket φ (generalizedVorticity σ φ)) - κ • dy φ = 0

namespace IsTruncatedHasegawaMima

/-- The generalized vorticity has no modes outside `Λ`. -/
lemma truncation_generalizedVorticity (h : IsTruncatedHasegawaMima Λ σ κ φ) :
    truncation Λ (generalizedVorticity σ φ) = generalizedVorticity σ φ := by
  rw [generalizedVorticity, map_sub, truncation_laplacian, map_smul, h.truncation_eq]

/-!

## B. The invariants

-/

/-- The product of the potential and the rate of change of the vorticity has zero integral. -/
lemma integral_mul_dt_vorticity (h : IsTruncatedHasegawaMima Λ σ κ φ) (t : ℝ) :
    integral t (φ * dt (generalizedVorticity σ φ)) = 0 := by
  set w := generalizedVorticity σ φ with hw
  have h1 : φ * dt w = κ • (φ * dy φ) - φ * truncation Λ (bracket φ w) := by
    rw [← mul_smul_comm]
    linear_combination φ * h.evolution
  have h2 : integral t (φ * dy φ) = 0 := by
    have h3 := integral_dy (φ * φ) t
    rw [dy_mul, map_add] at h3
    linarith
  rw [h1, map_sub, map_smul, h2, integral_mul_truncation, h.truncation_eq,
    integral_mul_bracket_self_left, smul_zero, sub_zero]

/-- The energy `∫ (|∇φ|² + σ φ²) / 2` is constant for the truncated equation. -/
lemma energy_eq (h : IsTruncatedHasegawaMima Λ σ κ φ) (t t' : ℝ) :
    integral t (dx φ * dx φ + dy φ * dy φ + σ • (φ * φ)) / 2 =
      integral t' (dx φ * dx φ + dy φ * dy φ + σ • (φ * φ)) / 2 := by
  congr 1
  refine integral_eq_of_hasDerivAt_zero (fun t => ?_) t t'
  have heq : dt (dx φ * dx φ + dy φ * dy φ + σ • (φ * φ)) =
      (-2 : ℝ) • (φ * dt (generalizedVorticity σ φ)) + dx (φ * dt (dx φ) + φ * dt (dx φ)) +
        dy (φ * dt (dy φ) + φ * dt (dy φ)) := by
    simp only [generalizedVorticity, laplacian, map_add, map_sub, Derivation.map_smul, dt_mul,
      dx_mul, dy_mul, dx_dt, dy_dt]
    simp only [Algebra.smul_def, map_neg, map_ofNat]
    ring
  have h1 := hasDerivAt_integral_of_eq heq t
  rwa [map_smul, h.integral_mul_dt_vorticity, smul_zero] at h1

/-- The product of the vorticity and its rate of change has zero integral. -/
lemma integral_vorticity_mul_dt (h : IsTruncatedHasegawaMima Λ σ κ φ) (t : ℝ) :
    integral t (generalizedVorticity σ φ * dt (generalizedVorticity σ φ)) = 0 := by
  have hP := h.truncation_generalizedVorticity
  set w := generalizedVorticity σ φ with hw
  have h1 : w * dt w = κ • (w * dy φ) - w * truncation Λ (bracket φ w) := by
    rw [← mul_smul_comm]
    linear_combination w * h.evolution
  have h2 : integral t (w * dy φ) = 0 := by
    have h3 : w * dy φ + w * dy φ = dx (dx φ * dy φ + dx φ * dy φ) +
        dy (dy φ * dy φ - dx φ * dx φ - σ • (φ * φ)) := by
      simp only [hw, generalizedVorticity, laplacian, map_add, map_sub, Derivation.map_smul, dx_mul,
        dy_mul, dy_dx]
      simp only [Algebra.smul_def]
      ring
    have h4 := congrArg (integral t) h3
    rw [map_add, map_add, integral_dx, integral_dy] at h4
    linarith
  rw [h1, map_sub, map_smul, h2, integral_mul_truncation, hP, integral_mul_bracket_self_right,
    smul_zero, sub_zero]

/-- The enstrophy `∫ (Δφ - σ φ)² / 2` is constant for the truncated equation. -/
lemma enstrophy_eq (h : IsTruncatedHasegawaMima Λ σ κ φ) (t t' : ℝ) :
    integral t (generalizedVorticity σ φ * generalizedVorticity σ φ) / 2 =
      integral t' (generalizedVorticity σ φ * generalizedVorticity σ φ) / 2 := by
  congr 1
  refine integral_eq_of_hasDerivAt_zero (fun t => ?_) t t'
  have heq : dt (generalizedVorticity σ φ * generalizedVorticity σ φ) =
      (2 : ℝ) • (generalizedVorticity σ φ * dt (generalizedVorticity σ φ)) + dx 0 + dy 0 := by
    rw [dt_mul, map_zero, map_zero, Algebra.smul_def, map_ofNat]
    ring
  have h1 := hasDerivAt_integral_of_eq heq t
  rwa [map_smul, h.integral_vorticity_mul_dt, smul_zero] at h1

end IsTruncatedHasegawaMima

/-!

## C. Plane waves

-/

/-- A plane wave `a cos (k x + l y) + b sin (k x + l y)` with time-dependent amplitudes `a` and `b`
is not changed by the truncation if `Λ` is symmetric and contains its wave numbers. -/
lemma truncation_wave (hΛ : ∀ p ∈ Λ, -p ∈ Λ) {k l : ℤ} (hkl : (k, l) ∈ Λ) (ω : ℝ) :
    truncation Λ (wave k l ω) = wave k l ω := by
  have hc : ∃ C D : PeriodicPlane, wave k l ω =
      spatialIntegral C * cosWave (k, l) + spatialIntegral D * sinWave (k, l) := by
    have hπ := Real.pi_pos
    refine ⟨((2 * Real.pi) ^ 2)⁻¹ • wave 0 0 ω,
      ((2 * Real.pi) ^ 2)⁻¹ • -complexWave 0 0 (ω * Complex.I) Complex.I, ?_⟩
    ext ⟨t, x, y⟩
    rw [PeriodicPlane.add_apply, PeriodicPlane.mul_apply, PeriodicPlane.mul_apply,
      spatialIntegral_apply, spatialIntegral_apply, map_smul, map_smul, map_neg,
      integral_apply (wave 0 0 ω), integral_apply (complexWave 0 0 (ω * Complex.I) Complex.I)]
    simp only [wave_apply, complexWave_apply, cosWave_apply, sinWave_apply]
    simp only [Int.cast_zero, zero_mul, zero_sub, Real.cos_neg, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      Real.exp_zero, one_mul]
    rw [Real.cos_sub]
    field_simp
  obtain ⟨C, D, h⟩ := hc
  rw [h, map_add, truncation_spatialIntegral_mul, truncation_spatialIntegral_mul,
    truncation_cosWave hΛ hkl, truncation_sinWave hΛ hkl]

/-- The plane wave `a cos (k x + l y - ω t)` with wave numbers in the symmetric set `Λ` and the
frequency `κ l / (σ + k² + l²)` satisfies the truncated equation. -/
lemma isTruncatedHasegawaMima_wave (hσ : 0 < σ) (hΛ : ∀ p ∈ Λ, -p ∈ Λ) {k l : ℤ}
    (hkl : (k, l) ∈ Λ) (a : ℝ) :
    IsTruncatedHasegawaMima Λ σ κ
      (a • wave k l (κ * l / (σ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2))) := by
  set ω := κ * l / (σ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) with hω
  have hpos : 0 < σ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := by positivity
  have hw : generalizedVorticity σ (a • wave k l ω) =
      (-(σ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2)) • (a • wave k l ω) := by
    have h1 : laplacian (a • wave k l ω) = a • laplacian (wave k l ω) := by
      simp only [laplacian, Derivation.map_smul, smul_add]
    rw [generalizedVorticity, h1, laplacian_wave]
    module
  have hb : bracket (a • wave k l ω) (generalizedVorticity σ (a • wave k l ω)) = 0 := by
    rw [hw]
    simp only [bracket, Derivation.map_smul, mul_smul_comm, smul_mul_assoc]
    rw [mul_comm (dy (wave k l ω)), sub_self]
  refine ⟨by rw [map_smul, truncation_wave hΛ hkl], ?_⟩
  rw [hb, map_zero, add_zero, hw]
  ext ⟨t, x, y⟩
  simp only [Derivation.map_smul, PeriodicPlane.sub_apply, PeriodicPlane.smul_apply, dt_wave_apply,
    dy_wave_apply, PeriodicPlane.zero_apply]
  have h1 : (σ + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) * ω = κ * l := mul_div_cancel₀ _ hpos.ne'
  linear_combination (-(a * Real.sin (k * x + l * y - ω * t))) * h1

end Plasma
