/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import ForMathlib.PeriodicPlane
import Mathlib.Analysis.Calculus.MeanValue
/-!

# The Hasegawa–Mima equation

## i. Overview

The Hasegawa–Mima equation describes drift waves in a plasma with a strong uniform magnetic field, a
density gradient in the `x` direction and electrons in equilibrium along the field. The unknown is
the electrostatic potential `φ`. In units of the ion sound gyroradius and of the corresponding time
the generalized vorticity `w = Δφ - φ` satisfies

`∂w/∂t + [φ, w] - κ ∂φ/∂y = 0`,

where `[f, g] = ∂ₓf ∂_y g - ∂_y f ∂ₓg` is the transport by the electric drift and `κ` is the inverse
density scale length. The potential has the period `2 π` in `x` and `y`.

The equation has two quadratic invariants, the energy `∫ (|∇φ|² + φ²) / 2` and the enstrophy
`∫ w² / 2`. A plane wave with the wave numbers `k` and `l` is a solution of the complete nonlinear
equation if its frequency is `κ l / (1 + k² + l²)`.

## ii. Key results

- `Plasma.IsHasegawaMima` : The equation.
- `Plasma.IsHasegawaMima.energy_eq` : The conservation of energy.
- `Plasma.IsHasegawaMima.enstrophy_eq` : The conservation of enstrophy.
- `Plasma.isHasegawaMima_wave_iff` : The dispersion relation.

## iii. Table of contents

- A. The equation
- B. The invariants
- C. Plane waves

## iv. References

* A. Hasegawa and K. Mima, Pseudo-three-dimensional turbulence in magnetized nonuniform plasma.
  [ref: hasegawa_mima_1978]
* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

open PeriodicPlane

variable {κ : ℝ} {φ : PeriodicPlane}

/-!

## A. The equation

-/

/-- The generalized vorticity `Δφ - φ`. -/
noncomputable def generalizedVorticity (φ : PeriodicPlane) : PeriodicPlane := laplacian φ - φ

/-- The Hasegawa–Mima equation for the potential `φ` with the density gradient `κ`. -/
def IsHasegawaMima (κ : ℝ) (φ : PeriodicPlane) : Prop :=
  dt (generalizedVorticity φ) + bracket φ (generalizedVorticity φ) - κ • dy φ = 0

/-!

## B. The invariants

-/

/-- An integral with zero rate of change is constant. -/
lemma integral_eq_of_hasDerivAt_zero {f : PeriodicPlane}
    (h : ∀ t, HasDerivAt (fun t => integral t f) 0 t) (t t' : ℝ) :
    integral t f = integral t' f :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t'

namespace IsHasegawaMima

/-- The energy `∫ (|∇φ|² + φ²) / 2` is constant. -/
theorem energy_eq (h : IsHasegawaMima κ φ) (t t' : ℝ) :
    integral t (dx φ * dx φ + dy φ * dy φ + φ * φ) / 2 =
      integral t' (dx φ * dx φ + dy φ * dy φ + φ * φ) / 2 := by
  congr 1
  refine integral_eq_of_hasDerivAt_zero (fun t => ?_) t t'
  set K := algebraMap ℝ PeriodicPlane κ
  have hK : dy K = 0 := dy.map_algebraMap κ
  set w := generalizedVorticity φ with hw
  have heq : dt (φ * φ + dx φ * dx φ + dy φ * dy φ) = 0 +
      dx (φ * dt (dx φ) + φ * dt (dx φ) + φ * φ * dy w) +
        dy (φ * dt (dy φ) + φ * dt (dy φ) - φ * φ * dx w - K * (φ * φ)) := by
    have h1 := h
    rw [IsHasegawaMima, Algebra.smul_def, ← hw] at h1
    have h2 : dt w = dt (dx (dx φ)) + dt (dy (dy φ)) - dt φ := by
      rw [hw, generalizedVorticity, laplacian, map_sub, map_add]
    simp only [map_add, map_sub, dt_mul, dx_mul, dy_mul, dx_dt, dy_dt, dy_dx, hK]
    rw [bracket] at h1
    linear_combination (-(φ + φ)) * h1 + (φ + φ) * h2
  have h3 : dx φ * dx φ + dy φ * dy φ + φ * φ = φ * φ + dx φ * dx φ + dy φ * dy φ := by ring
  rw [h3]
  simpa using hasDerivAt_integral_of_eq heq t

/-- The enstrophy `∫ (Δφ - φ)² / 2` is constant. -/
theorem enstrophy_eq (h : IsHasegawaMima κ φ) (t t' : ℝ) :
    integral t (generalizedVorticity φ * generalizedVorticity φ) / 2 =
      integral t' (generalizedVorticity φ * generalizedVorticity φ) / 2 := by
  congr 1
  refine integral_eq_of_hasDerivAt_zero (fun t => ?_) t t'
  set K := algebraMap ℝ PeriodicPlane κ
  have hK : dy K = 0 := dy.map_algebraMap κ
  have hK' : dx K = 0 := dx.map_algebraMap κ
  set w := generalizedVorticity φ with hw
  have heq : dt (w * w) = 0 + dx (dy φ * (w * w) + K * (dx φ * dy φ + dx φ * dy φ)) +
      dy (K * (dy φ * dy φ - dx φ * dx φ - φ * φ) - dx φ * (w * w)) := by
    have h1 := h
    rw [IsHasegawaMima, Algebra.smul_def, ← hw] at h1
    have h2 : w = dx (dx φ) + dy (dy φ) - φ := hw
    simp only [map_add, map_sub, dt_mul, dx_mul, dy_mul, dy_dx, hK, hK']
    rw [bracket] at h1
    linear_combination (w + w) * h1 + (K * dy φ + K * dy φ) * h2
  simpa using hasDerivAt_integral_of_eq heq t

end IsHasegawaMima

/-!

## C. Plane waves

-/

/-- The plane wave `a cos (k x + l y - ω t)` satisfies the equation if and only if its frequency is
`κ l / (1 + k² + l²)`. The nonlinear term is zero for a single wave. -/
theorem isHasegawaMima_wave_iff {a ω : ℝ} {k l : ℤ} (ha : a ≠ 0)
    (hkl : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≠ 0) :
    IsHasegawaMima κ (a • wave k l ω) ↔ ω = κ * l / (1 + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) := by
  have hpos : 0 < 1 + (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := by positivity
  have hw : generalizedVorticity (a • wave k l ω) =
      (-(1 + (k : ℝ) ^ 2 + (l : ℝ) ^ 2)) • (a • wave k l ω) := by
    have h1 : laplacian (a • wave k l ω) = a • laplacian (wave k l ω) := by
      simp only [laplacian, Derivation.map_smul, smul_add]
    rw [generalizedVorticity, h1, laplacian_wave]
    module
  have hb (c : ℝ) (f : PeriodicPlane) : bracket f (c • f) = 0 := by
    simp only [bracket, Derivation.map_smul, mul_smul_comm]
    rw [mul_comm (dy f), sub_self]
  have heval (t x y : ℝ) : (dt (generalizedVorticity (a • wave k l ω)) +
      bracket (a • wave k l ω) (generalizedVorticity (a • wave k l ω)) -
        κ • dy (a • wave k l ω)) (t, x, y) =
      a * (κ * l - (1 + (k : ℝ) ^ 2 + (l : ℝ) ^ 2) * ω) *
        Real.sin (k * x + l * y - ω * t) := by
    rw [hw, hb, add_zero]
    simp only [Derivation.map_smul, PeriodicPlane.sub_apply, PeriodicPlane.smul_apply,
      dt_wave_apply, dy_wave_apply]
    ring
  rw [eq_div_iff hpos.ne']
  constructor
  · intro h
    -- The phase is `π / 2` at this point.
    set c := Real.pi / 2 / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2)
    have h2 := heval 0 (c * k) (c * l)
    have h3 : (k : ℝ) * (c * k) + l * (c * l) - ω * 0 = Real.pi / 2 := by
      have : c * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) = Real.pi / 2 := div_mul_cancel₀ _ hkl
      linear_combination this
    rw [h, h3, Real.sin_pi_div_two, PeriodicPlane.zero_apply, mul_one] at h2
    have h4 := (mul_eq_zero.mp h2.symm).resolve_left ha
    linarith
  · intro h
    refine PeriodicPlane.ext fun ⟨t, x, y⟩ => (heval t x y).trans ?_
    rw [← h, PeriodicPlane.zero_apply]
    ring

end Plasma
