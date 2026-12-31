/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.PeriodicPlane.Basic
/-!

# The Hasegawa–Wakatani equations

A model of resistive drift waves and its balance of energy.

## i. Overview

In a collisional plasma the parallel resistivity prevents the electrons from reaching the
equilibrium along the field in a drift wave, and the potential and the density are not in phase. The
Hasegawa–Wakatani equations couple the potential `φ` and the density
perturbation `n`,

`∂Δφ/∂t + [φ, Δφ] = α (σ φ - n)`, `∂n/∂t + [φ, n] = α (σ φ - n) - κ ∂φ/∂y`,

where `α` measures the parallel conductivity for one parallel wave number and `κ` is the inverse
length of the background density gradient. The functions have the period `2 π` in `x` and `y`. The
units are those of the Hasegawa–Mima equation, and the number `σ` is the square of the ratio of the
unit of length and the ion sound gyroradius. Electrons in equilibrium along the field have the
density `n = σ φ`. For `σ = 1` the equations have the usual form with lengths in units of the
gyroradius.

The energy `∫ (σ |∇φ|² + n²) / 2` grows by the particle flux `-∫ n ∂φ/∂y` down the density gradient
and is dissipated by the parallel current `α (σ φ - n)`.

## ii. Key results

- `Plasma.IsHasegawaWakatani` : The equations.
- `Plasma.hasegawaWakataniEnergy`, `Plasma.electricDriftFlux` : The energy and the particle flux.
- `Plasma.IsHasegawaWakatani.hasDerivAt_energy` : The energy balance.
- `Plasma.IsHasegawaWakatani.deriv_energy_nonpos` : The energy does not grow without a gradient.

## iii. Table of contents

- A. The equations
- B. The energy balance

## iv. References

* M. Wakatani and A. Hasegawa, A collisional drift wave description of plasma edge turbulence.
  [ref: wakatani_hasegawa_1984]
-/

@[expose] public section

namespace Plasma

open PeriodicPlane

variable {σ α κ : ℝ} {φ n : PeriodicPlane}

/-!

## A. The equations

-/

/-- The Hasegawa–Wakatani equations for the potential `φ` and the density perturbation `n`. -/
structure IsHasegawaWakatani (σ α κ : ℝ) (φ n : PeriodicPlane) : Prop where
  /-- The vorticity equation. -/
  vorticity : dt (laplacian φ) + bracket φ (laplacian φ) = α • (σ • φ - n)
  /-- The density equation. -/
  density : dt n + bracket φ n = α • (σ • φ - n) - κ • dy φ

/-!

## B. The energy balance

-/

/-- The energy `∫ (σ |∇φ|² + n²) / 2` at the time `t`. -/
noncomputable def hasegawaWakataniEnergy (σ : ℝ) (φ n : PeriodicPlane) (t : ℝ) : ℝ :=
  integral t (σ • (dx φ * dx φ + dy φ * dy φ) + n * n) / 2

/-- The integral `-∫ n ∂φ/∂y` of the flux of particles in the `x` direction by the electric drift at
the time `t`. -/
noncomputable def electricDriftFlux (φ n : PeriodicPlane) (t : ℝ) : ℝ := -integral t (n * dy φ)

namespace IsHasegawaWakatani

/-- The rate of change of the energy is the difference of the source, `κ` times the particle
flux `-∫ n ∂φ/∂y`, and the dissipation `α ∫ (n - σ φ)²`. -/
lemma hasDerivAt_energy (h : IsHasegawaWakatani σ α κ φ n) (t : ℝ) :
    HasDerivAt (hasegawaWakataniEnergy σ φ n)
      (κ * electricDriftFlux φ n t - α * integral t ((n - σ • φ) * (n - σ • φ))) t := by
  set L := laplacian φ with hL
  set K := algebraMap ℝ PeriodicPlane κ
  set A := algebraMap ℝ PeriodicPlane α
  set S := algebraMap ℝ PeriodicPlane σ with hS
  have hSt : dt S = 0 := dt.map_algebraMap σ
  have hSx : dx S = 0 := dx.map_algebraMap σ
  have hSy : dy S = 0 := dy.map_algebraMap σ
  have heq : dt (σ • (dx φ * dx φ + dy φ * dy φ) + n * n) =
      (-(K * (n * dy φ) + K * (n * dy φ)) -
        (A * ((n - σ • φ) * (n - σ • φ)) + A * ((n - σ • φ) * (n - σ • φ)))) +
      dx (S * (φ * dt (dx φ) + φ * dt (dx φ) + φ * φ * dy L) + dy φ * (n * n)) +
        dy (S * (φ * dt (dy φ) + φ * dt (dy φ) - φ * φ * dx L) - dx φ * (n * n)) := by
    have h1 := h.vorticity
    have h2 := h.density
    rw [Algebra.smul_def, Algebra.smul_def, ← hL, bracket] at h1
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, bracket] at h2
    have h3 : dt L = dt (dx (dx φ)) + dt (dy (dy φ)) := by rw [hL, laplacian, map_add]
    simp only [Algebra.smul_def, ← hS, map_add, map_sub, dt_mul, dx_mul, dy_mul, dx_dt, dy_dt,
      dy_dx, hSt, hSx, hSy]
    linear_combination (-(S * (φ + φ))) * h1 + (n + n) * h2 + S * (φ + φ) * h3
  have h4 := (hasDerivAt_integral_of_eq heq t).div_const 2
  refine h4.congr_deriv ?_
  simp only [electricDriftFlux, K, A, ← Algebra.smul_def, map_sub, map_neg, map_add, map_smul,
    smul_eq_mul]
  ring

/-- Without a density gradient the energy does not grow. -/
lemma deriv_energy_nonpos (h : IsHasegawaWakatani σ α 0 φ n) (hα : 0 ≤ α) (t : ℝ) :
    deriv (hasegawaWakataniEnergy σ φ n) t ≤ 0 := by
  rw [(h.hasDerivAt_energy t).deriv]
  have h1 := mul_nonneg hα (integral_nonneg ((n - σ • φ) * (n - σ • φ)) (fun q => mul_self_nonneg _)
      t)
  linarith

end IsHasegawaWakatani

end Plasma
