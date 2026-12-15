/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import ForMathlib.PeriodicPlane
/-!

# The Hasegawa–Wakatani equations

## i. Overview

In a collisional plasma the electrons respond to a drift wave with a delay because of the parallel
resistivity. The Hasegawa–Wakatani equations couple the potential `φ` and the density perturbation
`n`,

`∂Δφ/∂t + [φ, Δφ] = α (φ - n)`, `∂n/∂t + [φ, n] = α (φ - n) - κ ∂φ/∂y`,

where `α` measures the parallel conductivity and `κ` is the inverse length of the background density
gradient. The functions have the period `2 π` in `x` and `y`.

The energy `∫ (|∇φ|² + n²) / 2` grows by the particle flux `-∫ n ∂φ/∂y` down the density gradient
and is dissipated by the parallel current `α (φ - n)`.

## ii. Key results

- `Plasma.IsHasegawaWakatani` : The equations.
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

variable {α κ : ℝ} {φ n : PeriodicPlane}

/-!

## A. The equations

-/

/-- The Hasegawa–Wakatani equations for the potential `φ` and the density perturbation `n`. -/
structure IsHasegawaWakatani (α κ : ℝ) (φ n : PeriodicPlane) : Prop where
  /-- The vorticity equation. -/
  vorticity : dt (laplacian φ) + bracket φ (laplacian φ) = α • (φ - n)
  /-- The density equation. -/
  density : dt n + bracket φ n = α • (φ - n) - κ • dy φ

/-!

## B. The energy balance

-/

namespace IsHasegawaWakatani

/-- The rate of change of the energy is the difference of the source `-κ ∫ n ∂φ/∂y` and the
dissipation `α ∫ (n - φ)²`. -/
theorem hasDerivAt_energy (h : IsHasegawaWakatani α κ φ n) (t : ℝ) :
    HasDerivAt (fun t => integral t (dx φ * dx φ + dy φ * dy φ + n * n) / 2)
      (-κ * integral t (n * dy φ) - α * integral t ((n - φ) * (n - φ))) t := by
  set L := laplacian φ with hL
  set K := algebraMap ℝ PeriodicPlane κ
  set A := algebraMap ℝ PeriodicPlane α
  have heq : dt (dx φ * dx φ + dy φ * dy φ + n * n) =
      (-(K * (n * dy φ) + K * (n * dy φ)) -
        (A * ((n - φ) * (n - φ)) + A * ((n - φ) * (n - φ)))) +
      dx (φ * dt (dx φ) + φ * dt (dx φ) + φ * φ * dy L + dy φ * (n * n)) +
        dy (φ * dt (dy φ) + φ * dt (dy φ) - φ * φ * dx L - dx φ * (n * n)) := by
    have h1 := h.vorticity
    have h2 := h.density
    rw [Algebra.smul_def, ← hL, bracket] at h1
    rw [Algebra.smul_def, Algebra.smul_def, bracket] at h2
    have h3 : dt L = dt (dx (dx φ)) + dt (dy (dy φ)) := by rw [hL, laplacian, map_add]
    simp only [map_add, map_sub, dt_mul, dx_mul, dy_mul, dx_dt, dy_dt, dy_dx]
    linear_combination (-(φ + φ)) * h1 + (n + n) * h2 + (φ + φ) * h3
  have h4 := (hasDerivAt_integral_of_eq heq t).div_const 2
  refine h4.congr_deriv ?_
  simp only [K, A, ← Algebra.smul_def, map_sub, map_neg, map_add, map_smul, smul_eq_mul]
  ring

/-- Without a density gradient the energy does not grow. -/
lemma deriv_energy_nonpos (h : IsHasegawaWakatani α 0 φ n) (hα : 0 ≤ α) (t : ℝ) :
    deriv (fun t => integral t (dx φ * dx φ + dy φ * dy φ + n * n) / 2) t ≤ 0 := by
  rw [(h.hasDerivAt_energy t).deriv]
  have h1 := mul_nonneg hα (integral_nonneg ((n - φ) * (n - φ)) (fun q => mul_self_nonneg _) t)
  linarith

end IsHasegawaWakatani

end Plasma
