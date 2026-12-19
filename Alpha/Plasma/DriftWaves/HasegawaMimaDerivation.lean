/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.DriftWaves.HasegawaMima
/-!

# The Hasegawa–Mima equation from the fluid equations for the ions

The drift ordering of the cold ion fluid leads to the Hasegawa–Mima equation.

## i. Overview

Cold ions move in a uniform magnetic field in the `z` direction, and the electrons are in
equilibrium along the field with the constant temperature `T`. Take as units

- a length `ℓ`, which is the length of the periodic plane divided by `2 π`,
- `1 / (ε Ω)` for time,
- `ε ℓ Ω` for velocity,
- `ε ℓ² Ω B = ε σ T / e` for the electrostatic potential.

The number `σ = ℓ² / ρ²` is the square of the ratio of the unit of length and the ion sound
gyroradius `ρ = √(T / m) / Ω`. For `σ = 1` these are the usual units with lengths measured in `ρ`.

The number `ε` is a small parameter. The frequencies are small compared to the gyrofrequency `Ω`,
and the relative perturbation of the density and the ratio of `ℓ` to the scale length of the density
are of the same order `ε`. The background density is `exp (-ε κ x)` and the logarithm of the density
of the electrons is `ε (σ φ - κ x)`. By quasineutrality this is also the density of the ions. The
equations for the ions are then

`∂ₜ ln n + v ⬝ ∇ ln n + ∇ ⬝ v = 0` and `ε (∂ₜ + v ⬝ ∇) v = -∇φ + v ⨯ e_z`.

Take for the velocity the electric drift and the polarization drift,

`v = v_E + ε v_p`, `v_E = (-∂_y φ, ∂ₓ φ)`, `v_p = -(∂ₜ + v_E ⬝ ∇) ∇φ`.

This velocity satisfies the momentum equation up to terms of order `ε²`. The left-hand side of the
continuity equation is `-ε` times that of the Hasegawa–Mima equation, plus `ε² v_p ⬝ ∇ (σ φ - κ x)`.
The Hasegawa–Mima equation is thus the continuity equation at the lowest order, and both errors are
given exactly. The theorems do not compare solutions of the two systems.

The equation has the same form as the quasi-geostrophic equation of Charney for a rotating shallow
fluid. There the potential is the height of the surface, the electric drift is the geostrophic wind,
the gyroradius is the deformation radius and the density gradient is the gradient of the Coriolis
parameter.

## ii. Key results

- `Plasma.electricDriftX`, `Plasma.polarizationDriftX` and the `y` components : The drifts.
- `Plasma.continuityResidual_eq` : The continuity equation for the sum of the drifts.
- `Plasma.momentumResidualX_eq`, `Plasma.momentumResidualY_eq` : The momentum equation.
- `Plasma.isHasegawaMima_iff_continuityResidual` : The equation in terms of the continuity equation.

## iii. Table of contents

- A. The equations for the ions
- B. The drifts
- C. The errors

## iv. References

* A. Hasegawa and K. Mima, Pseudo-three-dimensional turbulence in magnetized nonuniform plasma.
  [ref: hasegawa_mima_1978]
* P. H. Diamond, S.-I. Itoh and K. Itoh, Modern Plasma Physics, Volume 1. [ref: diamond_etal_2010]
-/

@[expose] public section

namespace Plasma

open PeriodicPlane

/-!

## A. The equations for the ions

-/

/-- The rate of change `(∂ₜ + v ⬝ ∇) f` along the flow with the velocity components `u` and `v`. -/
noncomputable def convectiveDerivative (u v f : PeriodicPlane) : PeriodicPlane :=
  dt f + u * dx f + v * dy f

/-- The left-hand side of the continuity equation `∂ₜ ln n + v ⬝ ∇ ln n + ∇ ⬝ v = 0` for the
density `n = exp (ε (σ φ - κ x))` and the velocity components `u` and `v`. -/
noncomputable def continuityResidual (σ ε κ : ℝ) (φ u v : PeriodicPlane) : PeriodicPlane :=
  ε • σ • dt φ + u * (ε • (σ • dx φ - algebraMap ℝ PeriodicPlane κ)) + v * (ε • σ • dy φ) +
    (dx u + dy v)

/-- The difference of the two sides of the `x` component of the momentum equation
`ε (∂ₜ + v ⬝ ∇) v = -∇φ + v ⨯ e_z`. -/
noncomputable def momentumResidualX (ε : ℝ) (φ u v : PeriodicPlane) : PeriodicPlane :=
  ε • convectiveDerivative u v u - (-dx φ + v)

/-- The difference of the two sides of the `y` component of the momentum equation
`ε (∂ₜ + v ⬝ ∇) v = -∇φ + v ⨯ e_z`. -/
noncomputable def momentumResidualY (ε : ℝ) (φ u v : PeriodicPlane) : PeriodicPlane :=
  ε • convectiveDerivative u v v - (-dy φ - u)

/-!

## B. The drifts

-/

/-- The `x` component `-∂_y φ` of the electric drift. -/
noncomputable def electricDriftX (φ : PeriodicPlane) : PeriodicPlane := -dy φ

/-- The `y` component `∂ₓ φ` of the electric drift. -/
noncomputable def electricDriftY (φ : PeriodicPlane) : PeriodicPlane := dx φ

/-- The `x` component of the polarization drift `-(∂ₜ + v_E ⬝ ∇) ∇φ`. -/
noncomputable def polarizationDriftX (φ : PeriodicPlane) : PeriodicPlane :=
  -convectiveDerivative (electricDriftX φ) (electricDriftY φ) (dx φ)

/-- The `y` component of the polarization drift `-(∂ₜ + v_E ⬝ ∇) ∇φ`. -/
noncomputable def polarizationDriftY (φ : PeriodicPlane) : PeriodicPlane :=
  -convectiveDerivative (electricDriftX φ) (electricDriftY φ) (dy φ)

/-- The divergence of the polarization drift is `-(∂ₜ Δφ + [φ, Δφ])`. -/
lemma div_polarizationDrift (φ : PeriodicPlane) :
    dx (polarizationDriftX φ) + dy (polarizationDriftY φ) =
      -(dt (laplacian φ) + bracket φ (laplacian φ)) := by
  simp only [polarizationDriftX, polarizationDriftY, convectiveDerivative, electricDriftX,
    electricDriftY, laplacian, bracket, map_neg, map_add, dx_mul, dy_mul, dx_dt, dy_dt, dy_dx]
  ring

/-!

## C. The errors

-/

/-- For the sum of the electric drift and the polarization drift the left-hand side of the
continuity equation is `-ε` times that of the Hasegawa–Mima equation plus a term of order `ε²`. -/
lemma continuityResidual_eq (σ ε κ : ℝ) (φ : PeriodicPlane) :
    continuityResidual σ ε κ φ (electricDriftX φ + ε • polarizationDriftX φ)
        (electricDriftY φ + ε • polarizationDriftY φ) =
      (-ε) • (dt (generalizedVorticity σ φ) + bracket φ (generalizedVorticity σ φ) - κ • dy φ) +
        ε ^ 2 • (polarizationDriftX φ * (σ • dx φ - algebraMap ℝ PeriodicPlane κ) +
          polarizationDriftY φ * (σ • dy φ)) := by
  have h1 := div_polarizationDrift φ
  have h2 : dx (-dy φ) + dy (dx φ) = 0 := by
    rw [map_neg, dy_dx, neg_add_cancel]
  have h3 : bracket φ (generalizedVorticity σ φ) = bracket φ (laplacian φ) := by
    simp only [generalizedVorticity, bracket, map_sub, Derivation.map_smul]
    simp only [Algebra.smul_def]
    ring
  have h4 : dt (generalizedVorticity σ φ) = dt (laplacian φ) - σ • dt φ := by
    rw [generalizedVorticity, map_sub, Derivation.map_smul]
  rw [continuityResidual, h3, h4]
  simp only [map_add, Derivation.map_smul]
  simp only [Algebra.smul_def, map_neg, map_pow]
  have h5 : electricDriftX φ = -dy φ := rfl
  have h6 : electricDriftY φ = dx φ := rfl
  rw [h5, h6]
  linear_combination h2 + algebraMap ℝ PeriodicPlane ε * h1

/-- The potential satisfies the Hasegawa–Mima equation if and only if the left-hand side of the
continuity equation for the sum of the two drifts contains only the term of order `ε²`. -/
lemma isHasegawaMima_iff_continuityResidual (σ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (κ : ℝ)
    (φ : PeriodicPlane) : IsHasegawaMima σ κ φ ↔
      continuityResidual σ ε κ φ (electricDriftX φ + ε • polarizationDriftX φ)
          (electricDriftY φ + ε • polarizationDriftY φ) =
        ε ^ 2 • (polarizationDriftX φ * (σ • dx φ - algebraMap ℝ PeriodicPlane κ) +
          polarizationDriftY φ * (σ • dy φ)) := by
  rw [continuityResidual_eq, add_eq_right, smul_eq_zero, or_iff_right (neg_ne_zero.mpr hε),
    IsHasegawaMima]

/-- The sum of the two drifts satisfies the `x` component of the momentum equation up to a term of
order `ε²`. -/
lemma momentumResidualX_eq (ε : ℝ) (φ : PeriodicPlane) :
    momentumResidualX ε φ (electricDriftX φ + ε • polarizationDriftX φ)
        (electricDriftY φ + ε • polarizationDriftY φ) =
      ε ^ 2 • (convectiveDerivative (electricDriftX φ + ε • polarizationDriftX φ)
          (electricDriftY φ + ε • polarizationDriftY φ) (polarizationDriftX φ) +
        polarizationDriftX φ * dx (electricDriftX φ) +
          polarizationDriftY φ * dy (electricDriftX φ)) := by
  have h1 : polarizationDriftY φ =
      convectiveDerivative (electricDriftX φ) (electricDriftY φ) (electricDriftX φ) := by
    simp only [polarizationDriftY, convectiveDerivative, electricDriftX, map_neg]
    ring
  have h2 : electricDriftY φ = dx φ := rfl
  rw [convectiveDerivative, h2] at h1
  simp only [momentumResidualX, convectiveDerivative, map_add, Derivation.map_smul, h2]
  simp only [Algebra.smul_def, map_pow]
  linear_combination (-(algebraMap ℝ PeriodicPlane ε)) * h1

/-- The sum of the two drifts satisfies the `y` component of the momentum equation up to a term of
order `ε²`. -/
lemma momentumResidualY_eq (ε : ℝ) (φ : PeriodicPlane) :
    momentumResidualY ε φ (electricDriftX φ + ε • polarizationDriftX φ)
        (electricDriftY φ + ε • polarizationDriftY φ) =
      ε ^ 2 • (convectiveDerivative (electricDriftX φ + ε • polarizationDriftX φ)
          (electricDriftY φ + ε • polarizationDriftY φ) (polarizationDriftY φ) +
        polarizationDriftX φ * dx (electricDriftY φ) +
          polarizationDriftY φ * dy (electricDriftY φ)) := by
  have h1 : polarizationDriftX φ =
      -convectiveDerivative (electricDriftX φ) (electricDriftY φ) (electricDriftY φ) := rfl
  have h2 : electricDriftX φ = -dy φ := rfl
  rw [convectiveDerivative, h2] at h1
  simp only [momentumResidualY, convectiveDerivative, map_add, Derivation.map_smul, h2]
  simp only [Algebra.smul_def, map_pow]
  linear_combination algebraMap ℝ PeriodicPlane ε * h1

end Plasma
