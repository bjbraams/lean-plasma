/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.GradShafranov
public import Alpha.Plasma.MagneticSurface.SurfaceAverage
public import Alpha.Plasma.Transport.AmbipolarField
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# Ambipolar transport in an axisymmetric torus

The particle fluxes in an axisymmetric torus carry no charge.

## i. Overview

In an axisymmetric magnetic field with the poloidal flux function `ψ` the toroidal component of the
magnetic force on a fluid element is determined by the velocity across the surfaces of constant `ψ`,
`R e_φ ⬝ (v ⨯ B) = -v ⬝ ∇ψ`. The balance of toroidal angular momentum of a species in a steady state
therefore determines its radial flux `Γ_s = ⟨n_s v_s ⬝ ∇ψ⟩`.

Let `f_s` be the force density on the species `s` by collisions and `τ_s` the sum of all other
toroidal torque densities, by sources such as neutral beams, inertia and viscosity. Without a
toroidal electric field the surface average of the toroidal momentum balance is
`-q_s Γ_s + ⟨R e_φ ⬝ f_s⟩ + ⟨τ_s⟩ = 0`. Collisions conserve the total momentum, `∑ f_s = 0`, so that
the radial current is the sum of the averages `⟨τ_s⟩`.

To leading order in the gyroradius the surface average of the toroidal torque by the collisional
viscosity is zero. Without external torques the radial current `∑ q_s Γ_s` is then zero for all
values of the radial electric field, and the plasma can rotate freely.

## ii. Key results

- `Plasma.toroidal_magnetic_force` : The toroidal magnetic force and the radial velocity.
- `Plasma.radialCurrent_eq_torque` : The radial current in terms of torques and viscosity.
- `Plasma.isIntrinsicallyAmbipolar_of_axisymmetric` : Ambipolarity for each electric field.

## iii. Table of contents

- A. The toroidal magnetic force
- B. The balance of toroidal momentum

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* P. Helander, Theory of plasma confinement in non-axisymmetric magnetic fields.
  [ref: helander_2014]
-/

@[expose] public section

namespace Plasma

open InnerProductSpace Matrix Space

/-!

## A. The toroidal magnetic force

-/

/-- In an axisymmetric field with the flux function `ψ` the toroidal component of `v ⨯ B`, times the
major radius, is the derivative of `ψ` along the velocity `v`. -/
lemma toroidal_magnetic_force {B : Space → EuclideanSpace ℝ (Fin 3)} {ψ F : ℝ → ℝ → ℝ}
    (h : IsAxisymmetricField B ψ F) {R : ℝ} (hR : 0 < R) (φ Z : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    R * ⟪azimuthalUnit φ, v ⨯ₑ₃ B (cylindricalPoint R φ Z)⟫_ℝ =
      -⟪v, deriv (fun r => ψ r Z) R • radialUnit φ + deriv (ψ R) Z • axialUnit⟫_ℝ := by
  have h0 := Real.sin_sq_add_cos_sq φ
  rw [h R φ Z hR, inner_eq_three, inner_eq_three]
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, radialUnit, azimuthalUnit,
    axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val]
  field_simp
  linear_combination (-(v 2 * deriv (ψ R) Z)) * h0

/-!

## B. The balance of toroidal momentum

-/

variable {ι : Type*} [Fintype ι]

/-- The surface average of a finite sum of continuous functions. -/
lemma surfaceAverage_sum {J : ℝ → ℝ → ℝ} (hJ : Continuous (Function.uncurry J))
    {g : ι → ℝ → ℝ → ℝ} (hg : ∀ s, Continuous (Function.uncurry (g s))) :
    surfaceAverage J (fun θ ζ => ∑ s, g s θ ζ) = ∑ s, surfaceAverage J (g s) := by
  have hc (s : ι) : Continuous (Function.uncurry fun θ ζ => g s θ ζ * J θ ζ) := (hg s).mul hJ
  simp only [surfaceAverage, angleIntegral, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  have h1 (θ : ℝ) : ∫ ζ in (0 : ℝ)..2 * Real.pi, ∑ s, g s θ ζ * J θ ζ =
      ∑ s, ∫ ζ in (0 : ℝ)..2 * Real.pi, g s θ ζ * J θ ζ :=
    intervalIntegral.integral_finsetSum fun s _ =>
      ((hc s).comp (by fun_prop : Continuous fun ζ : ℝ => (θ, ζ))).intervalIntegrable _ _
  simp only [h1]
  exact intervalIntegral.integral_finsetSum fun s _ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc s) _ _
      ).intervalIntegrable _ _

/-- The species with the charges `q`, the densities `n` and the velocities `v` are subject to the
magnetic force, the collisional force density `f` and the other toroidal torque densities `τ`. On
the surface with the coordinates `(R θ, ζ, Z θ)` the toroidal angular momentum is in balance. If
the collisional forces add up to zero, then the radial current is the sum of the surface averages
of the torque densities `τ`. -/
lemma radialCurrent_eq_torque {B : Space → EuclideanSpace ℝ (Fin 3)} {ψ F : ℝ → ℝ → ℝ}
    (h : IsAxisymmetricField B ψ F) {J : ℝ → ℝ → ℝ} (hJ : Continuous (Function.uncurry J))
    {R Z : ℝ → ℝ} (hR : ∀ θ, 0 < R θ) {q : ι → ℝ} {n τ : ι → ℝ → ℝ → ℝ}
    {v f : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hbalance : ∀ s θ ζ, R θ * ⟪azimuthalUnit ζ, (q s * n s θ ζ) •
      (v s θ ζ ⨯ₑ₃ B (cylindricalPoint (R θ) ζ (Z θ))) + f s θ ζ⟫_ℝ + τ s θ ζ = 0)
    (hcoll : ∀ θ ζ, ∑ s, f s θ ζ = 0) (hτ : ∀ s, Continuous (Function.uncurry (τ s)))
    (hf : ∀ s, Continuous (Function.uncurry fun θ ζ => R θ * ⟪azimuthalUnit ζ, f s θ ζ⟫_ℝ)) :
    radialCurrent q (fun s => surfaceAverage J fun θ ζ => n s θ ζ * ⟪v s θ ζ,
      deriv (fun r => ψ r (Z θ)) (R θ) • radialUnit ζ + deriv (ψ (R θ)) (Z θ) • axialUnit⟫_ℝ) =
        ∑ s, surfaceAverage J (τ s) := by
  have h1 (s : ι) (θ ζ : ℝ) : q s * (n s θ ζ * ⟪v s θ ζ,
      deriv (fun r => ψ r (Z θ)) (R θ) • radialUnit ζ + deriv (ψ (R θ)) (Z θ) • axialUnit⟫_ℝ) =
        R θ * ⟪azimuthalUnit ζ, f s θ ζ⟫_ℝ + τ s θ ζ := by
    have h2 := toroidal_magnetic_force h (hR θ) ζ (Z θ) (v s θ ζ)
    have h3 := hbalance s θ ζ
    rw [inner_add_right, real_inner_smul_right] at h3
    linear_combination -h3 + q s * n s θ ζ * h2
  simp only [radialCurrent, ← surfaceAverage_const_mul, h1]
  rw [← surfaceAverage_sum hJ
    (g := fun s θ ζ => R θ * ⟪azimuthalUnit ζ, f s θ ζ⟫_ℝ + τ s θ ζ) fun s => (hf s).add (hτ s),
    ← surfaceAverage_sum hJ hτ]
  congr 1
  funext θ ζ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hcoll, inner_zero_right, mul_zero,
    zero_add]

/-- The transport is intrinsically ambipolar if the surface averages of the toroidal torques other
than those of the collisions and the magnetic force add up to zero. The densities, the velocities,
the collisional forces and the torques may depend on the radial electric field `E`. -/
lemma isIntrinsicallyAmbipolar_of_axisymmetric {B : Space → EuclideanSpace ℝ (Fin 3)}
    {ψ F : ℝ → ℝ → ℝ} (h : IsAxisymmetricField B ψ F) {J : ℝ → ℝ → ℝ}
    (hJ : Continuous (Function.uncurry J)) {R Z : ℝ → ℝ} (hR : ∀ θ, 0 < R θ) {q : ι → ℝ}
    {n τ : ι → ℝ → ℝ → ℝ → ℝ} {v f : ι → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hbalance : ∀ s E θ ζ, R θ * ⟪azimuthalUnit ζ, (q s * n s E θ ζ) •
      (v s E θ ζ ⨯ₑ₃ B (cylindricalPoint (R θ) ζ (Z θ))) + f s E θ ζ⟫_ℝ + τ s E θ ζ = 0)
    (hcoll : ∀ E θ ζ, ∑ s, f s E θ ζ = 0)
    (hτ : ∀ s E, Continuous (Function.uncurry (τ s E)))
    (htorque : ∀ E, ∑ s, surfaceAverage J (τ s E) = 0)
    (hf : ∀ s E, Continuous
      (Function.uncurry fun θ ζ => R θ * ⟪azimuthalUnit ζ, f s E θ ζ⟫_ℝ)) :
    IsIntrinsicallyAmbipolar q fun s E => surfaceAverage J fun θ ζ => n s E θ ζ * ⟪v s E θ ζ,
      deriv (fun r => ψ r (Z θ)) (R θ) • radialUnit ζ +
        deriv (ψ (R θ)) (Z θ) • axialUnit⟫_ℝ := by
  intro E
  rw [IsAmbipolarRoot, radialCurrent_eq_torque h hJ hR (τ := fun s => τ s E)
    (f := fun s => f s E) (fun s => hbalance s E) (hcoll E) (fun s => hτ s E) fun s => hf s E]
  exact htorque E

end Plasma
