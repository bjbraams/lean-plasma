/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.SurfaceAverage
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# Particle and heat fluxes through a magnetic surface

The fluxes of particles and heat as moments of the distribution function.

## i. Overview

Let `f(v)` be the distribution function of the guiding centers of one species at a point of a
magnetic surface and `w(v)` the component of their drift velocity along the gradient of the
surface label. The surface average of the velocity integrals

* `∫ w f dv` is the particle flux `Γ`,
* `∫ w (m v² / 2) f dv` is the energy flux `Q`.

The product of `V'` with these averages gives the number of particles and the energy per unit time
that pass the whole surface. Particles carry on average the enthalpy `5 T / 2` each, with the
temperature `T` in units of energy. The conductive heat flux is therefore `q = Q - (5/2) T Γ`.

## ii. Key results

- `Plasma.SurfaceDistribution` : The distribution function and the radial drift on a surface.
- `Plasma.SurfaceDistribution.particleFlux`, `Plasma.SurfaceDistribution.energyFlux`,
  `Plasma.SurfaceDistribution.conductiveHeatFlux` : The fluxes.
- `Plasma.SurfaceDistribution.conductiveHeatFlux_eq` : The heat flux as one velocity moment.
- `Plasma.SurfaceDistribution.conductiveHeatFlux_of_eq` : The heat flux for particles with the same
  energy.

## iii. Table of contents

- A. The fluxes
- B. The conductive heat flux

## iv. References

* F. L. Hinton and R. D. Hazeltine, Theory of plasma transport in toroidal confinement systems.
  [ref: hinton_hazeltine_1976]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open MeasureTheory

/-!

## A. The fluxes

-/

/-- The distribution function and the radial drift velocity of the guiding centers of one species on
a magnetic surface, as functions of the two angles and of the velocity variables in `V`. -/
structure SurfaceDistribution (V : Type*) [MeasurableSpace V] where
  /-- The Jacobian of the angles. -/
  jacobian : ℝ → ℝ → ℝ
  /-- The volume element of the velocity variables, which contains their Jacobian. -/
  velocityMeasure : ℝ → ℝ → Measure V
  /-- The distribution function. -/
  distribution : ℝ → ℝ → V → ℝ
  /-- The component of the drift velocity along the gradient of the surface label. -/
  radialDrift : ℝ → ℝ → V → ℝ
  /-- The kinetic energy. -/
  energy : ℝ → ℝ → V → ℝ

namespace SurfaceDistribution

variable {V : Type*} [MeasurableSpace V] (F : SurfaceDistribution V)

/-- The radial flux at a point of the surface of the quantity that a particle carries in the amount
`g`. -/
noncomputable def localFlux (g : ℝ → ℝ → V → ℝ) (θ ζ : ℝ) : ℝ :=
  ∫ v, g θ ζ v * (F.radialDrift θ ζ v * F.distribution θ ζ v) ∂(F.velocityMeasure θ ζ)

/-- The surface average of the radial flux of a quantity that the particles carry. -/
noncomputable def flux (g : ℝ → ℝ → V → ℝ) : ℝ := surfaceAverage F.jacobian (F.localFlux g)

/-- The particle flux. -/
noncomputable def particleFlux : ℝ := F.flux fun _ _ _ => 1

/-- The energy flux. -/
noncomputable def energyFlux : ℝ := F.flux F.energy

/-- The conductive heat flux, which is the energy flux less the enthalpy `5 T / 2` per particle that
the particle flux carries at the temperature `T` in units of energy. -/
noncomputable def conductiveHeatFlux (T : ℝ) : ℝ := F.energyFlux - 5 / 2 * T * F.particleFlux

/-- The transport of a quantity through the whole surface per unit of the surface label and time is
the integral of the local flux with the weight `J`. -/
lemma angleIntegral_mul_flux (hJ : angleIntegral F.jacobian ≠ 0) (g : ℝ → ℝ → V → ℝ) :
    angleIntegral F.jacobian * F.flux g =
      angleIntegral fun θ ζ => F.localFlux g θ ζ * F.jacobian θ ζ := by
  rw [flux, surfaceAverage, mul_div_cancel₀ _ hJ]

/-!

## B. The conductive heat flux

-/

/-- The conductive heat flux is the moment of the radial drift with the weight `W - 5 T / 2`, where
`W` is the kinetic energy. -/
lemma conductiveHeatFlux_eq (T : ℝ)
    (h₀ : ∀ θ ζ, Integrable (fun v => F.radialDrift θ ζ v * F.distribution θ ζ v)
      (F.velocityMeasure θ ζ))
    (h₁ : ∀ θ ζ, Integrable (fun v => F.energy θ ζ v * (F.radialDrift θ ζ v *
      F.distribution θ ζ v)) (F.velocityMeasure θ ζ))
    (hJ : Continuous (Function.uncurry F.jacobian))
    (hc₀ : Continuous (Function.uncurry (F.localFlux fun _ _ _ => 1)))
    (hc₁ : Continuous (Function.uncurry (F.localFlux F.energy))) :
    F.conductiveHeatFlux T = F.flux fun θ ζ v => F.energy θ ζ v - 5 / 2 * T := by
  have h2 (θ ζ : ℝ) : F.localFlux (fun θ ζ v => F.energy θ ζ v - 5 / 2 * T) θ ζ =
      F.localFlux F.energy θ ζ - 5 / 2 * T * F.localFlux (fun _ _ _ => 1) θ ζ := by
    simp only [localFlux, sub_mul, one_mul]
    rw [integral_sub (h₁ θ ζ) ((h₀ θ ζ).const_mul _), integral_const_mul]
  have hl {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) (θ : ℝ) :
      IntervalIntegrable (G θ) volume 0 (2 * Real.pi) :=
    (hG.comp (by fun_prop : Continuous fun ζ : ℝ => (θ, ζ))).intervalIntegrable _ _
  have ho {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) :
      IntervalIntegrable (fun θ => ∫ ζ in (0 : ℝ)..2 * Real.pi, G θ ζ) volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG _ _
      ).intervalIntegrable _ _
  have hG₀ : Continuous (Function.uncurry fun θ ζ =>
      F.localFlux (fun _ _ _ => 1) θ ζ * F.jacobian θ ζ) := hc₀.mul hJ
  have hG₁ : Continuous (Function.uncurry fun θ ζ =>
      F.localFlux F.energy θ ζ * F.jacobian θ ζ) := hc₁.mul hJ
  simp only [conductiveHeatFlux, energyFlux, particleFlux, flux, surfaceAverage, h2, sub_mul]
  have h3 : angleIntegral (fun θ ζ => F.localFlux F.energy θ ζ * F.jacobian θ ζ -
      5 / 2 * T * F.localFlux (fun _ _ _ => 1) θ ζ * F.jacobian θ ζ) =
      angleIntegral (fun θ ζ => F.localFlux F.energy θ ζ * F.jacobian θ ζ) -
        5 / 2 * T * angleIntegral fun θ ζ =>
          F.localFlux (fun _ _ _ => 1) θ ζ * F.jacobian θ ζ := by
    have h4 (θ : ℝ) : ∫ ζ in (0 : ℝ)..2 * Real.pi, (F.localFlux F.energy θ ζ * F.jacobian θ ζ -
        5 / 2 * T * F.localFlux (fun _ _ _ => 1) θ ζ * F.jacobian θ ζ) =
        (∫ ζ in (0 : ℝ)..2 * Real.pi, F.localFlux F.energy θ ζ * F.jacobian θ ζ) -
          5 / 2 * T * ∫ ζ in (0 : ℝ)..2 * Real.pi,
            F.localFlux (fun _ _ _ => 1) θ ζ * F.jacobian θ ζ := by
      simp only [mul_assoc (5 / 2 * T)]
      rw [intervalIntegral.integral_sub (hl hG₁ θ) ((hl hG₀ θ).const_mul (5 / 2 * T)),
        intervalIntegral.integral_const_mul]
    simp only [angleIntegral, h4]
    rw [intervalIntegral.integral_sub (ho hG₁) ((ho hG₀).const_mul (5 / 2 * T)),
      intervalIntegral.integral_const_mul]
  rw [h3]
  ring

/-- Particles that all have the kinetic energy `W` carry the conductive heat flux
`(W - 5 T / 2) Γ`. -/
lemma conductiveHeatFlux_of_eq (T W : ℝ) (hW : ∀ θ ζ v, F.energy θ ζ v = W) :
    F.conductiveHeatFlux T = (W - 5 / 2 * T) * F.particleFlux := by
  have h1 (θ ζ : ℝ) : F.localFlux F.energy θ ζ = W * F.localFlux (fun _ _ _ => 1) θ ζ := by
    simp only [localFlux, hW, one_mul]
    rw [integral_const_mul]
  have h2 : F.energyFlux = W * F.particleFlux := by
    rw [energyFlux, particleFlux, flux, flux, ← surfaceAverage_const_mul]
    exact congrArg (surfaceAverage F.jacobian) (funext₂ h1)
  rw [conductiveHeatFlux, h2]
  ring

end SurfaceDistribution

end Plasma
