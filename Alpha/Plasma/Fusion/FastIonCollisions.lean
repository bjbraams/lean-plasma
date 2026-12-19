/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.SpeciesExchange
public import Alpha.Plasma.Fusion.FastIonDrag
/-!

# The drag law from the Landau operator

The drag on a fast ion as the velocity-space flux of Coulomb collisions.

## i. Overview

Fast ions of species `a` collide with field particles of species `b` that have a Maxwellian
distribution at rest. The Landau operator is the divergence in velocity space of a vector `S`, so
that the flux of particles in velocity space is `-S`. For an isotropic distribution function `f` of
the fast ions `S` is directed along the velocity, with the component `A (f + k_B T_b / (m_a v) f')`,
where `A = (2 κ n_b / (m_a m_b)) H(v / v_b) / v²` is the deceleration by drag. The flux `-S` of the
drag is directed to smaller speeds. Here `H(x)` is the fraction of the field particles that are
slower than `x` times the thermal speed `v_b`. The second term is diffusion in velocity. Its
coefficient is related to the drag by the relation of Einstein.

The sum over electrons and ions is the deceleration `Plasma.fastIonDrag`. For speeds between the
thermal speeds of the ions and the electrons it has the form `(v³ + v_c³) / (τ v²)`.

## ii. Key results

- `Plasma.slowerFraction_eq_mul_chandrasekhar` : The relation with the Chandrasekhar function.
- `Plasma.gradient_rosenbluthH_eq_slowerFraction` : The gradient of the potential.
- `ClassicalMechanics.ChargedParticle.dragCoefficient` : The coefficient of the drag.
- `ClassicalMechanics.ChargedParticle.integral_landauFlux_isotropic` : The vector `S` for drag and
  diffusion.
- `ClassicalMechanics.ChargedParticle.sum_integral_landauFlux_isotropic` : The vector `S` for
  electrons and ions.

## iii. Table of contents

- A. The gradient of the potential
- B. The collisional vector in velocity space

## iv. References

* J. D. Gaffey, Energetic ion distribution resulting from neutral beam injection in tokamaks.
  [ref: gaffey_1976]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

open ClassicalMechanics
open KineticTheory KineticTheory.VelocityDistribution
open InnerProductSpace MeasureTheory

namespace Plasma

/-!

## A. The gradient of the potential

-/

/-- The fraction of slower particles is `2 x²` times the Chandrasekhar function. -/
lemma slowerFraction_eq_mul_chandrasekhar {x : ℝ} (hx : x ≠ 0) :
    slowerFraction x = 2 * x ^ 2 * chandrasekhar x := by
  rw [slowerFraction, chandrasekhar, mul_div_cancel₀ _ (by positivity)]
  ring

/-- The gradient of the Rosenbluth potential of a Maxwellian is that of the slower particles at the
mean velocity. -/
lemma gradient_rosenbluthH_eq_slowerFraction {a : ℝ} (ha : 0 < a) (n : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    gradient (rosenbluthH (thermalGaussian ha n 0)) v =
      (-(n * slowerFraction (‖v‖ / a) / ‖v‖ ^ 3)) • v := by
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [gradient_rosenbluthH_thermalGaussian, sub_zero,
    slowerFraction_eq_mul_chandrasekhar (div_ne_zero hr ha.ne')]
  congr 1
  field_simp

/-!

## B. The collisional vector in velocity space

-/

end Plasma

namespace ClassicalMechanics.ChargedParticle

open Plasma

variable (a b : ChargedParticle) (kB : BoltzmannConstant) {T : Temperature}

/-- The coefficient `2 κ n_b / (m_a m_b)` of the drag on particles of species `a` by particles of
species `b`. -/
noncomputable def dragCoefficient (κ n : ℝ) : ℝ := 2 * κ * n / (a.mass * b.mass)

/-- The vector `S` of particles with an isotropic distribution function for collisions with a
Maxwellian at rest. The collision operator is the divergence of `S`, and the flux of particles in
velocity space is `-S`. The gradient of the distribution function at `v` is `f'` times the unit
vector along `v`. The first term is the drag and the second term is diffusion in velocity. -/
lemma integral_landauFlux_isotropic (hT : 0 < (T : ℝ)) (κ n : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {f' : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hf : gradient f v = (f' / ‖v‖) • v) :
    (κ / a.mass) • ∫ v', landauFlux a b f (maxwellian b.mass kB T n 0) v v' =
      (a.dragCoefficient b κ n * slowerFraction (‖v‖ / thermalSpeed b.mass kB T) / ‖v‖ ^ 2 *
        (f v + kB * T / (a.mass * ‖v‖) * f')) • (‖v‖⁻¹ • v) := by
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hma := a.mass_ne_zero
  have hmb := b.mass_ne_zero
  have hvb := thermalSpeed_pos b.mass_pos kB T hT
  have hD := velocityDiffusionTensor_thermalGaussian_sub hvb n 0 v
  rw [sub_zero] at hD
  rw [maxwellian_eq_thermalGaussian _ _ b kB hT, integral_landauFlux, hf, map_smul, hD,
    gradient_rosenbluthH_eq_slowerFraction hvb n hv]
  simp only [smul_smul, ← sub_smul]
  congr 1
  have h1 : (thermalSpeed b.mass kB T) ^ 2 = 2 * (kB * T) / b.mass := by
    rw [thermalSpeed_sq b.mass_pos]
    ring
  rw [h1, dragCoefficient]
  field_simp
  ring

/-- The vector `S` of fast ions for collisions with electrons and with ions. Without diffusion it is
the distribution function times the deceleration `fastIonDrag` along the velocity, and the flux of
particles in velocity space is `-S`. The diffusion in velocity has the
coefficient `k_B T / (m v)` times the drag of each species. -/
lemma sum_integral_landauFlux_isotropic (e i : ChargedParticle) {Te Ti : Temperature}
    (hTe : 0 < (Te : ℝ)) (hTi : 0 < (Ti : ℝ)) (κe κi ne ni : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {f' : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hf : gradient f v = (f' / ‖v‖) • v) :
    ((κe / a.mass) • ∫ v', landauFlux a e f (maxwellian e.mass kB Te ne 0) v v') +
      (κi / a.mass) • ∫ v', landauFlux a i f (maxwellian i.mass kB Ti ni 0) v v' =
      (fastIonDrag (a.dragCoefficient e κe ne) (a.dragCoefficient i κi ni)
          (thermalSpeed e.mass kB Te) (thermalSpeed i.mass kB Ti) ‖v‖ * f v +
        (kB * Te / (a.mass * ‖v‖) * (a.dragCoefficient e κe ne *
            slowerFraction (‖v‖ / thermalSpeed e.mass kB Te) / ‖v‖ ^ 2) +
          kB * Ti / (a.mass * ‖v‖) * (a.dragCoefficient i κi ni *
            slowerFraction (‖v‖ / thermalSpeed i.mass kB Ti) / ‖v‖ ^ 2)) * f') • (‖v‖⁻¹ • v) := by
  rw [integral_landauFlux_isotropic a e kB hTe κe ne hv hf,
    integral_landauFlux_isotropic a i kB hTi κi ni hv hf, ← add_smul, fastIonDrag]
  congr 1
  ring

end ClassicalMechanics.ChargedParticle
