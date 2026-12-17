/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Species.ThermalSpeed
public import Plasma.VelocityDistribution.Gaussian
/-!

# The Maxwellian velocity distribution

The velocity distribution in thermal equilibrium and its moments.

## i. Overview

A species in thermal equilibrium with density `n`, mean velocity `u` and temperature `T` has the
velocity distribution `n (√π v_T)⁻³ exp (-|v - u|² / v_T²)`, with the thermal speed
`v_T = √(2 k_B T / m)`. Its moments are the parameters `n` and `u`, the isotropic pressure tensor
with scalar pressure `n k_B T`, and a vanishing heat flux.

In a strong magnetic field collisions may be too rare to equalize the temperatures along and across
the field. The bi-Maxwellian describes such a state with a temperature for each. The magnetic field
is here along the third coordinate axis.

The temperature is required to be positive throughout. At zero temperature the distribution
function does not exist as a function.

## ii. Key results

- `Plasma.Species.maxwellian` : The Maxwellian velocity distribution.
- `Plasma.Species.density_maxwellian`, `Plasma.Species.meanVelocity_maxwellian` : The density and
  the mean velocity.
- `Plasma.Species.pressure_maxwellian` : The ideal gas law `p = n k_B T`.
- `Plasma.Species.heatFlux_maxwellian` : The heat flux vanishes.
- `Plasma.Species.kineticEnergyDensity_maxwellian` : The kinetic energy density
  `n (m |u|² / 2 + 3 k_B T / 2)`.
- `Plasma.Species.pressureTensor_biMaxwellian` : The pressure tensor of the bi-Maxwellian.

## iii. Table of contents

- A. The velocity variance
- B. The Maxwellian
- C. The moments of the Maxwellian
- D. The bi-Maxwellian

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, on the
  Maxwellian velocity distribution. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 36, for the Maxwellian
  distribution function. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open VelocityDistribution ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Species

variable (s : Species) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The velocity variance

-/

/-- The variance `k_B T / m` of one velocity component at temperature `T`. -/
noncomputable def velocityVariance : ℝ≥0 :=
  ⟨kB * T / s.mass, div_nonneg (mul_nonneg kB.val_nonneg T.val.2) s.mass_nonneg⟩

/-- The velocity variance as a real number. -/
lemma velocityVariance_coe : (s.velocityVariance kB T : ℝ) = kB * T / s.mass := rfl

/-- Twice the velocity variance is the squared thermal speed. -/
lemma two_mul_velocityVariance :
    2 * (s.velocityVariance kB T : ℝ) = s.thermalSpeed kB T ^ 2 := by
  rw [velocityVariance_coe, thermalSpeed_sq]
  ring

/-- The product of the mass and the velocity variance is `k_B T`. -/
lemma mass_mul_velocityVariance : s.mass * (s.velocityVariance kB T : ℝ) = kB * T := by
  rw [velocityVariance_coe, mul_div_cancel₀ _ s.mass_ne_zero]

variable {T} in
/-- The velocity variance at positive temperature is not zero. -/
lemma velocityVariance_ne_zero (hT : 0 < (T : ℝ)) : s.velocityVariance kB T ≠ 0 := by
  rw [← NNReal.coe_ne_zero, velocityVariance_coe]
  exact (div_pos (mul_pos kB.val_pos hT) s.mass_pos).ne'

/-!

## B. The Maxwellian

-/

/-- The Maxwellian velocity distribution with density `n`, mean velocity `u` and temperature
`T`. -/
noncomputable def maxwellian (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : VelocityDistribution :=
  fun v => n / (√Real.pi * s.thermalSpeed kB T) ^ 3 *
    Real.exp (-(‖v - u‖ ^ 2 / s.thermalSpeed kB T ^ 2))

/-- The Maxwellian is the Gaussian velocity distribution with equal variances `k_B T / m`. -/
lemma maxwellian_eq_gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    s.maxwellian kB T n u = gaussianDistribution n u fun _ => s.velocityVariance kB T := by
  funext v
  have hsqrt : √(2 * Real.pi * (s.velocityVariance kB T : ℝ)) =
      √Real.pi * s.thermalSpeed kB T := by
    rw [mul_right_comm, two_mul_velocityVariance, mul_comm, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (s.thermalSpeed_nonneg kB T)]
  simp only [maxwellian, gaussianDistribution, gaussianPDFReal, hsqrt, two_mul_velocityVariance,
    Fin.prod_univ_three, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply]
  rw [add_div, add_div, neg_add, neg_add, Real.exp_add, Real.exp_add, neg_div, neg_div, neg_div]
  ring

/-!

## C. The moments of the Maxwellian

-/

variable {T} {n : ℝ} {u : EuclideanSpace ℝ (Fin 3)}

/-- The density of a Maxwellian is the parameter `n`. -/
lemma density_maxwellian (hT : 0 < (T : ℝ)) : density (s.maxwellian kB T n u) = n := by
  rw [maxwellian_eq_gaussianDistribution,
    density_gaussianDistribution fun _ => s.velocityVariance_ne_zero kB hT]

/-- The mean velocity of a Maxwellian is the parameter `u`. -/
lemma meanVelocity_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    meanVelocity (s.maxwellian kB T n u) = u := by
  rw [maxwellian_eq_gaussianDistribution,
    meanVelocity_gaussianDistribution (fun _ => s.velocityVariance_ne_zero kB hT) hn]

/-- The pressure tensor of a Maxwellian is isotropic with entries `n k_B T`. -/
lemma pressureTensor_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    pressureTensor (s.maxwellian kB T n u) s = (n * (kB * T)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [maxwellian_eq_gaussianDistribution,
    pressureTensor_gaussianDistribution s (fun _ => s.velocityVariance_ne_zero kB hT) hn,
    Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  rw [mul_right_comm, mass_mul_velocityVariance, mul_comm]

/-- The ideal gas law for a Maxwellian, `p = n k_B T`. -/
lemma pressure_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    pressure (s.maxwellian kB T n u) s = n * (kB * T) := by
  rw [pressure, pressureTensor_maxwellian s kB hT hn, Matrix.trace_smul, Matrix.trace_one]
  simp

/-- The heat flux of a Maxwellian vanishes. -/
lemma heatFlux_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    heatFlux (s.maxwellian kB T n u) s = 0 := by
  rw [maxwellian_eq_gaussianDistribution,
    heatFlux_gaussianDistribution s (fun _ => s.velocityVariance_ne_zero kB hT) hn]

/-- The kinetic energy density of a Maxwellian is `n` times the sum of the energy of the mean
motion and the thermal energy `3 k_B T / 2`. -/
lemma kineticEnergyDensity_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    kineticEnergyDensity (s.maxwellian kB T n u) s =
      n * (s.kineticEnergy u + 3 / 2 * (kB * T)) := by
  have hw : ∀ _ : Fin 3, s.velocityVariance kB T ≠ 0 :=
    fun _ => s.velocityVariance_ne_zero kB hT
  have h0 : MeasureTheory.Integrable (s.maxwellian kB T n u) := by
    rw [maxwellian_eq_gaussianDistribution]
    exact integrable_gaussianDistribution hw
  have h2 : MeasureTheory.Integrable fun v => ‖v‖ ^ 2 * s.maxwellian kB T n u v := by
    rw [maxwellian_eq_gaussianDistribution]
    exact integrable_norm_sq_mul_gaussianDistribution hw
  rw [kineticEnergyDensity_eq s h0 h2 (by rwa [density_maxwellian s kB hT]),
    density_maxwellian s kB hT, meanVelocity_maxwellian s kB hT hn,
    pressure_maxwellian s kB hT hn]
  ring

/-!

## D. The bi-Maxwellian

-/

/-- The bi-Maxwellian velocity distribution in a magnetic field along the third coordinate axis,
with density `n`, mean velocity `u`, temperature `Tperp` across the field and temperature `Tpar`
along the field. -/
noncomputable def biMaxwellian (Tperp Tpar : Temperature) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : VelocityDistribution :=
  gaussianDistribution n u
    ![s.velocityVariance kB Tperp, s.velocityVariance kB Tperp, s.velocityVariance kB Tpar]

/-- The bi-Maxwellian with equal temperatures is the Maxwellian. -/
lemma biMaxwellian_self (T : Temperature) (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    s.biMaxwellian kB T T n u = s.maxwellian kB T n u := by
  rw [maxwellian_eq_gaussianDistribution, biMaxwellian]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {Tperp Tpar : Temperature}

/-- The velocity variances of a bi-Maxwellian at positive temperatures are not zero. -/
lemma biMaxwellian_variance_ne_zero (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ)) (i : Fin 3) :
    ![s.velocityVariance kB Tperp, s.velocityVariance kB Tperp, s.velocityVariance kB Tpar] i
      ≠ 0 := by
  fin_cases i
  · exact s.velocityVariance_ne_zero kB hperp
  · exact s.velocityVariance_ne_zero kB hperp
  · exact s.velocityVariance_ne_zero kB hpar

/-- The pressure tensor of a bi-Maxwellian is diagonal with the pressure `n k_B Tperp` across the
magnetic field and the pressure `n k_B Tpar` along it. -/
lemma pressureTensor_biMaxwellian (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ))
    (hn : n ≠ 0) :
    pressureTensor (s.biMaxwellian kB Tperp Tpar n u) s =
      Matrix.diagonal ![n * (kB * Tperp), n * (kB * Tperp), n * (kB * Tpar)] := by
  rw [biMaxwellian, pressureTensor_gaussianDistribution s
    (s.biMaxwellian_variance_ne_zero kB hperp hpar) hn]
  congr 1
  funext i
  rw [mul_right_comm]
  fin_cases i <;>
  simp [mass_mul_velocityVariance, mul_comm]

/-- The scalar pressure of a bi-Maxwellian is formed with the mean temperature
`(2 Tperp + Tpar) / 3`. -/
lemma pressure_biMaxwellian (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ)) (hn : n ≠ 0) :
    pressure (s.biMaxwellian kB Tperp Tpar n u) s =
      n * (kB * ((2 * Tperp + Tpar) / 3)) := by
  rw [pressure, pressureTensor_biMaxwellian s kB hperp hpar hn, Matrix.trace_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end Species

end Plasma
