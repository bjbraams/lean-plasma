/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.KineticTheory.ThermalSpeed
public import Plasma.KineticTheory.VelocityDistribution.Gaussian
/-!

# The Maxwellian velocity distribution

The velocity distribution in thermal equilibrium and its moments.

## i. Overview

A gas of particles of mass `m` in thermal equilibrium with density `n`, mean velocity `u` and
temperature `T` has the velocity distribution `n (√π v_T)⁻³ exp (-|v - u|² / v_T²)`, with the
thermal speed `v_T = √(2 k_B T / m)`. Its moments are the parameters `n` and `u`, the isotropic
pressure tensor with scalar pressure `n k_B T`, and a vanishing heat flux.

In a strong magnetic field collisions may be too rare to equalize the temperatures along and across
the field. The bi-Maxwellian describes such a state with a temperature for each. The magnetic field
is here along the third coordinate axis.

The temperature is required to be positive throughout. At zero temperature the distribution
function does not exist as a function. The mass `m` is a real number, and the lemmas assume
`0 < m`.

## ii. Key results

- `Plasma.KineticTheory.maxwellian` : The Maxwellian velocity distribution.
- `Plasma.KineticTheory.density_maxwellian`, `Plasma.KineticTheory.meanVelocity_maxwellian` : The
  density and the mean velocity.
- `Plasma.KineticTheory.pressure_maxwellian` : The ideal gas law `p = n k_B T`.
- `Plasma.KineticTheory.heatFlux_maxwellian` : The heat flux vanishes.
- `Plasma.KineticTheory.kineticEnergyDensity_maxwellian` : The kinetic energy density
  `n (m |u|² / 2 + 3 k_B T / 2)`.
- `Plasma.KineticTheory.pressureTensor_biMaxwellian` : The pressure tensor of the bi-Maxwellian.

## iii. Table of contents

- A. The velocity variance
- B. The Maxwellian
- C. The moments of the Maxwellian
- D. The bi-Maxwellian

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 2.1,
  equation (2.1.1) on page 4 for the Maxwellian, and section 5.1, equations (5.1.13) to (5.1.15)
  on pages 150 and 151 for the drifting Maxwellian and its pressure tensor and equation (5.1.16) on
  page 151 for the bi-Maxwellian. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 36](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=37),
  which is page 37 of the PDF, for the Maxwellian distribution function. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

namespace KineticTheory

open VelocityDistribution ProbabilityTheory InnerProductSpace
open scoped NNReal

variable (m : ℝ) (hm : 0 < m) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The velocity variance

-/

/-- The variance `k_B T / m` of one velocity component at temperature `T`. -/
noncomputable def velocityVariance : ℝ≥0 := Real.toNNReal (kB * T / m)

section Positive

variable {m}
include hm

/-- The velocity variance as a real number. -/
lemma velocityVariance_coe : (velocityVariance m kB T : ℝ) = kB * T / m :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg kB.val_nonneg T.val.2) hm.le)

/-- Twice the velocity variance is the squared thermal speed. -/
lemma two_mul_velocityVariance :
    2 * (velocityVariance m kB T : ℝ) = thermalSpeed m kB T ^ 2 := by
  rw [velocityVariance_coe hm, thermalSpeed_sq hm]
  ring

/-- The product of the mass and the velocity variance is `k_B T`. -/
lemma mass_mul_velocityVariance : m * (velocityVariance m kB T : ℝ) = kB * T := by
  rw [velocityVariance_coe hm, mul_div_cancel₀ _ hm.ne']

variable {T} in
/-- The velocity variance at positive temperature is not zero. -/
lemma velocityVariance_ne_zero (hT : 0 < (T : ℝ)) : velocityVariance m kB T ≠ 0 := by
  rw [← NNReal.coe_ne_zero, velocityVariance_coe hm]
  exact (div_pos (mul_pos kB.val_pos hT) hm).ne'

end Positive

/-!

## B. The Maxwellian

-/

/-- The Maxwellian velocity distribution with density `n`, mean velocity `u` and temperature
`T`. -/
noncomputable def maxwellian (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : VelocityDistribution :=
  fun v => n / (√Real.pi * thermalSpeed m kB T) ^ 3 *
    Real.exp (-(‖v - u‖ ^ 2 / thermalSpeed m kB T ^ 2))

variable {m} in
include hm in
/-- The Maxwellian is the Gaussian velocity distribution with equal variances `k_B T / m`. -/
lemma maxwellian_eq_gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    maxwellian m kB T n u = gaussianDistribution n u fun _ => velocityVariance m kB T := by
  funext v
  have hsqrt : √(2 * Real.pi * (velocityVariance m kB T : ℝ)) =
      √Real.pi * thermalSpeed m kB T := by
    rw [mul_right_comm, two_mul_velocityVariance hm, mul_comm, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (thermalSpeed_nonneg m kB T)]
  simp only [maxwellian, gaussianDistribution, gaussianPDFReal, hsqrt, two_mul_velocityVariance hm,
    Fin.prod_univ_three, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply]
  rw [add_div, add_div, neg_add, neg_add, Real.exp_add, Real.exp_add, neg_div, neg_div, neg_div]
  ring

/-!

## C. The moments of the Maxwellian

-/

section Moments

variable {m} {T} {n : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
include hm

/-- The density of a Maxwellian is the parameter `n`. -/
lemma density_maxwellian (hT : 0 < (T : ℝ)) : density (maxwellian m kB T n u) = n := by
  rw [maxwellian_eq_gaussianDistribution hm,
    density_gaussianDistribution fun _ => velocityVariance_ne_zero hm kB hT]

/-- The mean velocity of a Maxwellian is the parameter `u`. -/
lemma meanVelocity_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    meanVelocity (maxwellian m kB T n u) = u := by
  rw [maxwellian_eq_gaussianDistribution hm,
    meanVelocity_gaussianDistribution (fun _ => velocityVariance_ne_zero hm kB hT) hn]

/-- The pressure tensor of a Maxwellian is isotropic with entries `n k_B T`. -/
lemma pressureTensor_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    pressureTensor (maxwellian m kB T n u) m = (n * (kB * T)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [maxwellian_eq_gaussianDistribution hm,
    pressureTensor_gaussianDistribution m (fun _ => velocityVariance_ne_zero hm kB hT) hn,
    Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  rw [mul_right_comm, mass_mul_velocityVariance hm, mul_comm]

/-- The ideal gas law for a Maxwellian, `p = n k_B T`. -/
lemma pressure_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    pressure (maxwellian m kB T n u) m = n * (kB * T) := by
  rw [pressure, pressureTensor_maxwellian hm kB hT hn, Matrix.trace_smul, Matrix.trace_one]
  simp

/-- The heat flux of a Maxwellian vanishes. -/
lemma heatFlux_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    heatFlux (maxwellian m kB T n u) m = 0 := by
  rw [maxwellian_eq_gaussianDistribution hm,
    heatFlux_gaussianDistribution m (fun _ => velocityVariance_ne_zero hm kB hT) hn]

/-- The kinetic energy density of a Maxwellian is `n` times the sum of the energy of the mean
motion and the thermal energy `3 k_B T / 2`. -/
lemma kineticEnergyDensity_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    kineticEnergyDensity (maxwellian m kB T n u) m =
      n * (1 / 2 * m * ‖u‖ ^ 2 + 3 / 2 * (kB * T)) := by
  have hw : ∀ _ : Fin 3, velocityVariance m kB T ≠ 0 :=
    fun _ => velocityVariance_ne_zero hm kB hT
  have h0 : MeasureTheory.Integrable (maxwellian m kB T n u) := by
    rw [maxwellian_eq_gaussianDistribution hm]
    exact integrable_gaussianDistribution hw
  have h2 : MeasureTheory.Integrable fun v => ‖v‖ ^ 2 * maxwellian m kB T n u v := by
    rw [maxwellian_eq_gaussianDistribution hm]
    exact integrable_norm_sq_mul_gaussianDistribution hw
  rw [kineticEnergyDensity_eq m h0 h2 (by rwa [density_maxwellian hm kB hT]),
    density_maxwellian hm kB hT, meanVelocity_maxwellian hm kB hT hn,
    pressure_maxwellian hm kB hT hn]
  ring

end Moments

/-!

## D. The bi-Maxwellian

-/

/-- The bi-Maxwellian velocity distribution in a magnetic field along the third coordinate axis,
with density `n`, mean velocity `u`, temperature `Tperp` across the field and temperature `Tpar`
along the field. -/
noncomputable def biMaxwellian (Tperp Tpar : Temperature) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : VelocityDistribution :=
  gaussianDistribution n u
    ![velocityVariance m kB Tperp, velocityVariance m kB Tperp, velocityVariance m kB Tpar]

variable {m} in
include hm in
/-- The bi-Maxwellian with equal temperatures is the Maxwellian. -/
lemma biMaxwellian_self (T : Temperature) (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    biMaxwellian m kB T T n u = maxwellian m kB T n u := by
  rw [maxwellian_eq_gaussianDistribution hm, biMaxwellian]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {m} {Tperp Tpar : Temperature} {n : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
include hm

/-- The velocity variances of a bi-Maxwellian at positive temperatures are not zero. -/
lemma biMaxwellian_variance_ne_zero (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ)) (i : Fin 3) :
    ![velocityVariance m kB Tperp, velocityVariance m kB Tperp, velocityVariance m kB Tpar] i
      ≠ 0 := by
  fin_cases i
  · exact velocityVariance_ne_zero hm kB hperp
  · exact velocityVariance_ne_zero hm kB hperp
  · exact velocityVariance_ne_zero hm kB hpar

/-- The pressure tensor of a bi-Maxwellian is diagonal with the pressure `n k_B Tperp` across the
magnetic field and the pressure `n k_B Tpar` along it. -/
lemma pressureTensor_biMaxwellian (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ))
    (hn : n ≠ 0) :
    pressureTensor (biMaxwellian m kB Tperp Tpar n u) m =
      Matrix.diagonal ![n * (kB * Tperp), n * (kB * Tperp), n * (kB * Tpar)] := by
  rw [biMaxwellian, pressureTensor_gaussianDistribution m
    (biMaxwellian_variance_ne_zero hm kB hperp hpar) hn]
  congr 1
  funext i
  rw [mul_right_comm]
  fin_cases i <;>
  simp [mass_mul_velocityVariance hm, mul_comm]

/-- The scalar pressure of a bi-Maxwellian is formed with the mean temperature
`(2 Tperp + Tpar) / 3`. -/
lemma pressure_biMaxwellian (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ)) (hn : n ≠ 0) :
    pressure (biMaxwellian m kB Tperp Tpar n u) m =
      n * (kB * ((2 * Tperp + Tpar) / 3)) := by
  rw [pressure, pressureTensor_biMaxwellian hm kB hperp hpar hn, Matrix.trace_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end KineticTheory

end Plasma
