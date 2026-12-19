/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!

# The reactivity of a Maxwellian mixture

The mean of cross section times relative speed over Maxwellian distributions.

## i. Overview

Two species of nuclei react with a cross section `σ` that depends on the kinetic energy
`m v² / 2` of their relative motion, with the reduced mass `m`. The number of reactions per unit
volume and time is the product of the densities and the reactivity, the average of `σ v` over
the distribution of the relative velocity. If both species are Maxwellian with the same mean
velocity and the same temperature `T`, in units of energy, then the relative velocity has a
Maxwellian distribution with the mass `m` and the temperature `T`. This is taken as the definition
here. The reactivity is then an integral over the energy,
`√(8 / (π m)) T^(-3/2) ∫ σ(ε) ε exp (-ε / T) dε`.

## ii. Key results

- `Plasma.reactivity` : The average of `σ v` over a Maxwellian distribution.
- `Plasma.reactivity_eq_integral_energy` : The integral over the energy.
- `Plasma.reactivity_rpow` : The reactivity for a cross section that is a power of the energy.
- `Plasma.reactivity_const` : The reactivity for a constant cross section.
- `Plasma.reactivity_mono` : A larger cross section gives a larger reactivity.

## iii. Table of contents

- A. The reactivity
- B. Examples
- C. Comparison

## iv. References

* H.-S. Bosch and G. M. Hale, Improved formulas for fusion cross-sections and thermal
  reactivities. [ref: bosch_hale_1992]
* J. P. Freidberg, Plasma Physics and Fusion Energy. [ref: freidberg_2007]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 44 and 45, for the
  fusion reactions and the rates averaged over Maxwellian distributions. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open MeasureTheory Set
open scoped Real

/-!

## A. The reactivity

-/

/-- The probability density of the relative velocity, a Maxwellian with the reduced mass `m` and
the temperature `T` in units of energy, as a function of the relative speed. -/
noncomputable def relativeMaxwellian (m T v : ℝ) : ℝ :=
  (m / (2 * π * T)) ^ (3 / 2 : ℝ) * Real.exp (-(m * v ^ 2 / (2 * T)))

/-- The reactivity, the average of the product of the cross section `σ` and the relative speed. The
cross section is a function of the kinetic energy of the relative motion. -/
noncomputable def reactivity (σ : ℝ → ℝ) (m T : ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), σ (m * ‖v‖ ^ 2 / 2) * ‖v‖ * relativeMaxwellian m T ‖v‖

/-- A change of variables from the speed to the kinetic energy. -/
private lemma integral_comp_kinetic_energy {m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) :
    ∫ v in Ioi (0 : ℝ), m * v * g (m * v ^ 2 / 2) = ∫ ε in Ioi (0 : ℝ), g ε := by
  have h1 := integral_comp_mul_left_Ioi' g 0 (half_pos hm)
  have h2 := integral_comp_rpow_Ioi_of_pos (g := fun y => g (m / 2 * y)) two_pos
  rw [mul_zero] at h1
  rw [← h1, ← h2, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  have h3 : v ^ ((2 : ℝ) - 1) = v := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp only [smul_eq_mul, h3, Real.rpow_two]
  rw [show m * v ^ 2 / 2 = m / 2 * v ^ 2 by ring]
  ring

/-- The reactivity as an integral over the kinetic energy of the relative motion. -/
lemma reactivity_eq_integral_energy (σ : ℝ → ℝ) {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    reactivity σ m T = √(8 / (π * m)) * T ^ (-(3 / 2) : ℝ) *
      ∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / T)) := by
  have hπ := Real.pi_pos
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    fun v : ℝ => σ (m * v ^ 2 / 2) * v * relativeMaxwellian m T v
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  have henergy : ∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / T)) = ∫ v in Ioi (0 : ℝ),
      m * v * (σ (m * v ^ 2 / 2) * (m * v ^ 2 / 2) * Real.exp (-(m * v ^ 2 / 2 / T))) :=
    (integral_comp_kinetic_energy hm _).symm
  rw [reactivity, hrad, hball, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
    henergy, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  have hconst : 4 * π * (m / (2 * π * T)) ^ (3 / 2 : ℝ) =
      √(8 / (π * m)) * T ^ (-(3 / 2) : ℝ) * (m ^ 2 / 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have h1 : ((m / (2 * π * T)) ^ (3 / 2 : ℝ)) ^ 2 = (m / (2 * π * T)) ^ 3 := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
      norm_num
    have h2 : (T ^ (-(3 / 2) : ℝ)) ^ 2 = (T ^ 3)⁻¹ := by
      rw [← Real.rpow_mul_natCast hT.le, ← Real.rpow_natCast, ← Real.rpow_neg hT.le]
      norm_num
    rw [mul_pow (4 * π), h1, mul_pow (√(8 / (π * m)) * T ^ (-(3 / 2) : ℝ)), mul_pow (√_), h2,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hexp : -(m * v ^ 2 / 2 / T) = -(m * v ^ 2 / (2 * T)) := by rw [div_div]
  simp only [smul_eq_mul, relativeMaxwellian, hexp]
  push_cast
  linear_combination (v ^ 3 * σ (m * v ^ 2 / 2) * Real.exp (-(m * v ^ 2 / (2 * T)))) * hconst

/-!

## B. Examples

-/

/-- The reactivity for a cross section `C ε ^ s` that is a power of the energy. -/
lemma reactivity_rpow (C : ℝ) {s m T : ℝ} (hs : -2 < s) (hm : 0 < m) (hT : 0 < T) :
    reactivity (fun ε => C * ε ^ s) m T =
      C * √(8 / (π * m)) * Real.Gamma (s + 2) * T ^ (s + 1 / 2) := by
  have h : ∫ ε in Ioi (0 : ℝ), C * ε ^ s * ε * Real.exp (-(ε / T)) =
      C * (T ^ (s + 2) * Real.Gamma (s + 2)) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 2) (r := T⁻¹) (by linarith)
      (by positivity)
    rw [one_div, inv_inv] at h1
    rw [← h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ε (hε : 0 < ε) => ?_
    have h2 : ε ^ (s + 2 - 1) = ε ^ s * ε := by
      rw [show s + 2 - 1 = s + 1 by ring, Real.rpow_add_one hε.ne']
    simp only [h2]
    rw [show T⁻¹ * ε = ε / T by ring]
    ring
  rw [reactivity_eq_integral_energy _ hm hT, h]
  have h3 : T ^ (s + 1 / 2) = T ^ (-(3 / 2) : ℝ) * T ^ (s + 2) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  rw [h3]
  ring

/-- The reactivity for a constant cross section is its product with the mean relative speed
`√(8 T / (π m))`. -/
lemma reactivity_const (C : ℝ) {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    reactivity (fun _ => C) m T = C * √(8 * T / (π * m)) := by
  have hΓ : Real.Gamma 2 = 1 := by
    rw [← one_add_one_eq_two, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have h := reactivity_rpow C (s := 0) (by norm_num) hm hT
  simp only [Real.rpow_zero, mul_one, zero_add, hΓ] at h
  rw [h, ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2
  ring

/-!

## C. Comparison

-/

/-- The reactivity of a cross section that is not negative is not negative. -/
lemma reactivity_nonneg {σ : ℝ → ℝ} (hσ : ∀ ε, 0 ≤ ε → 0 ≤ σ ε) {m T : ℝ} (hm : 0 < m)
    (hT : 0 < T) : 0 ≤ reactivity σ m T := by
  refine integral_nonneg fun v => ?_
  have := hσ (m * ‖v‖ ^ 2 / 2) (by positivity)
  rw [relativeMaxwellian]
  positivity

/-- A bound on the cross section gives a bound on the reactivity. -/
lemma reactivity_mono {σ₁ σ₂ : ℝ → ℝ} {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (h : ∀ ε, 0 < ε → σ₁ ε ≤ σ₂ ε)
    (h₁ : IntegrableOn (fun ε => σ₁ ε * ε * Real.exp (-(ε / T))) (Ioi 0))
    (h₂ : IntegrableOn (fun ε => σ₂ ε * ε * Real.exp (-(ε / T))) (Ioi 0)) :
    reactivity σ₁ m T ≤ reactivity σ₂ m T := by
  rw [reactivity_eq_integral_energy _ hm hT, reactivity_eq_integral_energy _ hm hT]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on h₁ h₂ measurableSet_Ioi
    fun ε (hε : 0 < ε) => ?_) (by positivity)
  have := h ε hε
  gcongr

end Plasma
