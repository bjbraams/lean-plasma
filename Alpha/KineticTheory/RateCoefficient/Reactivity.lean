/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
import PhyslibAlpha.KineticTheory.Maxwellian.SpeedMoments
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!

# The reactivity of a Maxwellian mixture

The mean of cross section times relative speed over Maxwellian distributions.

## i. Overview

Particles of two species react with a cross section `σ` that depends on the kinetic energy
`m v² / 2` of their relative motion, where `m` is the reduced mass. The rate coefficient `⟨σ v⟩` is
the average of `σ v` over the distribution of the relative velocity. In fusion research it is
called the reactivity. For two different species the number of reactions per unit volume and time is
the product of the two densities and the reactivity. For reactions among the particles of one
species it is half of that, since the product counts each pair twice.

If both species are Maxwellian with the same mean velocity and the same temperature `T` then the
relative velocity has the Maxwellian distribution with the reduced mass and the temperature `T`.
This is proved in `KineticTheory.integral_relative_maxwellian_reducedMass`, and the reactivity is
defined here with that distribution. It is then an integral over the energy,
`√(8 / (π m)) (k_B T)^(-3/2) ∫ σ(ε) ε exp (-ε / (k_B T)) dε`.

Tables often give the cross section as a function of the energy of one particle that hits another
at rest. That energy is larger than the energy of the relative motion used here, by the ratio of the
mass of the moving particle to the reduced mass.

## ii. Key results

- `KineticTheory.reactivity` : The average of `σ v` over a Maxwellian distribution.
- `KineticTheory.reactivity_eq_integral_energy` : The integral over the energy.
- `KineticTheory.reactivity_rpow` : The reactivity for a cross section that is a power of the
  energy.
- `KineticTheory.reactivity_const` : The reactivity for a constant cross section.
- `KineticTheory.reactivity_mono` : A larger cross section gives a larger reactivity.

## iii. Table of contents

- A. The reactivity
- B. Examples
- C. Comparison

## iv. References

* H.-S. Bosch and G. M. Hale, Improved formulas for fusion cross-sections and thermal
  reactivities. [ref: bosch_hale_1992]
* J. P. Freidberg, Plasma Physics and Fusion Energy, section 3.3, page 44, with equation (3.15) for
  the factor one half in reactions of like particles. [ref: freidberg_2007]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 44 and 45, for the
  fusion reactions and the rates averaged over Maxwellian distributions. [ref: beresnyak_2023]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory Set VelocityDistribution
open scoped Real

/-!

## A. The reactivity

-/

/-- The reactivity `⟨σ v⟩`, the average of the product of the cross section `σ` and the relative
speed over the Maxwellian distribution with the reduced mass `m` and the temperature `T`. The cross
section is a function of the kinetic energy of the relative motion. -/
noncomputable def reactivity (m : ℝ) (kB : BoltzmannConstant) (T : Temperature) (σ : ℝ → ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), σ (m * ‖v‖ ^ 2 / 2) * ‖v‖ * maxwellian m kB T 1 0 v

/-- The normalized Maxwellian at rest as a function of the speed and the thermal energy `k_B T`. -/
private lemma maxwellian_one_zero {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellian m kB T 1 0 v = (m / (2 * π * (kB * T))) ^ (3 / 2 : ℝ) *
      Real.exp (-(m * ‖v‖ ^ 2 / (2 * (kB * T)))) := by
  have hW : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  have hv := thermalSpeed_pos hm kB T hT
  have hv2 := thermalSpeed_sq hm kB T
  have hπ := Real.pi_pos
  rw [maxwellian_apply, sub_zero, hv2]
  congr 1
  · refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [← Real.rpow_mul_natCast (by positivity), div_pow, ← pow_mul, mul_comm 3 2, pow_mul,
      mul_pow, Real.sq_sqrt hπ.le, hv2]
    norm_num
    rw [← inv_pow]
    congr 1
    field_simp
  · congr 2
    field_simp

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
lemma reactivity_eq_integral_energy {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) (σ : ℝ → ℝ) :
    reactivity m kB T σ = √(8 / (π * m)) * (kB * T) ^ (-(3 / 2) : ℝ) *
      ∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / (kB * T))) := by
  simp only [reactivity, maxwellian_one_zero hm kB hT]
  have hW : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  generalize kB * (T : ℝ) = W at hW ⊢
  have hπ := Real.pi_pos
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    fun v : ℝ => σ (m * v ^ 2 / 2) * v *
      ((m / (2 * π * W)) ^ (3 / 2 : ℝ) * Real.exp (-(m * v ^ 2 / (2 * W))))
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  have henergy : ∫ ε in Ioi (0 : ℝ), σ ε * ε * Real.exp (-(ε / W)) = ∫ v in Ioi (0 : ℝ),
      m * v * (σ (m * v ^ 2 / 2) * (m * v ^ 2 / 2) * Real.exp (-(m * v ^ 2 / 2 / W))) :=
    (integral_comp_kinetic_energy hm _).symm
  rw [hrad, hball, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
    henergy, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  have hconst : 4 * π * (m / (2 * π * W)) ^ (3 / 2 : ℝ) =
      √(8 / (π * m)) * W ^ (-(3 / 2) : ℝ) * (m ^ 2 / 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have h1 : ((m / (2 * π * W)) ^ (3 / 2 : ℝ)) ^ 2 = (m / (2 * π * W)) ^ 3 := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
      norm_num
    have h2 : (W ^ (-(3 / 2) : ℝ)) ^ 2 = (W ^ 3)⁻¹ := by
      rw [← Real.rpow_mul_natCast hW.le, ← Real.rpow_natCast, ← Real.rpow_neg hW.le]
      norm_num
    rw [mul_pow (4 * π), h1, mul_pow (√(8 / (π * m)) * W ^ (-(3 / 2) : ℝ)), mul_pow (√_), h2,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hexp : -(m * v ^ 2 / 2 / W) = -(m * v ^ 2 / (2 * W)) := by rw [div_div]
  simp only [smul_eq_mul, hexp]
  push_cast
  linear_combination (v ^ 3 * σ (m * v ^ 2 / 2) * Real.exp (-(m * v ^ 2 / (2 * W)))) * hconst

/-!

## B. Examples

-/

/-- The reactivity for a cross section `C ε ^ s` that is a power of the energy. -/
lemma reactivity_rpow {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) (C : ℝ) {s : ℝ} (hs : -2 < s) :
    reactivity m kB T (fun ε => C * ε ^ s) =
      C * √(8 / (π * m)) * Real.Gamma (s + 2) * (kB * T) ^ (s + 1 / 2) := by
  rw [reactivity_eq_integral_energy hm kB hT]
  have hW : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  generalize kB * (T : ℝ) = W at hW ⊢
  have h : ∫ ε in Ioi (0 : ℝ), C * ε ^ s * ε * Real.exp (-(ε / W)) =
      C * (W ^ (s + 2) * Real.Gamma (s + 2)) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 2) (r := W⁻¹) (by linarith)
      (by positivity)
    rw [one_div, inv_inv] at h1
    rw [← h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ε (hε : 0 < ε) => ?_
    have h2 : ε ^ (s + 2 - 1) = ε ^ s * ε := by
      rw [show s + 2 - 1 = s + 1 by ring, Real.rpow_add_one hε.ne']
    simp only [h2]
    rw [show W⁻¹ * ε = ε / W by ring]
    ring
  rw [h]
  have h3 : W ^ (s + 1 / 2) = W ^ (-(3 / 2) : ℝ) * W ^ (s + 2) := by
    rw [← Real.rpow_add hW]
    congr 1
    ring
  rw [h3]
  ring

/-- The reactivity for a constant cross section is its product with the mean relative speed
`2 v_T / √π`, where `v_T` is the thermal speed for the reduced mass. -/
lemma reactivity_const {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) (C : ℝ) :
    reactivity m kB T (fun _ => C) = C * (2 * thermalSpeed m kB T / √π) := by
  have h := integral_norm_mul_maxwellian (n := 1) (u := 0) hm kB hT
  simp only [sub_zero, one_mul] at h
  simp only [reactivity, mul_assoc, integral_const_mul, h]

/-!

## C. Comparison

-/

/-- The reactivity of a cross section that is not negative is not negative. -/
lemma reactivity_nonneg {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) {σ : ℝ → ℝ} (hσ : ∀ ε, 0 ≤ ε → 0 ≤ σ ε) : 0 ≤ reactivity m kB T σ := by
  refine integral_nonneg fun v => ?_
  have h1 := hσ (m * ‖v‖ ^ 2 / 2) (by positivity)
  have h2 := (maxwellian_pos (n := 1) (u := 0) hm kB hT one_pos v).le
  positivity

/-- A larger cross section gives a larger reactivity. -/
lemma reactivity_mono {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) {σ₁ σ₂ : ℝ → ℝ} (h : ∀ ε, 0 < ε → σ₁ ε ≤ σ₂ ε)
    (h₁ : IntegrableOn (fun ε => σ₁ ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0))
    (h₂ : IntegrableOn (fun ε => σ₂ ε * ε * Real.exp (-(ε / (kB * T)))) (Ioi 0)) :
    reactivity m kB T σ₁ ≤ reactivity m kB T σ₂ := by
  have hW : 0 < kB * (T : ℝ) := mul_pos kB.val_pos hT
  rw [reactivity_eq_integral_energy hm kB hT, reactivity_eq_integral_energy hm kB hT]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on h₁ h₂ measurableSet_Ioi
    fun ε (hε : 0 < ε) => ?_) (by positivity)
  have := h ε hε
  gcongr

end KineticTheory
