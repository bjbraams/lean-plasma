/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.HoopForce
public import PhyslibAlpha.SpaceAndTime.Space.Cylindrical
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
/-!

# The self-inductance of a thin ring

The inductance of a circular current loop for a small wire radius.

## i. Overview

The mutual inductance of two closed thin wires is given by the formula of Neumann,

`M = (μ₀ / (4 π)) ∮ ∮ dl₁ ⬝ dl₂ / |x₁ - x₂|`.

For two circles with the radii `R₁` and `R₂` around the same axis, in parallel planes, and with the
smallest distance `d` this is

`M = μ₀ √(R₁ R₂) G(d / √(R₁ R₂))`, `G(ε) = ∫₀^π cos θ / √(ε² + 4 sin² (θ / 2)) dθ`.

For `ε → 0` the integral has the expansion `G(ε) = log (8 / ε) - 2 + o(1)`. The logarithm comes from
the neighbouring parts of the two circles.

A ring with the major radius `R` and the minor radius `a` has outside the plasma in leading order
the field of a wire at its centre. The flux of this wire through a circle on the surface of the ring
gives the external inductance. It is `μ₀ R (log (8 R / a) - 2)` up to terms that vanish with `a / R`
in comparison with `μ₀ R`, and to this order it does not depend on the position of the circle on
the surface. The magnetic energy in the plasma is that of a straight column with the length `2 π R`
and adds the internal inductance `μ₀ R l_i / 2`. The sum is the inductance
`μ₀ R (log (8 R / a) - 2 + l_i / 2)`.

The deviation of the external field from that of the central wire, which is of relative order
`a / R`, is not calculated, and neither is the deviation of the internal field from that of a
straight column.

## ii. Key results

- `Plasma.circleMutualInductance` : The formula of Neumann for two coaxial circles.
- `Plasma.circleMutualInductance_eq` : The reduction to one integral.
- `Plasma.tendsto_ringIntegral_sub_log` : The expansion for a small distance.
- `Plasma.tendsto_externalInductance` : The external inductance.
- `Plasma.internalFieldEnergy_eq` : The internal inductance.
- `Plasma.tendsto_inductance_sub_ringInductance` : The sum of the external inductance and of the
  internal inductance.

## iii. Table of contents

- A. The formula of Neumann for two circles
- B. The expansion for a small distance
- C. The thin ring

## iv. References

* J. D. Jackson, Classical Electrodynamics. [ref: jackson_1999]
* V. D. Shafranov, Plasma equilibrium in a magnetic field. [ref: shafranov_1966]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 20, for the inductance
  of a circular loop in SI units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open Real MeasureTheory Filter Topology InnerProductSpace

/-!

## A. The formula of Neumann for two circles

-/

/-- The integral `G(ε) = ∫₀^π cos θ / √(ε² + 4 sin² (θ / 2)) dθ`. -/
noncomputable def ringIntegral (ε : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, cos θ / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2)

/-- The formula of Neumann for the mutual inductance of two circles around the third axis, with the
radii `R₁`, `R₂` and the heights `Z₁`, `Z₂`. The line elements are `R₁ e_φ dφ` and `R₂ e_φ dφ'`. -/
noncomputable def circleMutualInductance (𝓕 : FreeSpace) (R₁ Z₁ R₂ Z₂ : ℝ) : ℝ :=
  𝓕.μ₀ / (4 * π) * ∫ φ in (0 : ℝ)..2 * π, ∫ φ' in (0 : ℝ)..2 * π,
    ⟪R₁ • Space.azimuthalUnit φ, R₂ • Space.azimuthalUnit φ'⟫_ℝ /
      dist (Space.cylindricalPoint R₁ φ Z₁) (Space.cylindricalPoint R₂ φ' Z₂)

/-- The distance of two points in cylindrical coordinates. -/
lemma dist_cylindricalPoint (R₁ φ Z₁ R₂ φ' Z₂ : ℝ) :
    dist (Space.cylindricalPoint R₁ φ Z₁) (Space.cylindricalPoint R₂ φ' Z₂) =
      √((R₁ - R₂) ^ 2 + (Z₁ - Z₂) ^ 2 + 4 * (R₁ * R₂) * sin ((φ' - φ) / 2) ^ 2) := by
  have h1 : 2 * sin ((φ' - φ) / 2) ^ 2 = 1 - (cos φ' * cos φ + sin φ' * sin φ) := by
    rw [← cos_sub]
    have h := cos_two_mul ((φ' - φ) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [sin_sq_add_cos_sq ((φ' - φ) / 2)]
  rw [dist_eq_norm, Space.norm_eq, Fin.sum_univ_three]
  congr 1
  simp [Space.cylindricalPoint, Space.basis_apply]
  linear_combination (-(2 * (R₁ * R₂))) * h1 + R₁ ^ 2 * sin_sq_add_cos_sq φ +
    R₂ ^ 2 * sin_sq_add_cos_sq φ'

/-- The integral of `g (φ' - φ)` over a full period of `φ'` is twice the integral of `g` over half a
period, for a continuous and even function `g` with the period `2 π`. -/
private lemma integral_comp_sub_of_periodic_of_even {g : ℝ → ℝ} (hc : Continuous g)
    (hper : Function.Periodic g (2 * π)) (heven : ∀ θ, g (-θ) = g θ) (φ : ℝ) :
    ∫ φ' in (0 : ℝ)..2 * π, g (φ' - φ) = 2 * ∫ θ in (0 : ℝ)..π, g θ := by
  have e1 : ∫ φ' in (0 : ℝ)..2 * π, g (φ' - φ) = ∫ θ in (0 : ℝ)..2 * π, g θ := by
    rw [intervalIntegral.integral_comp_sub_right g φ]
    have h := hper.intervalIntegral_add_eq (0 - φ) 0
    rw [zero_add] at h
    rw [← h]
    congr 1
    ring
  have e3 : ∫ θ in (0 : ℝ)..π, g (2 * π - θ) = ∫ θ in π..2 * π, g θ := by
    rw [intervalIntegral.integral_comp_sub_left g (2 * π), sub_zero]
    congr 1
    ring
  have e4 (θ : ℝ) : g (2 * π - θ) = g θ := by
    rw [← heven θ, ← hper (-θ)]
    congr 1
    ring
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2 * π)), ← e3]
  simp only [e4]
  rw [two_mul]

/-- The mutual inductance of two coaxial circles with the smallest distance `d`. -/
lemma circleMutualInductance_eq {R₁ R₂ d : ℝ} (𝓕 : FreeSpace) (Z₁ Z₂ : ℝ) (h₁ : 0 < R₁)
    (h₂ : 0 < R₂)
    (hd0 : d ≠ 0) (hd : d ^ 2 = (R₁ - R₂) ^ 2 + (Z₁ - Z₂) ^ 2) :
    circleMutualInductance 𝓕 R₁ Z₁ R₂ Z₂ =
      𝓕.μ₀ * √(R₁ * R₂) * ringIntegral (d / √(R₁ * R₂)) := by
  have hR : 0 < R₁ * R₂ := mul_pos h₁ h₂
  have hs := sqrt_pos.mpr hR
  have hs2 : √(R₁ * R₂) ^ 2 = R₁ * R₂ := sq_sqrt hR.le
  set g : ℝ → ℝ := fun θ => cos θ / √((d / √(R₁ * R₂)) ^ 2 + 4 * sin (θ / 2) ^ 2) with hg
  have hc : Continuous g := by
    have hε : 0 < (d / √(R₁ * R₂)) ^ 2 := by positivity
    exact continuous_cos.div (by fun_prop) fun θ => by positivity
  have hsq (θ : ℝ) : sin ((θ + 2 * π) / 2) ^ 2 = sin (θ / 2) ^ 2 := by
    rw [add_div, mul_div_cancel_left₀ _ two_ne_zero, sin_add_pi, neg_sq]
  have hper : Function.Periodic g (2 * π) := fun θ => by simp only [hg, cos_add_two_pi, hsq]
  have heven (θ : ℝ) : g (-θ) = g θ := by simp only [hg, cos_neg, neg_div, sin_neg, neg_sq]
  -- The integrand depends on the difference of the angles only.
  have h3 (φ φ' : ℝ) : ⟪R₁ • Space.azimuthalUnit φ, R₂ • Space.azimuthalUnit φ'⟫_ℝ /
      dist (Space.cylindricalPoint R₁ φ Z₁) (Space.cylindricalPoint R₂ φ' Z₂) =
        √(R₁ * R₂) * g (φ' - φ) := by
    have e1 : ⟪R₁ • Space.azimuthalUnit φ, R₂ • Space.azimuthalUnit φ'⟫_ℝ =
        R₁ * R₂ * cos (φ' - φ) := by
      rw [real_inner_smul_left, real_inner_smul_right, Space.inner_eq_three, cos_sub]
      simp [Space.azimuthalUnit]
      ring
    have e2 : (R₁ - R₂) ^ 2 + (Z₁ - Z₂) ^ 2 + 4 * (R₁ * R₂) * sin ((φ' - φ) / 2) ^ 2 =
        R₁ * R₂ * ((d / √(R₁ * R₂)) ^ 2 + 4 * sin ((φ' - φ) / 2) ^ 2) := by
      rw [div_pow, hs2, ← hd]
      field_simp
    rw [e1, dist_cylindricalPoint, e2, sqrt_mul hR.le, hg]
    nth_rewrite 1 [← hs2]
    rw [sq, mul_assoc, mul_div_mul_left _ _ hs.ne', mul_div_assoc]
  have h4 (φ : ℝ) : ∫ φ' in (0 : ℝ)..2 * π, √(R₁ * R₂) * g (φ' - φ) =
      √(R₁ * R₂) * (2 * ringIntegral (d / √(R₁ * R₂))) := by
    rw [intervalIntegral.integral_const_mul, integral_comp_sub_of_periodic_of_even hc hper heven]
    rfl
  simp only [circleMutualInductance, h3, h4, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-!

## B. The expansion for a small distance

-/

/-- The main part of the integral is elementary. -/
private lemma integral_cos_half_div {ε : ℝ} (hε : 0 < ε) :
    ∫ θ in (0 : ℝ)..π, cos (θ / 2) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2) = arsinh (2 / ε) := by
  have hd (θ : ℝ) : HasDerivAt (fun θ => arsinh (2 * sin (θ / 2) / ε))
      (cos (θ / 2) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2)) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => 2 * sin (θ / 2) / ε) (cos (θ / 2) / ε) θ := by
      refine ((((hasDerivAt_id' θ).div_const 2).sin.const_mul 2).div_const ε).congr_deriv ?_
      ring
    refine h1.arsinh.congr_deriv ?_
    have h2 : ε ^ 2 + 4 * sin (θ / 2) ^ 2 = ε ^ 2 * (1 + (2 * sin (θ / 2) / ε) ^ 2) := by
      field_simp
      ring
    rw [h2, sqrt_mul (sq_nonneg ε), sqrt_sq hε.le, smul_eq_mul]
    field_simp
  have hc : Continuous fun θ => cos (θ / 2) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hc.intervalIntegrable _ _)]
  simp

/-- The limit of the integral of the remaining part. -/
private lemma integral_ring_remainder :
    ∫ θ in (0 : ℝ)..π, (sin (θ / 2) - sin (θ / 4) / cos (θ / 4) / 2) = 2 - log 2 := by
  have hcos : ∀ θ ∈ Set.uIcc 0 π, 0 < cos (θ / 4) := by
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    exact cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  have hd : ∀ θ ∈ Set.uIcc 0 π, HasDerivAt
      (fun θ => -(2 * cos (θ / 2)) + 2 * log (cos (θ / 4)))
      (sin (θ / 2) - sin (θ / 4) / cos (θ / 4) / 2) θ := by
    intro θ hθ
    refine (((((hasDerivAt_id' θ).div_const 2).cos.const_mul 2).fun_neg).fun_add
      ((((hasDerivAt_id' θ).div_const 4).cos.log (hcos θ hθ).ne').const_mul 2)).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun θ => sin (θ / 2) - sin (θ / 4) / cos (θ / 4) / 2)
      (Set.uIcc 0 π) :=
    (by fun_prop : Continuous fun θ => sin (θ / 2)).continuousOn.sub
      ((ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ => (hcos θ hθ).ne').div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have h1 : log (√2 / 2) = -(log 2 / 2) := by
    rw [log_div (by positivity) two_ne_zero, log_sqrt (by norm_num)]
    ring
  simp only [cos_pi_div_two, cos_pi_div_four, zero_div, cos_zero, log_one, h1]
  ring

/-- The half-angle formula `sin (θ / 2) = 2 sin (θ / 4) cos (θ / 4)`. -/
private lemma sin_half_eq (θ : ℝ) : sin (θ / 2) = 2 * sin (θ / 4) * cos (θ / 4) := by
  rw [← sin_two_mul]
  congr 1
  ring

/-- The difference of `cos (θ / 2)` and `cos θ` is of second order in `θ`. -/
private lemma cos_half_sub_cos (θ : ℝ) :
    cos (θ / 2) - cos θ = 2 * sin (θ / 2) ^ 2 - 2 * sin (θ / 4) ^ 2 := by
  have h1 := cos_two_mul (θ / 2)
  have h2 := cos_two_mul (θ / 4)
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  rw [show 2 * (θ / 4) = θ / 2 by ring] at h2
  linarith [sin_sq_add_cos_sq (θ / 2), sin_sq_add_cos_sq (θ / 4)]

/-- On the interval from `0` to `π` the difference of `cos (θ / 2)` and `cos θ` is at most
`2 sin (θ / 2)` in absolute value. -/
private lemma abs_cos_half_sub_cos_le {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 π) :
    |cos (θ / 2) - cos θ| ≤ 2 * sin (θ / 2) := by
  have hs4 : 0 < sin (θ / 4) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2, pi_pos])
  have hc4 : 0 < cos (θ / 4) := cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  have e1 := sin_le_one (θ / 2)
  have e3 : sin (θ / 4) ^ 2 ≤ sin (θ / 2) := by
    have e4 : cos (π / 4) ≤ cos (θ / 4) := cos_le_cos_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [pi_pos]) (by linarith [hθ.2])
    rw [cos_pi_div_four] at e4
    have e5 : 1 ≤ √2 := one_le_sqrt.mpr (by norm_num)
    rw [sin_half_eq]
    nlinarith [sin_le_one (θ / 4)]
  rw [cos_half_sub_cos, abs_le]
  constructor <;> nlinarith [sq_nonneg (sin (θ / 4))]

/-- The part of the integral with the numerator `cos (θ / 2) - cos θ` has a finite limit for a small
distance of the circles. -/
private lemma tendsto_integral_ring_remainder :
    Tendsto (fun ε => ∫ θ in (0 : ℝ)..π,
      (cos (θ / 2) - cos θ) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2)) (𝓝[>] 0) (𝓝 (2 - log 2)) := by
  rw [← integral_ring_remainder]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    exact (Continuous.div (by fun_prop) (by fun_prop)
      fun θ => by positivity).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun θ hθ => ?_
    rw [Set.uIoc_of_le pi_pos.le] at hθ
    have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos])
    have h1 : 2 * sin (θ / 2) ≤ √(ε ^ 2 + 4 * sin (θ / 2) ^ 2) :=
      le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
    rw [norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_one (by linarith)]
    exact (abs_cos_half_sub_cos_le hθ).trans h1
  · refine Eventually.of_forall fun θ hθ => ?_
    rw [Set.uIoc_of_le pi_pos.le] at hθ
    have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos])
    have hs4 : 0 < sin (θ / 4) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos])
    have hc4 : 0 < cos (θ / 4) := cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
    have hcont : ContinuousAt
        (fun ε => (cos (θ / 2) - cos θ) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have h1 : (cos (θ / 2) - cos θ) / √((0 : ℝ) ^ 2 + 4 * sin (θ / 2) ^ 2) =
        sin (θ / 2) - sin (θ / 4) / cos (θ / 4) / 2 := by
      rw [show (0 : ℝ) ^ 2 + 4 * sin (θ / 2) ^ 2 = (2 * sin (θ / 2)) ^ 2 by ring,
        sqrt_sq (by positivity), cos_half_sub_cos, sub_div]
      congr 1
      · field_simp
      · rw [sin_half_eq]
        field_simp
    rw [← h1]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- The function `arsinh (2 / ε)` is `log (4 / ε)` up to terms that vanish with `ε`. -/
private lemma tendsto_arsinh_sub_log :
    Tendsto (fun ε => arsinh (2 / ε) - log (4 / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun ε : ℝ => log ((2 + √(ε ^ 2 + 4)) / 4)) 0 :=
    ContinuousAt.log (by fun_prop) (by positivity)
  have h2 : log ((2 + √((0 : ℝ) ^ 2 + 4)) / 4) = 0 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    norm_num
  have h3 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [h2] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have h4 : √(1 + (2 / ε) ^ 2) = √(ε ^ 2 + 4) / ε := by
    rw [show 1 + (2 / ε) ^ 2 = (ε ^ 2 + 4) / ε ^ 2 by field_simp; ring,
      sqrt_div (by positivity), sqrt_sq hε'.le]
  rw [arsinh, h4, ← log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- For a small distance of the circles the integral has the expansion
`G(ε) = log (8 / ε) - 2 + o(1)`. -/
lemma tendsto_ringIntegral_sub_log :
    Tendsto (fun ε => ringIntegral ε - (log (8 / ε) - 2)) (𝓝[>] 0) (𝓝 0) := by
  have hsum := (tendsto_arsinh_sub_log.sub tendsto_integral_ring_remainder).add_const (2 - log 2)
  rw [zero_sub, neg_add_cancel] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hc1 : Continuous fun θ => cos (θ / 2) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => by positivity
  have hc2 : Continuous fun θ => (cos (θ / 2) - cos θ) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => by positivity
  have h5 : ringIntegral ε = arsinh (2 / ε) -
      ∫ θ in (0 : ℝ)..π, (cos (θ / 2) - cos θ) / √(ε ^ 2 + 4 * sin (θ / 2) ^ 2) := by
    rw [← integral_cos_half_div hε', ← intervalIntegral.integral_sub
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), ringIntegral]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  have h6 : log (8 / ε) = log (4 / ε) + log 2 := by
    rw [← log_mul (by positivity) two_ne_zero]
    congr 1
    ring
  rw [h5, h6]
  ring

/-!

## C. The thin ring

-/

variable {𝓕 : FreeSpace} {R : ℝ}

/-- The radius `R + a k` is positive for small `a`. -/
private lemma eventually_add_mul_pos (hR : 0 < R) (k : ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < R + a * k :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun a => R + a * k) 0).eventually
    (lt_mem_nhds (by simpa using hR)))

/-- The geometric mean `l` of the radii `R` and `R + a k` differs from `R` by a term of the order
`a`, so that `(l / R - 1) (log (8 l / a) - 2)` tends to zero with `a`. -/
private lemma tendsto_geomMean_sub_one_mul_log (hR : 0 < R) (k : ℝ) :
    Tendsto (fun a => (√(R * (R + a * k)) / R - 1) * (log (8 * √(R * (R + a * k)) / a) - 2))
      (𝓝[>] 0) (𝓝 0) := by
  set l : ℝ → ℝ := fun a => √(R * (R + a * k)) with hl
  have hl0 : l 0 = R := by simp only [hl, zero_mul, add_zero, sqrt_mul_self hR.le]
  have hlc : ContinuousAt l 0 := by fun_prop
  -- The statement in terms of the mean `l`.
  change Tendsto (fun a => (l a / R - 1) * (log (8 * l a / a) - 2)) _ _
  have e1 : ContinuousAt (fun a => k / (l a + R) *
      (a * log (8 * l a) - a * log a - 2 * a)) 0 := by
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      ((ContinuousAt.sub (continuousAt_id.mul (ContinuousAt.log (by fun_prop) ?_))
        continuous_mul_log.continuousAt).sub (by fun_prop))
    · rw [hl0]
      positivity
    · rw [hl0]
      positivity
  have e2 := e1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_mul, mul_zero, sub_zero] at e2
  refine e2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_add_mul_pos hR k] with a ha h
  have ha' : 0 < a := ha
  have hla : 0 < l a := sqrt_pos.mpr (mul_pos hR h)
  have e3 : l a ^ 2 = R * (R + a * k) := sq_sqrt (mul_pos hR h).le
  have e4 : l a / R - 1 = a * k / (l a + R) := by
    field_simp
    linear_combination e3
  rw [e4, log_div (by positivity) ha'.ne']
  field_simp

/-- The external inductance. The flux of a wire at the centre of the ring through the circle on the
surface at the angle `α` is `μ₀ R (log (8 R / a) - 2)` per unit current, up to terms that vanish
with `a / R` in comparison with `μ₀ R`. -/
lemma tendsto_externalInductance (hR : 0 < R) (α : ℝ) :
    Tendsto (fun a => circleMutualInductance 𝓕 R 0 (R + a * cos α) (a * sin α) / (𝓕.μ₀ * R) -
      (log (8 * R / a) - 2)) (𝓝[>] 0) (𝓝 0) := by
  have hμ := 𝓕.μ₀_ne_zero
  -- The geometric mean of the two radii in units of `R`.
  set l : ℝ → ℝ := fun a => √(R * (R + a * cos α)) with hl
  have hl0 : l 0 = R := by simp only [hl, zero_mul, add_zero, sqrt_mul_self hR.le]
  have hlc : ContinuousAt l 0 := by fun_prop
  have hlt : Tendsto l (𝓝[>] 0) (𝓝 R) := by
    have h := hlc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hl0] at h
  have hpos := eventually_add_mul_pos hR (cos α)
  have ht : Tendsto (fun a => a / l a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).div
        hlt hR.ne'
      rwa [zero_div] at h
    · filter_upwards [self_mem_nhdsWithin, hpos] with a ha h
      exact div_pos ha (sqrt_pos.mpr (mul_pos hR h))
  have h1 := (hlt.div_const R).mul (tendsto_ringIntegral_sub_log.comp ht)
  rw [mul_zero] at h1
  -- The correction of the logarithm: `(l / R - 1) log (8 l / a) + log (l / R)` tends to zero.
  have h2 := tendsto_geomMean_sub_one_mul_log hR (cos α)
  have h3 : Tendsto (fun a => log (l a / R)) (𝓝[>] 0) (𝓝 0) := by
    have h := (hlt.div_const R).log (by rw [div_self hR.ne']; exact one_ne_zero)
    rwa [div_self hR.ne', log_one] at h
  have h4 := (h1.add h2).add h3
  simp only [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with a ha h
  have ha' : 0 < a := ha
  have hla : 0 < l a := sqrt_pos.mpr (mul_pos hR h)
  have hd : a ^ 2 = (R - (R + a * cos α)) ^ 2 + (0 - a * sin α) ^ 2 := by
    linear_combination (-(a ^ 2)) * sin_sq_add_cos_sq α
  rw [circleMutualInductance_eq 𝓕 0 (a * sin α) hR h ha'.ne' hd]
  have e1 : log (8 * l a / a) = log (8 * R / a) + log (l a / R) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have e2 : 8 / (a / l a) = 8 * l a / a := by field_simp
  simp only [Function.comp_apply, e2]
  change _ = 𝓕.μ₀ * l a * ringIntegral (a / l a) / (𝓕.μ₀ * R) - _
  rw [e1]
  field_simp
  ring

/-- The internal inductance. The energy of the poloidal field in a column with the length `2 π R` is
`(μ₀ R l_i / 2) I² / 2`. -/
lemma internalFieldEnergy_eq {Bθ : ℝ → ℝ} {a I : ℝ} (ha : a ≠ 0) (hI : I ≠ 0)
    (hB : Bθ a = surfacePoloidalField 𝓕 I a) :
    2 * π * R * ∫ r in (0 : ℝ)..a, Bθ r ^ 2 / (2 * 𝓕.μ₀) * (2 * π * r) =
      𝓕.μ₀ * R * (internalInductance Bθ a / 2) * I ^ 2 / 2 := by
  have hμ := 𝓕.μ₀_ne_zero
  have h1 : ∫ r in (0 : ℝ)..a, Bθ r ^ 2 / (2 * 𝓕.μ₀) * (2 * π * r) =
      π / 𝓕.μ₀ * ∫ r in (0 : ℝ)..a, r * Bθ r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    field_simp
  rw [h1, internalInductance, hB, surfacePoloidalField]
  field_simp

/-- The sum of the external inductance, calculated with the field of the central wire, and of the
number `μ₀ R l_i / 2` is the expression `μ₀ R (log (8 R / a) - 2 + l_i / 2)`, up to terms that
vanish with `a / R` in comparison with `μ₀ R`. The second term is the internal inductance by
`Plasma.internalFieldEnergy_eq`, if the field in the plasma is that of a straight column. The two
approximations for the field of a thin ring are assumed and not derived. -/
lemma tendsto_inductance_sub_ringInductance (hR : 0 < R) (α li : ℝ) :
    Tendsto (fun a => (circleMutualInductance 𝓕 R 0 (R + a * cos α) (a * sin α) +
      𝓕.μ₀ * R * (li / 2) - ringInductance 𝓕 a li R) / (𝓕.μ₀ * R)) (𝓝[>] 0) (𝓝 0) := by
  have hμ := 𝓕.μ₀_ne_zero
  refine (tendsto_externalInductance (𝓕 := 𝓕) hR α).congr fun a => ?_
  rw [ringInductance]
  field_simp
  ring

end Plasma
