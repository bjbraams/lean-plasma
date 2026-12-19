/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Transport.TrappedFraction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!

# The effective trapped fraction at large aspect ratio

For a small inverse aspect ratio `ε` the trapped fraction is proportional to `√ε`.

## i. Overview

In a tokamak with circular magnetic surfaces and inverse aspect ratio `ε` the field strength is
`B = B₀ / (1 + ε cos θ)`, and the volume between two neighbouring surfaces is distributed over the
poloidal angle `θ` with the density `(1 + ε cos θ) / (2 π)`. With this average the effective trapped
fraction is proportional to `√ε` at large aspect ratio,

`|f_t - c √ε| ≤ 12 ε` for `0 < ε ≤ 1 / 2`.

With the mean value `m(z)` of `√(z + cos θ)` over the angle the constant is

`c = (3/4) (2 - ∫₁^∞ (1 / m(z) - 1 / √z) dz)`.

The number `2` is the contribution of the pitch angles of the trapped particles, which do not occur
in the integral over the passing particles. The integral over `z` is the correction from the
variation of the field strength along the orbits of the passing particles. Bounds for `m` give
`1.43 ≤ c ≤ 1.47`. The value that is quoted in the literature is `1.46`.

## ii. Key results

- `Plasma.circularSurfaceMeasure` : The surface average.
- `Plasma.trappedFractionCoefficient` : The constant `c`.
- `Plasma.trappedFractionCoefficient_mem_Icc` : The bounds for `c`.
- `Plasma.abs_effectiveTrappedFraction_circular_sub_le` : The estimate for `f_t`.
- `Plasma.tendsto_effectiveTrappedFraction_circular` : The limit of `f_t / √ε`.

## iii. Table of contents

- A. Mean values over the poloidal angle
- B. The coefficient
- C. The circular surface
- D. The limit of large aspect ratio

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas, on the effective
  fraction of trapped particles. [ref: helander_sigmar_2002]
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace Plasma

/-!

## A. Mean values over the poloidal angle

-/

/-- The mean value of `√(z + cos θ)` over the angle `θ`. -/
noncomputable def meanSqrtAddCos (z : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, √(z + Real.cos θ)

/-- The mean value of `√((1 + ε cos θ) (z + cos θ))` over the angle `θ`. -/
noncomputable def weightedMeanSqrtAddCos (ε z : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, √((1 + ε * Real.cos θ) * (z + Real.cos θ))

/-- The Taylor polynomial of degree three is an upper bound for `√(1 + u)` if `|u| ≤ 1`. -/
private lemma sqrt_one_add_le {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    √(1 + u) ≤ 1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16 := by
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · nlinarith [sq_nonneg u, mul_nonneg (by linarith : 0 ≤ 1 + u) (sq_nonneg u)]
  · have h3 : 0 ≤ u ^ 4 * (5 / 64 - u / 64 + u ^ 2 / 256) :=
      mul_nonneg (by positivity) (by nlinarith [sq_nonneg u])
    nlinarith [h3]

/-- A lower bound for `√(1 + u)` if `|u| ≤ 1`, with the Taylor polynomial of degree three and an
error of fourth order. -/
private lemma le_sqrt_one_add {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16 - 5 / 16 * u ^ 4 ≤ √(1 + u) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : 25 * u ^ 3 - 35 * u ^ 2 + 56 * u - 140 ≤ 0 := by
    nlinarith [sq_nonneg u, mul_nonneg (by linarith : 0 ≤ 1 - u) (sq_nonneg u)]
  have h4 : u ^ 4 * ((u + 1) * (25 * u ^ 3 - 35 * u ^ 2 + 56 * u - 140)) / 256 ≤ 0 := by
    have h5 : (u + 1) * (25 * u ^ 3 - 35 * u ^ 2 + 56 * u - 140) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) h3
    have h6 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ u ^ 4) h5
    linarith
  have h7 : (1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16 - 5 / 16 * u ^ 4) ^ 2 - (1 + u) =
      u ^ 4 * ((u + 1) * (25 * u ^ 3 - 35 * u ^ 2 + 56 * u - 140)) / 256 := by ring
  linarith

/-- The mean value of a polynomial of degree four in `cos θ`. -/
private lemma integral_poly_cos (a b c d : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, (1 + a * Real.cos θ + b * Real.cos θ ^ 2 + c * Real.cos θ ^ 3 +
      d * Real.cos θ ^ 4) = 2 * π * (1 + b / 2 + 3 / 8 * d) := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 (2 * π) :=
    hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul]
  have h2 : ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ 2 = π := by
    rw [integral_cos_sq]; simp
  have h3 : ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ 3 = 0 := by
    rw [integral_cos_pow (n := 1)]; simp
  have h4 : ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ 4 = 3 / 4 * π := by
    rw [integral_cos_pow (n := 2), h2]; simp; ring
  rw [h2, h3, h4, integral_cos]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, Real.sin_two_pi,
    Real.sin_zero, sub_self, mul_zero, add_zero]
  ring

/-- The factor `√z` can be taken out of `√(z + cos θ)`. -/
private lemma sqrt_add_cos {z : ℝ} (hz : 1 ≤ z) (θ : ℝ) :
    √(z + Real.cos θ) = √z * √(1 + Real.cos θ / z) := by
  have hz0 : 0 < z := by linarith
  rw [← Real.sqrt_mul hz0.le]
  congr 1
  field_simp

/-- The number `cos θ / z` lies between `-1` and `1` for `z ≥ 1`. -/
private lemma cos_div_mem {z : ℝ} (hz : 1 ≤ z) (θ : ℝ) :
    -1 ≤ Real.cos θ / z ∧ Real.cos θ / z ≤ 1 := by
  have hz0 : 0 < z := by linarith
  rw [le_div_iff₀ hz0, div_le_one hz0]
  constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

/-- The upper bound for the mean value of `√(z + cos θ)`. -/
lemma meanSqrtAddCos_le {z : ℝ} (hz : 1 ≤ z) :
    meanSqrtAddCos z ≤ √z * (1 - 1 / (16 * z ^ 2)) := by
  have hz0 : 0 < z := by linarith
  have hπ := Real.two_pi_pos
  have h1 : ∫ θ in (0 : ℝ)..2 * π, √(z + Real.cos θ) ≤ ∫ θ in (0 : ℝ)..2 * π,
      √z * (1 + 1 / (2 * z) * Real.cos θ + -1 / (8 * z ^ 2) * Real.cos θ ^ 2 +
        1 / (16 * z ^ 3) * Real.cos θ ^ 3 + 0 * Real.cos θ ^ 4) := by
    refine intervalIntegral.integral_mono_on hπ.le
      ((by fun_prop : Continuous fun θ => √(z + Real.cos θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => ?_
    rw [sqrt_add_cos hz]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg z)
    refine (sqrt_one_add_le (cos_div_mem hz θ).1 (cos_div_mem hz θ).2).trans (le_of_eq ?_)
    field_simp
    ring
  rw [intervalIntegral.integral_const_mul, integral_poly_cos] at h1
  rw [meanSqrtAddCos, inv_mul_le_iff₀ hπ]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- The lower bound for the mean value of `√(z + cos θ)`. -/
lemma le_meanSqrtAddCos {z : ℝ} (hz : 1 ≤ z) :
    √z * (1 - 1 / (16 * z ^ 2) - 15 / (128 * z ^ 4)) ≤ meanSqrtAddCos z := by
  have hz0 : 0 < z := by linarith
  have hπ := Real.two_pi_pos
  have h1 : ∫ θ in (0 : ℝ)..2 * π,
      √z * (1 + 1 / (2 * z) * Real.cos θ + -1 / (8 * z ^ 2) * Real.cos θ ^ 2 +
        1 / (16 * z ^ 3) * Real.cos θ ^ 3 + -5 / (16 * z ^ 4) * Real.cos θ ^ 4) ≤
      ∫ θ in (0 : ℝ)..2 * π, √(z + Real.cos θ) := by
    refine intervalIntegral.integral_mono_on hπ.le
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => √(z + Real.cos θ)).intervalIntegrable _ _) fun θ _ => ?_
    rw [sqrt_add_cos hz]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg z)
    refine le_trans (le_of_eq ?_) (le_sqrt_one_add (cos_div_mem hz θ).1 (cos_div_mem hz θ).2)
    field_simp
    ring
  rw [intervalIntegral.integral_const_mul, integral_poly_cos] at h1
  rw [meanSqrtAddCos, le_inv_mul_iff₀ hπ]
  refine le_trans (le_of_eq ?_) h1
  field_simp
  ring

/-- A lower bound of the mean value by a multiple of `√z`. -/
private lemma sqrt_le_meanSqrtAddCos {z : ℝ} (hz : 1 ≤ z) :
    √z * (105 / 128) ≤ meanSqrtAddCos z := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg z)) (le_meanSqrtAddCos hz)
  have h2 : 1 / (16 * z ^ 2) ≤ 1 / 16 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith [one_le_pow₀ hz (n := 2)]
  have h4 : 15 / (128 * z ^ 4) ≤ 15 / 128 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
    nlinarith [one_le_pow₀ hz (n := 4)]
  linarith

/-- The mean value of `√(z + cos θ)` is positive for `z ≥ 1`. -/
lemma meanSqrtAddCos_pos {z : ℝ} (hz : 1 ≤ z) : 0 < meanSqrtAddCos z :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num))
    (sqrt_le_meanSqrtAddCos hz)

/-- The mean value of `√(z + cos θ)` is a continuous function of `z`. -/
lemma continuous_meanSqrtAddCos : Continuous meanSqrtAddCos :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z θ => √(z + Real.cos θ)) (by fun_prop) _ _)

/-- The weighted mean value is a continuous function of `z`. -/
lemma continuous_weightedMeanSqrtAddCos (ε : ℝ) : Continuous (weightedMeanSqrtAddCos ε) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z θ => √((1 + ε * Real.cos θ) * (z + Real.cos θ))) (by fun_prop) _ _)

/-- The number `√(1 + ε cos θ)` differs from one by at most `ε`. -/
private lemma sqrt_weight_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (θ : ℝ) :
    1 - ε ≤ √(1 + ε * Real.cos θ) ∧ √(1 + ε * Real.cos θ) ≤ 1 + ε := by
  have hc1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0
  have hc2 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) h0
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  · refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith

/-- The weighted mean value differs from the mean value by a relative amount of at most `ε`. -/
lemma weightedMeanSqrtAddCos_mem {ε z : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 - ε) * meanSqrtAddCos z ≤ weightedMeanSqrtAddCos ε z ∧
      weightedMeanSqrtAddCos ε z ≤ (1 + ε) * meanSqrtAddCos z := by
  have hπ := Real.two_pi_pos
  have hw (θ : ℝ) : √((1 + ε * Real.cos θ) * (z + Real.cos θ)) =
      √(1 + ε * Real.cos θ) * √(z + Real.cos θ) := by
    refine Real.sqrt_mul ?_ _
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0]
  have hci : IntervalIntegrable (fun θ => √(z + Real.cos θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => √(z + Real.cos θ)).intervalIntegrable _ _
  have hwi : IntervalIntegrable (fun θ => √(1 + ε * Real.cos θ) * √(z + Real.cos θ)) volume 0
      (2 * π) := (by fun_prop : Continuous fun θ => √(1 + ε * Real.cos θ) *
        √(z + Real.cos θ)).intervalIntegrable _ _
  simp only [weightedMeanSqrtAddCos, meanSqrtAddCos, hw]
  rw [mul_left_comm, mul_left_comm (1 + ε), ← intervalIntegral.integral_const_mul (1 - ε),
    ← intervalIntegral.integral_const_mul (1 + ε)]
  have hπi : 0 ≤ (2 * π)⁻¹ := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hπ.le (hci.const_mul _) hwi
      fun θ _ => mul_le_mul_of_nonneg_right (sqrt_weight_mem h0 h1 θ).1 (Real.sqrt_nonneg _)) hπi,
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hπ.le hwi (hci.const_mul _)
      fun θ _ => mul_le_mul_of_nonneg_right (sqrt_weight_mem h0 h1 θ).2 (Real.sqrt_nonneg _)) hπi⟩

/-!

## B. The coefficient

-/

/-- The excess of `1 / m(z)` over `1 / √z`, with the mean value `m(z)` of `√(z + cos θ)`. -/
noncomputable def passingExcess (z : ℝ) : ℝ := (meanSqrtAddCos z)⁻¹ - (√z)⁻¹

/-- The coefficient of `√ε` in the effective trapped fraction of a circular surface. -/
noncomputable def trappedFractionCoefficient : ℝ :=
  3 / 4 * (2 - ∫ z in Ioi (1 : ℝ), passingExcess z)

/-- The quotient of `1 / √z` and `z ^ n` as a power of `z`. -/
private lemma inv_sqrt_div_pow {z : ℝ} (hz : 0 < z) (n : ℕ) :
    (√z)⁻¹ / z ^ n = z ^ (-(1 / 2) - n : ℝ) := by
  rw [Real.rpow_sub hz, Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]

/-- The lower bound for the excess. -/
lemma le_passingExcess {z : ℝ} (hz : 1 ≤ z) :
    1 / 16 * z ^ (-(5 / 2) : ℝ) ≤ passingExcess z := by
  have hz0 : 0 < z := by linarith
  have hs := Real.sqrt_pos.mpr hz0
  have hm := meanSqrtAddCos_pos hz
  have h1 := meanSqrtAddCos_le hz
  have ha : 0 < 1 - 1 / (16 * z ^ 2) := pos_of_mul_pos_right (hm.trans_le h1) hs.le
  have h2 : (√z)⁻¹ * (1 + 1 / (16 * z ^ 2)) ≤ (meanSqrtAddCos z)⁻¹ := by
    refine le_trans ?_ (inv_anti₀ hm h1)
    rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_inv_comm₀ (by positivity) ha, ← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 / (16 * z ^ 2))]
  have h3 := inv_sqrt_div_pow hz0 2
  rw [passingExcess, show (-(5 / 2) : ℝ) = -(1 / 2) - (2 : ℕ) by norm_num, ← h3]
  have h4 : (√z)⁻¹ * (1 + 1 / (16 * z ^ 2)) = (√z)⁻¹ + 1 / 16 * ((√z)⁻¹ / z ^ 2) := by
    field_simp
  linarith

/-- The upper bound for the excess. -/
lemma passingExcess_le {z : ℝ} (hz : 1 ≤ z) :
    passingExcess z ≤ 8 / 105 * z ^ (-(5 / 2) : ℝ) + 1 / 7 * z ^ (-(9 / 2) : ℝ) := by
  have hz0 : 0 < z := by linarith
  have hs := Real.sqrt_pos.mpr hz0
  have hm := meanSqrtAddCos_pos hz
  have h1 := le_meanSqrtAddCos hz
  have h2 := sqrt_le_meanSqrtAddCos hz
  have h3 := inv_sqrt_div_pow hz0 2
  have h4 := inv_sqrt_div_pow hz0 4
  rw [show (-(5 / 2) : ℝ) = -(1 / 2) - (2 : ℕ) by norm_num, ← h3,
    show (-(9 / 2) : ℝ) = -(1 / 2) - (4 : ℕ) by norm_num, ← h4, passingExcess]
  have h5 : (meanSqrtAddCos z)⁻¹ - (√z)⁻¹ =
      (√z - meanSqrtAddCos z) / (meanSqrtAddCos z * √z) := by field_simp
  have h6 : √z - meanSqrtAddCos z ≤ √z * (1 / (16 * z ^ 2) + 15 / (128 * z ^ 4)) := by linarith
  rw [h5]
  calc (√z - meanSqrtAddCos z) / (meanSqrtAddCos z * √z)
      ≤ √z * (1 / (16 * z ^ 2) + 15 / (128 * z ^ 4)) / (√z * (105 / 128) * √z) := by
        refine div_le_div₀ (by positivity) h6 (by positivity) ?_
        gcongr
    _ = 8 / 105 * ((√z)⁻¹ / z ^ 2) + 1 / 7 * ((√z)⁻¹ / z ^ 4) := by
        field_simp
        ring

/-- The integral of `z ^ (-5 / 2)` from one to infinity is `2 / 3`. -/
private lemma integral_rpow_five : ∫ z in Ioi (1 : ℝ), z ^ (-(5 / 2) : ℝ) = 2 / 3 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num

/-- The integral of `z ^ (-9 / 2)` from one to infinity is `2 / 7`. -/
private lemma integral_rpow_nine : ∫ z in Ioi (1 : ℝ), z ^ (-(9 / 2) : ℝ) = 2 / 7 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num

/-- The integral of `z ^ (-3 / 2)` from one to infinity is `2`. -/
private lemma integral_rpow_three : ∫ z in Ioi (1 : ℝ), z ^ (-(3 / 2) : ℝ) = 2 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num

/-- The upper bound for the integrand `passingExcess` is integrable from one to infinity. -/
private lemma integrableOn_bound : IntegrableOn
    (fun z : ℝ => 8 / 105 * z ^ (-(5 / 2) : ℝ) + 1 / 7 * z ^ (-(9 / 2) : ℝ)) (Ioi 1) :=
  ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _).add
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _)

/-- The integrand `passingExcess` is not negative. -/
private lemma passingExcess_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ passingExcess z :=
  le_trans (by positivity) (le_passingExcess hz)

/-- The integrand `passingExcess` is continuous for `z ≥ 1`. -/
private lemma continuousOn_passingExcess : ContinuousOn passingExcess (Ici 1) :=
  (continuous_meanSqrtAddCos.continuousOn.inv₀ fun _ hz => (meanSqrtAddCos_pos hz).ne').sub
    (Real.continuous_sqrt.continuousOn.inv₀ fun _ hz =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hz)).ne')

/-- The excess is integrable on `(1, ∞)`. -/
lemma integrableOn_passingExcess : IntegrableOn passingExcess (Ioi 1) := by
  refine Integrable.mono' integrableOn_bound
    ((continuousOn_passingExcess.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (passingExcess_nonneg (le_of_lt hz))]
  exact passingExcess_le (le_of_lt hz)

/-- Bounds for the integral of `passingExcess` from one to infinity. -/
private lemma integral_passingExcess_mem :
    1 / 24 ≤ ∫ z in Ioi (1 : ℝ), passingExcess z ∧
      ∫ z in Ioi (1 : ℝ), passingExcess z ≤ 8 / 105 * (2 / 3) + 1 / 7 * (2 / 7) := by
  have h5 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5 / 2) : ℝ) < -1) one_pos
  have h9 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(9 / 2) : ℝ) < -1) one_pos
  constructor
  · calc (1 / 24 : ℝ) = ∫ z in Ioi (1 : ℝ), 1 / 16 * z ^ (-(5 / 2) : ℝ) := by
          rw [integral_const_mul, integral_rpow_five]; norm_num
      _ ≤ _ := setIntegral_mono_on (h5.const_mul _) integrableOn_passingExcess measurableSet_Ioi
          fun z hz => le_passingExcess (le_of_lt hz)
  · calc _ ≤ ∫ z in Ioi (1 : ℝ), (8 / 105 * z ^ (-(5 / 2) : ℝ) + 1 / 7 * z ^ (-(9 / 2) : ℝ)) :=
          setIntegral_mono_on integrableOn_passingExcess integrableOn_bound measurableSet_Ioi
            fun z hz => passingExcess_le (le_of_lt hz)
      _ = _ := by
          rw [integral_add (h5.const_mul _) (h9.const_mul _), integral_const_mul,
            integral_const_mul, integral_rpow_five, integral_rpow_nine]

/-- The coefficient of `√ε` in the effective trapped fraction lies between `1.43` and `1.47`. -/
lemma trappedFractionCoefficient_mem_Icc :
    trappedFractionCoefficient ∈ Icc (1.43 : ℝ) 1.47 := by
  obtain ⟨h1, h2⟩ := integral_passingExcess_mem
  rw [trappedFractionCoefficient]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-!

## C. The circular surface

-/

/-- The surface average for a circular magnetic surface with the inverse aspect ratio `ε`. The
density with respect to the poloidal angle is `(1 + ε cos θ) / (2 π)`. -/
noncomputable def circularSurfaceMeasure (ε : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 (2 * π))).withDensity
    fun θ => ENNReal.ofReal ((2 * π)⁻¹ * (1 + ε * Real.cos θ))

/-- The surface average as an integral over the poloidal angle. -/
lemma integral_circularSurfaceMeasure {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (f : ℝ → ℝ) :
    ∫ θ, f θ ∂circularSurfaceMeasure ε =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (1 + ε * Real.cos θ) * f θ := by
  have hw (θ : ℝ) : 0 ≤ (2 * π)⁻¹ * (1 + ε * Real.cos θ) := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0
    exact mul_nonneg (by positivity) (by linarith)
  rw [circularSurfaceMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [ENNReal.toReal_ofReal (hw θ), smul_eq_mul]
  ring

/-- The surface average is normalized. -/
lemma isProbabilityMeasure_circularSurfaceMeasure {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsProbabilityMeasure (circularSurfaceMeasure ε) := by
  have hw (θ : ℝ) : 0 ≤ (2 * π)⁻¹ * (1 + ε * Real.cos θ) := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0
    exact mul_nonneg (by positivity) (by linarith)
  constructor
  rw [circularSurfaceMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun θ => (2 * π)⁻¹ * (1 + ε * Real.cos θ)).integrableOn_Ioc)
      (.of_forall hw), ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_const_mul]
  have h := integral_poly_cos ε 0 0 0
  simp only [zero_mul, add_zero, zero_div, mul_zero, mul_one] at h
  rw [h, inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- The surface average of the square of the field strength `1 / (1 + ε cos θ)`. -/
private lemma integral_sq_field_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    1 ≤ ∫ θ, (1 / (1 + ε * Real.cos θ)) ^ 2 ∂circularSurfaceMeasure ε ∧
      ∫ θ, (1 / (1 + ε * Real.cos θ)) ^ 2 ∂circularSurfaceMeasure ε ≤ 1 + 2 * ε ^ 2 := by
  have hπ := Real.two_pi_pos
  have hw (θ : ℝ) : 1 / 2 ≤ 1 + ε * Real.cos θ := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0
    linarith
  have hw0 (θ : ℝ) : 1 + ε * Real.cos θ ≠ 0 := by linarith [hw θ]
  have hc : Continuous fun θ => (1 + ε * Real.cos θ) * (1 / (1 + ε * Real.cos θ)) ^ 2 :=
    (by fun_prop : Continuous fun θ => 1 + ε * Real.cos θ).mul
      ((continuous_const.div (by fun_prop) hw0).pow 2)
  have hp (θ : ℝ) : (1 + ε * Real.cos θ) * (1 / (1 + ε * Real.cos θ)) ^ 2 =
      1 - ε * Real.cos θ + (ε * Real.cos θ) ^ 2 / (1 + ε * Real.cos θ) := by
    have := hw0 θ
    field_simp
    ring
  rw [integral_circularSurfaceMeasure h0 (by linarith), le_inv_mul_iff₀ hπ, inv_mul_le_iff₀ hπ]
  have hl := integral_poly_cos (-ε) 0 0 0
  have hu := integral_poly_cos (-ε) (2 * ε ^ 2) 0 0
  constructor
  · calc 2 * π * 1 = ∫ θ in (0 : ℝ)..2 * π, (1 + -ε * Real.cos θ + 0 * Real.cos θ ^ 2 +
          0 * Real.cos θ ^ 3 + 0 * Real.cos θ ^ 4) := by rw [hl]; ring
      _ ≤ _ := intervalIntegral.integral_mono_on hπ.le
          ((by fun_prop : Continuous _).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
          fun θ _ => by
            rw [hp]
            have : 0 ≤ (ε * Real.cos θ) ^ 2 / (1 + ε * Real.cos θ) :=
              div_nonneg (sq_nonneg _) (by linarith [hw θ])
            linarith
  · calc _ ≤ ∫ θ in (0 : ℝ)..2 * π, (1 + -ε * Real.cos θ + 2 * ε ^ 2 * Real.cos θ ^ 2 +
          0 * Real.cos θ ^ 3 + 0 * Real.cos θ ^ 4) :=
          intervalIntegral.integral_mono_on hπ.le (hc.intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => by
            rw [hp]
            have : (ε * Real.cos θ) ^ 2 / (1 + ε * Real.cos θ) ≤ 2 * (ε * Real.cos θ) ^ 2 := by
              rw [div_le_iff₀ (by linarith [hw θ])]
              nlinarith [hw θ, sq_nonneg (ε * Real.cos θ)]
            nlinarith
      _ ≤ 2 * π * (1 + 2 * ε ^ 2) := by
          rw [hu]
          refine mul_le_mul_of_nonneg_left ?_ hπ.le
          nlinarith [sq_nonneg ε]

/-- The integral over the pitch angle of the passing particles in a scaled variable. -/
private lemma integral_passing_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∫ l in (0 : ℝ)..1 / (1 / (1 - ε)),
      l / ∫ θ, √(1 - l * (1 / (1 + ε * Real.cos θ))) ∂circularSurfaceMeasure ε =
    √ε * ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / weightedMeanSqrtAddCos ε z := by
  have hs := Real.sqrt_pos.mpr h0
  have hsub := intervalIntegral.integral_comp_sub_mul (a := 1) (b := 1 / ε)
    (fun l => l / ∫ θ, √(1 - l * (1 / (1 + ε * Real.cos θ))) ∂circularSurfaceMeasure ε) h0.ne' 1
  rw [mul_one, mul_one_div_cancel h0.ne', sub_self, smul_eq_mul] at hsub
  rw [one_div_one_div, ← mul_inv_cancel_left₀ h0.ne' (∫ l in (0 : ℝ)..1 - ε, _), ← hsub,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z hz => ?_
  have hz1 : 1 ≤ z := by
    rw [uIcc_of_le (by rw [le_div_iff₀ h0]; linarith)] at hz
    exact hz.1
  have h2 : ∫ θ, √(1 - (1 - ε * z) * (1 / (1 + ε * Real.cos θ))) ∂circularSurfaceMeasure ε =
      √ε * weightedMeanSqrtAddCos ε z := by
    rw [integral_circularSurfaceMeasure h0.le (by linarith), weightedMeanSqrtAddCos,
      mul_left_comm (√ε), ← intervalIntegral.integral_const_mul (√ε)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hw : 0 < 1 + ε * Real.cos θ := by
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0.le
      linarith
    change (1 + ε * Real.cos θ) * √(1 - (1 - ε * z) * (1 / (1 + ε * Real.cos θ))) =
      √ε * √((1 + ε * Real.cos θ) * (z + Real.cos θ))
    rw [← Real.sqrt_mul h0.le]
    nth_rewrite 1 [← Real.sqrt_sq hw.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
    ring
  change ε * ((1 - ε * z) / ∫ θ, √(1 - (1 - ε * z) * (1 / (1 + ε * Real.cos θ)))
    ∂circularSurfaceMeasure ε) = √ε * ((1 - ε * z) / weightedMeanSqrtAddCos ε z)
  rw [h2]
  nth_rewrite 1 [← Real.mul_self_sqrt h0.le]
  rw [mul_assoc, mul_div_assoc', mul_div_mul_left _ _ hs.ne']

/-!

## D. The limit of large aspect ratio

-/

/-- The elementary part of the integral over the passing particles. -/
private lemma integral_elementary {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    √ε * ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) * (√z)⁻¹ = 4 / 3 - 2 * √ε + 2 / 3 * ε * √ε := by
  have hs := Real.sqrt_pos.mpr h0
  have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
  have hd (z : ℝ) (hz : z ∈ uIcc 1 (1 / ε)) :
      HasDerivAt (fun z => 2 * √z - ε * (2 / 3 * (z * √z))) ((1 - ε * z) * (√z)⁻¹) z := by
    rw [uIcc_of_le h1e] at hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hsz := Real.sqrt_pos.mpr hz0
    have h2 : HasDerivAt (fun z => √z) (1 / (2 * √z)) z := Real.hasDerivAt_sqrt hz0.ne'
    refine ((h2.const_mul 2).sub ((((hasDerivAt_id z).mul h2).const_mul (2 / 3)).const_mul
      ε)).congr_deriv ?_
    have h3 := Real.sq_sqrt hz0.le
    simp only [id]
    field_simp
    rw [h3]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · rw [one_div, Real.sqrt_inv, Real.sqrt_one]
    have h3 := Real.sq_sqrt h0.le
    field_simp
    nlinarith
  · refine ContinuousOn.intervalIntegrable fun z hz => ?_
    rw [uIcc_of_le h1e] at hz
    have hz0 : 0 < z := by linarith [hz.1]
    exact ((by fun_prop : ContinuousAt (fun z => 1 - ε * z) z).mul
      (Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hz0).ne')).continuousWithinAt

/-- The integral of the excess over a finite interval with the weight `1 - ε z`. -/
private lemma abs_integral_excess_sub_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    |(∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) * passingExcess z) -
      ∫ z in Ioi (1 : ℝ), passingExcess z| ≤ 2 * ε := by
  have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
  have h3 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) one_pos
  have hcont : ContinuousOn (fun z => (1 - ε * z) * passingExcess z) (Icc 1 (1 / ε)) :=
    (by fun_prop : Continuous fun z => 1 - ε * z).continuousOn.mul
      (continuousOn_passingExcess.mono Icc_subset_Ici_self)
  have hint : IntegrableOn (fun z => (1 - ε * z) * passingExcess z) (Ioc 1 (1 / ε)) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hind : ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) * passingExcess z =
      ∫ z in Ioi (1 : ℝ), (Iic (1 / ε)).indicator (fun z => (1 - ε * z) * passingExcess z) z := by
    rw [intervalIntegral.integral_of_le h1e, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic]
  have hint' : IntegrableOn ((Iic (1 / ε)).indicator fun z => (1 - ε * z) * passingExcess z)
      (Ioi 1) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact hint
  rw [hind, ← integral_sub hint' integrableOn_passingExcess, ← Real.norm_eq_abs]
  calc _ ≤ ∫ z in Ioi (1 : ℝ), ε * z ^ (-(3 / 2) : ℝ) := by
        refine norm_integral_le_of_norm_le (h3.const_mul ε) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hz1 : 1 ≤ z := le_of_lt hz
        have hz0 : 0 < z := by linarith
        have hD0 := passingExcess_nonneg hz1
        have hD : passingExcess z ≤ z ^ (-(5 / 2) : ℝ) := by
          refine (passingExcess_le hz1).trans ?_
          have h5 : z ^ (-(9 / 2) : ℝ) ≤ z ^ (-(5 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
          have h6 : 0 ≤ z ^ (-(5 / 2) : ℝ) := by positivity
          linarith
        have hzD : z * passingExcess z ≤ z ^ (-(3 / 2) : ℝ) := by
          calc z * passingExcess z ≤ z * z ^ (-(5 / 2) : ℝ) := by gcongr
            _ = z ^ (-(3 / 2) : ℝ) := by
                rw [show (-(3 / 2) : ℝ) = 1 + -(5 / 2) by norm_num, Real.rpow_add hz0,
                  Real.rpow_one]
        rw [Real.norm_eq_abs]
        by_cases hzε : z ≤ 1 / ε
        · rw [indicator_of_mem (mem_Iic.mpr hzε)]
          rw [show (1 - ε * z) * passingExcess z - passingExcess z =
            -(ε * (z * passingExcess z)) by ring, abs_neg, abs_of_nonneg (by positivity)]
          gcongr
        · rw [indicator_of_notMem (by simpa using hzε), zero_sub, abs_neg, abs_of_nonneg hD0]
          push Not at hzε
          rw [div_lt_iff₀ h0] at hzε
          calc passingExcess z ≤ z * ε * passingExcess z :=
                le_mul_of_one_le_left hD0 hzε.le
            _ = ε * (z * passingExcess z) := by ring
            _ ≤ ε * z ^ (-(3 / 2) : ℝ) := by gcongr
    _ = 2 * ε := by rw [integral_const_mul, integral_rpow_three]; ring

/-- The weight `1 + ε cos θ` in the average over the surface changes the integral over the passing
particles by a relative amount of order `ε`. -/
private lemma integral_div_weightedMean_mem {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    (1 - ε) * (∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / meanSqrtAddCos z) ≤
        ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / weightedMeanSqrtAddCos ε z ∧
      ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / weightedMeanSqrtAddCos ε z ≤
        (1 + 2 * ε) * ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / meanSqrtAddCos z := by
  have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
  have hmem (z : ℝ) (hz : z ∈ Icc 1 (1 / ε)) : 0 ≤ 1 - ε * z ∧ 0 < meanSqrtAddCos z ∧
      (1 - ε) * meanSqrtAddCos z ≤ weightedMeanSqrtAddCos ε z ∧
      weightedMeanSqrtAddCos ε z ≤ (1 + ε) * meanSqrtAddCos z := by
    have h2 := hz.2
    rw [le_div_iff₀ h0] at h2
    exact ⟨by linarith, meanSqrtAddCos_pos hz.1, weightedMeanSqrtAddCos_mem h0.le (by linarith)⟩
  have hwpos (z : ℝ) (hz : z ∈ Icc 1 (1 / ε)) : 0 < weightedMeanSqrtAddCos ε z :=
    lt_of_lt_of_le (mul_pos (by linarith) (hmem z hz).2.1) (hmem z hz).2.2.1
  have hiI : IntervalIntegrable (fun z => (1 - ε * z) / weightedMeanSqrtAddCos ε z) volume 1
      (1 / ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1e]
    exact (by fun_prop : Continuous fun z => 1 - ε * z).continuousOn.div
      (continuous_weightedMeanSqrtAddCos ε).continuousOn fun z hz => (hwpos z hz).ne'
  have hiJ : IntervalIntegrable (fun z => (1 - ε * z) / meanSqrtAddCos z) volume 1 (1 / ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1e]
    exact (by fun_prop : Continuous fun z => 1 - ε * z).continuousOn.div
      continuous_meanSqrtAddCos.continuousOn fun z hz => (hmem z hz).2.1.ne'
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (1 + 2 * ε)]
  constructor
  · refine intervalIntegral.integral_mono_on h1e (hiJ.const_mul _) hiI fun z hz => ?_
    obtain ⟨h2, h3, h4, h5⟩ := hmem z hz
    rw [mul_div_assoc', div_le_div_iff₀ h3 (hwpos z hz)]
    have h6 : (1 - ε) * weightedMeanSqrtAddCos ε z ≤ meanSqrtAddCos z := by
      nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 - ε),
        mul_nonneg (sq_nonneg ε) h3.le]
    nlinarith [mul_le_mul_of_nonneg_left h6 h2]
  · refine intervalIntegral.integral_mono_on h1e hiI (hiJ.const_mul _) fun z hz => ?_
    obtain ⟨h2, h3, h4, h5⟩ := hmem z hz
    rw [mul_div_assoc', div_le_div_iff₀ (hwpos z hz) h3]
    have h6 : meanSqrtAddCos z ≤ (1 + 2 * ε) * weightedMeanSqrtAddCos ε z := by
      have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + 2 * ε)
      have h8 : 0 ≤ ε * (1 - 2 * ε) * meanSqrtAddCos z :=
        mul_nonneg (mul_nonneg h0.le (by linarith)) h3.le
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 h2]

/-- The integral over the passing particles without the weight as the sum of the elementary part and
the integral of the excess. -/
private lemma integral_div_meanSqrtAddCos_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    √ε * ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / meanSqrtAddCos z =
      4 / 3 - 2 * √ε + 2 / 3 * ε * √ε +
        √ε * ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) * passingExcess z := by
  have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
  rw [← integral_elementary h0 h1, ← mul_add, ← intervalIntegral.integral_add]
  · congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [passingExcess]
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1e]
    exact (by fun_prop : Continuous fun z => 1 - ε * z).continuousOn.mul
      (Real.continuous_sqrt.continuousOn.inv₀ fun z hz =>
        (Real.sqrt_pos.mpr (by linarith [hz.1])).ne')
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1e]
    exact (by fun_prop : Continuous fun z => 1 - ε * z).continuousOn.mul
      (continuousOn_passingExcess.mono Icc_subset_Ici_self)

/-- **The effective trapped fraction at large aspect ratio.** For a circular surface with the
inverse aspect ratio `ε ≤ 1 / 2` the effective trapped fraction differs from `c √ε` by at most
`12 ε`. -/
lemma abs_effectiveTrappedFraction_circular_sub_le {B₀ ε : ℝ} (hB : 0 < B₀) (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) :
    |effectiveTrappedFraction (circularSurfaceMeasure ε) (fun θ => B₀ / (1 + ε * Real.cos θ))
      (B₀ / (1 - ε)) - trappedFractionCoefficient * √ε| ≤ 12 * ε := by
  have hs := Real.sqrt_pos.mpr h0
  have hs1 : √ε ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hscale := effectiveTrappedFraction_const_mul (circularSurfaceMeasure ε)
    (fun θ => 1 / (1 + ε * Real.cos θ)) (1 / (1 - ε)) hB
  simp only [mul_one_div] at hscale
  rw [hscale, effectiveTrappedFraction, integral_passing_eq h0 h1]
  obtain ⟨hb1, hb2⟩ := integral_sq_field_mem h0.le h1
  set b := ∫ θ, (1 / (1 + ε * Real.cos θ)) ^ 2 ∂circularSurfaceMeasure ε
  set I := √ε * ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / weightedMeanSqrtAddCos ε z with hI
  set J := √ε * ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) / meanSqrtAddCos z with hJ
  -- the weight changes the integral by a relative amount of order `ε`
  obtain ⟨hw1, hw2⟩ := integral_div_weightedMean_mem h0 h1
  have hI1 : (1 - ε) * J ≤ I := by
    rw [hI, hJ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hw1 hs.le
  have hI2 : I ≤ (1 + 2 * ε) * J := by
    rw [hI, hJ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hw2 hs.le
  -- the value of the integral without the weight
  have hJe := integral_div_meanSqrtAddCos_eq h0 h1
  rw [← hJ] at hJe
  have hE := abs_le.mp (abs_integral_excess_sub_le h0 h1)
  obtain ⟨hD1, hD2⟩ := integral_passingExcess_mem
  set E := ∫ z in (1 : ℝ)..1 / ε, (1 - ε * z) * passingExcess z
  set D := ∫ z in Ioi (1 : ℝ), passingExcess z with hD
  have hE1 := mul_le_mul_of_nonneg_left hE.1 hs.le
  have hE2 := mul_le_mul_of_nonneg_left hE.2 hs.le
  have hsε : ε * √ε ≤ ε := mul_le_of_le_one_right h0.le hs1
  have hsε0 : 0 ≤ ε * √ε := by positivity
  have hDs : √ε * D ≤ √ε * 1 := mul_le_mul_of_nonneg_left (by norm_num at hD2; linarith) hs.le
  have hDs0 : 0 ≤ √ε * D := mul_nonneg hs.le (by linarith)
  have hJ3 : J ≤ 3 := by rw [hJe]; nlinarith
  have hJ0 : 0 ≤ J := by rw [hJe]; nlinarith [sq_nonneg (√ε - 1), Real.sq_sqrt h0.le]
  have hc : trappedFractionCoefficient * √ε = 3 / 2 * √ε - 3 / 4 * (√ε * D) := by
    rw [trappedFractionCoefficient]; ring
  have hI0 : 0 ≤ I := le_trans (mul_nonneg (by linarith) hJ0) hI1
  have hbI1 : J - 3 * ε ≤ b * I := by
    have h2 : I ≤ b * I := le_mul_of_one_le_left hI0 hb1
    nlinarith [mul_le_mul_of_nonneg_left hJ3 h0.le]
  have hbI2 : b * I ≤ J + 12 * ε := by
    have h2 : b * I ≤ (1 + 2 * ε ^ 2) * ((1 + 2 * ε) * J) :=
      mul_le_mul hb2 hI2 hI0 (by positivity)
    have h3 : (1 + 2 * ε ^ 2) * (1 + 2 * ε) ≤ 1 + 4 * ε := by
      nlinarith [mul_nonneg h0.le (by linarith : 0 ≤ 1 / 2 - ε),
        mul_nonneg (mul_nonneg h0.le h0.le) (by linarith : 0 ≤ 1 / 2 - ε)]
    have h4 := mul_le_mul_of_nonneg_right h3 hJ0
    nlinarith [mul_le_mul_of_nonneg_left hJ3 h0.le]
  rw [hc, abs_le, mul_assoc]
  constructor <;> nlinarith

/-- The effective trapped fraction of a circular surface, divided by the square root of the inverse
aspect ratio, has the limit `c`. -/
lemma tendsto_effectiveTrappedFraction_circular {B₀ : ℝ} (hB : 0 < B₀) :
    Tendsto (fun ε => effectiveTrappedFraction (circularSurfaceMeasure ε)
      (fun θ => B₀ / (1 + ε * Real.cos θ)) (B₀ / (1 - ε)) / √ε) (𝓝[>] 0)
      (𝓝 trappedFractionCoefficient) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ => 12 * √ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ε : ℝ => 12 * √ε := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hs := Real.sqrt_pos.mpr hε.1
  have h := abs_effectiveTrappedFraction_circular_sub_le hB hε.1 hε.2
  rw [Real.norm_eq_abs, div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_assoc,
    Real.mul_self_sqrt hε.1.le, mul_comm (√ε)]
  exact h

end Plasma
