/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.BesselJ
public import Alpha.Mathematics.SpecialFunctions.BesselWeight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Alpha.Mathematics.SpecialFunctions.BesselJIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
/-!

# Gaussian averages of the Bessel function `J₀` in the plane

The Gaussian mean of `J₀²` in terms of the modified Bessel function `I₀`.

## i. Overview

The average of `J₀ (a |v|) ^ 2` over the plane with the Gaussian weight `(β / π) exp (-β |v|²)` is
`exp (-b) I₀ b` with `b = a² / (2 β)`. This is a case of the second exponential integral of Weber.

The proof writes both factors `J₀ (a |v|)` as averages of plane waves over the direction of the wave
vector and takes the Gaussian integral first.

## ii. Key results

- `Real.integral_gaussian_mul_besselJZero_sq` : The average of the square.
- `Real.besselJZero_sq_le_one` : The function `J₀` is bounded by one.
- `besselWeight_zero_lt_one` : The average is less than one for `b > 0`.

## iii. Table of contents

- A. Gaussian averages

## iv. References

* None.
-/

public section

open MeasureTheory Set Complex

namespace Real

/-!

## A. Gaussian averages

-/

/-- The Fourier integral of the normalized Gaussian function of two variables at the frequency
`(p, q)` converges and is equal to `exp (-(p² + q²) / (4 β))`. -/
private lemma gaussian_mul_exp {β : ℝ} (hβ : 0 < β) (p q : ℝ) :
    Integrable (fun v : ℝ × ℝ => ((β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) : ℝ) : ℂ) *
        cexp ((p * v.1 + q * v.2 : ℝ) * I)) ∧
      ∫ v : ℝ × ℝ, ((β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) : ℝ) : ℂ) *
        cexp ((p * v.1 + q * v.2 : ℝ) * I) = (rexp (-(p ^ 2 + q ^ 2) / (4 * β)) : ℂ) := by
  have hβre : 0 < (β : ℂ).re := by simpa using hβ
  have hprod : (fun v : ℝ × ℝ => ((β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) : ℝ) : ℂ) *
      cexp ((p * v.1 + q * v.2 : ℝ) * I)) = fun v =>
        (β / π : ℂ) * ((cexp (I * p * v.1) * cexp (-β * (v.1 : ℂ) ^ 2)) *
          (cexp (I * q * v.2) * cexp (-β * (v.2 : ℂ) ^ 2))) := by
    funext v
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hi (r : ℝ) : Integrable fun x : ℝ => cexp (I * r * x) * cexp (-β * (x : ℂ) ^ 2) := by
    refine ((integrable_cexp_neg_mul_sq hβre).bdd_mul (c := 1)
      (by fun_prop : Continuous fun x : ℝ => cexp (I * r * x)).aestronglyMeasurable
      (.of_forall fun x => ?_))
    have he : I * r * x = ((r * x : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he, norm_exp_ofReal_mul_I]
  rw [hprod]
  refine ⟨((hi p).mul_prod (hi q)).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
      (fun x : ℝ => cexp (I * p * x) * cexp (-β * (x : ℂ) ^ 2))
      (fun x : ℝ => cexp (I * q * x) * cexp (-β * (x : ℂ) ^ 2)),
    fourierIntegral_gaussian hβre, fourierIntegral_gaussian hβre]
  have hne : (π / β : ℂ) ≠ 0 := by
    have : (π / β : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hsq : (π / β : ℂ) ^ (1 / 2 : ℂ) * (π / β : ℂ) ^ (1 / 2 : ℂ) = π / β := by
    rw [← cpow_add _ _ hne]
    norm_num
  have hexp : cexp (-(p : ℂ) ^ 2 / (4 * β)) * cexp (-(q : ℂ) ^ 2 / (4 * β)) =
      (rexp (-(p ^ 2 + q ^ 2) / (4 * β)) : ℂ) := by
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hnorm : (β / π : ℂ) * (π / β) = 1 := by
    have h1 : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
    have h2 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
    field_simp
  rw [← hexp]
  linear_combination (β / π * (cexp (-(p : ℂ) ^ 2 / (4 * β)) * cexp (-(q : ℂ) ^ 2 / (4 * β)))) *
    hsq + (cexp (-(p : ℂ) ^ 2 / (4 * β)) * cexp (-(q : ℂ) ^ 2 / (4 * β))) * hnorm

/-- The average of plane waves over the direction of the wave vector. -/
private lemma integral_cexp_direction (a : ℝ) (v : ℝ × ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, cexp ((a * (v.1 * cos θ + v.2 * sin θ) : ℝ) * I) =
      2 * π * besselJZero (a * √(v.1 ^ 2 + v.2 ^ 2)) := by
  set z : ℂ := ⟨v.1, v.2⟩ with hz
  have hnorm : √(v.1 ^ 2 + v.2 ^ 2) = ‖z‖ := by rw [norm_eq_sqrt_sq_add_sq]
  have h1 : v.1 = ‖z‖ * cos (arg z) := (norm_mul_cos_arg z).symm
  have h2 : v.2 = ‖z‖ * sin (arg z) := (norm_mul_sin_arg z).symm
  rw [← integral_cexp_mul_cos_sub _ (arg z), hnorm]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h3 : a * (v.1 * cos θ + v.2 * sin θ) = a * ‖z‖ * cos (θ - arg z) := by
    rw [cos_sub]
    linear_combination a * cos θ * h1 + a * sin θ * h2
  rw [h3]
  push_cast
  ring_nf

/-- The average of `exp (-b (1 + cos θ))` over `θ`. -/
private lemma integral_exp_one_add_cos (b φ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, rexp (-(b * (1 + cos (θ - φ)))) = 2 * π * besselWeight b 0 := by
  have hper : Function.Periodic (fun θ => rexp (-(b * (1 + cos θ)))) (2 * π) := fun θ => by
    simp only [cos_add_two_pi]
  have h1 := intervalIntegral.integral_comp_sub_right (fun θ => rexp (-(b * (1 + cos θ)))) φ
    (a := 0) (b := 2 * π)
  have h2 := hper.intervalIntegral_add_eq (-φ) (-π)
  have e1 : 0 - φ = -φ := zero_sub φ
  have e2 : 2 * π - φ = -φ + 2 * π := by ring
  have e3 : -π + 2 * π = π := by ring
  rw [h1, e1, e2, h2, e3]
  have h3 (θ : ℝ) : rexp (-(b * (1 + cos θ))) = rexp (-b) * rexp (-b * cos θ) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [h3]
  rw [intervalIntegral.integral_const_mul, besselWeight_def]
  have h4 : ((∫ θ in -π..π, rexp (-b * cos θ) : ℝ) : ℂ) = (2 * π * besselI 0 b : ℝ) := by
    have h5 := integral_exp_mul_cos (-b : ℂ)
    rw [← intervalIntegral.integral_ofReal]
    have h6 : regularizedHGFun 0 {1} ((-b / 2 : ℂ) ^ 2) = (besselI 0 b : ℂ) := by
      have h7 := regularizedHGFun_zero_singleton_ofReal_im 1 ((b / 2) ^ 2)
      have h8 : ((-b / 2 : ℂ) ^ 2) = (((b / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [besselI_eq_rpow_mul, rpow_zero, one_mul, zero_add, h8]
      refine Complex.ext ?_ ?_
      · simp
      · simpa using h7
    rw [h6] at h5
    push_cast at h5 ⊢
    exact h5
  rw [ofReal_inj.mp h4]
  simp only [Int.natAbs_zero, CharP.cast_eq_zero]
  ring

/-- The Gaussian function in the plane is integrable. -/
lemma integrable_gaussian_plane {β : ℝ} (hβ : 0 < β) :
    Integrable fun v : ℝ × ℝ => rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq hβ).mul_prod (integrable_exp_neg_mul_sq hβ)).congr
    (.of_forall fun v => ?_)
  dsimp only
  rw [← Real.exp_add]
  ring_nf

/-- The normalized Gaussian function of two variables is integrable. -/
private lemma integrable_gaussian {β : ℝ} (hβ : 0 < β) :
    Integrable fun v : ℝ × ℝ => ((β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) : ℝ) : ℂ) := by
  simpa using (gaussian_mul_exp hβ 0 0).1

/-- The average over the direction of a wave vector can be taken after the Gaussian integral. -/
private lemma integral_mul_besselJZero {F : ℝ × ℝ → ℂ} (hF : Integrable F) (a : ℝ) :
    2 * π * ∫ v, F v * besselJZero (a * √(v.1 ^ 2 + v.2 ^ 2)) =
      ∫ θ in (0 : ℝ)..2 * π, ∫ v, F v * cexp ((a * (v.1 * cos θ + v.2 * sin θ) : ℝ) * I) := by
  rw [intervalIntegral.integral_of_le (by positivity), integral_integral_swap, ← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun v => ?_)
    have h := integral_cexp_direction a v
    rw [intervalIntegral.integral_of_le (by positivity)] at h
    dsimp only
    rw [integral_const_mul, h]
    ring
  · have h1 : Integrable (fun p : ℝ × (ℝ × ℝ) => F p.2)
        ((volume.restrict (Ioc 0 (2 * π))).prod volume) := hF.comp_snd _
    refine (h1.bdd_mul (c := 1) (f := fun p : ℝ × (ℝ × ℝ) =>
      cexp ((a * (p.2.1 * cos p.1 + p.2.2 * sin p.1) : ℝ) * I)) (by fun_prop)
        (.of_forall fun p => ?_)).congr
        (.of_forall fun p => mul_comm _ _)
    rw [norm_exp_ofReal_mul_I]

/-- The Bessel function `J₀` of a real argument is at most one in absolute value. -/
private lemma abs_besselJZero_le_one (x : ℝ) : |besselJZero x| ≤ 1 := by
  have h1 := integral_cexp_mul_cos_sub x 0
  have h2 : ‖∫ θ in (0 : ℝ)..2 * π, cexp (x * cos (θ - 0) * I)‖ ≤ 1 * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [h1, norm_mul, norm_real, sub_zero, abs_of_pos two_pi_pos, one_mul] at h2
  have h3 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [← ofReal_ofNat, ← ofReal_mul, norm_real, Real.norm_of_nonneg two_pi_pos.le]
  rw [h3, Real.norm_eq_abs] at h2
  exact (mul_le_iff_le_one_right two_pi_pos).mp h2

/-- The function `J₀` is bounded by one. -/
lemma besselJZero_sq_le_one (x : ℝ) : besselJZero x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_besselJZero_le_one x)

/-- The function `J₀` is continuous. -/
lemma continuous_besselJZero : Continuous besselJZero :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselJZero x).continuousAt

/-- The Gaussian average of `J₀ (a |v|)` times a plane wave with the wavenumber `a` in the direction
`φ` is the weight `exp (-b) I₀ b` with `b = a² / (2 β)` for every direction. -/
private lemma integral_gaussian_mul_besselJZero_mul_cexp {β : ℝ} (hβ : 0 < β) (a φ : ℝ) :
    ∫ v : ℝ × ℝ, ((β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) : ℝ) : ℂ) *
      besselJZero (a * √(v.1 ^ 2 + v.2 ^ 2)) * cexp ((a * (v.1 * cos φ + v.2 * sin φ) : ℝ) * I) =
        (besselWeight (a ^ 2 / (2 * β)) 0 : ℂ) := by
  set b := a ^ 2 / (2 * β) with hb
  set G : ℝ × ℝ → ℂ := fun v => ((β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) : ℝ) : ℂ)
  have hGi : Integrable G := integrable_gaussian hβ
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [pi_ne_zero]
  have hFi : Integrable fun v : ℝ × ℝ => G v * cexp ((a * (v.1 * cos φ + v.2 * sin φ) : ℝ) * I) :=
    (hGi.bdd_mul (c := 1) (f := fun v : ℝ × ℝ => cexp ((a * (v.1 * cos φ + v.2 * sin φ) : ℝ) * I))
      (by fun_prop) (.of_forall fun v => by rw [norm_exp_ofReal_mul_I])).congr
        (.of_forall fun v => mul_comm _ _)
  have h1 := integral_mul_besselJZero hFi a
  have h2 (θ : ℝ) : ∫ v : ℝ × ℝ, G v * cexp ((a * (v.1 * cos φ + v.2 * sin φ) : ℝ) * I) *
      cexp ((a * (v.1 * cos θ + v.2 * sin θ) : ℝ) * I) =
        (rexp (-(b * (1 + cos (θ - φ)))) : ℂ) := by
    have h3 := (gaussian_mul_exp hβ (a * (cos φ + cos θ)) (a * (sin φ + sin θ))).2
    have h4 : -((a * (cos φ + cos θ)) ^ 2 + (a * (sin φ + sin θ)) ^ 2) / (4 * β) =
        -(b * (1 + cos (θ - φ))) := by
      rw [hb, cos_sub]
      field_simp
      linear_combination (-2 * a ^ 2) * (sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ)
    rw [h4] at h3
    rw [← h3]
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [h2] at h1
  rw [intervalIntegral.integral_ofReal, integral_exp_one_add_cos, ofReal_mul, ofReal_mul,
    ofReal_ofNat] at h1
  rw [← mul_left_cancel₀ h2π h1]
  exact integral_congr_ae (.of_forall fun v => mul_right_comm _ _ _)

/-- The average of `J₀ (a |v|) ^ 2` with the Gaussian weight `(β / π) exp (-β |v|²)` in the plane is
`exp (-b) I₀ b` with `b = a² / (2 β)`. -/
lemma integral_gaussian_mul_besselJZero_sq {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    ∫ v : ℝ × ℝ, β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) *
      besselJZero (a * √(v.1 ^ 2 + v.2 ^ 2)) ^ 2 = besselWeight (a ^ 2 / (2 * β)) 0 := by
  set b := a ^ 2 / (2 * β) with hb
  set G : ℝ × ℝ → ℂ := fun v => ((β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) : ℝ) : ℂ) with hG
  have hGi : Integrable G := integrable_gaussian hβ
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [pi_ne_zero]
  have hJc : Continuous fun v : ℝ × ℝ => (besselJZero (a * √(v.1 ^ 2 + v.2 ^ 2)) : ℂ) :=
    continuous_ofReal.comp (continuous_besselJZero.comp (by fun_prop))
  have hFi : Integrable fun v : ℝ × ℝ => G v * besselJZero (a * √(v.1 ^ 2 + v.2 ^ 2)) :=
    (hGi.bdd_mul (c := 1) hJc.aestronglyMeasurable (.of_forall fun v => by
      rw [norm_real, Real.norm_eq_abs]
      exact abs_besselJZero_le_one _)).congr (.of_forall fun v => mul_comm _ _)
  have h1 := integral_mul_besselJZero hFi a
  simp only [hG, integral_gaussian_mul_besselJZero_mul_cexp hβ, ← hb] at h1
  rw [intervalIntegral.integral_const, sub_zero, real_smul, ofReal_mul, ofReal_ofNat] at h1
  have h2 := mul_left_cancel₀ h2π h1
  have h3 : ((∫ v : ℝ × ℝ, β / π * rexp (-β * (v.1 ^ 2 + v.2 ^ 2)) *
      besselJZero (a * √(v.1 ^ 2 + v.2 ^ 2)) ^ 2 : ℝ) : ℂ) = (besselWeight b 0 : ℂ) := by
    rw [← h2]
    refine integral_complex_ofReal.symm.trans (integral_congr_ae (.of_forall fun v => ?_))
    push_cast
    ring
  exact_mod_cast h3

end Real

/-- The weight of `n = 0` is less than one for `b > 0`. -/
lemma besselWeight_zero_lt_one {b : ℝ} (hb : 0 < b) : besselWeight b 0 < 1 := by
  have h1 := (hasSum_besselWeight b).summable.sum_le_tsum {0, 1}
    (fun n _ => besselWeight_nonneg hb.le n)
  rw [(hasSum_besselWeight b).tsum_eq, Finset.sum_pair (by norm_num)] at h1
  have h2 : 0 < besselWeight b 1 := by
    rw [besselWeight_def]
    exact mul_pos (Real.exp_pos _) (Real.besselI_pos (by norm_num) hb)
  linarith
