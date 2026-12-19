/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.ForMathlib.HalfLineFourier
public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionAsymptotics
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionBoundary
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# The plasma dispersion function as a Fourier integral on the half-line

An integral formula that holds in the entire complex plane.

## i. Overview

For every complex `z` the plasma dispersion function is `Z z = i ∫_0^∞ exp (i z s - s² / 4) ds`, and
`1 + z Z z = ∫_0^∞ (s / 2) exp (i z s - s² / 4) ds`. Both sides are entire functions that satisfy
the same linear differential equation.

## ii. Key results

- `plasmaDispersion_eq_halfLineFourier` : The integral for `Z z`.
- `one_add_mul_plasmaDispersion_eq_halfLineFourier` : The integral for `1 + z Z z`.
- `exists_norm_one_add_mul_plasmaDispersion_le` : The bound of `1 + z Z z` for large `z`.

## iii. Table of contents

- A. The Fourier integral

## iv. References

* None.
-/

public section

open Complex MeasureTheory Filter Topology Set

open scoped Real

/-!

## A. The Fourier integral

-/

/-- The Gaussian function on the half-line is bounded by exponential functions of every rate. -/
lemma norm_gaussian_quarter_le (c s : ℝ) :
    ‖exp (-((s : ℂ) ^ 2 / 4))‖ ≤ Real.exp (c ^ 2) * Real.exp (-(c * s)) := by
  have h : -((s : ℂ) ^ 2 / 4) = ((-(s ^ 2 / 4) : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_exp, ofReal_re, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (s / 2 - c)]

/-- The first moment of the Gaussian function on the half-line is bounded by exponential functions
of every rate. -/
lemma norm_half_mul_gaussian_quarter_le (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) / 2 * exp (-((s : ℂ) ^ 2 / 4))‖ ≤ Real.exp ((c + 1) ^ 2) * Real.exp (-(c * s)) := by
  have h1 := norm_gaussian_quarter_le (c + 1) s
  have h2 : s / 2 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h3 : ‖(s : ℂ) / 2‖ = s / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hs, norm_ofNat]
  rw [norm_mul, h3]
  calc s / 2 * ‖exp (-((s : ℂ) ^ 2 / 4))‖ ≤
        Real.exp s * (Real.exp ((c + 1) ^ 2) * Real.exp (-((c + 1) * s))) := by gcongr
    _ = Real.exp ((c + 1) ^ 2) * (Real.exp s * Real.exp (-((c + 1) * s))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- The function `exp (-s² / 4)` is continuous on the closed half-line. -/
private lemma continuousOn_gaussian :
    ContinuousOn (fun s : ℝ => exp (-((s : ℂ) ^ 2 / 4))) (Ici 0) :=
  Continuous.continuousOn (by fun_prop)

/-- The function `(s / 2) exp (-s² / 4)` is continuous on the closed half-line. -/
private lemma continuousOn_moment :
    ContinuousOn (fun s : ℝ => (s : ℂ) / 2 * exp (-((s : ℂ) ^ 2 / 4))) (Ici 0) :=
  Continuous.continuousOn (by fun_prop)

/-- Integration by parts. -/
private lemma moment_eq (z : ℂ) :
    halfLineFourier (fun s : ℝ => (s : ℂ) / 2 * exp (-((s : ℂ) ^ 2 / 4))) z =
      1 + I * z * halfLineFourier (fun s : ℝ => exp (-((s : ℂ) ^ 2 / 4))) z := by
  have hi0 := integrableOn_halfLineFourier (c := 1 - z.im) (ω := z) continuousOn_gaussian
    (fun s _ => norm_gaussian_quarter_le _ s) (by linarith)
  have hi1 := integrableOn_halfLineFourier (c := 1 - z.im) (ω := z) continuousOn_moment
    (fun s hs => norm_half_mul_gaussian_quarter_le _ hs) (by linarith)
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => -(exp (I * z * s) * exp (-((s : ℂ) ^ 2 / 4))))
      (exp (I * z * s) * ((s : ℂ) / 2 * exp (-((s : ℂ) ^ 2 / 4))) -
        I * z * (exp (I * z * s) * exp (-((s : ℂ) ^ 2 / 4)))) s := by
    have h1 : HasDerivAt (fun s : ℝ => I * z * s) (I * z) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul (I * z)
    have h2 : HasDerivAt (fun s : ℝ => -((s : ℂ) ^ 2 / 4)) (-((s : ℂ) / 2)) s := by
      have h3 := (((hasDerivAt_id s).ofReal_comp.fun_pow 2).div_const 4).fun_neg
      refine h3.congr_deriv ?_
      simp only [id, ofReal_one]
      push_cast
      ring
    refine (h1.cexp.fun_mul h2.cexp).fun_neg.congr_deriv ?_
    ring
  have hlim : Tendsto (fun s : ℝ => -(exp (I * z * s) * exp (-((s : ℂ) ^ 2 / 4)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp ((1 - z.im) ^ 2) * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (Real.exp ((1 - z.im) ^ 2))
    refine squeeze_zero_norm (fun s => ?_) h1
    rw [norm_neg, norm_mul, norm_exp, re_mul_ofReal, I_mul_re]
    calc Real.exp (-z.im * s) * ‖exp (-((s : ℂ) ^ 2 / 4))‖ ≤ Real.exp (-z.im * s) *
          (Real.exp ((1 - z.im) ^ 2) * Real.exp (-((1 - z.im) * s))) := by
          gcongr
          exact norm_gaussian_quarter_le _ s
      _ = Real.exp ((1 - z.im) ^ 2) * (Real.exp (-z.im * s) * Real.exp (-((1 - z.im) * s))) := by
          ring
      _ = _ := by
          rw [← Real.exp_add]
          congr 2
          ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun s _ => hd s)
    (hi1.sub (hi0.const_mul (I * z))) hlim
  rw [integral_sub hi1 (hi0.const_mul _), integral_const_mul] at key
  simp only [ofReal_zero, mul_zero, exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, neg_zero, mul_one, sub_neg_eq_add, zero_add] at key
  rw [halfLineFourier, halfLineFourier]
  linear_combination key

/-- The plasma dispersion function is `i ∫_0^∞ exp (i z s - s² / 4) ds` for every complex `z`. -/
lemma plasmaDispersion_eq_halfLineFourier (z : ℂ) :
    plasmaDispersion z = I * halfLineFourier (fun s : ℝ => exp (-((s : ℂ) ^ 2 / 4))) z := by
  set G : ℂ → ℂ := halfLineFourier (fun s : ℝ => exp (-((s : ℂ) ^ 2 / 4))) with hG
  have hGd (z : ℂ) : HasDerivAt G (2 * I * (1 + I * z * G z)) z := by
    have h1 := hasDerivAt_halfLineFourier (c := 1 - z.im) (ω := z) continuousOn_gaussian
      (fun s _ => norm_gaussian_quarter_le _ s) (by linarith)
    refine h1.congr_deriv ?_
    rw [hG, ← moment_eq, halfLineFourier, halfLineFourier, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    ring
  have hd (z : ℂ) : HasDerivAt (fun z => exp (z ^ 2) * (plasmaDispersion z - I * G z)) 0 z := by
    have h1 : HasDerivAt (fun z : ℂ => exp (z ^ 2)) (exp (z ^ 2) * (2 * z)) z := by
      simpa using ((hasDerivAt_id z).fun_pow 2).cexp
    refine (h1.fun_mul ((hasDerivAt_plasmaDispersion z).fun_sub
      ((hGd z).const_mul I))).congr_deriv ?_
    linear_combination (-2 * exp (z ^ 2) * (1 + I * z * G z)) * I_sq
  have hconst := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) z 0
  have h0 : G 0 = (√π : ℝ) := by
    have h1 := integral_gaussian_Ioi (1 / 4)
    have h2 : √(π / (1 / 4)) / 2 = √π := by
      rw [show π / (1 / 4) = 2 ^ 2 * π by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [h2] at h1
    rw [hG, halfLineFourier, ← h1, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [mul_zero, zero_mul, exp_zero, one_mul]
    push_cast
    congr 1
    ring
  simp only [h0, plasmaDispersion_zero, sub_self, mul_zero] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (exp_ne_zero _))

/-- The function `1 + z Z z` is `∫_0^∞ (s / 2) exp (i z s - s² / 4) ds` for every complex `z`. -/
lemma one_add_mul_plasmaDispersion_eq_halfLineFourier (z : ℂ) :
    1 + z * plasmaDispersion z =
      halfLineFourier (fun s : ℝ => (s : ℂ) / 2 * exp (-((s : ℂ) ^ 2 / 4))) z := by
  rw [moment_eq, plasmaDispersion_eq_halfLineFourier]
  ring

/-- The function `1 + z Z z` is bounded by a constant times `|z|⁻²` for `|z| ≥ 1` in the sector
`-|Re z| / 2 ≤ Im z`. -/
lemma exists_norm_one_add_mul_plasmaDispersion_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → -(1 / 2 * |z.re|) ≤ z.im →
      ‖1 + z * plasmaDispersion z‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_plasmaDispersion_add_dawsonSum_le 1 (κ := 1 / 2) (by norm_num)
  refine ⟨C, hC, fun z hz hz' => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1 : 1 + z * plasmaDispersion z = z * (plasmaDispersion z + 2 * dawsonSum 1 z) := by
    have h2 : dawsonSum 1 z = 1 / (2 * z) := by simp [dawsonSum]
    rw [h2]
    field_simp
    ring
  rw [h1, norm_mul]
  calc ‖z‖ * ‖plasmaDispersion z + 2 * dawsonSum 1 z‖ ≤ ‖z‖ * (C / ‖z‖ ^ (2 * 1 + 1)) := by
        gcongr
        exact h z hz hz'
    _ = C / ‖z‖ ^ 2 := by
        have : ‖z‖ ≠ 0 := by positivity
        field_simp
