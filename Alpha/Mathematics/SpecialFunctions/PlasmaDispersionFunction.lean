/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Dawson
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# The plasma dispersion function

The entire function of Fried and Conte and its differential equation.

## i. Overview

The plasma dispersion function of Fried and Conte is the entire function
`Z z = i √π exp (-z²) - 2 F z`, where `F` is Dawson's integral. It satisfies the differential
equation `Z' = -2 (1 + z Z)`. In the upper half-plane it is the Cauchy integral of a Gaussian
function, `Z z = π^(-1/2) ∫ exp (-t²) / (t - z) dt`.

## ii. Key results

- `plasmaDispersion` : The plasma dispersion function.
- `hasDerivAt_plasmaDispersion` : The differential equation.
- `plasmaDispersion_neg` : The reflection formula.
- `plasmaDispersion_eq_integral` : The formula as a Cauchy integral in the upper half-plane.
- `integral_mul_gaussian_div_sub` : The first moment of the Gaussian function divided by `t - z`.

## iii. Table of contents

- A. The function and its derivative
- B. The Cauchy integral of a Gaussian function

## iv. References

* [B. D. Fried and S. D. Conte, *The Plasma Dispersion Function*][friedconte1961]
* [A. Beresnyak, *NRL Plasma Formulary*][beresnyak2023], page 30
-/

public section

open Complex MeasureTheory Filter Topology

open scoped Real

/-!

## A. The function and its derivative

-/

/-- The plasma dispersion function `Z z = i √π exp (-z²) - 2 F z`, where `F` is Dawson's
integral. -/
noncomputable def plasmaDispersion (z : ℂ) : ℂ :=
  I * (√π : ℝ) * exp (-z ^ 2) - 2 * TauCeti.dawson z

/-- The defining formula of the plasma dispersion function. -/
lemma plasmaDispersion_def (z : ℂ) :
    plasmaDispersion z = I * (√π : ℝ) * exp (-z ^ 2) - 2 * TauCeti.dawson z := (rfl)

/-- The value of the plasma dispersion function at zero. -/
@[simp]
lemma plasmaDispersion_zero : plasmaDispersion 0 = I * (√π : ℝ) := by
  simp [plasmaDispersion_def]

/-- The derivative of `exp (-z²)` is `-2 z exp (-z²)`. -/
private lemma hasDerivAt_exp_neg_sq (z : ℂ) :
    HasDerivAt (fun z : ℂ => exp (-z ^ 2)) (-2 * z * exp (-z ^ 2)) z := by
  have h := ((hasDerivAt_pow 2 z).fun_neg).cexp
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_neg, neg_mul, neg_inj]
  ring

/-- The plasma dispersion function satisfies the differential equation `Z' = -2 (1 + z Z)`. -/
lemma hasDerivAt_plasmaDispersion (z : ℂ) :
    HasDerivAt plasmaDispersion (-2 * (1 + z * plasmaDispersion z)) z := by
  have h := ((hasDerivAt_exp_neg_sq z).const_mul (I * (√π : ℝ))).sub
    ((TauCeti.hasDerivAt_dawson z).const_mul 2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun w => plasmaDispersion_def w)
  rw [plasmaDispersion_def]
  ring

/-- The plasma dispersion function is entire. -/
lemma differentiable_plasmaDispersion : Differentiable ℂ plasmaDispersion := fun z =>
  (hasDerivAt_plasmaDispersion z).differentiableAt

/-- The reflection formula of the plasma dispersion function. -/
lemma plasmaDispersion_neg (z : ℂ) :
    plasmaDispersion (-z) = 2 * I * (√π : ℝ) * exp (-z ^ 2) - plasmaDispersion z := by
  rw [plasmaDispersion_def, plasmaDispersion_def, TauCeti.dawson_neg, neg_sq]
  ring

/-!

## B. The Cauchy integral of a Gaussian function

-/

/-- The distance of `z` from a real number is at least the imaginary part of `z`. -/
private lemma im_le_norm_sub (t : ℝ) (z : ℂ) : z.im ≤ ‖(t : ℂ) - z‖ := by
  have h := abs_im_le_norm ((t : ℂ) - z)
  rw [sub_im, ofReal_im, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

/-- A real number is different from a number in the open upper half-plane. -/
private lemma ofReal_sub_ne_zero {z : ℂ} (hz : 0 < z.im) (t : ℝ) : (t : ℂ) - z ≠ 0 :=
  norm_pos_iff.mp (hz.trans_le (im_le_norm_sub t z))

/-- The Gaussian function `exp (-t²)` with complex values is integrable. -/
private lemma integrable_gaussian : Integrable fun t : ℝ => exp (-(t : ℂ) ^ 2) := by
  have h := (integrable_exp_neg_mul_sq one_pos).ofReal (𝕜 := ℂ)
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp

/-- The integral of `exp (-t²)` with complex values is `√π`. -/
private lemma integral_exp_neg_ofReal_sq : ∫ t : ℝ, exp (-(t : ℂ) ^ 2) = (√π : ℝ) := by
  have h := integral_gaussian 1
  rw [div_one] at h
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp

/-- The product of a Gaussian function and a power of `1 / (t - z)` is integrable. -/
private lemma integrable_gaussian_div_pow {z : ℂ} (hz : 0 < z.im) (n : ℕ) :
    Integrable fun t : ℝ => exp (-(t : ℂ) ^ 2) / (t - z) ^ n := by
  have hc : Continuous fun t : ℝ => (((t : ℂ) - z) ^ n)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => pow_ne_zero n (ofReal_sub_ne_zero hz t)
  refine (integrable_gaussian.mul_bdd (c := (z.im ^ n)⁻¹) hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_))
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hz n) (pow_le_pow_left₀ hz.le (im_le_norm_sub t z) n)

/-- The Gaussian function divided by `t - z` is integrable if `z` is in the upper half-plane. -/
lemma integrable_gaussian_div_sub {z : ℂ} (hz : 0 < z.im) :
    Integrable fun t : ℝ => exp (-(t : ℂ) ^ 2) / (t - z) := by
  simpa using integrable_gaussian_div_pow hz 1

/-- The first moment of the Gaussian function divided by `t - z`. -/
lemma integral_mul_gaussian_div_sub {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, t * exp (-(t : ℂ) ^ 2) / (t - z) =
      (√π : ℝ) + z * ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z) := by
  rw [← integral_exp_neg_ofReal_sq, ← integral_const_mul,
    ← integral_add integrable_gaussian ((integrable_gaussian_div_sub hz).const_mul z)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h := ofReal_sub_ne_zero hz t
  field_simp
  ring

/-- The function `t exp (-t²) / (t - z)` is integrable for `z` in the open upper half-plane. -/
private lemma integrable_mul_gaussian_div_sub {z : ℂ} (hz : 0 < z.im) :
    Integrable fun t : ℝ => t * exp (-(t : ℂ) ^ 2) / (t - z) := by
  refine (integrable_gaussian.add ((integrable_gaussian_div_sub hz).const_mul z)).congr
    (Eventually.of_forall fun t => ?_)
  have h := ofReal_sub_ne_zero hz t
  simp only [Pi.add_apply]
  field_simp
  ring

/-- Integration by parts in the integral of the Gaussian function divided by `(t - z) ^ 2`. -/
private lemma integral_gaussian_div_sq {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z) ^ 2 =
      -2 * ∫ t : ℝ, t * exp (-(t : ℂ) ^ 2) / (t - z) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-(t : ℂ) ^ 2) / (t - z))
      (-2 * (t * exp (-(t : ℂ) ^ 2) / (t - z)) - exp (-(t : ℂ) ^ 2) / (t - z) ^ 2) t := by
    have h0 := ofReal_sub_ne_zero hz t
    have h := ((hasDerivAt_exp_neg_sq (t : ℂ)).fun_div ((hasDerivAt_id (t : ℂ)).sub_const z)
      h0).comp_ofReal
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have h1 := (integrable_mul_gaussian_div_sub hz).const_mul (-2)
  have h2 := integrable_gaussian_div_pow hz 2
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (h1.sub h2)
    (integrable_gaussian_div_sub hz)
  rw [integral_sub h1 h2, integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- The Cauchy integral of the Gaussian function satisfies the differential equation of the plasma
dispersion function, up to normalization. -/
private lemma hasDerivAt_cauchy_gaussian {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun z => ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z))
      (-2 * ((√π : ℝ) + z * ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z))) z := by
  rw [← integral_mul_gaussian_div_sub hz, ← integral_gaussian_div_sq hz]
  have hδ : 0 < z.im / 2 := half_pos hz
  have him {w : ℂ} (hw : w ∈ Metric.ball z (z.im / 2)) : z.im / 2 < w.im := by
    have h := (abs_im_le_norm (w - z)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [sub_im] at h
    linarith [(abs_lt.mp h).1]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hδ)
    (F := fun (w : ℂ) (t : ℝ) => exp (-(t : ℂ) ^ 2) / (t - w))
    (F' := fun (w : ℂ) (t : ℝ) => exp (-(t : ℂ) ^ 2) / (t - w) ^ 2)
    (bound := fun t : ℝ => ‖exp (-(t : ℂ) ^ 2)‖ * ((z.im / 2) ^ 2)⁻¹) ?_
    (integrable_gaussian_div_sub hz) (integrable_gaussian_div_pow hz 2).aestronglyMeasurable ?_
    (integrable_gaussian.norm.mul_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
    exact (integrable_gaussian_div_sub (hδ.trans (him hw))).aestronglyMeasurable
  · refine Eventually.of_forall fun t w hw => ?_
    rw [norm_div, norm_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hδ 2)
      (pow_le_pow_left₀ hδ.le ((him hw).le.trans (im_le_norm_sub t w)) 2)) (norm_nonneg _)
  · refine Eventually.of_forall fun t w hw => ?_
    have h0 := ofReal_sub_ne_zero (hδ.trans (him hw)) t
    refine (((hasDerivAt_const w (exp (-(t : ℂ) ^ 2))).fun_div
      ((hasDerivAt_id w).const_sub (t : ℂ)) h0)).congr_deriv ?_
    simp

/-- The Cauchy integral of the Gaussian function is bounded by `√π / Im z`. -/
private lemma norm_cauchy_gaussian_le {z : ℂ} (hz : 0 < z.im) :
    ‖∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z)‖ ≤ (∫ t : ℝ, ‖exp (-(t : ℂ) ^ 2)‖) / z.im := by
  rw [← integral_div]
  refine norm_integral_le_of_norm_le (integrable_gaussian.norm.div_const _)
    (Eventually.of_forall fun t => ?_)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hz (im_le_norm_sub t z)

/-- The values of `exp (z²) Z z` on the imaginary axis. -/
private lemma exp_sq_mul_plasmaDispersion_mul_I (y : ℝ) :
    exp ((y * I) ^ 2) * plasmaDispersion (y * I) =
      I * (√π : ℝ) * (1 - (TauCeti.Real.erf y : ℂ)) := by
  have h1 : (y * I : ℂ) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (y : ℂ) ^ 2 * I_sq
  have h2 : exp (-((y ^ 2 : ℝ) : ℂ)) * exp ((y ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [plasmaDispersion_def, TauCeti.dawson_mul_I, h1, neg_neg, ofReal_exp]
  push_cast at h2 ⊢
  linear_combination (I * (√π : ℝ) * (1 - (TauCeti.Real.erf y : ℂ))) * h2

/-- In the upper half-plane the plasma dispersion function is the Cauchy integral
`π^(-1/2) ∫ exp (-t²) / (t - z) dt` of the Gaussian function. -/
lemma plasmaDispersion_eq_integral {z : ℂ} (hz : 0 < z.im) :
    plasmaDispersion z = ((√π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z) := by
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let U : Set ℂ := {z | 0 < z.im}
  let G (z : ℂ) : ℂ := ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z)
  let H (z : ℂ) : ℂ := exp (z ^ 2) * (plasmaDispersion z - ((√π : ℝ) : ℂ)⁻¹ * G z)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUc : Convex ℝ U := convex_halfSpace_im_gt 0
  have hd {w : ℂ} (hw : w ∈ U) : HasDerivAt H 0 w := by
    have he : HasDerivAt (fun z : ℂ => exp (z ^ 2)) (exp (w ^ 2) * (2 * w)) w := by
      simpa using (hasDerivAt_pow 2 w).cexp
    refine (he.mul ((hasDerivAt_plasmaDispersion w).sub
      ((hasDerivAt_cauchy_gaussian hw).const_mul ((√π : ℝ) : ℂ)⁻¹))).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hconst {w : ℂ} (hw : w ∈ U) : H w = H z :=
    hU.is_const_of_deriv_eq_zero hUc.isPreconnected
      (fun x hx => (hd hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd hx).deriv)
      hw hz
  have hlim : Tendsto (fun y : ℝ => H (y * I)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => exp ((y * I) ^ 2) * plasmaDispersion (y * I)) atTop (𝓝 0) := by
      simp only [exp_sq_mul_plasmaDispersion_mul_I]
      have he := ((continuous_ofReal.tendsto 1).comp TauCeti.Real.tendsto_erf_atTop).const_sub 1
      simpa using he.const_mul (I * (√π : ℝ))
    have h2 : Tendsto (fun y : ℝ => exp ((y * I) ^ 2) * G (y * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun y : ℝ => (∫ t : ℝ, ‖exp (-(t : ℂ) ^ 2)‖) / y) atTop (𝓝 0))
      filter_upwards [eventually_gt_atTop 0] with y hy
      have hyI : (y * I : ℂ).im = y := by simp
      have hb := norm_cauchy_gaussian_le (z := y * I) (by rw [hyI]; exact hy)
      rw [hyI] at hb
      have he : ‖exp ((y * I : ℂ) ^ 2)‖ ≤ 1 := by
        rw [norm_exp, Real.exp_le_one_iff, mul_pow, I_sq, mul_neg_one, neg_re, ← ofReal_pow,
          ofReal_re]
        exact neg_nonpos.mpr (sq_nonneg y)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hb
    have h3 := h1.sub (h2.const_mul ((√π : ℝ) : ℂ)⁻¹)
    rw [mul_zero, sub_zero] at h3
    refine h3.congr fun y => ?_
    simp only [H]
    ring
  have hz0 : H z = 0 := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := H z)).congr' ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact (hconst (show 0 < (y * I : ℂ).im by simpa using hy)).symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left (exp_ne_zero _))
