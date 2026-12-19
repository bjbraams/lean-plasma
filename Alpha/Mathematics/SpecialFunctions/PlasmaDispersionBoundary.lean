/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
/-!

# The plasma dispersion function on the real axis and in the lower half-plane

Boundary values and analytic continuation of the Cauchy integral of a Gaussian.

## i. Overview

In the upper half-plane the plasma dispersion function `Z z` is the integral
`π^(-1/2) ∫ exp (-t²) / (t - z) dt`. On the real axis the real part of `Z` is the principal value of
this integral, and the imaginary part is `√π exp (-x²)`. In the lower half-plane the analytic
continuation differs from the integral by the term `2 i √π exp (-z²)`.

## ii. Key results

- `plasmaDispersion_eq_integral_add` : The formula in the lower half-plane.
- `plasmaDispersion_ofReal_im` : The imaginary part on the real axis.
- `tendsto_principalValue_gaussian` : The real part as a principal value.

## iii. Table of contents

- A. Values on the real axis
- B. The principal value

## iv. References

* [B. D. Fried and S. D. Conte, *The Plasma Dispersion Function*][friedconte1961]
-/

public section

open Complex MeasureTheory Filter Topology Set

open scoped Real

/-!

## A. Values on the real axis

-/

/-- In the lower half-plane the plasma dispersion function is the sum of the Cauchy integral of the
Gaussian function and `2 i √π exp (-z²)`. -/
lemma plasmaDispersion_eq_integral_add {z : ℂ} (hz : z.im < 0) :
    plasmaDispersion z = ((√π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z)) +
      2 * I * (√π : ℝ) * exp (-z ^ 2) := by
  have h1 := plasmaDispersion_eq_integral (z := -z) (by simpa using hz)
  have h2 : ∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - -z) =
      -∫ t : ℝ, exp (-(t : ℂ) ^ 2) / (t - z) := by
    rw [← integral_neg_eq_self, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ofReal_neg, neg_sq]
    rw [show -(t : ℂ) - -z = -(t - z) by ring, div_neg]
  rw [plasmaDispersion_neg, h2] at h1
  linear_combination -h1

/-- The imaginary part of the plasma dispersion function on the real axis. -/
lemma plasmaDispersion_ofReal_im (x : ℝ) :
    (plasmaDispersion x).im = √π * Real.exp (-x ^ 2) := by
  have hd : (TauCeti.dawson x).im = 0 := by
    have h : TauCeti.dawson x =
        ((Real.exp (-x ^ 2) * (x * ∫ s in (0 : ℝ)..1, Real.exp ((s * x) ^ 2)) : ℝ) : ℂ) := by
      rw [TauCeti.dawson_eq]
      push_cast
      rw [← intervalIntegral.integral_ofReal]
      push_cast
      rfl
    rw [h, ofReal_im]
  have he : I * (√π : ℝ) * exp (-(x : ℂ) ^ 2) = ((√π * Real.exp (-x ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [plasmaDispersion_def, he, sub_im, im_ofReal_mul, I_im, mul_one, mul_im, hd]
  simp

/-!

## B. The principal value

-/

/-- The Gaussian function `exp (-x²)` is Lipschitz continuous with the constant one. -/
private lemma abs_gaussian_sub_le (a b : ℝ) :
    |Real.exp (-a ^ 2) - Real.exp (-b ^ 2)| ≤ |a - b| := by
  have hd (u : ℝ) : HasDerivAt (fun u => Real.exp (-u ^ 2)) (Real.exp (-u ^ 2) * (-(2 * u))) u := by
    simpa using ((hasDerivAt_pow 2 u).fun_neg).exp
  have hb (u : ℝ) : ‖Real.exp (-u ^ 2) * (-(2 * u))‖ ≤ 1 := by
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      inv_mul_le_one₀ (Real.exp_pos _), Real.norm_eq_abs]
    have h := Real.add_one_le_exp (u ^ 2)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => hb u) (mem_univ b) (mem_univ a)

/-- The combination of the values of `exp (-t²) / (t - x)` at `t = x + s` and `t = x - s`. -/
private noncomputable def oddGaussian (x s : ℝ) : ℝ :=
  (Real.exp (-(x + s) ^ 2) - Real.exp (-(x - s) ^ 2)) / s

/-- The Gaussian function `exp (-(x + s)²)` is integrable in `s`. -/
private lemma integrable_shift (x : ℝ) : Integrable fun s : ℝ => Real.exp (-(x + s) ^ 2) := by
  have h := (integrable_exp_neg_mul_sq one_pos).comp_add_left x
  simpa using h

/-- The difference of `exp (-(x + s)²)` and `exp (-(x - s)²)`, divided by `s`, is integrable for
`s > 0`. -/
private lemma integrableOn_oddGaussian (x : ℝ) : IntegrableOn (oddGaussian x) (Ioi 0) := by
  have hm : Measurable (oddGaussian x) := by
    unfold oddGaussian
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (g := fun _ => (2 : ℝ)) (by simp) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := abs_gaussian_sub_le (x + s) (x - s)
    rw [oddGaussian, norm_div, Real.norm_of_nonneg hs.1.le, div_le_iff₀ hs.1, Real.norm_eq_abs]
    refine h.trans_eq ?_
    rw [show x + s - (x - s) = 2 * s by ring, abs_of_pos (by linarith [hs.1])]
  · have h1 := integrable_shift x
    have h2 := h1.comp_neg
    refine Integrable.mono' (h1.add h2).integrableOn hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (1 : ℝ) < s := hs
    rw [oddGaussian, norm_div, Real.norm_of_nonneg (by linarith : 0 ≤ s)]
    refine (div_le_self (norm_nonneg _) hs'.le).trans ((norm_sub_le _ _).trans_eq ?_)
    simp [sub_eq_add_neg, abs_of_pos (Real.exp_pos _)]

/-- The integral over the real line is the integral of `h s + h (-s)` over the positive half-line.
-/
private lemma integral_eq_integral_Ioi {h : ℝ → ℝ} (hh : Integrable h) :
    ∫ s, h s = ∫ s in Ioi 0, (h s + h (-s)) := by
  rw [integral_add hh.integrableOn hh.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero,
    add_comm, intervalIntegral.integral_Iic_add_Ioi hh.integrableOn hh.integrableOn]

/-- The real part of the plasma dispersion function slightly above the real axis. -/
private lemma re_plasmaDispersion_add (x : ℝ) {y : ℝ} (hy : 0 < y) :
    √π * (plasmaDispersion (x + y * I)).re =
      ∫ s in Ioi 0, s ^ 2 / (s ^ 2 + y ^ 2) * oddGaussian x s := by
  have hz : 0 < (x + y * I : ℂ).im := by simpa using hy
  have hi := ((integrable_gaussian_div_sub hz).comp_add_left x)
  have h1 : √π * (plasmaDispersion (x + y * I)).re =
      ∫ s : ℝ, (exp (-((x + s : ℝ) : ℂ) ^ 2) / (((x + s : ℝ) : ℂ) - (x + y * I))).re := by
    rw [plasmaDispersion_eq_integral hz, ← ofReal_inv, re_ofReal_mul,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr Real.pi_pos).ne',
      ← integral_add_left_eq_self (fun t : ℝ => exp (-(t : ℂ) ^ 2) / (t - (x + y * I))) x]
    exact (reCLM.integral_comp_comm hi).symm
  have hre (s : ℝ) : (exp (-((x + s : ℝ) : ℂ) ^ 2) / (((x + s : ℝ) : ℂ) - (x + y * I))).re =
      Real.exp (-(x + s) ^ 2) * s / (s ^ 2 + y ^ 2) := by
    have h2 : exp (-((x + s : ℝ) : ℂ) ^ 2) = (Real.exp (-(x + s) ^ 2) : ℂ) := by push_cast; rfl
    have h3 : ((x + s : ℝ) : ℂ) - (x + y * I) = s - y * I := by push_cast; ring
    have h4 : normSq (s - y * I : ℂ) = s ^ 2 + y ^ 2 := by simp [normSq_apply]; ring
    rw [h2, h3, div_re, h4, ofReal_re, ofReal_im]
    simp
  have hir : Integrable fun s : ℝ => Real.exp (-(x + s) ^ 2) * s / (s ^ 2 + y ^ 2) := by
    exact hi.re.congr (Eventually.of_forall hre)
  rw [h1]
  simp only [hre]
  rw [integral_eq_integral_Ioi hir]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  simp only [oddGaussian, neg_sq, ← sub_eq_add_neg]
  field_simp
  ring

/-- The real part of the plasma dispersion function on the real axis, as the limit from the upper
half-plane. -/
private lemma re_plasmaDispersion_ofReal (x : ℝ) :
    √π * (plasmaDispersion x).re = ∫ s in Ioi 0, oddGaussian x s := by
  have hg := integrableOn_oddGaussian x
  have h1 : Tendsto (fun y : ℝ => √π * (plasmaDispersion (x + y * I)).re) (𝓝[>] 0)
      (𝓝 (√π * (plasmaDispersion x).re)) := by
    have hc : Continuous fun y : ℝ => √π * (plasmaDispersion (x + y * I)).re := by
      have := differentiable_plasmaDispersion.continuous
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun y : ℝ => ∫ s in Ioi 0, s ^ 2 / (s ^ 2 + y ^ 2) * oddGaussian x s)
      (𝓝[>] 0) (𝓝 (∫ s in Ioi 0, oddGaussian x s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖oddGaussian x s‖)
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_) hg.norm ?_
    · exact (by fun_prop : Measurable fun s : ℝ => s ^ 2 / (s ^ 2 + y ^ 2)).aestronglyMeasurable
        |>.mul hg.aestronglyMeasurable
    · filter_upwards with s
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg y)) (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : (0 : ℝ) < s := hs
      have hc : ContinuousAt (fun y : ℝ => s ^ 2 / (s ^ 2 + y ^ 2) * oddGaussian x s) 0 :=
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).mul continuousAt_const
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_pow two_ne_zero, add_zero, div_self (by positivity), one_mul] at h
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact re_plasmaDispersion_add x hy

/-- The integral of `exp (-t²) / (t - x)` without the interval of length `2 ε` around `x`, after the
combination of the values at `x + s` and `x - s`. -/
private lemma integral_gaussian_div_sub_truncated (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in {t | ε < |t - x|}, Real.exp (-t ^ 2) / (t - x) =
      ∫ s in Ioi 0, (Ioi ε).indicator (oddGaussian x) s := by
  have hS : MeasurableSet {s : ℝ | ε < |s|} := measurableSet_lt measurable_const (by fun_prop)
  have hS' : MeasurableSet {t : ℝ | ε < |t - x|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hi : Integrable ({s : ℝ | ε < |s|}.indicator fun s => Real.exp (-(x + s) ^ 2) / s) := by
    refine ((integrable_shift x).const_mul ε⁻¹).mono'
      (((by fun_prop : Measurable fun s : ℝ => Real.exp (-(x + s) ^ 2) / s).indicator
        hS).aestronglyMeasurable) (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ {s : ℝ | ε < |s|}
    · rw [indicator_of_mem hs, norm_div, Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (le_of_lt hs)) (Real.exp_pos _).le
    · rw [indicator_of_notMem hs, norm_zero]
      positivity
  rw [← integral_indicator hS', ← integral_add_left_eq_self _ x]
  have hfun : (fun s => {t | ε < |t - x|}.indicator (fun t => Real.exp (-t ^ 2) / (t - x))
      (x + s)) = {s : ℝ | ε < |s|}.indicator fun s => Real.exp (-(x + s) ^ 2) / s := by
    funext s
    simp [indicator]
  rw [hfun, integral_eq_integral_Ioi hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  by_cases h : ε < s
  · simp [indicator, abs_of_pos hs', h, oddGaussian, sub_div, div_neg, ← sub_eq_add_neg]
  · simp [indicator, abs_of_pos hs', h]

/-- The principal value of the integral of `exp (-t²) / (t - x)` is the real part of the plasma
dispersion function at `x`, multiplied by `√π`. -/
lemma tendsto_principalValue_gaussian (x : ℝ) :
    Tendsto (fun ε => ∫ t in {t | ε < |t - x|}, Real.exp (-t ^ 2) / (t - x)) (𝓝[>] 0)
      (𝓝 (√π * (plasmaDispersion x).re)) := by
  have hg := integrableOn_oddGaussian x
  rw [re_plasmaDispersion_ofReal]
  refine Tendsto.congr' (f₁ := fun ε => ∫ s in Ioi 0, (Ioi ε).indicator (oddGaussian x) s) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_gaussian_div_sub_truncated x hε).symm
  · refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖oddGaussian x s‖)
      (Eventually.of_forall fun ε => hg.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun ε => Eventually.of_forall fun s =>
        norm_indicator_le_norm_self _ _) hg.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (0 : ℝ) < s := hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hs')] with ε hε
    rw [indicator_of_mem (mem_Ioi.mpr hε)]
