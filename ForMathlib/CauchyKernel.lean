/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# Integrals of products of Cauchy kernels

Integrals over the real line of two simple poles.

## i. Overview

For complex numbers `a` and `b` outside the real line the integral over the real line of
`1 / ((v - a) (v - b))` is zero if `a` and `b` are on the same side, and `2 π i / (a - b)` if `a` is
in the upper and `b` in the lower half-plane. The same is true with `(v - b) ^ 2` and `(a - b) ^ 2`
in place of `v - b` and `a - b`.

## ii. Key results

- `integral_inv_sub_mul_inv_sub` : The integral for opposite sides.
- `integral_inv_sub_mul_inv_sub_sq` : The integral with a double pole, for opposite sides.
- `integral_inv_sub_mul_inv_sub_sq_eq_zero` : The integral with a double pole, for the same side.

## iii. Table of contents

- A. Products of two kernels

## iv. References

* None.
-/

public section

open Complex MeasureTheory Filter Topology

/-!

## A. Products of two kernels

-/

/-- A real number is different from a complex number with nonzero imaginary part. -/
private lemma ofReal_sub_ne_zero {a : ℂ} (ha : a.im ≠ 0) (v : ℝ) : (v : ℂ) - a ≠ 0 := fun h =>
  ha (by simpa using congrArg im h)

/-- The square of `1 / |v - a|` is at most a multiple of `1 / (1 + v²)` if `a` is not real. -/
private lemma norm_inv_sub_le {a : ℂ} (ha : a.im ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ‖((v : ℂ) - a)⁻¹‖ ^ 2 ≤ C * (1 + v ^ 2)⁻¹ := by
  have ha2 : 0 < a.im ^ 2 := by positivity
  refine ⟨2 + (1 + 2 * a.re ^ 2) / a.im ^ 2, by positivity, fun v => ?_⟩
  have h : ‖(v : ℂ) - a‖ ^ 2 = (v - a.re) ^ 2 + a.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, mul_neg, neg_mul, neg_neg]
    ring
  rw [norm_inv, inv_pow, h, ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity),
    inv_div, div_le_iff₀ (by positivity)]
  have h1 : (1 + 2 * a.re ^ 2) / a.im ^ 2 * a.im ^ 2 = 1 + 2 * a.re ^ 2 :=
    div_mul_cancel₀ _ ha2.ne'
  have h2 : 0 ≤ (1 + 2 * a.re ^ 2) / a.im ^ 2 := by positivity
  nlinarith [sq_nonneg (v - 2 * a.re), mul_nonneg h2 (sq_nonneg (v - a.re))]

/-- The function `1 / (v - a)` is continuous on the real line if `a` is not real. -/
private lemma continuous_inv_sub {a : ℂ} (ha : a.im ≠ 0) :
    Continuous fun v : ℝ => ((v : ℂ) - a)⁻¹ :=
  Continuous.inv₀ (by fun_prop) (ofReal_sub_ne_zero ha)

/-- The product of two Cauchy kernels is integrable. -/
lemma integrable_inv_sub_mul_inv_sub {a b : ℂ} (ha : a.im ≠ 0) (hb : b.im ≠ 0) :
    Integrable fun v : ℝ => ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ := by
  obtain ⟨C, _, hC⟩ := norm_inv_sub_le ha
  obtain ⟨D, _, hD⟩ := norm_inv_sub_le hb
  refine (integrable_inv_one_add_sq.const_mul (C + D)).mono'
    ((continuous_inv_sub ha).mul (continuous_inv_sub hb)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul]
  nlinarith [hC v, hD v, sq_nonneg (‖((v : ℂ) - a)⁻¹‖ - ‖((v : ℂ) - b)⁻¹‖),
    sq_nonneg ‖((v : ℂ) - a)⁻¹‖, sq_nonneg ‖((v : ℂ) - b)⁻¹‖]

/-- The product of a Cauchy kernel and the square of a Cauchy kernel is integrable. -/
lemma integrable_inv_sub_mul_inv_sub_sq {a b : ℂ} (ha : a.im ≠ 0) (hb : b.im ≠ 0) :
    Integrable fun v : ℝ => ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ ^ 2 := by
  have h := (integrable_inv_sub_mul_inv_sub ha hb).mul_bdd (c := |b.im|⁻¹)
    (continuous_inv_sub hb).aestronglyMeasurable (Eventually.of_forall fun v => by
      have h := abs_im_le_norm ((v : ℂ) - b)
      rw [sub_im, ofReal_im, zero_sub, abs_neg] at h
      rw [norm_inv]
      exact inv_anti₀ (abs_pos.mpr hb) h)
  refine h.congr (Eventually.of_forall fun v => ?_)
  ring

/-- A branch of the logarithm of `v - a` along the real line. -/
private lemma hasDerivAt_log_mul_sub {a c : ℂ} (hc : 0 < (c * -a).re) (hcre : c.re = 0) (v : ℝ) :
    HasDerivAt (fun v : ℝ => log (c * (v - a))) ((v : ℂ) - a)⁻¹ v := by
  have hre : 0 < (c * (v - a)).re := by
    rw [sub_eq_add_neg, mul_add, add_re, re_mul_ofReal, hcre, zero_mul, zero_add]
    exact hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h : HasDerivAt (fun v : ℝ => c * ((v : ℂ) - a)) (c * 1) v :=
    ((hasDerivAt_id v).ofReal_comp.sub_const a).const_mul c
  refine (h.clog_real (Or.inl hre)).congr_deriv ?_
  rw [mul_one, div_mul_eq_div_div, div_self hc0, one_div]

/-- For large `r` the difference of `log (c (r - a))` and `log r` tends to `log c`, for `c` away
from the negative real axis. -/
private lemma tendsto_log_mul_sub (a : ℂ) {c : ℂ} (hc : c ∈ slitPlane) :
    Tendsto (fun r : ℝ => log (c * (r - a)) - Real.log r) atTop (𝓝 (log c)) := by
  have h1 : Tendsto (fun r : ℝ => c * (1 - a * ((r⁻¹ : ℝ) : ℂ))) atTop (𝓝 c) := by
    have h := (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa using ((h.const_mul a).const_sub 1).const_mul c
  refine (h1.clog hc).congr' ?_
  filter_upwards [eventually_gt_atTop 0, h1.eventually_ne (slitPlane_ne_zero hc)] with r hr hne
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have h : c * (r - a) = r * (c * (1 - a * ((r⁻¹ : ℝ) : ℂ))) := by
    push_cast
    field_simp
  rw [h, log_ofReal_mul hr hne, add_sub_cancel_left]

/-- The integral of the difference of two Cauchy kernels on opposite sides of the real line. -/
private lemma integral_sub_inv_sub {a b : ℂ} (ha : 0 < a.im) (hb : b.im < 0) :
    ∫ v : ℝ, (((v : ℂ) - a)⁻¹ - ((v : ℂ) - b)⁻¹) = 2 * Real.pi * I := by
  have hint : Integrable fun v : ℝ => ((v : ℂ) - a)⁻¹ - ((v : ℂ) - b)⁻¹ := by
    refine ((integrable_inv_sub_mul_inv_sub ha.ne' hb.ne).const_mul (a - b)).congr
      (Eventually.of_forall fun v => ?_)
    have h1 := ofReal_sub_ne_zero ha.ne' v
    have h2 := ofReal_sub_ne_zero hb.ne v
    field_simp
    ring
  have hd (v : ℝ) := (hasDerivAt_log_mul_sub (a := a) (c := I) (by simpa using ha) I_re v).fun_sub
    (hasDerivAt_log_mul_sub (a := b) (c := -I) (by simpa using hb) (by simp) v)
  have hIs : I ∈ slitPlane := Or.inr (by simp)
  have hIs' : -I ∈ slitPlane := Or.inr (by simp)
  have htop : Tendsto (fun v : ℝ => log (I * (v - a)) - log (-I * (v - b))) atTop
      (𝓝 (Real.pi * I)) := by
    have h := (tendsto_log_mul_sub a hIs).sub (tendsto_log_mul_sub b hIs')
    rw [log_I, log_neg_I] at h
    have he : Real.pi / 2 * I - -(Real.pi / 2) * I = Real.pi * I := by ring
    rw [he] at h
    exact h.congr fun v => by ring
  have hbot : Tendsto (fun v : ℝ => log (I * (v - a)) - log (-I * (v - b))) atBot
      (𝓝 (-(Real.pi * I))) := by
    have h := ((tendsto_log_mul_sub (-a) hIs').sub (tendsto_log_mul_sub (-b) hIs)).comp
      tendsto_neg_atBot_atTop
    rw [log_I, log_neg_I] at h
    have he : -(Real.pi / 2) * I - Real.pi / 2 * I = -(Real.pi * I) := by ring
    rw [he] at h
    refine h.congr fun v => ?_
    have h1 : -I * (((-v : ℝ) : ℂ) - -a) = I * (v - a) := by push_cast; ring
    have h2 : I * (((-v : ℝ) : ℂ) - -b) = -I * (v - b) := by push_cast; ring
    simp only [Function.comp_apply, h1, h2]
    ring
  rw [integral_of_hasDerivAt_of_tendsto hd hint hbot htop]
  ring

/-- The integral of the product of two Cauchy kernels on opposite sides of the real line. -/
lemma integral_inv_sub_mul_inv_sub {a b : ℂ} (ha : 0 < a.im) (hb : b.im < 0) :
    ∫ v : ℝ, ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ = 2 * Real.pi * I / (a - b) := by
  have hab : a - b ≠ 0 := fun h => by
    have := congrArg im h
    rw [sub_im, zero_im] at this
    linarith
  rw [eq_div_iff hab, ← integral_sub_inv_sub ha hb, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h1 := ofReal_sub_ne_zero ha.ne' v
  have h2 := ofReal_sub_ne_zero hb.ne v
  field_simp
  ring

/-- The function `1 / (v - b)` tends to zero at both ends of the real line. -/
private lemma tendsto_inv_sub (b : ℂ) :
    Tendsto (fun v : ℝ => ((v : ℂ) - b)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun v : ℝ => ((v : ℂ) - b)⁻¹) atBot (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => (z - b)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded b)
  constructor
  · exact h.comp (tendsto_norm_atTop_iff_cobounded.mp (by
      simpa using tendsto_abs_atTop_atTop))
  · exact h.comp (tendsto_norm_atTop_iff_cobounded.mp (by
      simpa using tendsto_abs_atBot_atTop))

/-- The derivative of `1 / (v - b)` along the real line is `-1 / (v - b)²`. -/
private lemma hasDerivAt_inv_sub {b : ℂ} (hb : b.im ≠ 0) (v : ℝ) :
    HasDerivAt (fun v : ℝ => ((v : ℂ) - b)⁻¹) (-((v : ℂ) - b)⁻¹ ^ 2) v := by
  have h : HasDerivAt (fun v : ℝ => (v : ℂ) - b) 1 v := (hasDerivAt_id v).ofReal_comp.sub_const b
  refine (h.fun_inv (ofReal_sub_ne_zero hb v)).congr_deriv ?_
  rw [inv_pow, neg_div, one_div]

/-- The integral of the square of a Cauchy kernel is zero. -/
lemma integral_inv_sub_sq {b : ℂ} (hb : b.im ≠ 0) : ∫ v : ℝ, ((v : ℂ) - b)⁻¹ ^ 2 = 0 := by
  have hi : Integrable fun v : ℝ => ((v : ℂ) - b)⁻¹ ^ 2 := by
    simpa only [sq] using integrable_inv_sub_mul_inv_sub hb hb
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_inv_sub hb) hi.neg (tendsto_inv_sub b).2
    (tendsto_inv_sub b).1
  rwa [integral_neg, sub_zero, neg_eq_zero] at h

/-- The integral with a double pole at `b` is equal to the integral with two simple poles, divided
by `a - b`. -/
private lemma integral_double_pole {a b : ℂ} (ha : a.im ≠ 0) (hb : b.im ≠ 0) (hab : a ≠ b) :
    ∫ v : ℝ, ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ ^ 2 =
      (∫ v : ℝ, ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹) / (a - b) := by
  have hi : Integrable fun v : ℝ => ((v : ℂ) - b)⁻¹ ^ 2 := by
    simpa only [sq] using integrable_inv_sub_mul_inv_sub hb hb
  have h0 : ∫ v : ℝ, (((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ - ((v : ℂ) - b)⁻¹ ^ 2) =
      ∫ v : ℝ, ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ := by
    rw [integral_sub (integrable_inv_sub_mul_inv_sub ha hb) hi, integral_inv_sub_sq hb, sub_zero]
  rw [eq_div_iff (sub_ne_zero.mpr hab), ← h0, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h1 := ofReal_sub_ne_zero ha v
  have h2 := ofReal_sub_ne_zero hb v
  field_simp
  ring

/-- The integral of the product of a Cauchy kernel and the square of a Cauchy kernel on opposite
sides of the real line. -/
lemma integral_inv_sub_mul_inv_sub_sq {a b : ℂ} (ha : 0 < a.im) (hb : b.im < 0) :
    ∫ v : ℝ, ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ ^ 2 = 2 * Real.pi * I / (a - b) ^ 2 := by
  have hab : a ≠ b := fun h => by
    rw [h] at ha
    exact ha.not_gt hb
  rw [integral_double_pole ha.ne' hb.ne hab, integral_inv_sub_mul_inv_sub ha hb, div_div, sq]

/-- The integral of the product of a Cauchy kernel and the square of a Cauchy kernel on the same
side of the real line is zero. -/
lemma integral_inv_sub_mul_inv_sub_sq_eq_zero {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    ∫ v : ℝ, ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ ^ 2 = 0 := by
  rcases eq_or_ne a b with rfl | hab
  · have hi := integrable_inv_sub_mul_inv_sub_sq ha.ne' ha.ne'
    have hd (v : ℝ) : HasDerivAt (fun v : ℝ => ((v : ℂ) - a)⁻¹ ^ 2)
        (-2 * (((v : ℂ) - a)⁻¹ * ((v : ℂ) - a)⁻¹ ^ 2)) v := by
      refine ((hasDerivAt_inv_sub ha.ne' v).fun_pow 2).congr_deriv ?_
      push_cast
      ring
    have h := integral_of_hasDerivAt_of_tendsto hd (hi.const_mul (-2))
      ((tendsto_inv_sub a).2.pow 2) ((tendsto_inv_sub a).1.pow 2)
    rw [integral_const_mul, sub_self, mul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  · -- The Cauchy integral formula for both poles on one side follows from a third point.
    have hc : (-I : ℂ).im < 0 := by simp
    have h1 := integral_sub_inv_sub ha hc
    have h2 := integral_sub_inv_sub hb hc
    have hdiff : ∫ v : ℝ, ((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹ = 0 := by
      have hi {c : ℂ} (hc' : 0 < c.im) :
          Integrable fun v : ℝ => ((v : ℂ) - c)⁻¹ - ((v : ℂ) - -I)⁻¹ := by
        refine ((integrable_inv_sub_mul_inv_sub hc'.ne' hc.ne).const_mul (c - -I)).congr
          (Eventually.of_forall fun v => ?_)
        have h1 := ofReal_sub_ne_zero hc'.ne' v
        have h2 := ofReal_sub_ne_zero hc.ne v
        field_simp
        ring
      have h3 := integral_sub (hi ha) (hi hb)
      rw [h1, h2, sub_self] at h3
      have h4 : ∫ v : ℝ, (a - b) * (((v : ℂ) - a)⁻¹ * ((v : ℂ) - b)⁻¹) = 0 := by
        rw [← h3]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        have h1 := ofReal_sub_ne_zero ha.ne' v
        have h2 := ofReal_sub_ne_zero hb.ne' v
        simp only [sub_sub_sub_cancel_right]
        field_simp
        ring
      rw [integral_const_mul, mul_eq_zero] at h4
      exact h4.resolve_left (sub_ne_zero.mpr hab)
    rw [integral_double_pole ha.ne' hb.ne' hab, hdiff, zero_div]
