/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
/-!

# The Abel transform

The inversion of the integral with the kernel `1 / √(x - t)`.

## i. Overview

The Abel transform of a function `g` is `x ↦ ∫ t in 0..x, g t / √(x - t)`. Applied twice it gives
`π` times the integral of `g`. Hence the derivative of the Abel transform of the Abel transform of
a continuous function `g` is `π g`, and `g` is determined by its Abel transform.

Some transforms are calculated: those of constants, of the square root and of `arctan √(t / c)`.

## ii. Key results

- `abelTransform_abelTransform` : The Abel transform applied twice.
- `hasDerivAt_abelTransform_abelTransform` : The inversion formula.
- `eq_of_abelTransform_eq` : A continuous function is determined by its Abel transform.
- `abelTransform_sqrt`, `abelTransform_arctan` : examples.

## iii. Table of contents

- A. The transform and its inversion
- B. Examples

## iv. References

* None.
-/

public section

open MeasureTheory Set

/-!

## A. The transform and its inversion

-/

/-- The Abel transform `∫ t in 0..x, g t / √(x - t)` of `g`. -/
noncomputable def abelTransform (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, g t / √(x - t)

/-- The Abel transform as an integral. -/
lemma abelTransform_def (g : ℝ → ℝ) (x : ℝ) :
    abelTransform g x = ∫ t in 0..x, g t / √(x - t) := (rfl)

/-- The derivative of `arcsin ((2 s - a - b) / (b - a))` is `1 / (√(b - s) √(s - a))` for
`a < s < b`. -/
private lemma hasDerivAt_arcsin_affine {a b s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun s => Real.arcsin ((2 * s - a - b) / (b - a)))
      (1 / (√(b - s) * √(s - a))) s := by
  have h1 : 0 < b - s := sub_pos.mpr hs.2
  have h2 : 0 < s - a := sub_pos.mpr hs.1
  have hab : 0 < b - a := by linarith
  set u := (2 * s - a - b) / (b - a) with hu
  have hsq : 1 - u ^ 2 = (2 * (√(b - s) * √(s - a)) / (b - a)) ^ 2 := by
    have h : (2 * (√(b - s) * √(s - a)) / (b - a)) ^ 2 =
        2 ^ 2 * ((b - s) * (s - a)) / (b - a) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    rw [h, hu]
    field_simp
    ring
  have hlt : u ^ 2 < 1 := by
    have : 0 < (2 * (√(b - s) * √(s - a)) / (b - a)) ^ 2 := by positivity
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one u).mp hlt)
  have hd : HasDerivAt (fun s => (2 * s - a - b) / (b - a)) (2 / (b - a)) s := by
    simpa using ((((hasDerivAt_id s).const_mul 2).sub_const a).sub_const b).div_const (b - a)
  refine ((Real.hasDerivAt_arcsin hl.ne' hr.ne).comp s hd).congr_deriv ?_
  rw [hsq, Real.sqrt_sq (by positivity)]
  field_simp

/-- The function `1 / √((b - s) (s - a))` is integrable, and its integral from `a` to `b` is
`π`. -/
lemma integral_one_div_sqrt_mul_sqrt {a b : ℝ} (hab : a < b) :
    IntervalIntegrable (fun s => 1 / (√(b - s) * √(s - a))) volume a b ∧
      ∫ s in a..b, 1 / (√(b - s) * √(s - a)) = Real.pi := by
  have hc : ContinuousOn (fun s => Real.arcsin ((2 * s - a - b) / (b - a))) (Icc a b) :=
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn
  have hi : IntervalIntegrable (fun s => 1 / (√(b - s) * √(s - a))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hc (fun s hs => hasDerivAt_arcsin_affine hs)
        fun s _ => by positivity)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc
    (fun s hs => hasDerivAt_arcsin_affine hs) hi]
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [show 2 * b - a - b = b - a by ring, show 2 * a - a - b = -(b - a) by ring, div_self h,
    neg_div, div_self h, Real.arcsin_neg, Real.arcsin_one]
  ring

/-- For `0 < t < x` the function `g t / (√(s - t) √(x - s))` of `s` is integrable on `(0, x]` with
the integral `π g t`. The real square root of a negative number is zero, so only `s > t`
contributes. -/
private lemma setIntegral_kernel {g : ℝ → ℝ} {x t : ℝ} (ht : t ∈ Ioo 0 x) :
    IntegrableOn (fun s => g t / √(s - t) / √(x - s)) (Ioc 0 x) ∧
      ∫ s in Ioc 0 x, g t / √(s - t) / √(x - s) = Real.pi * g t := by
  obtain ⟨hi, hI⟩ := integral_one_div_sqrt_mul_sqrt ht.2
  have hfun : (fun s => g t / √(s - t) / √(x - s)) =
      fun s => g t * (1 / (√(x - s) * √(s - t))) := by
    funext s
    rw [div_div, mul_one_div, mul_comm √(s - t)]
  have hzero : ∀ s ∈ Ioc 0 x \ Ioc t x, g t * (1 / (√(x - s) * √(s - t))) = 0 := fun s hs => by
    have hle : s - t ≤ 0 := sub_nonpos.mpr (not_lt.mp fun h => hs.2 ⟨h, hs.1.2⟩)
    rw [Real.sqrt_eq_zero_of_nonpos hle]
    simp
  have hsub : Ioc t x ⊆ Ioc 0 x := Ioc_subset_Ioc_left ht.1.le
  rw [hfun]
  constructor
  · have h : IntegrableOn (fun s => g t * (1 / (√(x - s) * √(s - t)))) (Ioc t x) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mp hi).const_mul (g t)
    exact h.of_forall_sdiff_eq_zero measurableSet_Ioc hzero
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub hzero,
      integral_const_mul, ← intervalIntegral.integral_of_le ht.2.le, hI, mul_comm]

/-- The Abel transform applied twice is `π` times the integral. -/
lemma abelTransform_abelTransform {g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hg : IntervalIntegrable g volume 0 x) :
    abelTransform (abelTransform g) x = Real.pi * ∫ t in 0..x, g t := by
  have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hg
  have hIoo : ∀ᵐ t ∂volume.restrict (Ioc 0 x), t ∈ Ioo 0 x := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hm : AEStronglyMeasurable (Function.uncurry fun s t => g t / √(s - t) / √(x - s))
      ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2)
        ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))) :=
      hg'.aestronglyMeasurable.comp_snd
    have h2 : Measurable fun p : ℝ × ℝ => (√(p.1 - p.2))⁻¹ * (√(x - p.1))⁻¹ := by fun_prop
    refine (h1.mul h2.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply, Function.uncurry, div_eq_mul_inv, mul_assoc]
  have hint : Integrable (Function.uncurry fun s t => g t / √(s - t) / √(x - s))
      ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))) := by
    refine (integrable_prod_iff' hm).mpr ⟨hIoo.mono fun t ht => (setIntegral_kernel ht).1, ?_⟩
    refine (hg'.norm.const_mul Real.pi).congr (hIoo.mono fun t ht => ?_)
    have h := (setIntegral_kernel (g := fun t => ‖g t‖) ht).2
    simp only [Function.uncurry, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h.symm
  have hinner : ∀ s ∈ Ioc 0 x, ∫ t in Ioc 0 x, g t / √(s - t) / √(x - s) =
      abelTransform g s / √(x - s) := fun s hs => by
    rw [integral_div, abelTransform, intervalIntegral.integral_of_le hs.1.le]
    congr 1
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hs.2) fun t ht => ?_
    have hle : s - t ≤ 0 := sub_nonpos.mpr (not_le.mp fun h => ht.2 ⟨ht.1.1, h⟩).le
    rw [Real.sqrt_eq_zero_of_nonpos hle, div_zero]
  rw [abelTransform, intervalIntegral.integral_of_le hx,
    ← setIntegral_congr_fun measurableSet_Ioc hinner, integral_integral_swap hint,
    intervalIntegral.integral_of_le hx, ← integral_const_mul]
  exact integral_congr_ae (hIoo.mono fun t ht => (setIntegral_kernel ht).2)

/-- The inversion formula for the Abel transform `f` of a continuous function `g`. The derivative
of the Abel transform of `f` is `π g`. -/
lemma hasDerivAt_abelTransform_abelTransform {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ}
    (hx : 0 < x) : HasDerivAt (abelTransform (abelTransform g)) (Real.pi * g x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_mul Real.pi
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact abelTransform_abelTransform hy.le (hg.intervalIntegrable 0 y)

/-- The Abel transform at `x` depends only on the values of the function between `0` and `x`. -/
lemma abelTransform_congr {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ t ∈ Ioc 0 x, f t = g t) :
    abelTransform f x = abelTransform g x := by
  rw [abelTransform, abelTransform, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hx]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [h t ht]

/-- Continuous functions with the same Abel transform on `(0, c)` are equal there. -/
lemma eq_of_abelTransform_eq {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) {c : ℝ}
    (h : ∀ x ∈ Ioo 0 c, abelTransform g₁ x = abelTransform g₂ x) {x : ℝ} (hx : x ∈ Ioo 0 c) :
    g₁ x = g₂ x := by
  have hd := (hasDerivAt_abelTransform_abelTransform h₂ hx.1).congr_of_eventuallyEq
    (f₁ := abelTransform (abelTransform g₁)) (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact abelTransform_congr hy.1.le fun t ht => h t ⟨ht.1, ht.2.trans_lt hy.2⟩)
  exact mul_left_cancel₀ Real.pi_ne_zero
    ((hasDerivAt_abelTransform_abelTransform h₁ hx.1).unique hd)

/-!

## B. Examples

-/

/-- The function `1 / √(x - t)` is integrable on `[0, x]` with the integral `2 √x`. -/
private lemma integral_one_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t => 1 / √(x - t)) volume 0 x ∧
      ∫ t in 0..x, 1 / √(x - t) = 2 * √x := by
  have hc : ContinuousOn (fun t => -(2 * √(x - t))) (Icc 0 x) := by fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt (fun t => -(2 * √(x - t))) (1 / √(x - t)) t := by
    have h0 : 0 < x - t := sub_pos.mpr ht.2
    refine (((((hasDerivAt_id t).const_sub x).sqrt h0.ne').const_mul 2).neg).congr_deriv ?_
    simp only [id]
    field_simp
  have hi : IntervalIntegrable (fun t => 1 / √(x - t)) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t _ => by positivity)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hc hd hi]
  simp

/-- The integrand of the Abel transform of a continuous function is integrable. -/
lemma intervalIntegrable_div_sqrt_sub {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t => g t / √(x - t)) volume 0 x := by
  simpa only [mul_one_div] using
    (integral_one_div_sqrt hx).1.continuousOn_mul hg.continuousOn

/-- The Abel transform of a constant. -/
lemma abelTransform_const (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    abelTransform (fun _ => c) x = 2 * c * √x := by
  have h := (integral_one_div_sqrt hx).2
  simp only [abelTransform, div_eq_mul_one_div c]
  rw [intervalIntegral.integral_const_mul, h]
  ring

/-- The Abel transform is additive on continuous functions. -/
lemma abelTransform_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {x : ℝ}
    (hx : 0 ≤ x) :
    abelTransform (fun t => f t + g t) x = abelTransform f x + abelTransform g x := by
  simp only [abelTransform, add_div]
  exact intervalIntegral.integral_add (intervalIntegrable_div_sqrt_sub hf hx)
    (intervalIntegrable_div_sqrt_sub hg hx)

/-- The Abel transform of a multiple of a function. -/
lemma abelTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    abelTransform (fun t => c * f t) x = c * abelTransform f x := by
  simp only [abelTransform, mul_div_assoc]
  exact intervalIntegral.integral_const_mul _ _

/-- The Abel transform of the square root. -/
lemma abelTransform_sqrt {x : ℝ} (hx : 0 ≤ x) :
    abelTransform (fun t => √t) x = Real.pi / 2 * x := by
  have h1 : abelTransform (fun t => √t) x = abelTransform (abelTransform fun _ => 1 / 2) x :=
    abelTransform_congr hx fun t ht => by
      rw [abelTransform_const _ ht.1.le]
      ring
  rw [h1, abelTransform_abelTransform hx intervalIntegrable_const]
  simp only [one_div, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The Abel transform of `1 / √(c + t)` is `2 arctan √(x / c)`. -/
private lemma abelTransform_one_div_sqrt_add {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    abelTransform (fun t => 1 / √(c + t)) x = 2 * Real.arctan √(x / c) := by
  have hcont : ContinuousOn (fun t => -(2 * Real.arctan √((x - t) / (c + t)))) (Icc 0 x) := by
    refine ((Real.continuous_arctan.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_))).const_smul (2 : ℝ)).neg
    linarith [ht.1]
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt
      (fun t => -(2 * Real.arctan √((x - t) / (c + t)))) (1 / √(c + t) / √(x - t)) t := by
    have h1 : 0 < x - t := sub_pos.mpr ht.2
    have h2 : 0 < c + t := by linarith [ht.1]
    have hq : HasDerivAt (fun t => (x - t) / (c + t))
        ((-1 * (c + t) - (x - t) * 1) / (c + t) ^ 2) t :=
      ((hasDerivAt_id t).const_sub x).fun_div ((hasDerivAt_id t).const_add c) h2.ne'
    refine ((((hq.sqrt (div_pos h1 h2).ne').arctan).const_mul 2).neg).congr_deriv ?_
    have hs1 := Real.sq_sqrt h1.le
    have hs2 := Real.sq_sqrt h2.le
    rw [Real.sq_sqrt (div_pos h1 h2).le, Real.sqrt_div h1.le]
    have e1 : x - t = √(x - t) ^ 2 := hs1.symm
    have e2 : c + t = √(c + t) ^ 2 := hs2.symm
    have p1 : 0 < √(x - t) := Real.sqrt_pos.mpr h1
    have p2 : 0 < √(c + t) := Real.sqrt_pos.mpr h2
    have hsum : 1 + (x - t) / (c + t) = (c + x) / (c + t) := by
      field_simp
      ring
    have hcx : 0 < c + x := by linarith
    rw [hsum]
    field_simp
    rw [hs2]
    ring
  have hi : IntervalIntegrable (fun t => 1 / √(c + t) / √(x - t)) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hd fun t _ => by positivity)
  rw [abelTransform, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hd hi]
  simp

/-- The Abel transform of `arctan √(t / c)`. -/
lemma abelTransform_arctan {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    abelTransform (fun t => Real.arctan √(t / c)) x = Real.pi * (√(c + x) - √c) := by
  have h1 : abelTransform (fun t => Real.arctan √(t / c)) x =
      abelTransform (fun t => 1 / 2 * abelTransform (fun t => 1 / √(c + t)) t) x :=
    abelTransform_congr hx fun t ht => by
      rw [abelTransform_one_div_sqrt_add hc ht.1.le]
      ring
  have hcont : ContinuousOn (fun t => 1 / √(c + t)) (uIcc 0 x) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    exact (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
  have hd (t : ℝ) (ht : t ∈ uIcc 0 x) : HasDerivAt (fun t => 2 * √(c + t)) (1 / √(c + t)) t := by
    rw [uIcc_of_le hx] at ht
    have h2 : 0 < c + t := by linarith [ht.1]
    refine ((((hasDerivAt_id t).const_add c).sqrt h2.ne').const_mul 2).congr_deriv ?_
    simp only [id]
    field_simp
  rw [h1, abelTransform_const_mul, abelTransform_abelTransform hx hcont.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable, add_zero]
  ring
