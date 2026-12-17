/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# Integrals with an inverse square root

The derivative of `∫ √(E - U x)` with respect to `E`.

## i. Overview

For a function `U` on a compact interval the integrals `∫ √(E - U x)` and `∫ 1 / √(E - U x)` are
functions of the number `E`. The square root of a negative number is zero, so only points with
`U x < E` contribute.

If every zero of `E - U` is simple, then the second integral converges, and it is twice the
derivative of the first with respect to `E`.

If `E` approaches a nondegenerate maximum of `U`, the second integral diverges logarithmically. This
is formulated for a function `V` on `[0, L]` with the minimum `V 0 = 0` and the second derivative
`k` there. The integral `∫ 1 / √(V y - ε)` divided by `log (1 / ε)` has the limit `1 / √(2 k)`.

## ii. Key results

- `integrableOn_inv_sqrt_abs_sub` : The integral converges if the zeros are simple.
- `hasDerivAt_setIntegral_sqrt_sub` : The derivative of the integral of the square root.
- `tendsto_setIntegral_inv_sqrt_div_log` : The logarithmic divergence at a minimum of `V`.
- `eventually_integrableOn_inv_sqrt_sub` : The integral converges for small `ε > 0`.
- `not_integrableOn_inv_sqrt` : The integral diverges for `ε = 0`.

## iii. Table of contents

- A. The integrals

## iv. References

* None.
-/

public section

open MeasureTheory Set Filter Topology

/-!

## A. The integrals

-/

/-- For real numbers `x ≠ 0` and `y` the square roots differ by at most `|y - x| / √|x|`. This holds
also for negative numbers, for which the square root is zero. -/
lemma abs_sqrt_sub_sqrt_le {x : ℝ} (hx : x ≠ 0) (y : ℝ) : |√y - √x| ≤ (√|x|)⁻¹ * |y - x| := by
  have hpos : 0 < √|x| := Real.sqrt_pos.mpr (abs_pos.mpr hx)
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  rcases hx.lt_or_gt with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h.le, sub_zero, abs_of_nonneg (Real.sqrt_nonneg y),
      abs_of_neg h]
    rcases le_or_gt y 0 with hy | hy
    · rw [Real.sqrt_eq_zero_of_nonpos hy, zero_mul]
      positivity
    · rw [abs_of_pos (by linarith)]
      nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt (neg_pos.mpr h).le, sq_nonneg (√y - √(-x))]
  · rw [abs_of_pos h]
    rcases le_or_gt y 0 with hy | hy
    · rw [Real.sqrt_eq_zero_of_nonpos hy, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg x),
        abs_of_nonpos (by linarith), Real.mul_self_sqrt h.le]
      linarith
    · have h1 : |y - x| = |√y - √x| * (√y + √x) := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg x)), ← abs_mul]
        congr 1
        linear_combination Real.sq_sqrt h.le - Real.sq_sqrt hy.le
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg y]) (abs_nonneg _)

/-- The function `1 / √|x|` is the sum of `x ^ (-1 / 2)` and `(-x) ^ (-1 / 2)`, since this real
power of a negative number is zero. -/
private lemma inv_sqrt_abs_eq (x : ℝ) :
    (√|x|)⁻¹ = x ^ (-(1 / 2) : ℝ) + (-x) ^ (-(1 / 2) : ℝ) := by
  have hpos {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2) : ℝ) = (√x)⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have hneg {x : ℝ} (hx : x < 0) : x ^ (-(1 / 2) : ℝ) = 0 := by
    have h1 : -(1 / 2) * Real.pi = -(Real.pi / 2) := by ring
    rw [Real.rpow_def_of_neg hx, h1, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [hneg h, hpos (neg_pos.mpr h), abs_of_neg h, zero_add]
  · rw [h, neg_zero, Real.zero_rpow (by norm_num), abs_zero, Real.sqrt_zero, inv_zero, add_zero]
  · rw [hpos h, hneg (neg_lt_zero.mpr h), abs_of_pos h, add_zero]

/-- The function `1 / √|x - a|` is integrable on bounded intervals. -/
lemma integrableOn_inv_sqrt_abs_sub_const (a c d : ℝ) :
    IntegrableOn (fun x => (√|x - a|)⁻¹) (Icc c d) := by
  rcases le_or_gt c d with hcd | hcd
  · have h1 (c d : ℝ) : IntervalIntegrable (fun x : ℝ => (√|x|)⁻¹) volume c d := by
      have h2 (c d : ℝ) : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume c d :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h3 : IntervalIntegrable (fun x : ℝ => (-x) ^ (-(1 / 2) : ℝ)) volume c d := by
        simpa using (IntervalIntegrable.iff_comp_neg).mp (h2 (-c) (-d))
      simp only [inv_sqrt_abs_eq]
      exact (h2 c d).add h3
    have h4 : IntervalIntegrable (fun x : ℝ => (√|x - a|)⁻¹) volume c d := by
      simpa using (h1 (c - a) (d - a)).comp_sub_right a
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mp h4
  · rw [Icc_eq_empty hcd.not_ge]
    exact integrableOn_empty

/-- If `U` is continuous and every solution of `U x = E` in a compact interval is a simple zero of
`E - U`, then the function `1 / √|E - U x|` is integrable on the interval. -/
lemma integrableOn_inv_sqrt_abs_sub {U : ℝ → ℝ} {c d E : ℝ} (hU : ContinuousOn U (Icc c d))
    (hzero : ∀ x ∈ Icc c d, U x = E → ∃ U', U' ≠ 0 ∧ HasDerivAt U U' x) :
    IntegrableOn (fun x => (√|E - U x|)⁻¹) (Icc c d) := by
  have hmeas : AEStronglyMeasurable (fun x => (√|E - U x|)⁻¹) (volume.restrict (Icc c d)) :=
    ((((continuousOn_const.sub hU).abs.sqrt).aemeasurable
      measurableSet_Icc).inv).aestronglyMeasurable
  refine LocallyIntegrableOn.integrableOn_isCompact (fun x hx => ?_) isCompact_Icc
  by_cases hE : U x = E
  · obtain ⟨U', hU', hd⟩ := hzero x hx hE
    have hev : ∀ᶠ y in 𝓝 x, |U'| / 2 * |y - x| ≤ |E - U y| := by
      have h1 := (hasDerivAt_iff_isLittleO.mp hd).def (half_pos (abs_pos.mpr hU'))
      filter_upwards [h1] with y hy
      rw [hE, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hy
      have h2 : |(y - x) * U'| ≤ |U y - E - (y - x) * U'| + |E - U y| := by
        have := abs_sub (U y - E) (U y - E - (y - x) * U')
        rw [sub_sub_cancel, abs_sub_comm (U y) E] at this
        linarith
      rw [abs_mul] at h2
      nlinarith
    obtain ⟨u, hu', huo, hxu⟩ := _root_.mem_nhds_iff.mp hev
    refine ⟨u ∩ Icc c d, inter_mem (mem_nhdsWithin_of_mem_nhds (huo.mem_nhds hxu))
      self_mem_nhdsWithin, ?_⟩
    have hint : IntegrableOn (fun y => (√(|U'| / 2))⁻¹ * (√|y - x|)⁻¹) (u ∩ Icc c d) :=
      IntegrableOn.mono_set ((integrableOn_inv_sqrt_abs_sub_const x c d).const_mul _)
        inter_subset_right
    refine Integrable.mono' hint (hmeas.mono_set inter_subset_right) ?_
    filter_upwards [ae_restrict_mem (huo.measurableSet.inter measurableSet_Icc),
      ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hyx
    have hy0 : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    rw [Real.norm_of_nonneg (by positivity), ← mul_inv, ← Real.sqrt_mul (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (hu' hy.1))
  · have hc : ContinuousWithinAt (fun x => (√|E - U x|)⁻¹) (Icc c d) x :=
      ((continuousWithinAt_const.sub (hU x hx)).abs.sqrt).inv₀
        (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hE)))).ne'
    exact hc.integrableAtFilter ⟨Icc c d, self_mem_nhdsWithin, hmeas⟩
      (volume.finiteAt_nhdsWithin x _)

/-- If the zeros of `E - U` in a set are simple, the set of zeros has measure zero. -/
lemma volume_setOf_eq_zero_of_hasDerivAt {U : ℝ → ℝ} {s : Set ℝ} {E : ℝ}
    (hzero : ∀ x ∈ s, U x = E → ∃ U', U' ≠ 0 ∧ HasDerivAt U U' x) :
    volume {x ∈ s | U x = E} = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨U', hU', hd⟩ := hzero x hx.1 hx.2
  refine ⟨{x}, ?_, Real.volume_singleton⟩
  have h1 := hd.eventually_ne (c := E) hU'
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hys
  by_contra hne
  exact hy hne hys.2

/-- The derivative of the integral of `√(E - U x)` with respect to `E`, if the zeros of `E₀ - U` are
simple. -/
lemma hasDerivAt_setIntegral_sqrt_sub {U : ℝ → ℝ} {c d E₀ : ℝ} (hU : ContinuousOn U (Icc c d))
    (hzero : ∀ x ∈ Icc c d, U x = E₀ → ∃ U', U' ≠ 0 ∧ HasDerivAt U U' x) :
    HasDerivAt (fun E => ∫ x in Icc c d, √(E - U x)) (∫ x in Icc c d, (2 * √(E₀ - U x))⁻¹) E₀ := by
  have hcont (E : ℝ) : ContinuousOn (fun x => √(E - U x)) (Icc c d) :=
    (continuousOn_const.sub hU).sqrt
  have hmeas' : AEStronglyMeasurable
      (fun x => ContinuousLinearMap.toSpanSingleton ℝ ((2 * √(E₀ - U x))⁻¹))
      (volume.restrict (Icc c d)) := by
    refine (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
      |>.comp_aestronglyMeasurable ?_
    exact (((hcont E₀).aemeasurable measurableSet_Icc).const_mul 2).inv.aestronglyMeasurable
  have hne : ∀ᵐ x ∂volume.restrict (Icc c d), U x ≠ E₀ := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun x hx => ?_) (volume_setOf_eq_zero_of_hasDerivAt hzero)
    simpa [and_assoc] using hx
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := volume.restrict (Icc c d))
    (F := fun E x => √(E - U x)) (x₀ := E₀) (s := univ) (bound := fun x => (√|E₀ - U x|)⁻¹)
    (F' := fun x => ContinuousLinearMap.toSpanSingleton ℝ ((2 * √(E₀ - U x))⁻¹)) univ_mem
    (fun E _ => (hcont E).aestronglyMeasurable measurableSet_Icc)
    ((hcont E₀).integrableOn_compact isCompact_Icc) hmeas'
    (by
      filter_upwards [hne] with x hx E _
      have h1 := abs_sqrt_sub_sqrt_le (sub_ne_zero.mpr hx.symm) (E - U x)
      simpa using h1)
    (integrableOn_inv_sqrt_abs_sub hU hzero)
    (by
      filter_upwards [hne] with x hx
      have h1 : HasDerivAt (fun E => √(E - U x)) ((2 * √(E₀ - U x))⁻¹) E₀ := by
        rcases (sub_ne_zero.mpr hx.symm : E₀ - U x ≠ 0).lt_or_gt with h | h
        · rw [Real.sqrt_eq_zero_of_nonpos h.le, mul_zero, inv_zero]
          refine (hasDerivAt_const E₀ 0).congr_of_eventuallyEq ?_
          filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually_lt
            continuousAt_const h] with E hE
          exact Real.sqrt_eq_zero_of_nonpos hE.le
        · simpa using ((hasDerivAt_id E₀).sub_const (U x)).sqrt h.ne'
      exact h1.hasFDerivAt)
  have h2 := h.2.hasDerivAt
  refine h2.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply h.1]
  simp

/-- The derivative of `log (y + √(y² - a²))` is `1 / √(y² - a²)` for `y > a`. -/
private lemma hasDerivAt_log_add_sqrt {a y : ℝ} (ha : 0 < a) (hy : a < y) :
    HasDerivAt (fun y => Real.log (y + √(y ^ 2 - a ^ 2))) (√(y ^ 2 - a ^ 2))⁻¹ y := by
  have h1 : 0 < y ^ 2 - a ^ 2 := by nlinarith
  have h2 : 0 < √(y ^ 2 - a ^ 2) := Real.sqrt_pos.mpr h1
  have h4 : y + √(y ^ 2 - a ^ 2) ≠ 0 := by linarith [ha.trans hy]
  have h3 := ((hasDerivAt_id' y).fun_add (((hasDerivAt_pow 2 y).sub_const (a ^ 2)).sqrt h1.ne')).log
    h4
  refine h3.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- The integral of `1 / √(y² - a²)` from `a` to `b`. -/
private lemma integral_inv_sqrt_sq_sub {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun y => (√(y ^ 2 - a ^ 2))⁻¹) (Ioc a b) ∧
      ∫ y in Ioc a b, (√(y ^ 2 - a ^ 2))⁻¹ = Real.log (b + √(b ^ 2 - a ^ 2)) - Real.log a := by
  have hc : ContinuousOn (fun y => Real.log (y + √(y ^ 2 - a ^ 2))) (Icc a b) := by
    refine ContinuousOn.log (by fun_prop) fun y hy => ?_
    have := Real.sqrt_nonneg (y ^ 2 - a ^ 2)
    linarith [hy.1]
  have hd (y : ℝ) (hy : y ∈ Ioo a b) := hasDerivAt_log_add_sqrt ha hy.1
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun y _ => by positivity
  refine ⟨hi, ?_⟩
  rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab.le hc hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi)]
  simp

/-- The integral of `1 / √(y² - a²)` from `a` to `b` lies between `log (b / a)` and `log (2 b / a)`.
-/
private lemma integral_inv_sqrt_sq_sub_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.log b - Real.log a ≤ ∫ y in Ioc a b, (√(y ^ 2 - a ^ 2))⁻¹ ∧
      ∫ y in Ioc a b, (√(y ^ 2 - a ^ 2))⁻¹ ≤ Real.log (2 * b) - Real.log a := by
  rw [(integral_inv_sqrt_sq_sub ha hab).2]
  have hb : 0 < b := ha.trans hab
  have h1 : √(b ^ 2 - a ^ 2) ≤ b := Real.sqrt_le_iff.mpr ⟨hb.le, by nlinarith⟩
  have h2 := Real.sqrt_nonneg (b ^ 2 - a ^ 2)
  constructor
  · have := Real.log_le_log hb (by linarith : b ≤ b + √(b ^ 2 - a ^ 2))
    linarith
  · have := Real.log_le_log (by linarith) (by linarith : b + √(b ^ 2 - a ^ 2) ≤ 2 * b)
    linarith

/-- Bounds for `V y - V x` from bounds for the derivative of `V`. -/
private lemma sub_bounds_of_deriv_bounds {V V' : ℝ → ℝ} {k₁ k₂ δ : ℝ}
    (hcont : ContinuousOn V (Icc 0 δ)) (hd : ∀ y ∈ Ioo 0 δ, HasDerivAt V (V' y) y)
    (hb : ∀ y ∈ Ioo 0 δ, k₁ * y ≤ V' y ∧ V' y ≤ k₂ * y) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ δ) :
    k₁ / 2 * (y ^ 2 - x ^ 2) ≤ V y - V x ∧ V y - V x ≤ k₂ / 2 * (y ^ 2 - x ^ 2) := by
  have hmem : x ∈ Icc 0 δ := ⟨hx, hxy.trans hy⟩
  have hmem' : y ∈ Icc 0 δ := ⟨hx.trans hxy, hy⟩
  have hsq (k y : ℝ) : HasDerivAt (fun y : ℝ => k / 2 * y ^ 2) (k * y) y := by
    refine ((hasDerivAt_pow 2 y).const_mul (k / 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h1 : MonotoneOn (fun y => V y - k₁ / 2 * y ^ 2) (Icc 0 δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ) (hcont.sub (by fun_prop))
      (f' := fun y => V' y - k₁ * y) (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Icc] at hy ⊢
      exact ((hd y hy).sub (hsq k₁ y)).hasDerivWithinAt
    · rw [interior_Icc] at hy
      linarith [(hb y hy).1]
  have h2 : MonotoneOn (fun y => k₂ / 2 * y ^ 2 - V y) (Icc 0 δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      ((by fun_prop : ContinuousOn (fun y : ℝ => k₂ / 2 * y ^ 2) (Icc 0 δ)).sub hcont)
      (f' := fun y => k₂ * y - V' y) (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Icc] at hy ⊢
      exact ((hsq k₂ y).sub (hd y hy)).hasDerivWithinAt
    · rw [interior_Icc] at hy
      linarith [(hb y hy).2]
  have h3 := h1 hmem hmem' hxy
  have h4 := h2 hmem hmem' hxy
  dsimp only at h3 h4
  constructor <;> linarith

/-- If `k a² / 2` is at least `ε`, then `log a` is at least `(log (2 / k) + log ε) / 2`. -/
private lemma log_ge_of_le_mul_sq {k a ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (h : ε ≤ k / 2 * a ^ 2) : (Real.log (2 / k) + Real.log ε) / 2 ≤ Real.log a := by
  have h1 : 2 / k * ε ≤ a ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hε.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

/-- If `k a² / 2` is at most `ε`, then `log a` is at most `(log (2 / k) + log ε) / 2`. -/
private lemma log_le_of_mul_sq_le {k a ε : ℝ} (hk : 0 < k) (ha : 0 < a) (hε : 0 < ε)
    (h : k / 2 * a ^ 2 ≤ ε) : Real.log a ≤ (Real.log (2 / k) + Real.log ε) / 2 := by
  have h1 : a ^ 2 ≤ 2 / k * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hε.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

/-- Bounds `k₁ s ≤ t ≤ k₂ s` give bounds for `1 / √t` in terms of `1 / √s`. -/
private lemma inv_sqrt_bounds {k₁ k₂ s t : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hs : 0 < s)
    (h : k₁ * s ≤ t ∧ t ≤ k₂ * s) :
    (√k₂)⁻¹ * (√s)⁻¹ ≤ (√t)⁻¹ ∧ (√t)⁻¹ ≤ (√k₁)⁻¹ * (√s)⁻¹ := by
  rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul hk₂.le, ← Real.sqrt_mul hk₁.le]
  have h3 : 0 < k₁ * s := mul_pos hk₁ hs
  exact ⟨inv_anti₀ (Real.sqrt_pos.mpr (h3.trans_le h.1)) (Real.sqrt_le_sqrt h.2),
    inv_anti₀ (Real.sqrt_pos.mpr h3) (Real.sqrt_le_sqrt h.1)⟩

/-- The part of the integral near the minimum of `V`. -/
private lemma near_integral_bounds {V V' : ℝ → ℝ} {k₁ k₂ δ ε : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hcont : ContinuousOn V (Icc 0 δ)) (hδ : 0 < δ) (h0 : V 0 = 0)
    (hd : ∀ y ∈ Ioo 0 δ, HasDerivAt V (V' y) y)
    (hb : ∀ y ∈ Ioo 0 δ, k₁ * y ≤ V' y ∧ V' y ≤ k₂ * y) (hε : 0 < ε) (hεδ : ε < V δ) :
    IntegrableOn (fun y => (√(V y - ε))⁻¹) (Icc 0 δ) ∧
    (√(k₂ / 2))⁻¹ * (Real.log δ - (Real.log (2 / k₁) + Real.log ε) / 2) ≤
        ∫ y in Icc 0 δ, (√(V y - ε))⁻¹ ∧
      ∫ y in Icc 0 δ, (√(V y - ε))⁻¹ ≤
        (√(k₁ / 2))⁻¹ * (Real.log (2 * δ) - (Real.log (2 / k₂) + Real.log ε) / 2) := by
  have hbd {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ δ) :=
    sub_bounds_of_deriv_bounds hcont hd hb hx hxy hy
  obtain ⟨a, ha, hVa⟩ := intermediate_value_Ioo hδ.le hcont ⟨by rwa [h0], hεδ⟩
  have ha0 := ha.1
  have hsub : Ioc a δ ⊆ Icc 0 δ := fun y hy => ⟨(ha0.trans hy.1).le, hy.2⟩
  -- The zero of `V - ε`.
  have hsq := hbd le_rfl ha0.le ha.2.le
  rw [hVa, h0, sub_zero, zero_pow two_ne_zero, sub_zero] at hsq
  have hlog1 := log_ge_of_le_mul_sq hk₂ hε hsq.2
  have hlog2 := log_le_of_mul_sq_le hk₁ ha0 hε hsq.1
  -- Comparison of the integrand.
  have hfle (y : ℝ) (hy : y ∈ Ioc a δ) :
      (√(k₂ / 2))⁻¹ * (√(y ^ 2 - a ^ 2))⁻¹ ≤ (√(V y - ε))⁻¹ ∧
        (√(V y - ε))⁻¹ ≤ (√(k₁ / 2))⁻¹ * (√(y ^ 2 - a ^ 2))⁻¹ := by
    have h1 := hbd ha0.le hy.1.le hy.2
    rw [hVa] at h1
    exact inv_sqrt_bounds (half_pos hk₁) (half_pos hk₂) (by nlinarith [hy.1]) h1
  have hzero (y : ℝ) (hy : y ∈ Icc 0 δ \ Ioc a δ) : (√(V y - ε))⁻¹ = 0 := by
    have hya : y ≤ a := not_lt.mp fun h => hy.2 ⟨h, hy.1.2⟩
    have h1 := (hbd hy.1.1 hya ha.2.le).1
    rw [hVa] at h1
    have h2 : 0 ≤ k₁ / 2 * (a ^ 2 - y ^ 2) := by
      have := hy.1.1
      have : 0 ≤ a ^ 2 - y ^ 2 := by nlinarith
      positivity
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), inv_zero]
  obtain ⟨hgi, -⟩ := integral_inv_sqrt_sq_sub ha0 ha.2
  have hmeas : AEStronglyMeasurable (fun y => (√(V y - ε))⁻¹) (volume.restrict (Ioc a δ)) :=
    (((((hcont.mono hsub).sub continuousOn_const).sqrt).aemeasurable
      measurableSet_Ioc).inv).aestronglyMeasurable
  have hfi : IntegrableOn (fun y => (√(V y - ε))⁻¹) (Ioc a δ) := by
    refine Integrable.mono' (hgi.const_mul (√(k₁ / 2))⁻¹) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact (hfle y hy).2
  have heq : ∫ y in Icc 0 δ, (√(V y - ε))⁻¹ = ∫ y in Ioc a δ, (√(V y - ε))⁻¹ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub hzero
  obtain ⟨hl, hu⟩ := integral_inv_sqrt_sq_sub_bounds ha0 ha.2
  refine ⟨hfi.of_forall_sdiff_eq_zero measurableSet_Icc hzero, ?_, ?_⟩
  · rw [heq]
    refine le_trans ?_ (setIntegral_mono_on (hgi.const_mul (√(k₂ / 2))⁻¹) hfi measurableSet_Ioc
      fun y hy => (hfle y hy).1)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [heq]
    refine (setIntegral_mono_on hfi (hgi.const_mul (√(k₁ / 2))⁻¹) measurableSet_Ioc
      fun y hy => (hfle y hy).2).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- If `V' y / y` has the limit `k` for `y → 0` and `k₁ < k < k₂`, then `V' y` is between `k₁ y` and
`k₂ y` on an interval from `0` to some `δ ≤ L`. -/
private lemma exists_deriv_bounds {V V' : ℝ → ℝ} {k k₁ k₂ L : ℝ} (hL : 0 < L)
    (hd : ∀ᶠ y in 𝓝[>] 0, HasDerivAt V (V' y) y)
    (hV' : Tendsto (fun y => V' y / y) (𝓝[>] 0) (𝓝 k)) (h₁ : k₁ < k) (h₂ : k < k₂) :
    ∃ δ, 0 < δ ∧ δ ≤ L ∧ ∀ y ∈ Ioo 0 δ, HasDerivAt V (V' y) y ∧ k₁ * y ≤ V' y ∧ V' y ≤ k₂ * y := by
  have h := hd.and ((hV'.eventually_const_lt h₁).and (hV'.eventually_lt_const h₂))
  obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨min δ' L, lt_min hδ' hL, min_le_right _ _, fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := hsub ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  rw [lt_div_iff₀ hy.1, div_lt_iff₀ hy.1] at h4
  exact ⟨h3, h4.1.le, h4.2.le⟩

/-- On an interval on which `V` is continuous and positive the integral of `1 / √(V y - ε)` is
bounded for small `ε`. -/
private lemma exists_far_integral_bound {V : ℝ → ℝ} {δ L : ℝ} (hδL : δ ≤ L)
    (hcont : ContinuousOn V (Icc δ L)) (hpos : ∀ y ∈ Icc δ L, 0 < V y) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 ≤ c ∧ ∀ ε < κ, IntegrableOn (fun y => (√(V y - ε))⁻¹) (Ioc δ L) ∧
      ∫ y in Ioc δ L, (√(V y - ε))⁻¹ ≤ c := by
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hδL) hcont
  have hκ : 0 < V z := hpos z hz
  refine ⟨V z / 2, (√(V z / 2))⁻¹ * (L - δ), half_pos hκ,
    mul_nonneg (by positivity) (by linarith), fun ε hε => ?_⟩
  have hκε (y : ℝ) (hy : y ∈ Icc δ L) : V z / 2 ≤ V y - ε := by
    have h1 : V z ≤ V y := hmin hy
    linarith
  have hfar : ContinuousOn (fun y => (√(V y - ε))⁻¹) (Icc δ L) :=
    ((hcont.sub continuousOn_const).sqrt).inv₀ fun y hy =>
      (Real.sqrt_pos.mpr ((half_pos hκ).trans_le (hκε y hy))).ne'
  have hfi : IntegrableOn (fun y => (√(V y - ε))⁻¹) (Ioc δ L) :=
    (hfar.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hfi, ?_⟩
  have h1 := setIntegral_mono_on hfi (integrableOn_const (C := (√(V z / 2))⁻¹)
    measure_Ioc_lt_top.ne) measurableSet_Ioc fun y hy =>
      inv_anti₀ (Real.sqrt_pos.mpr (half_pos hκ))
        (Real.sqrt_le_sqrt (hκε y (Ioc_subset_Icc_self hy)))
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hδL, smul_eq_mul, mul_comm] at h1
  exact h1

/-- Bounds for the integral of `1 / √(V y - ε)` with a logarithmic main term. -/
private lemma exists_log_bounds {V V' : ℝ → ℝ} {k k₁ k₂ L : ℝ} (hL : 0 < L)
    (hcont : ContinuousOn V (Icc 0 L)) (h0 : V 0 = 0) (hpos : ∀ y ∈ Ioc 0 L, 0 < V y)
    (hd : ∀ᶠ y in 𝓝[>] 0, HasDerivAt V (V' y) y)
    (hV' : Tendsto (fun y => V' y / y) (𝓝[>] 0) (𝓝 k)) (hk₁ : 0 < k₁) (h₁ : k₁ < k) (h₂ : k < k₂) :
    ∃ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun y => (√(V y - ε))⁻¹) (Icc 0 L) ∧
      (√(2 * k₂))⁻¹ * Real.log (1 / ε) - C ≤ ∫ y in Icc 0 L, (√(V y - ε))⁻¹ ∧
      ∫ y in Icc 0 L, (√(V y - ε))⁻¹ ≤ (√(2 * k₁))⁻¹ * Real.log (1 / ε) + C := by
  have hk₂ : 0 < k₂ := hk₁.trans (h₁.trans h₂)
  -- An interval on which the derivative of `V` is close to `k y`, and the rest of the interval.
  obtain ⟨δ, hδ, hδL, hall⟩ := exists_deriv_bounds hL hd hV' h₁ h₂
  obtain ⟨κ, c₃, hκ, hc₃, hfar⟩ := exists_far_integral_bound hδL
    (hcont.mono (Icc_subset_Icc_left hδ.le)) fun y hy => hpos y ⟨hδ.trans_le hy.1, hy.2⟩
  have hs (c : ℝ) (hc : 0 < c) : (√(c / 2))⁻¹ * (1 / 2) = (√(2 * c))⁻¹ := by
    have h1 : 2 * c = 2 ^ 2 * (c / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), mul_inv]
    ring
  set c₁ := (√(k₁ / 2))⁻¹ * (Real.log (2 * δ) - Real.log (2 / k₂) / 2)
  set c₂ := (√(k₂ / 2))⁻¹ * (Real.log δ - Real.log (2 / k₁) / 2)
  refine ⟨|c₁| + |c₂| + c₃, ?_⟩
  have hVδ : 0 < V δ := hpos δ ⟨hδ, hδL⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hVδ hκ)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hlog : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  obtain ⟨hi, hl, hu⟩ := near_integral_bounds hk₁ hk₂ (hcont.mono (Icc_subset_Icc_right hδL)) hδ h0
    (fun y hy => (hall y hy).1) (fun y hy => (hall y hy).2) hε0 (hε.2.trans_le (min_le_left _ _))
  obtain ⟨hfi, hfar1⟩ := hfar ε (hε.2.trans_le (min_le_right _ _))
  have hunion : Icc 0 L = Icc 0 δ ∪ Ioc δ L := (Icc_union_Ioc_eq_Icc hδ.le hδL).symm
  have hdisj : Disjoint (Icc 0 δ) (Ioc δ L) :=
    Set.disjoint_left.mpr fun y hy hy' => hy'.1.not_ge hy.2
  have hfar0 : 0 ≤ ∫ y in Ioc δ L, (√(V y - ε))⁻¹ :=
    integral_nonneg fun y => by positivity
  rw [hunion]
  refine ⟨hi.union hfi, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioc hi hfi, hlog, ← hs k₁ hk₁, ← hs k₂ hk₂]
  have e1 : (√(k₂ / 2))⁻¹ * (Real.log δ - (Real.log (2 / k₁) + Real.log ε) / 2) =
      c₂ + (√(k₂ / 2))⁻¹ * (1 / 2) * -Real.log ε := by ring
  have e2 : (√(k₁ / 2))⁻¹ * (Real.log (2 * δ) - (Real.log (2 / k₂) + Real.log ε) / 2) =
      c₁ + (√(k₁ / 2))⁻¹ * (1 / 2) * -Real.log ε := by ring
  rw [e1] at hl
  rw [e2] at hu
  constructor
  · linarith [neg_abs_le c₂, abs_nonneg c₁]
  · linarith [le_abs_self c₁, abs_nonneg c₂]

/-- The logarithmic divergence of the integral of `1 / √(V y - ε)` for `ε → 0`, if `V` has the
minimum `V 0 = 0` at the end of the interval and the derivative of `V` is `k y` to leading order. -/
lemma tendsto_setIntegral_inv_sqrt_div_log {V V' : ℝ → ℝ} {k L : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hcont : ContinuousOn V (Icc 0 L)) (h0 : V 0 = 0) (hpos : ∀ y ∈ Ioc 0 L, 0 < V y)
    (hd : ∀ᶠ y in 𝓝[>] 0, HasDerivAt V (V' y) y)
    (hV' : Tendsto (fun y => V' y / y) (𝓝[>] 0) (𝓝 k)) :
    Tendsto (fun ε => (∫ y in Icc 0 L, (√(V y - ε))⁻¹) / Real.log (1 / ε)) (𝓝[>] 0)
      (𝓝 (√(2 * k))⁻¹) := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hC (C : ℝ) : Tendsto (fun ε : ℝ => C / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) :=
    hlog.const_div_atTop C
  have hcts : ContinuousAt (fun c : ℝ => (√(2 * c))⁻¹) k :=
    ((continuous_const.mul continuous_id).sqrt.continuousAt).inv₀
      (Real.sqrt_pos.mpr (by simpa using hk)).ne'
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨k₂, hk₂, hk₂a⟩ := (((hcts.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi k ∈ 𝓝[>] k)).exists
    obtain ⟨C, hCb⟩ := exists_log_bounds hL hcont h0 hpos hd hV' (half_pos hk)
      (half_lt_self hk) hk₂a
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C / Real.log (1 / ε) < (√(2 * k₂))⁻¹ - a :=
      (hC C).eventually_lt_const (sub_pos.mpr hk₂)
    filter_upwards [hCb, h1, hlog.eventually_gt_atTop 0] with ε h2 h3 h4
    rw [lt_div_iff₀ h4]
    rw [div_lt_iff₀ h4] at h3
    linarith [h2.2.1]
  · obtain ⟨k₁, ⟨hk₁, hk₁0⟩, hk₁k⟩ := (((hcts.eventually_lt_const hb).and
      (lt_mem_nhds hk)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Iio k ∈ 𝓝[<] k)).exists
    obtain ⟨C, hCb⟩ := exists_log_bounds hL hcont h0 hpos hd hV' hk₁0 hk₁k (lt_add_one k)
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C / Real.log (1 / ε) < b - (√(2 * k₁))⁻¹ :=
      (hC C).eventually_lt_const (sub_pos.mpr hk₁)
    filter_upwards [hCb, h1, hlog.eventually_gt_atTop 0] with ε h2 h3 h4
    rw [div_lt_iff₀ h4]
    rw [div_lt_iff₀ h4] at h3
    linarith [h2.2.2]

/-- Under the assumptions of `tendsto_setIntegral_inv_sqrt_div_log` the function `1 / √(V y - ε)` is
integrable for small `ε > 0`. -/
lemma eventually_integrableOn_inv_sqrt_sub {V V' : ℝ → ℝ} {k L : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hcont : ContinuousOn V (Icc 0 L)) (h0 : V 0 = 0) (hpos : ∀ y ∈ Ioc 0 L, 0 < V y)
    (hd : ∀ᶠ y in 𝓝[>] 0, HasDerivAt V (V' y) y)
    (hV' : Tendsto (fun y => V' y / y) (𝓝[>] 0) (𝓝 k)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun y => (√(V y - ε))⁻¹) (Icc 0 L) := by
  obtain ⟨C, hC⟩ := exists_log_bounds hL hcont h0 hpos hd hV' (half_pos hk) (half_lt_self hk)
    (lt_add_one k)
  exact hC.mono fun ε h => h.1

/-- The function `1 / √V` is not integrable if `V` has the minimum `V 0 = 0` at the end of the
interval and the derivative of `V` is `k y` to leading order. -/
lemma not_integrableOn_inv_sqrt {V V' : ℝ → ℝ} {k L : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hcont : ContinuousOn V (Icc 0 L)) (h0 : V 0 = 0) (hpos : ∀ y ∈ Ioc 0 L, 0 < V y)
    (hd : ∀ᶠ y in 𝓝[>] 0, HasDerivAt V (V' y) y)
    (hV' : Tendsto (fun y => V' y / y) (𝓝[>] 0) (𝓝 k)) :
    ¬IntegrableOn (fun y => (√(V y))⁻¹) (Icc 0 L) := by
  intro hint
  obtain ⟨δ', hδ', hall⟩ : ∃ δ' > 0, ∀ y ∈ Ioo 0 δ',
      HasDerivAt V (V' y) y ∧ k / 2 < V' y / y ∧ V' y / y < 2 * k := by
    have h := hd.and ((hV'.eventually_const_lt (half_lt_self hk)).and
      (hV'.eventually_lt_const (by linarith : k < 2 * k)))
    obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    exact ⟨δ', hδ', fun y hy => hsub hy⟩
  set δ := min δ' L
  have hδ : 0 < δ := lt_min hδ' hL
  have hδL : δ ≤ L := min_le_right _ _
  have hb {y : ℝ} (hy : y ∈ Ioc 0 δ) : V y ≤ k * y ^ 2 := by
    have h := (sub_bounds_of_deriv_bounds (k₁ := k / 2) (k₂ := 2 * k) (V' := V')
      (hcont.mono (Icc_subset_Icc_right hδL))
      (fun y hy => (hall y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩).1) (fun y hy => by
        have h := (hall y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩).2
        rw [lt_div_iff₀ hy.1, div_lt_iff₀ hy.1] at h
        exact ⟨h.1.le, h.2.le⟩) le_rfl hy.1.le hy.2).2
    rw [h0] at h
    linarith
  have hinv : IntegrableOn (fun y : ℝ => y⁻¹) (Ioc 0 δ) := by
    refine Integrable.mono' ((hint.mono_set (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right hδL))).const_mul √k) measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hVy := hpos y ⟨hy.1, hy.2.trans hδL⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hy.1.le), ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr hVy), inv_mul_le_iff₀ hy.1, mul_comm, ← Real.sqrt_sq hy.1.le,
      ← Real.sqrt_mul hk.le]
    exact Real.sqrt_le_sqrt (by simpa [Real.sqrt_sq hy.1.le] using hb hy)
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr hinv
  rw [intervalIntegrable_inv_iff] at h1
  rcases h1 with h1 | h1
  · exact hδ.ne h1
  · exact h1 left_mem_uIcc
