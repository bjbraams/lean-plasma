/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
import Alpha.Mathematics.ForMathlib.QuantitativeZero
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionAsymptotics
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionBoundary
import Mathlib.Analysis.Complex.ExponentialBounds
/-!

# The weakly damped zero of `d² + 1 + z Z(z)`

The real and imaginary part of the zero for small `d` with error bounds.

## i. Overview

Let `Z` be the plasma dispersion function. For small `d > 0` the equation `d² + 1 + z Z(z) = 0` has
a simple zero near `z = 1 / (√2 d)`. In terms of `w = √2 d z` its real and imaginary parts are

* `(Re w)² = 1 + 3 d² + O(d⁴)`,
* `Im w = -√(π / 8) d⁻³ exp (-1 / (2 d²) - 3 / 2) (1 + O(d²))`.

The imaginary part is smaller than every power of `d`. It cannot be found from the expansion of
`Z` in powers of `1 / z`, because the error of the expansion is larger. The proof first finds a
number `x` at which the real part of the equation holds. The imaginary part at `x` is exactly
`√π x exp (-x²)`. The theorem on the displacement of a zero in
`Alpha.Mathematics.ForMathlib.QuantitativeZero` then gives the zero with an error that is small
relative to the imaginary displacement.

## ii. Key results

- `exists_zero_plasmaDispersion` : The zero, its uniqueness and its real and imaginary parts.

## iii. Table of contents

- A. The zero

## iv. References

* None.
-/

public section

open Complex Metric Set

open scoped Real

/-!

## A. The zero

-/

/-- The expansions of `1 + z Z(z)` and of its derivative. -/
private lemma exists_norm_one_add_mul_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → -(1 / 2 * |z.re|) ≤ z.im →
      ‖1 + z * plasmaDispersion z + (1 / (2 * z ^ 2) + 3 / (4 * z ^ 4))‖ ≤ C / ‖z‖ ^ 6 ∧
      ‖plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z) - 1 / z ^ 3‖ ≤ C / ‖z‖ ^ 5 := by
  obtain ⟨C, hC, h⟩ := exists_norm_plasmaDispersion_add_dawsonSum_le 3 (κ := 1 / 2) (by norm_num)
  refine ⟨3 / 4 + 3 * C + 1, by linarith, fun z hz1 hz => ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  have hz' : z ≠ 0 := norm_pos_iff.mp hz0
  have hR := h z hz1 hz
  set R := plasmaDispersion z + 2 * dawsonSum 3 z with hRdef
  have hZ : plasmaDispersion z = -(1 / z + 1 / (2 * z ^ 3) + 3 / (4 * z ^ 5)) + R := by
    rw [hRdef]
    simp only [dawsonSum, Finset.sum_range_succ, Finset.sum_range_zero, dawsonCoeff]
    push_cast
    field_simp
    ring
  norm_num only at hR
  constructor
  · have h1 : 1 + z * plasmaDispersion z + (1 / (2 * z ^ 2) + 3 / (4 * z ^ 4)) = z * R := by
      rw [hZ]
      field_simp
      ring
    rw [h1, norm_mul]
    calc ‖z‖ * ‖R‖ ≤ ‖z‖ * (C / ‖z‖ ^ 7) := by gcongr
      _ = C / ‖z‖ ^ 6 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have h1 : plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z) - 1 / z ^ 3 =
        -(3 / (4 * z ^ 5)) + R - 2 * z ^ 2 * R := by
      rw [hZ]
      field_simp
      ring
    have h2 : ‖R‖ ≤ C / ‖z‖ ^ 5 := hR.trans (by gcongr; norm_num)
    have h3 : ‖2 * z ^ 2 * R‖ ≤ 2 * C / ‖z‖ ^ 5 := by
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖(2 : ℂ)‖ * ‖z‖ ^ 2 * ‖R‖ ≤ ‖(2 : ℂ)‖ * ‖z‖ ^ 2 * (C / ‖z‖ ^ 7) := by gcongr
        _ = _ := by rw [norm_ofNat]; field_simp
    have h4 : ‖-(3 / (4 * z ^ 5))‖ = 3 / 4 / ‖z‖ ^ 5 := by
      rw [norm_neg, norm_div, norm_mul, norm_pow, norm_ofNat, norm_ofNat, div_div]
    rw [h1]
    calc ‖-(3 / (4 * z ^ 5)) + R - 2 * z ^ 2 * R‖
        ≤ 3 / 4 / ‖z‖ ^ 5 + C / ‖z‖ ^ 5 + 2 * C / ‖z‖ ^ 5 :=
          (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add h4.le h2)) h3)
      _ = (3 / 4 + 3 * C) / ‖z‖ ^ 5 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Differences of inverse cubes near a large real number. -/
private lemma norm_inv_cube_sub_le {x ρ : ℝ} {z : ℂ} (hx : 0 < x) (hz : ‖z - x‖ ≤ ρ)
    (hρ : ρ ≤ x / 10) : ‖1 / z ^ 3 - 1 / (x : ℂ) ^ 3‖ ≤ 5 * ρ / x ^ 4 := by
  have hxn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg hx.le]
  have h1 : 9 / 10 * x ≤ ‖z‖ := by
    have := norm_sub_norm_le (x : ℂ) z
    rw [norm_sub_rev, hxn] at this
    linarith
  have h2 : ‖z‖ ≤ 11 / 10 * x := by
    have := norm_le_norm_sub_add z (x : ℂ)
    rw [hxn] at this
    linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have hz' : z ≠ 0 := norm_pos_iff.mp hz0
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have h3 : 1 / z ^ 3 - 1 / (x : ℂ) ^ 3 =
      -((z - x) * (x ^ 2 + x * z + z ^ 2)) / (z ^ 3 * x ^ 3) := by
    field_simp
    ring
  have h4 : ‖(x : ℂ) ^ 2 + x * z + z ^ 2‖ ≤ 363 / 100 * x ^ 2 := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_pow, norm_pow, hxn]
    nlinarith [mul_le_mul_of_nonneg_left h2 hx.le, mul_le_mul h2 h2 hz0.le (by positivity)]
  rw [h3, norm_div, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, hxn,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (9 / 10 * x) ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  calc ‖z - x‖ * ‖(x : ℂ) ^ 2 + x * z + z ^ 2‖ * x ^ 4
      ≤ ρ * (363 / 100 * x ^ 2) * x ^ 4 := by gcongr
    _ ≤ 5 * ρ * ((9 / 10 * x) ^ 3 * x ^ 3) := by
        have : 0 ≤ ρ * x ^ 6 := by positivity
        nlinarith
    _ ≤ 5 * ρ * (‖z‖ ^ 3 * x ^ 3) := by gcongr

/-- The size `√π x⁴ exp (-x²)` of the imaginary displacement of the zero decreases faster than
`x⁻³`. -/
private lemma sqrt_pi_mul_pow_mul_exp_le {x : ℝ} (hx : 1 ≤ x) :
    √π * x ^ 4 * Real.exp (-x ^ 2) ≤ 48 / x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hπ : √π ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_le_four]
  have h1 : (x ^ 2) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (x ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 4
  have h2 : Real.exp (-x ^ 2) ≤ 24 / x ^ 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    refine le_trans (le_of_eq ?_) h1
    norm_num [Nat.factorial]
    ring
  calc √π * x ^ 4 * Real.exp (-x ^ 2) ≤ 2 * x ^ 4 * (24 / x ^ 8) := by gcongr
    _ = 48 / x ^ 4 := by field_simp; ring
    _ ≤ 48 / x ^ 3 := by gcongr; norm_num

/-- The derivative of `d² + 1 + z Z(z)` is `Z(z) - 2 z (1 + z Z(z))`. -/
private lemma hasDerivAt_add_mul_plasmaDispersion (d : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => (d : ℂ) ^ 2 + 1 + z * plasmaDispersion z)
      (plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z)) z := by
  refine (((hasDerivAt_id z).fun_mul (hasDerivAt_plasmaDispersion z)).const_add
    ((d : ℂ) ^ 2 + 1)).congr_deriv ?_
  simp only [id_eq]
  ring

/-- At a real number `x` where the real part of `d² + 1 + x Z(x)` vanishes the value is
`i √π x exp (-x²)`. -/
private lemma add_mul_plasmaDispersion_eq_of_re {d x : ℝ}
    (hd : d ^ 2 + 1 + x * (plasmaDispersion x).re = 0) :
    (d : ℂ) ^ 2 + 1 + x * plasmaDispersion x = I * (√π * x * Real.exp (-x ^ 2) : ℝ) := by
  apply Complex.ext
  · have h1 : ((d : ℂ) ^ 2 + 1 + x * plasmaDispersion x).re =
        d ^ 2 + 1 + x * (plasmaDispersion x).re := by
      simp only [add_re, re_ofReal_mul, one_re]
      norm_cast
    rw [h1, hd]
    simp only [mul_re, I_re, I_im, ofReal_im, ofReal_re]
    ring
  · have h1 : ((d : ℂ) ^ 2 + 1 + x * plasmaDispersion x).im = x * (plasmaDispersion x).im := by
      simp only [add_im, im_ofReal_mul, one_im]
      norm_cast
      simp
    rw [h1, plasmaDispersion_ofReal_im]
    simp only [mul_im, I_re, I_im, ofReal_im, ofReal_re]
    ring

/-- A complex number at a distance at most `x / 10` from `x > 0` has a norm of at least `9 x / 10`
and lies in the sector `|Im z| ≤ Re z / 2`. -/
private lemma norm_ge_and_im_ge_of_norm_sub_le {x : ℝ} {z : ℂ} (hx : 0 < x)
    (hz : ‖z - x‖ ≤ x / 10) : 9 / 10 * x ≤ ‖z‖ ∧ -(1 / 2 * |z.re|) ≤ z.im := by
  have hre : 9 / 10 * x ≤ z.re := by
    have := (abs_re_le_norm (z - x)).trans hz
    rw [sub_re, ofReal_re, abs_le] at this
    linarith [this.1]
  have him : |z.im| ≤ x / 10 := by
    have := (abs_im_le_norm (z - x)).trans hz
    rwa [sub_im, ofReal_im, sub_zero] at this
  refine ⟨hre.trans (re_le_norm z), ?_⟩
  rw [abs_of_pos (by linarith : 0 < z.re)]
  linarith [(abs_le.mp him).1]

/-- The derivative of `d² + 1 + z Z(z)` in a ball around a large real number `x` is close to
`x⁻³`. -/
private lemma exists_norm_deriv_sub_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ρ : ℝ, 2 ≤ x → ρ ≤ x / 10 → ∀ z ∈ closedBall (x : ℂ) ρ,
      ‖plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z) - 1 / (x : ℂ) ^ 3‖ ≤
        (5 * ρ / x + 2 * C / x ^ 2) * ‖1 / (x : ℂ) ^ 3‖ := by
  obtain ⟨C, hC, hasy⟩ := exists_norm_one_add_mul_le
  refine ⟨C, hC, fun x ρ hx hρ z hz => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  have hx0 : 0 < x := by linarith
  obtain ⟨h1, hsec⟩ := norm_ge_and_im_ge_of_norm_sub_le hx0 (hz.trans hρ)
  have h2 := (hasy z (by linarith) hsec).2
  have hzp : 0 < ‖z‖ := by linarith
  have h3 : C / ‖z‖ ^ 5 ≤ 2 * C / x ^ 5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (9 / 10 * x) ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
    have h5 : x ^ 5 ≤ 2 * ‖z‖ ^ 5 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 zero_le_two)
      have : 0 ≤ x ^ 5 := by positivity
      nlinarith
    nlinarith
  have hxn : ‖1 / (x : ℂ) ^ 3‖ = 1 / x ^ 3 := by
    rw [norm_div, norm_one, norm_pow, norm_real, Real.norm_of_nonneg hx0.le]
  calc _ ≤ 2 * C / x ^ 5 + 5 * ρ / x ^ 4 :=
        (norm_sub_le_norm_sub_add_norm_sub _ (1 / z ^ 3) _).trans
          (add_le_add (h2.trans h3) (norm_inv_cube_sub_le hx0 hz hρ))
    _ = _ := by rw [hxn]; field_simp; ring

/-- A zero in a ball where the derivative differs from the number `a` by at most `3 |a| / 4` is at a
distance at most `4 |h x / a|` from the center `x`. If the derivative is closer to `a` in the ball
with this smaller radius then the zero is correspondingly closer to `x - h x / a`. -/
private lemma exists_zero_of_two_radii {h h' : ℂ → ℂ} {x a : ℂ} {r q : ℝ} (ha : a ≠ 0)
    (hd : ∀ z, HasDerivAt h (h' z) z) (hb : ∀ z ∈ closedBall x r, ‖h' z - a‖ ≤ 3 / 4 * ‖a‖)
    (hr : 4 * ‖h x / a‖ ≤ r) (hq0 : 0 ≤ q) (hq : q ≤ 3 / 4)
    (hbq : ∀ z ∈ closedBall x (4 * ‖h x / a‖), ‖h' z - a‖ ≤ q * ‖a‖) :
    ∃ z, h z = 0 ∧ h' z ≠ 0 ∧ ‖z - x‖ ≤ 4 * ‖h x / a‖ ∧
      (∀ w ∈ closedBall x r, h w = 0 → w = z) ∧
      ‖z - (x - h x / a)‖ ≤ q * (4 * ‖h x / a‖) := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hn : ‖h x‖ = 1 / 4 * ‖a‖ * (4 * ‖h x / a‖) := by
    rw [norm_div]
    field_simp
  have h0 : 0 ≤ 4 * ‖h x / a‖ := by positivity
  obtain ⟨z, hz, hz0, huniq, -, -⟩ := exists_unique_zero_of_norm_deriv_sub_le (h0.trans hr) ha
    (by norm_num) (by norm_num) (fun z _ => hd z) hb (by
      refine hn.le.trans ?_
      norm_num only
      gcongr)
  obtain ⟨z', hz', hz0', -, -, hdisp⟩ := exists_unique_zero_of_norm_deriv_sub_le h0 ha hq0
    (by linarith) (fun z _ => hd z) hbq (by
      refine hn.le.trans ?_
      gcongr
      linarith)
  obtain rfl : z' = z := huniq z' (closedBall_subset_closedBall hr hz') hz0'
  rw [mem_closedBall, dist_eq_norm] at hz'
  refine ⟨z', hz0, fun hne => ?_, hz', huniq, hdisp.trans (by gcongr)⟩
  have h1 := hb z' hz
  rw [hne, zero_sub, norm_neg] at h1
  linarith

/-- A zero of `d² + 1 + z Z(z)` near a large real number `x` at which the real part vanishes. -/
private lemma exists_zero_near_real :
    ∃ X K : ℝ, 2 ≤ X ∧ 0 < K ∧ ∀ x : ℝ, X ≤ x → ∀ d : ℝ,
      d ^ 2 + 1 + x * (plasmaDispersion x).re = 0 →
      ∃ z : ℂ, d ^ 2 + 1 + z * plasmaDispersion z = 0 ∧
        plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z) ≠ 0 ∧ ‖z - x‖ ≤ K / x ^ 3 ∧
        (∀ w ∈ closedBall (x : ℂ) (x / 10), d ^ 2 + 1 + w * plasmaDispersion w = 0 → w = z) ∧
        |z.im + √π * x ^ 4 * Real.exp (-x ^ 2)| ≤
          K / x ^ 2 * (√π * x ^ 4 * Real.exp (-x ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_deriv_sub_le
  refine ⟨8 * C + 80, 4000 + 8 * C, by linarith, by linarith, fun x hx d hd => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have he3 := sqrt_pi_mul_pow_mul_exp_le (x := x) (by linarith)
  set e : ℝ := √π * x ^ 4 * Real.exp (-x ^ 2) with he
  have he0 : 0 < e := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hdiv : ((d : ℂ) ^ 2 + 1 + x * plasmaDispersion x) / (1 / (x : ℂ) ^ 3) = I * (e : ℝ) := by
    rw [add_mul_plasmaDispersion_eq_of_re hd, he]
    push_cast
    field_simp
  have hn : ‖I * (e : ℝ)‖ = e := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg he0.le]
  -- The bounds for the displacement and for the relative error.
  have he2 : e ≤ x / 40 := by
    refine he3.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) (by linarith : (80 : ℝ) ≤ x) 4]
  have hCx : 2 * C / x ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hex : 5 * (4 * e) / x ≤ 1 / 2 := by
    rw [div_le_iff₀ hx0]
    linarith
  have hqK : 4 * (5 * (4 * e) / x + 2 * C / x ^ 2) ≤ (4000 + 8 * C) / x ^ 2 := by
    have h1 : 80 * e / x ≤ 80 * (48 / x ^ 3) / 1 := by gcongr; linarith
    have h2 : 80 * (48 / x ^ 3) / 1 ≤ 4000 / x ^ 2 := by
      rw [div_one, ← mul_div_assoc]
      gcongr <;> linarith
    calc _ = 80 * e / x + 8 * C / x ^ 2 := by ring
      _ ≤ 4000 / x ^ 2 + 8 * C / x ^ 2 := by linarith
      _ = _ := by ring
  obtain ⟨z, hz0, hzs, hdist, huniq, hdisp⟩ := exists_zero_of_two_radii (r := x / 10)
    (q := 5 * (4 * e) / x + 2 * C / x ^ 2) (one_div_ne_zero (pow_ne_zero 3 hx'))
    (hasDerivAt_add_mul_plasmaDispersion d) (fun z hz => (hb x _ (by linarith) le_rfl z hz).trans
      (by gcongr; rw [show 5 * (x / 10) / x = 1 / 2 by field_simp; norm_num]; linarith))
    (by rw [hdiv, hn]; linarith) (by positivity) (by linarith)
    (by rw [hdiv, hn]; exact hb x _ (by linarith) (by linarith))
  rw [hdiv, hn] at hdist hdisp
  refine ⟨z, hz0, hzs, hdist.trans ?_, huniq, ?_⟩
  · calc 4 * e ≤ 4 * (48 / x ^ 3) := by gcongr
      _ = 192 / x ^ 3 := by ring
      _ ≤ _ := by gcongr; linarith
  · have h2 := (abs_im_le_norm _).trans hdisp
    rw [show (z - (x - I * (e : ℝ))).im = z.im + e by simp] at h2
    calc |z.im + e| ≤ 4 * (5 * (4 * e) / x + 2 * C / x ^ 2) * e := h2.trans_eq (by ring)
      _ ≤ _ := by gcongr

/-- The expansion `-(1 + x Z(x)) = 1 / (2 x²) + 3 / (4 x⁴) + O(x⁻⁶)` of the real part for real
`x`. -/
private lemma exists_abs_one_add_mul_re_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |-(1 + x * (plasmaDispersion x).re) - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4)| ≤ C / x ^ 6 := by
  obtain ⟨C, hC, hasy⟩ := exists_norm_one_add_mul_le
  refine ⟨C, hC, fun x hx => ?_⟩
  have hxn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 := (hasy x (by rwa [hxn]) (by
    rw [ofReal_im]
    have := abs_nonneg (x : ℂ).re
    linarith)).1
  rw [hxn] at h1
  have h2 := (abs_re_le_norm _).trans h1
  have h3 : (1 + x * plasmaDispersion x + (1 / (2 * (x : ℂ) ^ 2) + 3 / (4 * (x : ℂ) ^ 4))).re =
      -(-(1 + x * (plasmaDispersion x).re) - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4)) := by
    have h4 : (1 / (2 * (x : ℂ) ^ 2) + 3 / (4 * (x : ℂ) ^ 4)) =
        ((1 / (2 * x ^ 2) + 3 / (4 * x ^ 4) : ℝ) : ℂ) := by push_cast; ring
    rw [h4, add_re, add_re, re_ofReal_mul, ofReal_re, one_re]
    ring
  rwa [h3, abs_neg] at h2

/-- A number with the expansion `1 / (2 x²) + 3 / (4 x⁴) + O(x⁻⁶)` lies between `1 / (2 x²)` and
`2 / x²` for large `x`. -/
private lemma bounds_of_abs_sub_le {f x C : ℝ} (hx : 1 ≤ x) (hC : 2 * C ≤ x)
    (h : |f - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4)| ≤ C / x ^ 6) :
    1 / (2 * x ^ 2) ≤ f ∧ f ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 := abs_le.mp h
  have h2 : C / x ^ 6 ≤ 3 / (4 * x ^ 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 4 * C ≤ 3 * x ^ 2 := by nlinarith
    calc C * (4 * x ^ 4) = 4 * C * x ^ 4 := by ring
      _ ≤ 3 * x ^ 2 * x ^ 4 := by gcongr
      _ = 3 * x ^ 6 := by ring
  have h3 : 3 / (4 * x ^ 4) ≤ 3 / (4 * x ^ 2) := by gcongr; norm_num
  have h4 : 1 / (2 * x ^ 2) + 3 / (4 * x ^ 2) + 3 / (4 * x ^ 2) = 2 / x ^ 2 := by
    field_simp
    norm_num
  constructor <;> linarith

/-- The expansion `s = 1 / (2 x²) + 3 / (4 x⁴) + O(x⁻⁶)` with `s = d²` gives
`2 d² x² = 1 + 3 d² + O(d⁴)`. -/
private lemma abs_two_mul_sq_mul_sq_sub_le {d x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C)
    (h : |d ^ 2 - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4)| ≤ C / x ^ 6)
    (hd : 1 / (2 * x ^ 2) ≤ d ^ 2) :
    |2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2| ≤ (9 + 32 * C) * d ^ 4 := by
  have hx0 : 0 < x := by linarith
  set E := d ^ 2 - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4) with hEdef
  have h2 : 2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2 = -(9 / (4 * x ^ 4)) + (2 * x ^ 2 - 3) * E := by
    rw [hEdef]
    field_simp
    ring
  have h3 : |2 * x ^ 2 - 3| ≤ 5 * x ^ 2 := by
    have := one_le_pow₀ hx (n := 2)
    rw [abs_le]
    constructor <;> linarith
  have h4 : (1 / (2 * x ^ 2)) ^ 2 ≤ (d ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  rw [h2]
  calc |-(9 / (4 * x ^ 4)) + (2 * x ^ 2 - 3) * E|
      ≤ 9 / (4 * x ^ 4) + 5 * x ^ 2 * (C / x ^ 6) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_of_nonneg (by positivity)]
        · rw [abs_mul]
          gcongr
    _ = (9 + 20 * C) * (1 / (2 * x ^ 2)) ^ 2 := by field_simp; ring
    _ ≤ (9 + 32 * C) * (d ^ 2) ^ 2 := by gcongr; linarith
    _ = _ := by ring

/-- The real part of the equation has a large root `x` if `d` is small, with the expansion
`2 d² x² = 1 + 3 d² + O(d⁴)`. -/
private lemma exists_real_root (X : ℝ) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ x : ℝ, X ≤ x ∧ 1 ≤ x ∧
      d ^ 2 + 1 + x * (plasmaDispersion x).re = 0 ∧ 1 / (2 * x ^ 2) ≤ d ^ 2 ∧
      |2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2| ≤ C * d ^ 4 := by
  obtain ⟨C, hC, hfE⟩ := exists_abs_one_add_mul_re_le
  set f : ℝ → ℝ := fun x => -(1 + x * (plasmaDispersion x).re) with hf
  have hfc : Continuous f := by
    have := differentiable_plasmaDispersion.continuous
    fun_prop
  set X₁ : ℝ := max (max X 1) (2 * C) with hX₁
  have hX₁X : X ≤ X₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hX₁1 : 1 ≤ X₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hX₁C : 2 * C ≤ X₁ := le_max_right _ _
  have hbd {x : ℝ} (hx : X₁ ≤ x) : 1 / (2 * x ^ 2) ≤ f x ∧ f x ≤ 2 / x ^ 2 :=
    bounds_of_abs_sub_le (hX₁1.trans hx) (hX₁C.trans hx) (hfE x (hX₁1.trans hx))
  refine ⟨1 / (2 * X₁), 9 + 32 * C, by positivity, by positivity, fun d hd0 hd => ?_⟩
  -- The function `f` takes the value `d²` between `X₁` and `max X₁ (2 / d)`.
  have hdX : d ^ 2 ≤ f X₁ := by
    refine le_trans ?_ (hbd le_rfl).1
    have h1 : d ^ 2 ≤ (1 / (2 * X₁)) ^ 2 := pow_le_pow_left₀ hd0.le hd.le 2
    refine h1.trans ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg X₁]
  set Y : ℝ := max X₁ (2 / d) with hY
  have hYX : X₁ ≤ Y := le_max_left _ _
  have hdY : f Y ≤ d ^ 2 := by
    refine (hbd hYX).2.trans ?_
    have h1 : 2 / d ≤ Y := le_max_right _ _
    have hY0 : 0 < Y := by linarith
    rw [div_le_iff₀ hd0] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hYX hfc.continuousOn ⟨hdY, hdX⟩
  have hx1 : 1 ≤ x := hX₁1.trans hx.1
  have hlx := (hbd hx.1).1
  have h1 : |f x - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4)| ≤ C / x ^ 6 := hfE x hx1
  rw [hfx] at hlx h1
  refine ⟨x, hX₁X.trans hx.1, hx1, ?_, hlx,
    abs_two_mul_sq_mul_sq_sub_le hx1 (by linarith) h1 hlx⟩
  simp only [hf] at hfx
  linarith

/-- The distance from `1` of a product of two numbers near `1`. -/
private lemma abs_mul_sub_one_le {a b α β : ℝ} (ha : |a - 1| ≤ α) (hb : |b - 1| ≤ β)
    (hβ : β ≤ 1) : |a * b - 1| ≤ 2 * α + β := by
  have hα : 0 ≤ α := (abs_nonneg _).trans ha
  have h1 : |b| ≤ 2 := by
    have := abs_le.mp (hb.trans hβ)
    rw [abs_le]
    constructor <;> linarith
  have h2 : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  calc |a * b - 1| ≤ |a - 1| * |b| + |b - 1| := by
        rw [h2, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ α * 2 + β := by gcongr
    _ = _ := by ring

/-- The real part of the zero in the scaled variable. Here `x` is the real root and `u` is the real
part of the zero. -/
private lemma abs_re_sq_sub_le {d x u C K : ℝ} (hx0 : 0 < x) (hK : 0 ≤ K)
    (h1 : |u - x| ≤ K / x ^ 3) (h3 : |u + x| ≤ 3 * x)
    (hxA : |2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2| ≤ C * d ^ 4) (hx2 : 1 / x ^ 2 ≤ 2 * d ^ 2) :
    |(√2 * d * u) ^ 2 - (1 + 3 * d ^ 2)| ≤ (12 * K + C) * d ^ 4 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (√2 * d * u) ^ 2 - (1 + 3 * d ^ 2) =
      2 * d ^ 2 * ((u - x) * (u + x)) + (2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2) := by
    rw [mul_pow, mul_pow, h2]
    ring
  rw [h4]
  calc |2 * d ^ 2 * ((u - x) * (u + x)) + (2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2)|
      ≤ 2 * d ^ 2 * (K / x ^ 3 * (3 * x)) + C * d ^ 4 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hxA)
        rw [abs_mul _ ((u - x) * _), abs_mul (u - x),
          abs_of_nonneg (by positivity : 0 ≤ 2 * d ^ 2)]
        gcongr
    _ = 6 * K * d ^ 2 * (1 / x ^ 2) + C * d ^ 4 := by field_simp; ring
    _ ≤ 6 * K * d ^ 2 * (2 * d ^ 2) + C * d ^ 4 := by gcongr
    _ = (12 * K + C) * d ^ 4 := by ring

/-- The imaginary displacement `√2 d √π x⁴ exp (-x²)` in the scaled variable in terms of
`A = 2 d² x²`. The number `(A - 1 - 3 d²) / (2 d²)` is the error in the exponent. -/
private lemma sqrt_two_mul_displacement_eq {d : ℝ} (hd : d ≠ 0) (x : ℝ) :
    √2 * d * (√π * x ^ 4 * Real.exp (-x ^ 2)) =
      √(π / 8) / d ^ 3 * Real.exp (-1 / (2 * d ^ 2) - 3 / 2) * ((2 * d ^ 2 * x ^ 2) ^ 2 *
        Real.exp (-((2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2) / (2 * d ^ 2)))) := by
  have hsqrt : √2 * √π = 4 * √(π / 8) := by
    have h1 : √(π / 8) = √π / √8 := Real.sqrt_div Real.pi_pos.le 8
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : √8 = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h1, h3]
    field_simp
    linear_combination 2 * h2
  have hexp : Real.exp (-x ^ 2) = Real.exp (-1 / (2 * d ^ 2) - 3 / 2) *
      Real.exp (-((2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2) / (2 * d ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc _ = (√2 * √π) * d * x ^ 4 * Real.exp (-x ^ 2) := by ring
    _ = _ := by
      rw [hsqrt, hexp]
      field_simp
      ring

/-- The imaginary part of the zero in the scaled variable. Here `x` is the real root and `v` is the
imaginary part of the zero. -/
private lemma abs_im_add_le {d x v C K : ℝ} (hd0 : 0 < d) (hx0 : 0 < x) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hCd : C * d ^ 2 ≤ 1 / 1000) (hKd : K * d ^ 2 ≤ 1 / 1000)
    (h3d : 3 * d ^ 2 ≤ 1 / 1000) (hA1 : |2 * d ^ 2 * x ^ 2 - 1| ≤ (C + 3) * d ^ 2)
    (hxA : |2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2| ≤ C * d ^ 4) (hx2 : 1 / x ^ 2 ≤ 2 * d ^ 2)
    (him : |v + √π * x ^ 4 * Real.exp (-x ^ 2)| ≤
      K / x ^ 2 * (√π * x ^ 4 * Real.exp (-x ^ 2))) :
    |√2 * d * v + √(π / 8) / d ^ 3 * Real.exp (-1 / (2 * d ^ 2) - 3 / 2)| ≤
      (8 * C + 2 * K + 12) * d ^ 2 *
        (√(π / 8) / d ^ 3 * Real.exp (-1 / (2 * d ^ 2) - 3 / 2)) := by
  set A : ℝ := 2 * d ^ 2 * x ^ 2 with hA
  set G : ℝ := √(π / 8) / d ^ 3 * Real.exp (-1 / (2 * d ^ 2) - 3 / 2) with hG
  have hG0 : 0 < G := by
    have : 0 < √(π / 8) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set δ : ℝ := (A - 1 - 3 * d ^ 2) / (2 * d ^ 2) with hδ
  have hδ1 : |δ| ≤ C * d ^ 2 := by
    rw [hδ, abs_div, abs_of_pos (by positivity : 0 < 2 * d ^ 2), div_le_iff₀ (by positivity)]
    refine hxA.trans ?_
    have : 0 ≤ C * d ^ 4 := by positivity
    linarith [show C * d ^ 2 * (2 * d ^ 2) = 2 * (C * d ^ 4) by ring]
  set e : ℝ := √π * x ^ 4 * Real.exp (-x ^ 2) with he
  have he0 : 0 < e := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have heG : √2 * d * e = G * (A ^ 2 * Real.exp (-δ)) := sqrt_two_mul_displacement_eq hd0.ne' x
  set η : ℝ := -v / e with hη
  have hη1 : |η - 1| ≤ 2 * K * d ^ 2 := by
    have h1 : η - 1 = -(v + e) / e := by rw [hη]; field_simp; ring
    rw [h1, abs_div, abs_neg, abs_of_pos he0, div_le_iff₀ he0]
    refine him.trans ?_
    gcongr
    calc K / x ^ 2 = K * (1 / x ^ 2) := by ring
      _ ≤ K * (2 * d ^ 2) := by gcongr
      _ = _ := by ring
  have hzη : √2 * d * v = -(G * (A * (A * (Real.exp (-δ) * η)))) := by
    have h1 : v = -(e * η) := by rw [hη]; field_simp
    calc √2 * d * v = -(√2 * d * e * η) := by rw [h1]; ring
      _ = _ := by rw [heG]; ring
  have hexp1 : |Real.exp (-δ) - 1| ≤ 2 * (C * d ^ 2) := by
    have h1 : |-δ| ≤ 1 := by rw [abs_neg]; linarith
    refine (Real.abs_exp_sub_one_le h1).trans ?_
    rw [abs_neg]
    linarith
  have hp1 := abs_mul_sub_one_le hexp1 hη1 (by linarith)
  have hp2 := abs_mul_sub_one_le hA1 hp1 (by linarith)
  have hp3 := abs_mul_sub_one_le hA1 hp2 (by linarith)
  have h5 : √2 * d * v + G = -(G * (A * (A * (Real.exp (-δ) * η)) - 1)) := by
    rw [hzη]
    ring
  rw [h5, abs_neg, abs_mul, abs_of_pos hG0, mul_comm G]
  gcongr
  linarith

/-- The number `2 d² x²` differs from `1` by at most a multiple of `d²`. -/
private lemma abs_sub_one_le_of_abs_sub_le {A d C : ℝ} (hC : 0 ≤ C) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h : |A - 1 - 3 * d ^ 2| ≤ C * d ^ 4) : |A - 1| ≤ (C + 3) * d ^ 2 := by
  calc |A - 1| = |(A - 1 - 3 * d ^ 2) + 3 * d ^ 2| := by rw [sub_add_cancel]
    _ ≤ |A - 1 - 3 * d ^ 2| + |3 * d ^ 2| := abs_add_le _ _
    _ ≤ C * d ^ 2 + 3 * d ^ 2 := by
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * d ^ 2)]
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hd0 hd1 (by norm_num)) hC)
    _ = _ := by ring

/-- The distance from `1` of a positive number is at most that of its square. -/
private lemma abs_sub_one_le_abs_sq_sub_one {y : ℝ} (hy : 0 ≤ y) : |y - 1| ≤ |y ^ 2 - 1| := by
  have h : |y ^ 2 - 1| = |y - 1| * (y + 1) := by
    rw [← abs_of_pos (by linarith : 0 < y + 1), ← abs_mul]
    congr 1
    ring
  nlinarith [abs_nonneg (y - 1)]

/-- The comparison of the balls around `x` with the ball around `1` in the scaled variable `c z`, if
`c x` is close to `1`. -/
private lemma norm_mul_sub_one_le_and {c x : ℝ} (hc : 0 < c) (h : |c * x - 1| ≤ 1 / 60) (z : ℂ) :
    (‖z - x‖ ≤ x / 1000 → ‖(c : ℂ) * z - 1‖ ≤ 1 / 20) ∧
      (‖(c : ℂ) * z - 1‖ ≤ 1 / 20 → ‖z - x‖ ≤ x / 10) := by
  have hscale : ‖(c : ℂ) * z - (c * x : ℝ)‖ = c * ‖z - x‖ := by
    rw [ofReal_mul, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hc.le]
  have h1 : ‖((c * x : ℝ) : ℂ) - 1‖ ≤ 1 / 60 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real]
    exact h
  have h2 := abs_le.mp h
  constructor <;> intro hz
  · have h3 := norm_sub_le_norm_sub_add_norm_sub ((c : ℂ) * z) ((c * x : ℝ) : ℂ) 1
    have h4 := mul_le_mul_of_nonneg_left hz hc.le
    rw [hscale] at h3
    linarith
  · have h3 := norm_sub_le_norm_sub_add_norm_sub ((c : ℂ) * z) 1 ((c * x : ℝ) : ℂ)
    rw [hscale, norm_sub_rev (1 : ℂ)] at h3
    exact le_of_mul_le_mul_left (by linarith : c * ‖z - x‖ ≤ c * (x / 10)) hc

/-- If `K / x²` is small then `K / x³` is small in comparison with `x`. -/
private lemma div_cube_le {K x : ℝ} (hx : 2 ≤ x) (h : K / x ^ 2 ≤ 1 / 500) :
    K / x ^ 3 ≤ x / 1000 := by
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ (by positivity)] at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ x * x / 4) (sq_nonneg x)]

/-- For small `d > 0` the equation `d² + 1 + z Z(z) = 0` with the plasma dispersion function `Z` has
exactly one zero `z` for which `√2 d z` is at a distance at most `1 / 20` from `1`. The zero is
simple. The number `√2 d z` has a real part with the square `1 + 3 d² + O(d⁴)` and the imaginary
part `-√(π / 8) d⁻³ exp (-1 / (2 d²) - 3 / 2) (1 + O(d²))`. The last error is relative. -/
lemma exists_zero_plasmaDispersion :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ z : ℂ,
      d ^ 2 + 1 + z * plasmaDispersion z = 0 ∧
      plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z) ≠ 0 ∧
      ‖(√2 * d : ℝ) * z - 1‖ ≤ 1 / 20 ∧
      (∀ w : ℂ, ‖(√2 * d : ℝ) * w - 1‖ ≤ 1 / 20 →
        d ^ 2 + 1 + w * plasmaDispersion w = 0 → w = z) ∧
      |(√2 * d * z.re) ^ 2 - (1 + 3 * d ^ 2)| ≤ C * d ^ 4 ∧
      |√2 * d * z.im + √(π / 8) / d ^ 3 * Real.exp (-1 / (2 * d ^ 2) - 3 / 2)| ≤
        C * d ^ 2 * (√(π / 8) / d ^ 3 * Real.exp (-1 / (2 * d ^ 2) - 3 / 2)) := by
  obtain ⟨X, K, hX, hK, hroot⟩ := exists_zero_near_real
  obtain ⟨d₁, C, hd₁, hC, hreal⟩ := exists_real_root X
  -- All corrections are at most a small constant if `M d² ≤ 1`.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1000 * (C + K + 3) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨min d₁ (min 1 (1 / M)), M, by positivity, hM0, fun d hd0 hd => ?_⟩
  have hdd₁ : d < d₁ := hd.trans_le (min_le_left _ _)
  have hd1 : d < 1 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdM : M * d ^ 2 ≤ 1 := by
    have h1 := (lt_div_iff₀ hM0).mp (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  obtain ⟨x, hxX, hx1, hxeq, hxd, hxA⟩ := hreal d hd0 hdd₁
  obtain ⟨z, hz0, hzs, hzx, huniq, him⟩ := hroot x hxX d hxeq
  have hx0 : 0 < x := by linarith
  have hdsq : 0 < d ^ 2 := by positivity
  have hsmall {c : ℝ} (hc : 1000 * c ≤ M) : c * d ^ 2 ≤ 1 / 1000 := by
    linarith [mul_le_mul_of_nonneg_right hc hdsq.le]
  have hCd : C * d ^ 2 ≤ 1 / 1000 := hsmall (by linarith)
  have hKd : K * d ^ 2 ≤ 1 / 1000 := hsmall (by linarith)
  have h3d : 3 * d ^ 2 ≤ 1 / 1000 := hsmall (by linarith)
  have hx2 : 1 / x ^ 2 ≤ 2 * d ^ 2 := by
    rw [show 1 / x ^ 2 = 2 * (1 / (2 * x ^ 2)) by field_simp]
    linarith
  have hA1 := abs_sub_one_le_of_abs_sub_le hC.le hd0.le hd1.le hxA
  have hc : 0 < √2 * d := mul_pos (Real.sqrt_pos.mpr two_pos) hd0
  -- The scaled real number `√2 d x` is close to `1`.
  have hy1 : |√2 * d * x - 1| ≤ 1 / 60 := by
    refine (abs_sub_one_le_abs_sq_sub_one (mul_pos hc hx0).le).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    linarith
  have hKx : K / x ^ 3 ≤ x / 1000 := by
    refine div_cube_le (hX.trans hxX) ?_
    calc K / x ^ 2 = K * (1 / x ^ 2) := by ring
      _ ≤ K * (2 * d ^ 2) := by gcongr
      _ ≤ 1 / 500 := by linarith
  refine ⟨z, hz0, hzs, (norm_mul_sub_one_le_and hc hy1 z).1 (hzx.trans hKx), fun w hw hw0 =>
    huniq w (mem_closedBall_iff_norm.mpr ((norm_mul_sub_one_le_and hc hy1 w).2 hw)) hw0, ?_, ?_⟩
  · -- The real part.
    have h1 : |z.re - x| ≤ K / x ^ 3 := by
      have := (abs_re_le_norm (z - x)).trans hzx
      rwa [sub_re, ofReal_re] at this
    have h2 := abs_le.mp (h1.trans hKx)
    have h3 : |z.re + x| ≤ 3 * x := abs_le.mpr ⟨by linarith, by linarith⟩
    refine (abs_re_sq_sub_le hx0 hK.le h1 h3 hxA hx2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · -- The imaginary part.
    refine (abs_im_add_le hd0 hx0 hC.le hK.le hCd hKd h3d hA1 hxA hx2 him).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hdsq.le)
        (by positivity))
