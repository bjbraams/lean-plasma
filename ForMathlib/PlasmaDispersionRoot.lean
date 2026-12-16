/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import ForMathlib.PlasmaDispersionFunction
import ForMathlib.PlasmaDispersionAsymptotics
import ForMathlib.PlasmaDispersionBoundary
import ForMathlib.QuantitativeZero
import Mathlib.Analysis.Complex.ExponentialBounds
/-!

# The weakly damped zero of `d² + 1 + z Z(z)`

## i. Overview

Let `Z` be the plasma dispersion function. For small `d > 0` the equation `d² + 1 + z Z(z) = 0` has
a simple zero near `z = 1 / (√2 d)`. In terms of `w = √2 d z` its real and imaginary parts are

* `(Re w)² = 1 + 3 d² + O(d⁴)`,
* `Im w = -√(π / 8) d⁻³ exp (-1 / (2 d²) - 3 / 2) (1 + O(d²))`.

The imaginary part is smaller than every power of `d`. It cannot be found from the expansion of
`Z` in powers of `1 / z`, because the error of the expansion is larger. The proof first finds a
number `x` at which the real part of the equation holds. The imaginary part at `x` is exactly
`√π x exp (-x²)`. The theorem on the displacement of a zero in `ForMathlib.QuantitativeZero` then
gives the zero with an error that is small relative to the imaginary displacement.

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

/-- A zero of `d² + 1 + z Z(z)` near a large real number `x` at which the real part vanishes. -/
private lemma exists_zero_near_real :
    ∃ X K : ℝ, 2 ≤ X ∧ 0 < K ∧ ∀ x : ℝ, X ≤ x → ∀ d : ℝ,
      d ^ 2 + 1 + x * (plasmaDispersion x).re = 0 →
      ∃ z : ℂ, d ^ 2 + 1 + z * plasmaDispersion z = 0 ∧
        plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z) ≠ 0 ∧ ‖z - x‖ ≤ K / x ^ 3 ∧
        (∀ w ∈ closedBall (x : ℂ) (x / 10), d ^ 2 + 1 + w * plasmaDispersion w = 0 → w = z) ∧
        |z.im + √π * x ^ 4 * Real.exp (-x ^ 2)| ≤
          K / x ^ 2 * (√π * x ^ 4 * Real.exp (-x ^ 2)) := by
  obtain ⟨C, hC, hasy⟩ := exists_norm_one_add_mul_le
  refine ⟨8 * C + 80, 4000 + 8 * C, by linarith, by linarith, fun x hx d hd => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hxn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg hx0.le]
  have hπ : √π ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_le_four]
  set e : ℝ := √π * x ^ 4 * Real.exp (-x ^ 2) with he
  have he0 : 0 < e := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have he1 : e ≤ 48 / x ^ 4 := by
    have h1 : (x ^ 2) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (x ^ 2) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 4
    have h2 : Real.exp (-x ^ 2) ≤ 24 / x ^ 8 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      refine le_trans (le_of_eq ?_) h1
      norm_num [Nat.factorial]
      ring
    calc e ≤ 2 * x ^ 4 * (24 / x ^ 8) := by rw [he]; gcongr
      _ = 48 / x ^ 4 := by field_simp; ring
  have he3 : e ≤ 48 / x ^ 3 := he1.trans (by gcongr; norm_num)
  have he2 : e ≤ x / 40 := by
    refine he3.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (80 : ℝ) ≤ x := by linarith
    nlinarith [pow_le_pow_left₀ (by norm_num) this 4]
  set h : ℂ → ℂ := fun z => d ^ 2 + 1 + z * plasmaDispersion z with hh
  set h' : ℂ → ℂ := fun z => plasmaDispersion z - 2 * z * (1 + z * plasmaDispersion z) with hh'
  have hderiv (z : ℂ) : HasDerivAt h (h' z) z := by
    have h1 := ((hasDerivAt_id z).fun_mul (hasDerivAt_plasmaDispersion z)).const_add
      ((d : ℂ) ^ 2 + 1)
    refine h1.congr_deriv ?_
    simp only [hh', id_eq]
    ring
  have hhx : h x = I * (√π * x * Real.exp (-x ^ 2) : ℝ) := by
    apply Complex.ext
    · have h1 : (h x).re = d ^ 2 + 1 + x * (plasmaDispersion x).re := by
        simp only [hh, add_re, re_ofReal_mul, one_re]
        norm_cast
      rw [h1, hd]
      simp only [mul_re, I_re, I_im, ofReal_im, ofReal_re]
      ring
    · have h1 : (h x).im = x * (plasmaDispersion x).im := by
        simp only [hh, add_im, im_ofReal_mul, one_im]
        norm_cast
        simp
      rw [h1, plasmaDispersion_ofReal_im]
      simp only [mul_im, I_re, I_im, ofReal_im, ofReal_re]
      ring
  have hhxn : ‖h x‖ = e / x ^ 3 := by
    rw [hhx, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (by positivity), he]
    field_simp
  set a : ℂ := 1 / (x : ℂ) ^ 3 with ha
  have ha0 : a ≠ 0 := one_div_ne_zero (pow_ne_zero _ hx')
  have han : ‖a‖ = 1 / x ^ 3 := by rw [ha, norm_div, norm_one, norm_pow, hxn]
  -- The derivative in a ball with radius `ρ ≤ x / 10`.
  have hbound {ρ : ℝ} (hρ : ρ ≤ x / 10) : ∀ z ∈ closedBall (x : ℂ) ρ,
      ‖h' z - a‖ ≤ (5 * ρ / x + 2 * C / x ^ 2) * ‖a‖ := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h0 := hz.trans hρ
    have h1 : 9 / 10 * x ≤ ‖z‖ := by
      have := norm_sub_norm_le (x : ℂ) z
      rw [norm_sub_rev, hxn] at this
      linarith
    have hre : 9 / 10 * x ≤ z.re := by
      have := (abs_re_le_norm (z - x)).trans h0
      rw [sub_re, ofReal_re, abs_le] at this
      linarith [this.1]
    have him : |z.im| ≤ x / 10 := by
      have := (abs_im_le_norm (z - x)).trans h0
      rwa [sub_im, ofReal_im, sub_zero] at this
    have hsec : -(1 / 2 * |z.re|) ≤ z.im := by
      rw [abs_of_pos (by linarith : 0 < z.re)]
      linarith [(abs_le.mp him).1]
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
    have h6 : h' z - a = (h' z - 1 / z ^ 3) + (1 / z ^ 3 - a) := by ring
    rw [h6]
    calc ‖(h' z - 1 / z ^ 3) + (1 / z ^ 3 - a)‖ ≤ 2 * C / x ^ 5 + 5 * ρ / x ^ 4 :=
          (norm_add_le _ _).trans (add_le_add (h2.trans h3) (norm_inv_cube_sub_le hx0 hz hρ))
      _ = _ := by rw [han]; field_simp; ring
  have hCx : 2 * C / x ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- The zero in the larger ball.
  obtain ⟨z, hz, hz0, huniq, hdist, -⟩ := exists_unique_zero_of_norm_deriv_sub_le (h := h)
    (h' := h') (x := (x : ℂ)) (a := a) (r := x / 10) (q := 3 / 4) (by positivity) ha0 (by norm_num)
    (by norm_num) (fun z _ => hderiv z) (fun z hz => (hbound le_rfl z hz).trans (by
      gcongr
      have : 5 * (x / 10) / x = 1 / 2 := by field_simp; norm_num
      rw [this]
      linarith)) (by
      rw [hhxn, han, div_le_iff₀ (by positivity)]
      have : (1 - 3 / 4) * (1 / x ^ 3) * (x / 10) * x ^ 3 = x / 40 := by field_simp; norm_num
      rw [this]
      exact he2)
  have hdist' : ‖z - x‖ ≤ 4 * e := by
    refine hdist.trans (le_of_eq ?_)
    rw [hhxn, han]
    field_simp
    norm_num
  -- The zero in the smaller ball.
  set q : ℝ := 5 * (4 * e) / x + 2 * C / x ^ 2 with hq
  have hq34 : q ≤ 3 / 4 := by
    have : 5 * (4 * e) / x ≤ 1 / 2 := by
      rw [div_le_iff₀ hx0]
      linarith
    linarith
  have hqK : 4 * q ≤ (4000 + 8 * C) / x ^ 2 := by
    have h1 : 5 * (4 * e) / x ≤ 960 / x ^ 2 := by
      rw [div_le_div_iff₀ hx0 (by positivity)]
      rw [le_div_iff₀ (by positivity)] at he3
      have h3 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
      have h4 : e * x ^ 2 ≤ 48 * x := by
        nlinarith [mul_pos he0 (pow_pos hx0 2), mul_le_mul_of_nonneg_left hx1
          (mul_pos he0 (pow_pos hx0 2)).le]
      linarith
    have h2 : (4000 + 8 * C) / x ^ 2 = 4 * (1000 / x ^ 2 + 2 * C / x ^ 2) := by ring
    have h3 : 960 / x ^ 2 ≤ 1000 / x ^ 2 := by gcongr; norm_num
    rw [h2]
    linarith
  obtain ⟨z', hz', hz0', -, -, hdisp⟩ := exists_unique_zero_of_norm_deriv_sub_le (h := h)
    (h' := h') (x := (x : ℂ)) (a := a) (r := 4 * e) (q := q) (by positivity) ha0 (by positivity)
    (by linarith) (fun z _ => hderiv z) (hbound (by linarith)) (by
      rw [hhxn, han]
      have : e / x ^ 3 = 1 / 4 * (1 / x ^ 3) * (4 * e) := by ring
      rw [this]
      gcongr
      linarith)
  have hzz' : z' = z := huniq z' (closedBall_subset_closedBall (by linarith) hz') hz0'
  rw [hzz'] at hdisp
  refine ⟨z, hz0, fun hne => ?_, hdist'.trans ?_, huniq, ?_⟩
  · have h1 := (hbound le_rfl z hz).trans (b := (5 * (x / 10) / x + 2 * C / x ^ 2) * ‖a‖) le_rfl
    have h2 : h' z = 0 := hne
    rw [h2, zero_sub, norm_neg] at h1
    have h3 : 5 * (x / 10) / x = 1 / 2 := by field_simp; norm_num
    rw [h3] at h1
    nlinarith [norm_pos_iff.mpr ha0]
  · calc 4 * e ≤ 4 * (48 / x ^ 3) := by gcongr
      _ = 192 / x ^ 3 := by ring
      _ ≤ _ := by gcongr; linarith
  · have h1 : h x / a = I * (e : ℝ) := by
      rw [hhx, ha, he]
      push_cast
      field_simp
    rw [h1] at hdisp
    have h2 := (abs_im_le_norm _).trans hdisp
    have h3 : (z - (x - I * (e : ℝ))).im = z.im + e := by simp
    rw [h3] at h2
    calc |z.im + e| ≤ q * (4 * e) := h2.trans (by gcongr)
      _ = 4 * q * e := by ring
      _ ≤ _ := by gcongr

/-- The real part of the equation has a large root `x` if `d` is small, with the expansion
`2 d² x² = 1 + 3 d² + O(d⁴)`. -/
private lemma exists_real_root (X : ℝ) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ x : ℝ, X ≤ x ∧ 1 ≤ x ∧
      d ^ 2 + 1 + x * (plasmaDispersion x).re = 0 ∧ 1 / (2 * x ^ 2) ≤ d ^ 2 ∧
      |2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2| ≤ C * d ^ 4 := by
  obtain ⟨C, hC, hasy⟩ := exists_norm_one_add_mul_le
  set f : ℝ → ℝ := fun x => -(1 + x * (plasmaDispersion x).re) with hf
  have hfc : Continuous f := by
    have := differentiable_plasmaDispersion.continuous
    fun_prop
  have hfE {x : ℝ} (hx : 1 ≤ x) : |f x - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4)| ≤ C / x ^ 6 := by
    have hxn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 := (hasy x (by rwa [hxn]) (by
      rw [ofReal_im]
      have := abs_nonneg (x : ℂ).re
      linarith)).1
    rw [hxn] at h1
    have h2 := (abs_re_le_norm _).trans h1
    have h3 : (1 + x * plasmaDispersion x + (1 / (2 * (x : ℂ) ^ 2) + 3 / (4 * (x : ℂ) ^ 4))).re =
        -(f x - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4)) := by
      have h4 : (1 / (2 * (x : ℂ) ^ 2) + 3 / (4 * (x : ℂ) ^ 4)) =
          ((1 / (2 * x ^ 2) + 3 / (4 * x ^ 4) : ℝ) : ℂ) := by push_cast; ring
      rw [h4, add_re, add_re, re_ofReal_mul, ofReal_re, one_re, hf]
      ring
    rwa [h3, abs_neg] at h2
  set X₁ : ℝ := max (max X 1) (2 * C) with hX₁
  have hX₁X : X ≤ X₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hX₁1 : 1 ≤ X₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hX₁C : 2 * C ≤ X₁ := le_max_right _ _
  have hE {x : ℝ} (hx : X₁ ≤ x) : C / x ^ 6 ≤ 3 / (4 * x ^ 4) := by
    have hx0 : 0 < x := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 4 * C ≤ 3 * x ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ x ^ 4)
    calc C * (4 * x ^ 4) = 4 * C * x ^ 4 := by ring
      _ ≤ 3 * x ^ 2 * x ^ 4 := h2
      _ = 3 * x ^ 6 := by ring
  have hlow {x : ℝ} (hx : X₁ ≤ x) : 1 / (2 * x ^ 2) ≤ f x := by
    have h1 := (abs_le.mp (hfE (hX₁1.trans hx))).1
    have h2 := hE hx
    linarith
  have hup {x : ℝ} (hx : X₁ ≤ x) : f x ≤ 2 / x ^ 2 := by
    have hx1 := hX₁1.trans hx
    have h1 := (abs_le.mp (hfE hx1)).2
    have h2 := hE hx
    have h3 : 3 / (4 * x ^ 4) ≤ 3 / (4 * x ^ 2) := by gcongr; norm_num
    have h4 : 1 / (2 * x ^ 2) + 3 / (4 * x ^ 2) + 3 / (4 * x ^ 2) = 2 / x ^ 2 := by
      have : x ≠ 0 := by linarith
      field_simp
      norm_num
    linarith
  refine ⟨1 / (2 * X₁), 9 + 32 * C, by positivity, by positivity, fun d hd0 hd => ?_⟩
  have hdX : d ^ 2 ≤ f X₁ := by
    refine le_trans ?_ (hlow le_rfl)
    have h1 : d ^ 2 ≤ (1 / (2 * X₁)) ^ 2 := pow_le_pow_left₀ hd0.le hd.le 2
    refine h1.trans ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg X₁]
  set Y : ℝ := max X₁ (2 / d) with hY
  have hYX : X₁ ≤ Y := le_max_left _ _
  have hdY : f Y ≤ d ^ 2 := by
    refine (hup hYX).trans ?_
    have h1 : 2 / d ≤ Y := le_max_right _ _
    have hY0 : 0 < Y := by linarith
    rw [div_le_iff₀ hd0] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hYX hfc.continuousOn ⟨hdY, hdX⟩
  have hx1 : 1 ≤ x := hX₁1.trans hx.1
  have hx0 : 0 < x := by linarith
  have hlx := hlow hx.1
  rw [hfx] at hlx
  refine ⟨x, hX₁X.trans hx.1, hx1, ?_, hlx, ?_⟩
  · simp only [hf] at hfx
    linarith
  · have h1 := hfE hx1
    rw [hfx] at h1
    set E := d ^ 2 - 1 / (2 * x ^ 2) - 3 / (4 * x ^ 4) with hEdef
    have h2 : 2 * d ^ 2 * x ^ 2 - 1 - 3 * d ^ 2 = -(9 / (4 * x ^ 4)) + (2 * x ^ 2 - 3) * E := by
      rw [hEdef]
      field_simp
      ring
    have h3 : |2 * x ^ 2 - 3| ≤ 5 * x ^ 2 := by
      have := one_le_pow₀ hx1 (n := 2)
      rw [abs_le]
      constructor <;> linarith
    have h4 : (1 / (2 * x ^ 2)) ^ 2 ≤ (d ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hlx 2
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
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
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
  have hsqrt : √2 * √π = 4 * √(π / 8) := by
    have h1 : √(π / 8) = √π / √8 := Real.sqrt_div Real.pi_pos.le 8
    have h3 : √8 = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h1, h3]
    field_simp
    linear_combination 2 * h2
  have hexp : Real.exp (-x ^ 2) =
      Real.exp (-1 / (2 * d ^ 2) - 3 / 2) * Real.exp (-δ) := by
    rw [← Real.exp_add]
    congr 1
    rw [hδ, hA]
    field_simp
    ring
  have heG : √2 * d * e = G * (A ^ 2 * Real.exp (-δ)) := by
    have h1 : √2 * d * e = (√2 * √π) * d * x ^ 4 * Real.exp (-x ^ 2) := by rw [he]; ring
    rw [h1, hsqrt, hexp, hG, hA]
    field_simp
    ring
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
  have hM1 : 12 * K + C ≤ M := by linarith
  have hM2 : 8 * C + 2 * K + 12 ≤ M := by linarith
  refine ⟨min d₁ (min 1 (1 / M)), M, by positivity, hM0, fun d hd0 hd => ?_⟩
  have hdd₁ : d < d₁ := hd.trans_le (min_le_left _ _)
  have hd1 : d < 1 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdM : M * d ^ 2 ≤ 1 := by
    have h1 : d < 1 / M := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hM0] at h1
    nlinarith
  obtain ⟨x, hxX, hx1, hxeq, hxd, hxA⟩ := hreal d hd0 hdd₁
  obtain ⟨z, hz0, hzs, hzx, huniq, him⟩ := hroot x hxX d hxeq
  have hx0 : 0 < x := by linarith
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hdsq : 0 < d ^ 2 := by positivity
  have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith
  have hCd : C * d ^ 2 ≤ 1 / 1000 := by
    have : 1000 * C * d ^ 2 ≤ M * d ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hdsq.le
    linarith
  have hKd : K * d ^ 2 ≤ 1 / 1000 := by
    have : 1000 * K * d ^ 2 ≤ M * d ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hdsq.le
    linarith
  have h3d : 3 * d ^ 2 ≤ 1 / 1000 := by
    have : 1000 * 3 * d ^ 2 ≤ M * d ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hdsq.le
    linarith
  have hx2 : 1 / x ^ 2 ≤ 2 * d ^ 2 := by
    have : 1 / x ^ 2 = 2 * (1 / (2 * x ^ 2)) := by field_simp
    rw [this]
    linarith
  set A : ℝ := 2 * d ^ 2 * x ^ 2 with hA
  have hA1 : |A - 1| ≤ (C + 3) * d ^ 2 := by
    have h1 : A - 1 = (A - 1 - 3 * d ^ 2) + 3 * d ^ 2 := by ring
    calc |A - 1| ≤ |A - 1 - 3 * d ^ 2| + |3 * d ^ 2| := by
          conv_lhs => rw [h1]
          exact abs_add_le _ _
      _ ≤ C * d ^ 2 + 3 * d ^ 2 := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * d ^ 2)]
          gcongr
          exact hxA.trans (by gcongr)
      _ = _ := by ring
  -- The scaled real number `√2 d x`.
  set y : ℝ := √2 * d * x with hy
  have hy0 : 0 < y := by positivity
  have hyA : y ^ 2 = A := by rw [hy, hA, mul_pow, mul_pow, h2]
  have hy1 : |y - 1| ≤ 1 / 60 := by
    have h1 : |A - 1| ≤ 1 / 60 := hA1.trans (by linarith)
    have h3 : |A - 1| = |y - 1| * (y + 1) := by
      rw [← hyA, ← abs_of_pos (by linarith : 0 < y + 1), ← abs_mul]
      congr 1
      ring
    nlinarith [abs_nonneg (y - 1)]
  have hylow : 59 / 60 ≤ y := by linarith [(abs_le.mp hy1).1]
  have hscale (w : ℂ) : ‖((√2 * d : ℝ) : ℂ) * w - y‖ = √2 * d * ‖w - x‖ := by
    have h1 : ((√2 * d : ℝ) : ℂ) * w - y = ((√2 * d : ℝ) : ℂ) * (w - x) := by
      rw [hy]
      push_cast
      ring
    rw [h1, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have hy1' : ‖(y : ℂ) - 1‖ ≤ 1 / 60 := by
    have : (y : ℂ) - 1 = ((y - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real]
    exact hy1
  have hKx : K / x ^ 3 ≤ x / 1000 := by
    have h1 : K * (1 / x ^ 2) ≤ 1 / 500 := by
      have := mul_le_mul_of_nonneg_left hx2 hK.le
      linarith
    have h3 : K / x ^ 3 = K * (1 / x ^ 2) * (1 / x) := by field_simp
    have hX2 : 2 ≤ x := hX.trans hxX
    have h4 : 1 / x ≤ x / 2 := by
      rw [div_le_div_iff₀ hx0 (by norm_num)]
      nlinarith
    rw [h3]
    calc K * (1 / x ^ 2) * (1 / x) ≤ 1 / 500 * (x / 2) := by gcongr
      _ = _ := by ring
  refine ⟨z, hz0, hzs, ?_, fun w hw hw0 => huniq w ?_ hw0, ?_, ?_⟩
  · have h1 : ‖((√2 * d : ℝ) : ℂ) * z - y‖ ≤ y / 1000 := by
      rw [hscale]
      calc √2 * d * ‖z - x‖ ≤ √2 * d * (x / 1000) := by gcongr; exact hzx.trans hKx
        _ = y / 1000 := by rw [hy]; ring
    have h3 := norm_sub_le_norm_sub_add_norm_sub (((√2 * d : ℝ) : ℂ) * z) (y : ℂ) 1
    linarith [(abs_le.mp hy1).2]
  · rw [mem_closedBall, dist_eq_norm]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (((√2 * d : ℝ) : ℂ) * w) 1 (y : ℂ)
    rw [hscale, norm_sub_rev (1 : ℂ)] at h1
    have h3 : √2 * d * ‖w - x‖ ≤ √2 * d * (x / 10) := by
      have : √2 * d * (x / 10) = y / 10 := by rw [hy]; ring
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  · -- The real part.
    have h1 : |z.re - x| ≤ K / x ^ 3 := by
      have := (abs_re_le_norm (z - x)).trans hzx
      rwa [sub_re, ofReal_re] at this
    have h3 : |z.re + x| ≤ 3 * x := by
      have := abs_le.mp (h1.trans hKx)
      rw [abs_le]
      constructor <;> linarith
    refine (abs_re_sq_sub_le hx0 hK.le h1 h3 hxA hx2).trans
      (mul_le_mul_of_nonneg_right hM1 (by positivity))
  · -- The imaginary part.
    refine (abs_im_add_le hd0 hx0 hC.le hK.le hCd hKd h3d hA1 hxA hx2 him).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hdsq.le) (by positivity))
