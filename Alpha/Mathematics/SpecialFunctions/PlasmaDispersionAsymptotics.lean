/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionFunction
import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!

# Asymptotic expansions of Dawson's integral and the plasma dispersion function

Expansions for large argument with bounds for the remainder.

## i. Overview

Let `a j = (2 j)! / (4 ^ j j!)`, so that `√π a j` is the integral of `t ^ (2 j) exp (-t²)`. For
large `z` Dawson's integral has the expansion `F z ~ ∑ a j / (2 z ^ (2 j + 1))` in closed sectors
about the real axis with a half-angle less than `π / 4`. The plasma dispersion function has the
expansion `Z z ~ -∑ a j / z ^ (2 j + 1)` in closed sectors about the positive imaginary axis with a
half-angle less than `3 π / 4`. The sectors are given here by inequalities for real and imaginary
parts. After `n` terms the error is at most a constant divided by `|z| ^ (2 n + 1)`.

On the real axis the expansion of `Z` does not show the imaginary part, which is exponentially
small. The expansion of Dawson's integral and the identity `Z z = i √π exp (-z²) - 2 F z` retain
this part.

The proof for Dawson's integral compares solutions of the differential equation along rays. The
difference `R` of `F` and the sum of `n` terms satisfies `R' + 2 z R = a n / z ^ (2 n)`.

## ii. Key results

- `norm_dawson_sub_dawsonSum_le` : The expansion of Dawson's integral.
- `norm_plasmaDispersion_add_dawsonSum_le_of_im_pos` : An explicit bound in the upper half-plane.
- `exists_norm_plasmaDispersion_add_dawsonSum_le` : The expansion of the plasma dispersion function.

## iii. Table of contents

- A. The coefficients
- B. Dawson's integral in a sector about the real axis
- C. The plasma dispersion function

## iv. References

* [B. D. Fried and S. D. Conte, *The Plasma Dispersion Function*][friedconte1961]
* [A. Beresnyak, *NRL Plasma Formulary*][beresnyak2023], page 30
-/

public section

open Complex MeasureTheory Filter Topology Set

open scoped Real

/-!

## A. The coefficients

-/

/-- The coefficients `1, 1/2, 3/4, 15/8, …` of the asymptotic expansion of Dawson's integral. They
are the moments of even order of the function `π^(-1/2) exp (-t²)`. -/
@[expose] noncomputable def dawsonCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * n + 1) / 2 * dawsonCoeff n

/-- The first coefficient. -/
@[simp]
lemma dawsonCoeff_zero : dawsonCoeff 0 = 1 := rfl

/-- The recurrence for the coefficients of the asymptotic expansion. -/
lemma dawsonCoeff_succ (n : ℕ) : dawsonCoeff (n + 1) = (2 * n + 1) / 2 * dawsonCoeff n := rfl

/-- The coefficients of the asymptotic expansion are positive. -/
lemma dawsonCoeff_pos (n : ℕ) : 0 < dawsonCoeff n := by
  induction n with
  | zero => simp
  | succ n ih => rw [dawsonCoeff_succ]; positivity

/-- The coefficients of the asymptotic expansion in terms of factorials. -/
lemma dawsonCoeff_eq (n : ℕ) : dawsonCoeff n = (2 * n).factorial / (4 ^ n * n.factorial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [dawsonCoeff_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The sum of the first `n` terms of the asymptotic expansion of Dawson's integral. -/
@[expose] noncomputable def dawsonSum (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, (dawsonCoeff j : ℂ) / (2 * z ^ (2 * j + 1))

/-- Adding a term to the asymptotic expansion. -/
lemma dawsonSum_succ (n : ℕ) (z : ℂ) :
    dawsonSum (n + 1) z = dawsonSum n z + (dawsonCoeff n : ℂ) / (2 * z ^ (2 * n + 1)) :=
  Finset.sum_range_succ _ _

/-- The expansion without terms. -/
@[simp]
lemma dawsonSum_zero (z : ℂ) : dawsonSum 0 z = 0 := rfl

/-- The sum of the first terms of the asymptotic expansion is an odd function. -/
lemma dawsonSum_neg (n : ℕ) (z : ℂ) : dawsonSum n (-z) = -dawsonSum n z := by
  rw [dawsonSum, dawsonSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Odd.neg_pow ⟨j, rfl⟩, mul_neg, div_neg]

/-- The sum `S` of the first `n` terms of the asymptotic expansion satisfies Dawson's equation
`S' = 1 - 2 z S` up to the term `-a n / z ^ (2 n)`. -/
lemma hasDerivAt_dawsonSum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (dawsonSum n) (1 - 2 * z * dawsonSum n z - dawsonCoeff n / z ^ (2 * n)) z := by
  induction n with
  | zero =>
    have h : dawsonSum 0 = fun _ => 0 := funext dawsonSum_zero
    rw [h]
    simpa using hasDerivAt_const z (0 : ℂ)
  | succ n ih =>
    have h1 : HasDerivAt (fun z : ℂ => (dawsonCoeff n : ℂ) / (2 * z ^ (2 * n + 1)))
        (-((dawsonCoeff n : ℂ) * (2 * ((2 * n + 1 : ℕ) * z ^ (2 * n)))) /
          (2 * z ^ (2 * n + 1)) ^ 2) z := by
      have h := (hasDerivAt_pow (2 * n + 1) z).const_mul (2 : ℂ)
      simpa using (hasDerivAt_const z (dawsonCoeff n : ℂ)).fun_div h
        (mul_ne_zero two_ne_zero (pow_ne_zero _ hz))
    have h2 : dawsonSum (n + 1) =
        fun z => dawsonSum n z + (dawsonCoeff n : ℂ) / (2 * z ^ (2 * n + 1)) :=
      funext (dawsonSum_succ n)
    rw [h2]
    refine (ih.fun_add h1).congr_deriv ?_
    rw [dawsonCoeff_succ]
    push_cast
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_succ z (2 * n), pow_add z (2 * n) 2]
    have h3 : z ^ (2 * n) ≠ 0 := pow_ne_zero _ hz
    field_simp
    ring

/-!

## B. Dawson's integral in a sector about the real axis

-/

/-- The remainder of the asymptotic sum for Dawson's integral, multiplied by `exp z²`, has a
derivative with a single term. -/
private lemma hasDerivAt_exp_sq_mul_dawson_sub (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => exp (w ^ 2) * (TauCeti.dawson w - dawsonSum n w))
      (exp (z ^ 2) * (dawsonCoeff n / z ^ (2 * n))) z := by
  have h3 : HasDerivAt (fun w : ℂ => exp (w ^ 2)) (exp (z ^ 2) * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).cexp
  refine (h3.fun_mul ((TauCeti.hasDerivAt_dawson _).fun_sub
    (hasDerivAt_dawsonSum n hz))).congr_deriv ?_
  ring

/-- The derivative of the comparison function `K exp (b x²) / x ^ (2 n + 1)`. -/
private lemma hasDerivAt_exp_sq_div_pow (n : ℕ) (K b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => K * Real.exp (b * x ^ 2) / x ^ (2 * n + 1))
      (K * Real.exp (b * x ^ 2) * (2 * b - (2 * n + 1) / x ^ 2) / x ^ (2 * n)) x := by
  have h1 : HasDerivAt (fun x : ℝ => K * Real.exp (b * x ^ 2))
      (K * (Real.exp (b * x ^ 2) * (b * (2 * x)))) x := by
    simpa using (((hasDerivAt_pow 2 x).const_mul b).exp).const_mul K
  refine (h1.fun_div (hasDerivAt_pow (2 * n + 1) x) (by positivity)).congr_deriv ?_
  push_cast
  rw [pow_succ x (2 * n)]
  have h3 : x ^ (2 * n) ≠ 0 := pow_ne_zero _ hx.ne'
  field_simp

/-- The inequality between the derivatives of the remainder and of the comparison function, without
the common factors. It holds for `x ≥ 1` with `x ≥ (2 n + 1) / c`. -/
private lemma dawsonCoeff_le_mul_sub (n : ℕ) {b c x K : ℝ} (hc : 0 < c) (hcb : c ≤ b)
    (hx1 : 1 ≤ x) (hx : (2 * n + 1) / c ≤ x) (hK : dawsonCoeff n / c ≤ K) :
    dawsonCoeff n ≤ K * (2 * b - (2 * n + 1) / x ^ 2) := by
  have hK0 : 0 < K := (div_pos (dawsonCoeff_pos n) hc).trans_le hK
  have h1 : (2 * n + 1) / x ^ 2 ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hc] at hx
    nlinarith [mul_le_mul_of_nonneg_left hx1 (mul_pos hc (zero_lt_one.trans_le hx1)).le]
  rw [div_le_iff₀ hc] at hK
  exact hK.trans (mul_le_mul_of_nonneg_left (by linarith) hK0.le)

/-- The comparison of the remainder along a ray. -/
private lemma norm_remainder_le_of_ray (n : ℕ) {c s₀ K : ℝ} {ζ : ℂ} (hc : 0 < c) (hs₀ : 1 ≤ s₀)
    (hs₀n : (2 * n + 1) / c ≤ s₀) (hζ : ‖ζ‖ = 1) (hζc : c ≤ (ζ ^ 2).re)
    (hK : dawsonCoeff n / c ≤ K)
    (h0 : ‖TauCeti.dawson (s₀ * ζ) - dawsonSum n (s₀ * ζ)‖ ≤ K / s₀ ^ (2 * n + 1)) {s : ℝ}
    (hs : s₀ ≤ s) :
    ‖TauCeti.dawson (s * ζ) - dawsonSum n (s * ζ)‖ ≤ K / s ^ (2 * n + 1) := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  set b := (ζ ^ 2).re with hb
  set φ : ℝ → ℂ := fun s => exp ((s * ζ) ^ 2) *
    (TauCeti.dawson (s * ζ) - dawsonSum n (s * ζ)) with hφ
  set φ' : ℝ → ℂ := fun s => exp ((s * ζ) ^ 2) * (dawsonCoeff n / (s * ζ) ^ (2 * n)) * ζ with hφ'
  have hexp (x : ℝ) : ‖exp ((x * ζ) ^ 2)‖ = Real.exp (b * x ^ 2) := by
    rw [norm_exp, mul_pow, ← ofReal_pow, re_ofReal_mul, mul_comm]
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt φ (φ' x) x := by
    have h1 : HasDerivAt (fun x : ℝ => (x * ζ : ℂ)) ζ x := by
      simpa using (hasDerivAt_id x).ofReal_comp.mul_const ζ
    exact (hasDerivAt_exp_sq_mul_dawson_sub n
      (mul_ne_zero (by exact_mod_cast hx.ne') hζ0)).comp x h1
  have hpos {x : ℝ} (hx : x ∈ Icc s₀ s) : 0 < x := by linarith [hx.1]
  -- the comparison function grows faster than the remainder
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := φ) (f' := φ')
    (a := s₀) (b := s)
    (fun x hx => (hd (hpos hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hd (hpos (Ico_subset_Icc_self hx))).hasDerivWithinAt)
    (B := fun x => K * Real.exp (b * x ^ 2) / x ^ (2 * n + 1))
    (B' := fun x => K * Real.exp (b * x ^ 2) * (2 * b - (2 * n + 1) / x ^ 2) / x ^ (2 * n))
    (by
      simp only [hφ]
      rw [norm_mul, hexp, mul_comm K, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
    (fun x hx => (hasDerivAt_exp_sq_div_pow n K b
      (hpos hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_exp_sq_div_pow n K b
      (hpos (Ico_subset_Icc_self hx))).hasDerivWithinAt)
    (fun x hx => by
      have hx0 := hpos (Ico_subset_Icc_self hx)
      have h2 := dawsonCoeff_le_mul_sub n hc hζc (hs₀.trans hx.1) (hs₀n.trans hx.1) hK
      simp only [hφ']
      rw [norm_mul, norm_mul, hζ, hexp, mul_one, norm_div, norm_pow, norm_mul, hζ, mul_one,
        norm_real, norm_real, Real.norm_of_nonneg hx0.le,
        Real.norm_of_nonneg (dawsonCoeff_pos n).le, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [mul_comm K, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    (right_mem_Icc.mpr hs)
  simp only [hφ] at key
  rw [norm_mul, hexp, mul_comm K, mul_div_assoc] at key
  exact le_of_mul_le_mul_left key (Real.exp_pos _)

/-- The asymptotic expansion of Dawson's integral in the sector `c |z|² ≤ Re z²` about the real
axis, for any `c > 0`. The error after `n` terms is at most a constant times `|z| ^ (-(2 n + 1))`
for `|z| ≥ 1`. -/
lemma norm_dawson_sub_dawsonSum_le (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → c * ‖z‖ ^ 2 ≤ (z ^ 2).re →
      ‖TauCeti.dawson z - dawsonSum n z‖ ≤ C / ‖z‖ ^ (2 * n + 1) := by
  set s₀ : ℝ := max 1 ((2 * n + 1) / c) with hs₀
  have h1 : 1 ≤ s₀ := le_max_left _ _
  have hcomp : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ s₀} := by
    have h : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ s₀} = Metric.closedBall 0 s₀ ∩ {z | 1 ≤ ‖z‖} := by
      ext z
      simp [and_comm]
    rw [h]
    exact (isCompact_closedBall 0 s₀).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (fun z => TauCeti.dawson z - dawsonSum n z)
      {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ s₀} := fun z hz =>
    (TauCeti.differentiable_dawson.continuous.continuousAt.sub (hasDerivAt_dawsonSum n
      (norm_pos_iff.mp (by linarith [hz.1]))).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  set K : ℝ := max (dawsonCoeff n / c) (M * s₀ ^ (2 * n + 1)) with hK
  have hK0 : 0 < K := (div_pos (dawsonCoeff_pos n) hc).trans_le (le_max_left _ _)
  have hMK : M * s₀ ^ (2 * n + 1) ≤ K := le_max_right _ _
  have hsmall {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz2 : ‖z‖ ≤ s₀) :
      ‖TauCeti.dawson z - dawsonSum n z‖ ≤ K / ‖z‖ ^ (2 * n + 1) := by
    have hM' := hM z ⟨hz1, hz2⟩
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul hM' (pow_le_pow_left₀ (norm_nonneg _) hz2 _) (by positivity)
      ((norm_nonneg _).trans hM')).trans hMK
  refine ⟨K, hK0, fun z hz1 hz2 => ?_⟩
  rcases le_total ‖z‖ s₀ with h | h
  · exact hsmall hz1 h
  · have hz0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖z‖ ≠ 0)
    set ζ : ℂ := z / ‖z‖ with hζ
    have hzζ : (‖z‖ : ℂ) * ζ = z := by rw [hζ]; field_simp
    have hζ1 : ‖ζ‖ = 1 := by
      rw [hζ, norm_div, norm_real, norm_norm, div_self (by linarith)]
    have hζc : c ≤ (ζ ^ 2).re := by
      rw [hζ, div_pow, ← ofReal_pow, div_ofReal_re, le_div_iff₀ (by positivity)]
      exact hz2
    have hs₀n : ‖(s₀ : ℂ) * ζ‖ = s₀ := by
      rw [norm_mul, hζ1, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    have h0 := hsmall (z := s₀ * ζ) (by rw [hs₀n]; exact h1) hs₀n.le
    rw [hs₀n] at h0
    have := norm_remainder_le_of_ray n hc h1 (le_max_right _ _) hζ1 hζc (le_max_left _ _) h0 h
    rwa [hzζ] at this

/-!

## C. The plasma dispersion function

-/

/-- The moments of the Gaussian function. -/
private lemma integral_pow_add_two_mul_gaussian (n : ℕ) :
    ∫ t : ℝ, (t : ℂ) ^ (n + 2) * exp (-(t : ℂ) ^ 2) =
      (n + 1) / 2 * ∫ t : ℝ, (t : ℂ) ^ n * exp (-(t : ℂ) ^ 2) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1) * exp (-(t : ℂ) ^ 2))
      ((n + 1) * ((t : ℂ) ^ n * exp (-(t : ℂ) ^ 2)) -
        2 * ((t : ℂ) ^ (n + 2) * exp (-(t : ℂ) ^ 2))) t := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ (n + 1) * exp (-z ^ 2))
        ((n + 1) * ((t : ℂ) ^ n * exp (-(t : ℂ) ^ 2)) -
          2 * ((t : ℂ) ^ (n + 2) * exp (-(t : ℂ) ^ 2))) t := by
      refine ((hasDerivAt_pow (n + 1) (t : ℂ)).fun_mul
        (hasDerivAt_pow 2 (t : ℂ)).fun_neg.cexp).congr_deriv ?_
      push_cast
      ring
    exact h1.comp_ofReal
  have hi1 := (integrable_pow_mul_gaussian n).const_mul ((n : ℂ) + 1)
  have hi2 := (integrable_pow_mul_gaussian (n + 2)).const_mul (2 : ℂ)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi1.sub hi2)
    (integrable_pow_mul_gaussian (n + 1))
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at h
  linear_combination -h / 2

/-- The moments of even order of the Gaussian function. -/
lemma integral_even_pow_mul_gaussian (n : ℕ) :
    ∫ t : ℝ, (t : ℂ) ^ (2 * n) * exp (-(t : ℂ) ^ 2) = (√π : ℝ) * dawsonCoeff n := by
  induction n with
  | zero =>
    have h := integral_gaussian (1 : ℝ)
    simp only [neg_mul, one_mul, div_one] at h
    simp only [mul_zero, pow_zero, one_mul, dawsonCoeff_zero, ofReal_one, mul_one]
    rw [← h, ← integral_complex_ofReal]
    simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, integral_pow_add_two_mul_gaussian, ih,
      dawsonCoeff_succ]
    push_cast
    ring

/-- The moments of odd order of the Gaussian function vanish. -/
lemma integral_odd_pow_mul_gaussian (n : ℕ) :
    ∫ t : ℝ, (t : ℂ) ^ (2 * n + 1) * exp (-(t : ℂ) ^ 2) = 0 := by
  have h : ∫ t : ℝ, (t : ℂ) ^ (2 * n + 1) * exp (-(t : ℂ) ^ 2) =
      -∫ t : ℝ, (t : ℂ) ^ (2 * n + 1) * exp (-(t : ℂ) ^ 2) := by
    conv_lhs => rw [← integral_neg_eq_self]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ofReal_neg, neg_sq]
    rw [Odd.neg_pow ⟨n, rfl⟩, neg_mul]
  linear_combination h / 2

/-- The remainder of the asymptotic expansion of the plasma dispersion function in the upper
half-plane is an integral. -/
lemma plasmaDispersion_add_dawsonSum_eq_integral (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    plasmaDispersion z + 2 * dawsonSum n z = ((√π : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, (t : ℂ) ^ (2 * n) * exp (-(t : ℂ) ^ 2) / (t - z)) / z ^ (2 * n) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  induction n with
  | zero => simp [plasmaDispersion_eq_integral hz]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, integral_pow_succ_mul_gaussian_div_sub hz.ne',
      integral_pow_succ_mul_gaussian_div_sub hz.ne', integral_odd_pow_mul_gaussian,
      integral_even_pow_mul_gaussian, dawsonSum_succ, mul_add, ← add_assoc, ih]
    field_simp
    ring

/-- The asymptotic expansion of the plasma dispersion function in the upper half-plane, with an
explicit bound of the error. -/
lemma norm_plasmaDispersion_add_dawsonSum_le_of_im_pos (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ‖plasmaDispersion z + 2 * dawsonSum n z‖ ≤ dawsonCoeff n / (z.im * ‖z‖ ^ (2 * n)) := by
  have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hz0 : 0 < ‖z‖ := hz.trans_le (z.im_le_norm)
  have him (t : ℝ) : z.im ≤ ‖(t : ℂ) - z‖ := by
    have h := abs_im_le_norm ((t : ℂ) - z)
    rw [sub_im, ofReal_im, zero_sub, abs_neg] at h
    exact (le_abs_self _).trans h
  have hn (t : ℝ) : ‖(t : ℂ) ^ (2 * n) * exp (-(t : ℂ) ^ 2)‖ = t ^ (2 * n) * Real.exp (-t ^ 2) := by
    rw [norm_mul, norm_pow, norm_real, norm_exp, pow_mul, Real.norm_eq_abs, sq_abs, ← pow_mul]
    norm_cast
  have hmom : ∫ t : ℝ, t ^ (2 * n) * Real.exp (-t ^ 2) = √π * dawsonCoeff n := by
    have h := integral_even_pow_mul_gaussian n
    have h2 : ∫ t : ℝ, (t : ℂ) ^ (2 * n) * exp (-(t : ℂ) ^ 2) =
        ((∫ t : ℝ, t ^ (2 * n) * Real.exp (-t ^ 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp
    rw [h2] at h
    exact_mod_cast h
  have hint : Integrable fun t : ℝ => t ^ (2 * n) * Real.exp (-t ^ 2) / z.im := by
    have h := (integrable_pow_mul_gaussian (2 * n)).norm
    simp only [hn] at h
    exact h.div_const _
  have hb : ‖∫ t : ℝ, (t : ℂ) ^ (2 * n) * exp (-(t : ℂ) ^ 2) / (t - z)‖ ≤
      √π * dawsonCoeff n / z.im := by
    rw [← hmom, ← integral_div]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)
    rw [norm_div, hn]
    exact div_le_div_of_nonneg_left (mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le)
      hz (him t)
  rw [plasmaDispersion_add_dawsonSum_eq_integral n hz, norm_div, norm_mul, norm_inv, norm_real,
    Real.norm_of_nonneg hπ.le, norm_pow]
  calc (√π)⁻¹ * ‖∫ t : ℝ, (t : ℂ) ^ (2 * n) * exp (-(t : ℂ) ^ 2) / (t - z)‖ / ‖z‖ ^ (2 * n)
      ≤ (√π)⁻¹ * (√π * dawsonCoeff n / z.im) / ‖z‖ ^ (2 * n) := by gcongr
    _ = dawsonCoeff n / (z.im * ‖z‖ ^ (2 * n)) := by field_simp

/-- For every `m` and `c > 0` the function `x ^ m exp (-c x²)` is bounded for `x ≥ 0`. -/
private lemma exists_pow_mul_exp_neg_le (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-(c * x ^ 2)) ≤ C / x ^ m := by
  refine ⟨m.factorial / c ^ m, by positivity, fun x hx => ?_⟩
  have h1 : (c * x ^ 2) ^ m / m.factorial ≤ Real.exp (c * x ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  have h2 : (c * x) ^ m ≤ (c * x ^ 2) ^ m := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hc.le) m
    nlinarith
  have hm : (0 : ℝ) < m.factorial := by positivity
  rw [Real.exp_neg, div_div, ← mul_pow, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  exact (div_le_div_of_nonneg_right h2 hm.le).trans h1

/-- In the sector `|Im z| ≤ μ |Re z|` with `μ < 1` the real part of `z²` is at least
`((1 - μ²) / 2) |z|²`. -/
private lemma mul_sq_norm_le_re_sq {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {z : ℂ}
    (hz : |z.im| ≤ μ * |z.re|) : (1 - μ ^ 2) / 2 * ‖z‖ ^ 2 ≤ (z ^ 2).re := by
  have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hsq : z.im ^ 2 ≤ μ ^ 2 * z.re ^ 2 := by
    rw [← sq_abs z.im, ← sq_abs z.re, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have h3 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, mul_re]; ring
  have h4 : μ ^ 2 ≤ 1 := by nlinarith
  rw [h3, hns]
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg z.re), sq_nonneg z.re, sq_nonneg z.im,
    mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hsq), sq_nonneg μ]

/-- The asymptotic expansion of the plasma dispersion function in the sector `c |z|² ≤ Re z²` about
the real axis, where the term with `exp (-z²)` is smaller than each power of `1 / |z|`. -/
private lemma exists_norm_plasmaDispersion_add_dawsonSum_le_of_re (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → c * ‖z‖ ^ 2 ≤ (z ^ 2).re →
      ‖plasmaDispersion z + 2 * dawsonSum n z‖ ≤ C / ‖z‖ ^ (2 * n + 1) := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_dawson_sub_dawsonSum_le n hc
  obtain ⟨C₂, hC₂, h₂⟩ := exists_pow_mul_exp_neg_le (2 * n + 1) hc
  refine ⟨√π * C₂ + 2 * C₁, by positivity, fun z hz1 hre => ?_⟩
  have h5 : ‖exp (-z ^ 2)‖ ≤ C₂ / ‖z‖ ^ (2 * n + 1) := by
    rw [norm_exp, neg_re]
    exact (Real.exp_le_exp.mpr (neg_le_neg hre)).trans (h₂ ‖z‖ hz1)
  have h6 : plasmaDispersion z + 2 * dawsonSum n z =
      I * (√π : ℝ) * exp (-z ^ 2) - 2 * (TauCeti.dawson z - dawsonSum n z) := by
    rw [plasmaDispersion_def]
    ring
  rw [h6]
  calc ‖I * (√π : ℝ) * exp (-z ^ 2) - 2 * (TauCeti.dawson z - dawsonSum n z)‖
      ≤ √π * ‖exp (-z ^ 2)‖ + 2 * ‖TauCeti.dawson z - dawsonSum n z‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        norm_num
    _ ≤ √π * (C₂ / ‖z‖ ^ (2 * n + 1)) + 2 * (C₁ / ‖z‖ ^ (2 * n + 1)) := by
        gcongr
        exact h₁ z hz1 hre
    _ = _ := by ring

/-- The asymptotic expansion of the plasma dispersion function in the sector `μ |z| ≤ 2 Im z` in
the upper half-plane. -/
private lemma norm_plasmaDispersion_add_dawsonSum_le_of_le_im (n : ℕ) {μ : ℝ} (hμ : 0 < μ) {z : ℂ}
    (hz : 0 < ‖z‖) (h : μ * ‖z‖ ≤ 2 * z.im) :
    ‖plasmaDispersion z + 2 * dawsonSum n z‖ ≤ 2 * dawsonCoeff n / μ / ‖z‖ ^ (2 * n + 1) := by
  have ha := dawsonCoeff_pos n
  have hμz : 0 < μ * ‖z‖ := mul_pos hμ hz
  refine (norm_plasmaDispersion_add_dawsonSum_le_of_im_pos n (by linarith)).trans ?_
  calc dawsonCoeff n / (z.im * ‖z‖ ^ (2 * n))
      ≤ dawsonCoeff n / (μ * ‖z‖ / 2 * ‖z‖ ^ (2 * n)) := by
        gcongr
        linarith
    _ = 2 * dawsonCoeff n / μ / ‖z‖ ^ (2 * n + 1) := by
        rw [pow_succ]
        field_simp

/-- The asymptotic expansion of the plasma dispersion function in the sector
`-κ |Re z| ≤ Im z` with `κ < 1`. For `0 < κ` this sector contains the upper half-plane and the real
axis, and its boundary rays make an angle less than `π / 4` with the real axis. The error after `n`
terms is at most a constant times `|z| ^ (-(2 n + 1))` for `|z| ≥ 1`. -/
lemma exists_norm_plasmaDispersion_add_dawsonSum_le (n : ℕ) {κ : ℝ} (hκ : κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → -(κ * |z.re|) ≤ z.im →
      ‖plasmaDispersion z + 2 * dawsonSum n z‖ ≤ C / ‖z‖ ^ (2 * n + 1) := by
  -- The sector about the real axis is given by `|Im z| ≤ μ |Re z|`.
  set μ : ℝ := max κ (1 / 2) with hμ
  have hμ0 : 0 < μ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hμ1 : μ < 1 := max_lt hκ (by norm_num)
  have hc0 : 0 < (1 - μ ^ 2) / 2 := by nlinarith
  obtain ⟨C, hC, h₁⟩ := exists_norm_plasmaDispersion_add_dawsonSum_le_of_re n hc0
  have ha : 0 < 2 * dawsonCoeff n / μ := by
    have := dawsonCoeff_pos n
    positivity
  refine ⟨C + 2 * dawsonCoeff n / μ, by positivity, fun z hz1 hz => ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  by_cases hs : |z.im| ≤ μ * |z.re|
  · refine (h₁ z hz1 (mul_sq_norm_le_re_sq hμ0.le hμ1 hs)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · push Not at hs
    have him : 0 < z.im := by
      by_contra h
      rw [abs_of_nonpos (not_lt.mp h)] at hs
      have : κ * |z.re| ≤ μ * |z.re| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      linarith
    rw [abs_of_pos him] at hs
    have h7 : μ * ‖z‖ ≤ 2 * z.im := by
      have := norm_le_abs_re_add_abs_im z
      rw [abs_of_pos him] at this
      nlinarith
    refine (norm_plasmaDispersion_add_dawsonSum_le_of_le_im n hμ0 hz0 h7).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
