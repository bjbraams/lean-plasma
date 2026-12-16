/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
/-!

# The bounded solution of `y'' = x² y - x`

Existence, uniqueness and an integral formula for the bounded solution.

## i. Overview

The equation `y'' = x² y - x` has exactly one bounded solution on the real line. It is the odd
function

`y x = (x / 2) ∫ θ in 0..π/2, √(cos θ) exp (-(x² / 2) sin θ)`.

This module proves the equation, the uniqueness, and the formula

`∫ (1 - x y) = √(2 π) ∫ θ in 0..π/2, √(sin θ cos θ)`.

The integral representation is the integral of the semigroup of the harmonic oscillator
`-d²/dx² + x²` applied to the function `x`, after a change of variables. The equation occurs in the
theory of resistive instabilities of a plasma.

## ii. Key results

- `Real.forcedOscillator` : The bounded solution.
- `Real.forcedOscillatorConst` : The value of the integral of `1 - x y`.
- `Real.hasDerivAt_forcedOscillator`, `Real.hasDerivAt_forcedOscillatorDeriv` : The equation.
- `Real.abs_forcedOscillator_le` : The solution is bounded.
- `Real.eq_zero_of_bounded_of_oscillator` : The equation `y'' = x² y` has no bounded solution except
  zero.
- `Real.eq_forcedOscillator` : The uniqueness.
- `Real.integral_one_sub_mul_forcedOscillator` : The integral of `1 - x y`.
- `Real.forcedOscillatorConst_eq` : The integral in terms of the Gamma function.

## iii. Table of contents

- A. Exponential moments
- B. The solution
- C. The integral of `1 - x y`

## iv. References

* None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace Real

/-!

## A. Exponential moments

-/

/-- The integral of `sin θ ^ n √(cos θ) exp (-z sin θ)` over `[0, π / 2]`. -/
noncomputable def oscillatorMoment (n : ℕ) (z : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π / 2, sin θ ^ n * √(cos θ) * exp (-(z * sin θ))

/-- The integrand of a moment is continuous. -/
private lemma continuous_moment (n : ℕ) (z : ℝ) :
    Continuous fun θ => sin θ ^ n * √(cos θ) * exp (-(z * sin θ)) := by fun_prop

/-- The derivative of a moment is minus the next moment. -/
lemma hasDerivAt_oscillatorMoment (n : ℕ) (z : ℝ) :
    HasDerivAt (oscillatorMoment n) (-oscillatorMoment (n + 1) z) z := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := π / 2) (F := fun z θ => sin θ ^ n * √(cos θ) * exp (-(z * sin θ)))
    (F' := fun z θ => -(sin θ ^ (n + 1) * √(cos θ) * exp (-(z * sin θ)))) (x₀ := z)
    (bound := fun _ => exp (|z| + 1)) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun z => (continuous_moment n z).aestronglyMeasurable)
    ((continuous_moment n z).intervalIntegrable _ _)
    (continuous_moment (n + 1) z).neg.aestronglyMeasurable
    (Eventually.of_forall fun θ _ x hx => ?_) (by simp)
    (Eventually.of_forall fun θ _ x _ => ?_)
  · refine h.2.congr_deriv ?_
    rw [oscillatorMoment, ← intervalIntegral.integral_neg]
  · rw [Metric.mem_ball, dist_eq] at hx
    have h1 : |x| ≤ |z| + 1 := by
      have := abs_sub_abs_le_abs_sub x z
      linarith
    have h2 : |sin θ ^ (n + 1) * √(cos θ)| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_of_nonneg (sqrt_nonneg _)]
      exact (mul_le_of_le_one_left (sqrt_nonneg _) (pow_le_one₀ (abs_nonneg _)
        (abs_sin_le_one θ))).trans (sqrt_le_one.mpr (cos_le_one θ))
    have h3 : -(x * sin θ) ≤ |z| + 1 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg x) (abs_sin_le_one θ)).trans h1
    rw [norm_neg, norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), ← one_mul (exp (|z| + 1))]
    exact mul_le_mul h2 (exp_le_exp.mpr h3) (exp_pos _).le zero_le_one
  · have h1 := (((hasDerivAt_id' x).mul_const (sin θ)).fun_neg.exp).const_mul
      (sin θ ^ n * √(cos θ))
    refine h1.congr_deriv ?_
    ring

/-- A relation between three consecutive moments. -/
lemma oscillatorMoment_relation (z : ℝ) :
    3 / 2 * oscillatorMoment 1 z + z * oscillatorMoment 0 z - z * oscillatorMoment 2 z = 1 := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hcont (n : ℕ) := (continuous_moment n z).intervalIntegrable (μ := volume) 0 (π / 2)
  have hder : ∀ θ ∈ Ioo 0 (π / 2), HasDerivAt
      (fun θ => -(cos θ * √(cos θ) * exp (-(z * sin θ))))
      (3 / 2 * (sin θ ^ 1 * √(cos θ) * exp (-(z * sin θ))) +
        z * (sin θ ^ 0 * √(cos θ) * exp (-(z * sin θ))) -
          z * (sin θ ^ 2 * √(cos θ) * exp (-(z * sin θ)))) θ := by
    intro θ hθ
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hs : √(cos θ) ≠ 0 := (sqrt_pos.mpr hc).ne'
    have hs2 : √(cos θ) * √(cos θ) = cos θ := mul_self_sqrt hc.le
    have h1 := (hasDerivAt_cos θ).sqrt hc.ne'
    have h2 := (((hasDerivAt_sin θ).const_mul z).fun_neg).exp
    refine ((((hasDerivAt_cos θ).fun_mul h1).fun_mul h2).fun_neg).congr_deriv ?_
    have h3 : cos θ * (-sin θ / (2 * √(cos θ))) = -sin θ * √(cos θ) / 2 := by
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero two_ne_zero hs) two_ne_zero]
      linear_combination (2 * sin θ) * hs2
    rw [h3]
    linear_combination (z * √(cos θ) * exp (-(z * sin θ))) * sin_sq_add_cos_sq θ
  have h := integral_eq_sub_of_hasDerivAt_of_le hπ (by fun_prop) hder
    ((((hcont 1).const_mul _).add ((hcont 0).const_mul _)).sub ((hcont 2).const_mul _))
  rw [intervalIntegral.integral_sub (((hcont 1).const_mul _).add ((hcont 0).const_mul _))
    ((hcont 2).const_mul _), intervalIntegral.integral_add ((hcont 1).const_mul _)
      ((hcont 0).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simpa [oscillatorMoment] using h

/-!

## B. The solution

-/

/-- The bounded solution of the equation `y'' = x² y - x`. -/
noncomputable def forcedOscillator (x : ℝ) : ℝ :=
  x / 2 * ∫ θ in (0 : ℝ)..π / 2, √(cos θ) * exp (-(x ^ 2 / 2 * sin θ))

/-- The derivative of the function `forcedOscillator`. -/
noncomputable def forcedOscillatorDeriv (x : ℝ) : ℝ :=
  oscillatorMoment 0 (x ^ 2 / 2) / 2 - x ^ 2 / 2 * oscillatorMoment 1 (x ^ 2 / 2)

/-- The solution in terms of the moment of order zero. -/
private lemma forcedOscillator_eq (x : ℝ) :
    forcedOscillator x = x / 2 * oscillatorMoment 0 (x ^ 2 / 2) := by
  simp [forcedOscillator, oscillatorMoment]

/-- The solution is an odd function. -/
lemma forcedOscillator_neg (x : ℝ) : forcedOscillator (-x) = -forcedOscillator x := by
  simp [forcedOscillator, neg_div]

/-- The derivative of a moment at `x² / 2` with respect to `x`. -/
private lemma hasDerivAt_moment_sq (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => oscillatorMoment n (x ^ 2 / 2))
      (-oscillatorMoment (n + 1) (x ^ 2 / 2) * x) x := by
  have h := (hasDerivAt_oscillatorMoment n (x ^ 2 / 2)).comp x ((hasDerivAt_pow 2 x).div_const 2)
  refine h.congr_deriv ?_
  push_cast
  ring

/-- The function `forcedOscillatorDeriv` is the derivative of `forcedOscillator`. -/
lemma hasDerivAt_forcedOscillator (x : ℝ) :
    HasDerivAt forcedOscillator (forcedOscillatorDeriv x) x := by
  rw [funext forcedOscillator_eq]
  refine (((hasDerivAt_id' x).div_const 2).fun_mul (hasDerivAt_moment_sq 0 x)).congr_deriv ?_
  rw [forcedOscillatorDeriv]
  ring

/-- The function `forcedOscillator` satisfies the equation `y'' = x² y - x`. -/
lemma hasDerivAt_forcedOscillatorDeriv (x : ℝ) :
    HasDerivAt forcedOscillatorDeriv (x ^ 2 * forcedOscillator x - x) x := by
  refine (((hasDerivAt_moment_sq 0 x).div_const 2).fun_sub
    (((hasDerivAt_pow 2 x).div_const 2).fun_mul (hasDerivAt_moment_sq 1 x))).congr_deriv ?_
  rw [forcedOscillator_eq]
  push_cast
  linear_combination -x * oscillatorMoment_relation (x ^ 2 / 2)

/-- The solution is continuous. -/
lemma continuous_forcedOscillator : Continuous forcedOscillator :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_forcedOscillator x).continuousAt

/-- The solution is bounded. -/
lemma abs_forcedOscillator_le (x : ℝ) : |forcedOscillator x| ≤ π / 2 := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have h0 : 0 ≤ oscillatorMoment 0 (x ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hπ fun θ _ => by positivity
  rw [forcedOscillator_eq, abs_mul, abs_of_nonneg h0, abs_div, abs_two]
  have hc := (continuous_moment 0 (x ^ 2 / 2)).intervalIntegrable (μ := volume) 0 (π / 2)
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : oscillatorMoment 0 (x ^ 2 / 2) ≤ ∫ _ in (0 : ℝ)..π / 2, (1 : ℝ) := by
      refine integral_mono_on hπ hc (by simp) fun θ hθ => ?_
      have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
      rw [pow_zero, one_mul]
      exact (mul_le_of_le_one_left (exp_pos _).le (sqrt_le_one.mpr (cos_le_one θ))).trans
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
    nlinarith [abs_nonneg x, pi_pos]
  · have hx0 : 0 < |x| := by linarith
    have hx2 : 0 < x ^ 2 := by
      rw [← sq_abs]
      positivity
    have hx' : x ≠ 0 := abs_pos.mp hx0
    have he : Continuous fun θ => exp (-(x ^ 2 / π * θ)) := by fun_prop
    have h1 : oscillatorMoment 0 (x ^ 2 / 2) ≤
        ∫ θ in (0 : ℝ)..π / 2, exp (-(x ^ 2 / π * θ)) := by
      refine integral_mono_on hπ hc (he.intervalIntegrable 0 (π / 2)) fun θ hθ => ?_
      have hs := mul_le_sin hθ.1 hθ.2
      have h2 : x ^ 2 / π * θ ≤ x ^ 2 / 2 * sin θ := by
        have h3 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x ^ 2 / 2)
        refine le_trans (le_of_eq ?_) h3
        ring
      rw [pow_zero, one_mul]
      exact (mul_le_of_le_one_left (exp_pos _).le (sqrt_le_one.mpr (cos_le_one θ))).trans
        (exp_le_exp.mpr (neg_le_neg h2))
    have h4 : ∫ θ in (0 : ℝ)..π / 2, exp (-(x ^ 2 / π * θ)) ≤ π / x ^ 2 := by
      have h5 : ∀ θ ∈ uIcc 0 (π / 2), HasDerivAt
          (fun θ => -(π / x ^ 2) * exp (-(x ^ 2 / π * θ))) (exp (-(x ^ 2 / π * θ))) θ := by
        intro θ _
        refine ((((hasDerivAt_id' θ).const_mul (x ^ 2 / π)).fun_neg.exp).const_mul
          (-(π / x ^ 2))).congr_deriv ?_
        field_simp
      rw [integral_eq_sub_of_hasDerivAt h5 (he.intervalIntegrable 0 (π / 2))]
      have h6 : 0 ≤ π / x ^ 2 * exp (-(x ^ 2 / π * (π / 2))) := by positivity
      simp only [mul_zero, neg_zero, exp_zero, mul_one]
      linarith
    calc |x| / 2 * oscillatorMoment 0 (x ^ 2 / 2) ≤ |x| / 2 * (π / x ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity)
      _ = π / 2 / |x| := by
          rw [← sq_abs x]
          field_simp
      _ ≤ π / 2 := div_le_self hπ hx.le

/-- A function on the real line with a monotone derivative lies above its tangents. -/
private lemma add_mul_sub_le_of_monotone_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hm : Monotone f') (a x : ℝ) : f a + f' a * (x - a) ≤ f x := by
  have hc (s : Set ℝ) : ContinuousOn f s := fun y _ => (hf y).continuousAt.continuousWithinAt
  rcases lt_trichotomy a x with h | rfl | h
  · obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope f f' h (hc _) fun y _ => hf y
    rw [eq_div_iff (by linarith)] at h1
    nlinarith [hm hc.1.le]
  · simp
  · obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope f f' h (hc _) fun y _ => hf y
    rw [eq_div_iff (by linarith)] at h1
    nlinarith [hm hc.2.le]

/-- If a function on the real line has a monotone derivative and is bounded from above, then the
derivative is zero. -/
private lemma eq_zero_of_monotone_deriv_of_le {f f' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hm : Monotone f') (hM : ∀ x, f x ≤ M) (a : ℝ) :
    f' a = 0 := by
  by_contra hne
  have h1 := add_mul_sub_le_of_monotone_deriv hf hm a (a + (M - f a + 1) / f' a)
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hne] at h1
  linarith [hM (a + (M - f a + 1) / f' a)]

/-- A bounded solution of `y'' = x² y` on the real line is zero. -/
lemma eq_zero_of_bounded_of_oscillator {y y' : ℝ → ℝ} {C : ℝ} (h₁ : ∀ x, HasDerivAt y (y' x) x)
    (h₂ : ∀ x, HasDerivAt y' (x ^ 2 * y x) x) (hC : ∀ x, |y x| ≤ C) (x : ℝ) : y x = 0 := by
  -- The function `y y'` is monotone.
  have hd (x : ℝ) : HasDerivAt (fun x => y x * y' x) (y' x ^ 2 + (x * y x) ^ 2) x :=
    ((h₁ x).fun_mul (h₂ x)).congr_deriv (by ring)
  have hmono : Monotone fun x => y x * y' x :=
    monotone_of_hasDerivAt_nonneg hd fun x => by positivity
  -- It is half the derivative of the bounded function `y²`, which is convex, so it vanishes.
  have hzero (a : ℝ) : y a * y' a = 0 :=
    eq_zero_of_monotone_deriv_of_le (f := fun x => y x ^ 2 / 2) (M := C ^ 2 / 2)
      (fun x => (((h₁ x).fun_pow 2).div_const 2).congr_deriv (by push_cast; ring)) hmono
      (fun x => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
        rw [sq_abs] at h
        linarith) a
  have hz (x : ℝ) : y' x = 0 := by
    have h3 := hd x
    rw [funext hzero] at h3
    have h4 := h3.unique (hasDerivAt_const x 0)
    nlinarith [sq_nonneg (y' x), sq_nonneg (x * y x)]
  have h5 := h₂ x
  rw [funext hz] at h5
  rcases mul_eq_zero.mp (h5.unique (hasDerivAt_const x 0)) with h6 | h6
  · have h7 : y x = y 1 := is_const_of_deriv_eq_zero (fun x => (h₁ x).differentiableAt)
      (fun x => by rw [(h₁ x).deriv, hz]) x 1
    have h8 := h₂ 1
    rw [funext hz] at h8
    rw [h7]
    simpa using h8.unique (hasDerivAt_const 1 0)
  · exact h6

/-- The function `forcedOscillator` is the only bounded solution of `y'' = x² y - x`. -/
lemma eq_forcedOscillator {y y' : ℝ → ℝ} {C : ℝ} (h₁ : ∀ x, HasDerivAt y (y' x) x)
    (h₂ : ∀ x, HasDerivAt y' (x ^ 2 * y x - x) x) (hC : ∀ x, |y x| ≤ C) :
    y = forcedOscillator := by
  funext x
  refine sub_eq_zero.mp (eq_zero_of_bounded_of_oscillator (C := C + π / 2)
    (y := fun x => y x - forcedOscillator x) (y' := fun x => y' x - forcedOscillatorDeriv x)
    (fun x => (h₁ x).fun_sub (hasDerivAt_forcedOscillator x))
    (fun x => ((h₂ x).fun_sub (hasDerivAt_forcedOscillatorDeriv x)).congr_deriv (by ring))
    (fun x => (abs_sub _ _).trans (add_le_add (hC x) (abs_forcedOscillator_le x))) x)

/-!

## C. The integral of `1 - x y`

-/

/-- The integral of `1 - x y` for the bounded solution `y` of `y'' = x² y - x`. -/
noncomputable def forcedOscillatorConst : ℝ :=
  √(2 * π) * ∫ θ in (0 : ℝ)..π / 2, √(sin θ * cos θ)

/-- The integral of `1 - x y` is positive. -/
lemma forcedOscillatorConst_pos : 0 < forcedOscillatorConst := by
  refine mul_pos (by positivity) (intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun θ => √(sin θ * cos θ)).intervalIntegrable _ _) (fun θ hθ => ?_)
      (by positivity))
  exact sqrt_pos.mpr (mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
    (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩))

/-- The second moment of a Gaussian function. -/
private lemma integral_sq_mul_gaussian {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => x ^ 2 / 2 * exp (-(x ^ 2 / 2 * s))) ∧
      ∫ x : ℝ, x ^ 2 / 2 * exp (-(x ^ 2 / 2 * s)) = √(2 * π) / 2 * (1 / (s * √s)) := by
  have hb : 0 < s / 2 := by positivity
  have e (x : ℝ) : exp (-(x ^ 2 / 2 * s)) = exp (-(s / 2) * x ^ 2) := by
    congr 1
    ring
  have i0 : Integrable fun x : ℝ => exp (-(x ^ 2 / 2 * s)) := by
    simpa only [e] using integrable_exp_neg_mul_sq hb
  have i1 : Integrable fun x : ℝ => x * exp (-(x ^ 2 / 2 * s)) := by
    simpa only [e] using integrable_mul_exp_neg_mul_sq hb
  have i2 : Integrable fun x : ℝ => x ^ 2 / 2 * exp (-(x ^ 2 / 2 * s)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).div_const 2
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [e, rpow_two]
    ring
  refine ⟨i2, ?_⟩
  have h1 : ∫ x : ℝ, (exp (-(x ^ 2 / 2 * s)) -
      2 * s * (x ^ 2 / 2 * exp (-(x ^ 2 / 2 * s)))) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_)
      (i0.sub (i2.const_mul (2 * s))) i1
    refine ((hasDerivAt_id' x).fun_mul (((((hasDerivAt_pow 2 x).div_const 2).mul_const s
      ).fun_neg).exp)).congr_deriv ?_
    push_cast
    ring
  rw [integral_sub i0 (i2.const_mul _), MeasureTheory.integral_const_mul] at h1
  have h2 : ∫ x : ℝ, exp (-(x ^ 2 / 2 * s)) = √(2 * π) / √s := by
    simp only [e]
    rw [integral_gaussian, ← sqrt_div (by positivity)]
    congr 1
    field_simp
  rw [h2] at h1
  have hs' : √s ≠ 0 := (sqrt_pos.mpr hs).ne'
  field_simp at h1 ⊢
  linarith

/-- The function `1 - x y` as a Gaussian function minus an integral with a nonnegative weight. -/
private lemma one_sub_eq (x : ℝ) : 1 - x * forcedOscillator x = exp (-(x ^ 2 / 2)) -
    ∫ θ in (0 : ℝ)..π / 2,
      (√(cos θ) - cos θ) * (x ^ 2 / 2 * exp (-(x ^ 2 / 2 * sin θ))) := by
  have h1 : ∫ θ in (0 : ℝ)..π / 2, cos θ * (x ^ 2 / 2 * exp (-(x ^ 2 / 2 * sin θ))) =
      1 - exp (-(x ^ 2 / 2)) := by
    have hd : ∀ θ ∈ uIcc 0 (π / 2), HasDerivAt (fun θ => -exp (-(x ^ 2 / 2 * sin θ)))
        (cos θ * (x ^ 2 / 2 * exp (-(x ^ 2 / 2 * sin θ)))) θ := fun θ _ =>
      ((((hasDerivAt_sin θ).const_mul (x ^ 2 / 2)).fun_neg.exp).fun_neg).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sin_pi_div_two, mul_one, sin_zero, mul_zero, neg_zero, exp_zero, sub_neg_eq_add]
    ring
  have h2 : x * forcedOscillator x =
      ∫ θ in (0 : ℝ)..π / 2, √(cos θ) * (x ^ 2 / 2 * exp (-(x ^ 2 / 2 * sin θ))) := by
    rw [forcedOscillator, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun θ _ => ?_
    ring
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h2]
  ring

/-- The cosine is not larger than its square root on `[0, π / 2]`. -/
private lemma cos_le_sqrt_cos {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) : cos θ ≤ √(cos θ) := by
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  exact le_sqrt_of_sq_le (by nlinarith [cos_le_one θ])

/-- The sine and the cosine are positive on `(0, π / 2)`. -/
private lemma sin_pos_and_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : 0 < sin θ ∧ 0 < cos θ :=
  ⟨sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩⟩

/-- The function `2 (1 - cos θ ^ (3 / 2)) / √(sin θ)`. Its derivative is the weight
`(√(cos θ) - cos θ) / sin θ ^ (3 / 2)` plus `2 √(sin θ cos θ)`. -/
private noncomputable def weightPrimitive (θ : ℝ) : ℝ :=
  2 * ((1 - cos θ * √(cos θ)) / √(sin θ))

/-- The function `weightPrimitive` vanishes at zero like `sin θ ^ (3 / 2)`. -/
private lemma abs_weightPrimitive_le {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    |weightPrimitive θ| ≤ 2 * (sin θ * √(sin θ)) := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have h2 : cos θ ^ 2 ≤ cos θ * √(cos θ) := by nlinarith [cos_le_sqrt_cos hθ]
  have h4 : cos θ * √(cos θ) ≤ 1 :=
    (mul_le_of_le_one_left (sqrt_nonneg _) (cos_le_one θ)).trans (sqrt_le_one.mpr (cos_le_one θ))
  rw [weightPrimitive,
    abs_of_nonneg (mul_nonneg two_pos.le (div_nonneg (by linarith) (sqrt_nonneg _)))]
  rcases eq_or_lt_of_le hs with h5 | h5
  · simp [← h5]
  · refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    rw [div_le_iff₀ (sqrt_pos.mpr h5), mul_assoc, mul_self_sqrt h5.le]
    nlinarith [sin_sq_add_cos_sq θ]

/-- The function `weightPrimitive` is continuous on `[0, π / 2]`. -/
private lemma continuousOn_weightPrimitive : ContinuousOn weightPrimitive (Icc 0 (π / 2)) := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with h0 | h0
  · subst h0
    have hlim : Tendsto (fun θ => 2 * (sin θ * √(sin θ))) (𝓝[Icc 0 (π / 2)] 0) (𝓝 0) := by
      have : Continuous fun θ => 2 * (sin θ * √(sin θ)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, show weightPrimitive 0 = 0 by simp [weightPrimitive]]
    exact squeeze_zero_norm'
      (eventually_nhdsWithin_of_forall fun θ hθ => abs_weightPrimitive_le hθ) hlim
  · have h1 : √(sin θ) ≠ 0 := (sqrt_pos.mpr (sin_pos_of_pos_of_lt_pi h0
      (by linarith [hθ.2, pi_pos]))).ne'
    refine ContinuousAt.continuousWithinAt ?_
    unfold weightPrimitive
    fun_prop (disch := assumption)

/-- The derivative of `weightPrimitive` on `(0, π / 2)`. -/
private lemma hasDerivAt_weightPrimitive {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    HasDerivAt weightPrimitive
      ((√(cos θ) - cos θ) * (1 / (sin θ * √(sin θ))) + 2 * √(sin θ * cos θ)) θ := by
  obtain ⟨hs, hc⟩ := sin_pos_and_cos_pos hθ
  have hc' : √(cos θ) ≠ 0 := (sqrt_pos.mpr hc).ne'
  have hs' : √(sin θ) ≠ 0 := (sqrt_pos.mpr hs).ne'
  have hc2 : √(cos θ) ^ 2 = cos θ := sq_sqrt hc.le
  have hs2 : √(sin θ) ^ 2 = sin θ := sq_sqrt hs.le
  refine (((((hasDerivAt_cos θ).fun_mul ((hasDerivAt_cos θ).sqrt hc.ne')).const_sub 1).fun_div
    ((hasDerivAt_sin θ).sqrt hs.ne') hs').const_mul 2).congr_deriv ?_
  have htrig := sin_sq_add_cos_sq θ
  rw [sqrt_mul hs.le]
  generalize √(cos θ) = x at *
  generalize √(sin θ) = y at *
  rw [← hc2, ← hs2] at htrig ⊢
  field_simp
  linear_combination htrig

/-- The weight in the representation of `1 - x y` has an integrable singularity of its second
moment. -/
private lemma weight_integral :
    IntegrableOn (fun θ => (√(cos θ) - cos θ) * (1 / (sin θ * √(sin θ)))) (Ioc 0 (π / 2)) ∧
      ∫ θ in (0 : ℝ)..π / 2, (√(cos θ) - cos θ) * (1 / (sin θ * √(sin θ))) =
        2 - 2 * ∫ θ in (0 : ℝ)..π / 2, √(sin θ * cos θ) := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  set G : ℝ → ℝ := fun θ => (√(cos θ) - cos θ) * (1 / (sin θ * √(sin θ))) + 2 * √(sin θ * cos θ)
    with hG
  have hder : ∀ θ ∈ Ioo 0 (π / 2), HasDerivAt weightPrimitive (G θ) θ :=
    fun θ hθ => hasDerivAt_weightPrimitive hθ
  have hG0 : ∀ θ ∈ Ioo 0 (π / 2), 0 ≤ G θ := fun θ hθ => by
    have h1 := (sin_pos_and_cos_pos hθ).1
    have h2 := sub_nonneg.mpr (cos_le_sqrt_cos (Ioo_subset_Icc_self hθ))
    simp only [hG]
    positivity
  have hGi : IntegrableOn G (Ioc 0 (π / 2)) :=
    integrableOn_deriv_of_nonneg continuousOn_weightPrimitive hder hG0
  have hsc : Continuous fun θ => 2 * √(sin θ * cos θ) := by fun_prop
  have hsc' : IntegrableOn (fun θ => 2 * √(sin θ * cos θ)) (Ioc 0 (π / 2)) :=
    (hsc.intervalIntegrable 0 (π / 2)).1
  have hi : IntegrableOn (fun θ => (√(cos θ) - cos θ) * (1 / (sin θ * √(sin θ))))
      (Ioc 0 (π / 2)) := by
    refine (hGi.sub hsc').congr (Eventually.of_forall fun θ => ?_)
    simp [hG]
  refine ⟨hi, ?_⟩
  have h1 := integral_eq_sub_of_hasDerivAt_of_le hπ continuousOn_weightPrimitive hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mpr hGi)
  rw [hG, intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mpr hi)
    (hsc.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h1
  simp [weightPrimitive] at h1
  simp only [one_div, mul_inv_rev] at h1 ⊢
  linarith

/-- The Gaussian function `exp (-x² / 2)` is integrable, and its integral is `√(2 π)`. -/
private lemma integral_exp_neg_sq_div_two :
    Integrable (fun x : ℝ => exp (-(x ^ 2 / 2))) ∧ ∫ x : ℝ, exp (-(x ^ 2 / 2)) = √(2 * π) := by
  have e (x : ℝ) : exp (-(x ^ 2 / 2)) = exp (-(1 / 2) * x ^ 2) := by ring_nf
  simp only [e]
  refine ⟨integrable_exp_neg_mul_sq (by norm_num), ?_⟩
  rw [integral_gaussian]
  ring_nf

/-- The function `1 - x y` is integrable for the bounded solution `y`, and its integral is
`√(2 π) ∫ θ in 0..π/2, √(sin θ cos θ)`. -/
lemma integral_one_sub_mul_forcedOscillator :
    Integrable (fun x => 1 - x * forcedOscillator x) ∧
      ∫ x, (1 - x * forcedOscillator x) = forcedOscillatorConst := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  set f : ℝ → ℝ → ℝ := fun x θ =>
    (√(cos θ) - cos θ) * (x ^ 2 / 2 * exp (-(x ^ 2 / 2 * sin θ))) with hf
  have hfc : Continuous (Function.uncurry f) := by
    rw [hf]
    unfold Function.uncurry
    fun_prop
  have hmem : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (π / 2))), θ ∈ Ioo 0 (π / 2) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hw {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : 0 < sin θ ∧ 0 ≤ √(cos θ) - cos θ :=
    ⟨(sin_pos_and_cos_pos hθ).1, sub_nonneg.mpr (cos_le_sqrt_cos (Ioo_subset_Icc_self hθ))⟩
  obtain ⟨hi, hval⟩ := weight_integral
  have hslice {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : ∫ x, f x θ =
      √(2 * π) / 2 * ((√(cos θ) - cos θ) * (1 / (sin θ * √(sin θ)))) := by
    simp only [hf]
    rw [MeasureTheory.integral_const_mul, (integral_sq_mul_gaussian (hw hθ).1).2]
    ring
  have hint : Integrable (Function.uncurry f)
      ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 (π / 2)))) := by
    refine (integrable_prod_iff' hfc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hmem] with θ hθ
      exact (integral_sq_mul_gaussian (hw hθ).1).1.const_mul (√(cos θ) - cos θ)
    · refine (hi.const_mul (√(2 * π) / 2)).congr ?_
      filter_upwards [hmem] with θ hθ
      rw [← hslice hθ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry_apply_pair, norm_eq_abs]
      rw [abs_of_nonneg]
      exact mul_nonneg (hw hθ).2 (by positivity)
  have e1 (x : ℝ) : 1 - x * forcedOscillator x =
      exp (-(x ^ 2 / 2)) - ∫ θ in Ioc 0 (π / 2), f x θ := by
    rw [one_sub_eq, integral_of_le hπ]
  obtain ⟨i1, h1⟩ := integral_exp_neg_sq_div_two
  have i2 : Integrable fun x => ∫ θ in Ioc 0 (π / 2), f x θ := hint.integral_prod_left
  simp only [e1]
  refine ⟨i1.sub i2, ?_⟩
  have h2 : ∫ x, ∫ θ in Ioc 0 (π / 2), f x θ =
      √(2 * π) / 2 * (2 - 2 * ∫ θ in (0 : ℝ)..π / 2, √(sin θ * cos θ)) := by
    rw [integral_integral_swap hint, ← hval, integral_of_le hπ,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmem] with θ hθ
    exact hslice hθ
  rw [integral_sub i1 i2, h1, h2, forcedOscillatorConst]
  ring

/-- The real beta integral with two equal parameters `3 / 4`. -/
private lemma beta_three_quarters :
    IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 4) : ℝ) * (1 - u) ^ (-(1 / 4) : ℝ)) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, u ^ (-(1 / 4) : ℝ) * (1 - u) ^ (-(1 / 4) : ℝ) =
        2 * Gamma (3 / 4) ^ 2 / √π := by
  have h34 : 0 < ((3 / 4 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    norm_num
  have e : ∀ u ∈ uIcc (0 : ℝ) 1,
      (u : ℂ) ^ (((3 / 4 : ℝ) : ℂ) - 1) * (1 - (u : ℂ)) ^ (((3 / 4 : ℝ) : ℂ) - 1) =
        ((u ^ (-(1 / 4) : ℝ) * (1 - u) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h1 : ((3 / 4 : ℝ) : ℂ) - 1 = ((-(1 / 4) : ℝ) : ℂ) := by
      push_cast
      norm_num
    rw [h1, Complex.ofReal_mul, Complex.ofReal_cpow hu.1, Complex.ofReal_cpow (by linarith [hu.2])]
    push_cast
    rfl
  have hi := Complex.betaIntegral_convergent h34 h34
  have hi' : IntervalIntegrable
      (fun u : ℝ => ((u ^ (-(1 / 4) : ℝ) * (1 - u) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)) volume 0 1 :=
    hi.congr fun u hu => e u (uIoc_subset_uIcc hu)
  refine ⟨⟨by simpa using hi'.1.re, by simp⟩, ?_⟩
  have h2 := Complex.betaIntegral_eq_Gamma_mul_div _ _ h34 h34
  rw [Complex.betaIntegral, integral_congr e, intervalIntegral.integral_ofReal,
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h2
  have h3 : Gamma (3 / 4 + 3 / 4) = √π / 2 := by
    rw [show (3 / 4 + 3 / 4 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  rw [h3] at h2
  have h4 : (∫ u in (0 : ℝ)..1, u ^ (-(1 / 4) : ℝ) * (1 - u) ^ (-(1 / 4) : ℝ)) =
      Gamma (3 / 4) * Gamma (3 / 4) / (√π / 2) := by exact_mod_cast h2
  rw [h4]
  field_simp

/-- The integrand of the beta integral with parameters `3 / 4` after the substitution
`u = sin² θ`. -/
private lemma betaIntegrand_sin_sq {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    (sin θ ^ 2) ^ (-(1 / 4) : ℝ) * (1 - sin θ ^ 2) ^ (-(1 / 4) : ℝ) * (2 * sin θ * cos θ) =
      2 * √(sin θ * cos θ) := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  rcases eq_or_lt_of_le (mul_nonneg hs hc) with h0 | h0
  · rw [mul_assoc 2, ← h0]
    simp
  have h1 : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  have h2 : (sin θ * cos θ) ^ (-(1 / 2) : ℝ) * (sin θ * cos θ) = √(sin θ * cos θ) := by
    rw [sqrt_eq_rpow, ← rpow_add_one h0.ne']
    norm_num
  rw [h1, ← mul_rpow (sq_nonneg _) (sq_nonneg _), ← mul_pow, ← rpow_natCast, ← rpow_mul h0.le]
  norm_num at h2 ⊢
  linarith

/-- The integral of `1 - x y` is `√2 Γ(3 / 4)²`, approximately `2.12`. -/
lemma forcedOscillatorConst_eq : forcedOscillatorConst = √2 * Gamma (3 / 4) ^ 2 := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  obtain ⟨hi, hval⟩ := beta_three_quarters
  set g : ℝ → ℝ := fun u => u ^ (-(1 / 4) : ℝ) * (1 - u) ^ (-(1 / 4) : ℝ)
  have key : ∀ θ ∈ Icc 0 (π / 2),
      (g ∘ fun θ => sin θ ^ 2) θ * (2 * sin θ * cos θ) = 2 * √(sin θ * cos θ) :=
    fun θ hθ => betaIntegrand_sin_sq hθ
  have hsub := integral_comp_mul_deriv''' (a := 0) (b := π / 2) (f := fun θ => sin θ ^ 2)
    (f' := fun θ => 2 * sin θ * cos θ) (g := g) (by fun_prop)
    (fun θ _ => (((hasDerivAt_sin θ).fun_pow 2).congr_deriv (by
      push_cast
      ring)).hasDerivWithinAt)
    (by
      rw [min_eq_left hπ, max_eq_right hπ]
      rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨h1, h2⟩ := sin_pos_and_cos_pos hθ
      have h3 : sin θ ^ 2 ≠ 0 := by positivity
      have h4 : 1 - sin θ ^ 2 ≠ 0 := by
        rw [show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [sin_sq_add_cos_sq θ]]
        positivity
      exact ((continuousAt_rpow_const _ _ (Or.inl h3)).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h4))).continuousWithinAt)
    (by
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi).mono_set ?_
      rintro _ ⟨θ, _, rfl⟩
      exact ⟨sq_nonneg _, sin_sq_le_one θ⟩)
    (by
      rw [uIcc_of_le hπ]
      exact (integrableOn_congr_fun key measurableSet_Icc).mpr
        ((by fun_prop : Continuous fun θ => 2 * √(sin θ * cos θ)).continuousOn.integrableOn_Icc))
  rw [integral_congr (g := fun θ => 2 * √(sin θ * cos θ))
    fun θ hθ => key θ (uIcc_of_le hπ ▸ hθ), intervalIntegral.integral_const_mul] at hsub
  simp only [sin_zero, sin_pi_div_two, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hsub
  rw [hval] at hsub
  have hp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h5 : ∫ θ in (0 : ℝ)..π / 2, √(sin θ * cos θ) = Gamma (3 / 4) ^ 2 / √π := by
    rw [mul_div_assoc] at hsub
    linarith
  rw [forcedOscillatorConst, h5, sqrt_mul zero_le_two]
  field_simp

end Real
