/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.BesselWeight
import TauCeti.Analysis.SpecialFunctions.Bessel.I
import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
/-!

# The Fourier series of `(cos θ + b (1 - cos θ)²) exp (-b (1 - cos θ))`

Fourier coefficients of a trigonometric factor times `exp (-b (1 - cos θ))`.

## i. Overview

The function `exp (-b (1 - cos θ))` has the Fourier coefficients `besselWeight b n`. Multiplication
by `cos θ` replaces a sequence of Fourier coefficients by the average of its two neighbours. This
gives the Fourier coefficients of `(cos θ + b (1 - cos θ)²) exp (-b (1 - cos θ))`, which is the
correlation function of the velocity components transverse to a wave and a magnetic field.

## ii. Key results

- `neighborAverage` : The average of the two neighbours in a sequence.
- `besselWeightTransverse` : The Fourier coefficients.
- `hasSum_besselWeightTransverse_mul_cexp` : The Fourier series.
- `tendsto_besselWeightTransverse_zero_div`, `tendsto_besselWeightTransverse_one` : The limits of
  the coefficients `0` and `1` for `b → 0`.
- `exists_hasSum_abs_besselWeightTransverse_le` : The sum of the other coefficients is at most
  `5 b`.
- `besselWeightTransverse_eq` : The coefficients in terms of modified Bessel functions.

## iii. Table of contents

- A. The Fourier coefficients
- B. Small values of the parameter
- C. The expression with Bessel functions

## iv. References

* None.
-/

public section

open Filter Topology

/-!

## A. The Fourier coefficients

-/

/-- The average of the two neighbours in a sequence. -/
@[expose] noncomputable def neighborAverage (c : ℤ → ℝ) (n : ℤ) : ℝ := (c (n - 1) + c (n + 1)) / 2

/-- The average of nonnegative numbers is not negative. -/
lemma neighborAverage_nonneg {c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n) (n : ℤ) :
    0 ≤ neighborAverage c n := by
  have h1 := hc (n - 1)
  have h2 := hc (n + 1)
  rw [neighborAverage]
  positivity

/-- The average over the neighbours does not change the sum. -/
lemma HasSum.neighborAverage {c : ℤ → ℝ} {s : ℝ} (h : HasSum c s) :
    HasSum (neighborAverage c) s := by
  have h1 := (Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h
  have h2 := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h
  convert! (h1.add h2).div_const 2 using 1
  ring

/-- The average over the neighbours multiplies the sum of a Fourier series by `cos θ`. -/
lemma hasSum_neighborAverage_mul_cexp {c : ℤ → ℝ} {θ : ℝ} {s : ℂ}
    (h : HasSum (fun n : ℤ => (c n : ℂ) * Complex.exp (n * θ * Complex.I)) s) :
    HasSum (fun n : ℤ => (neighborAverage c n : ℂ) * Complex.exp (n * θ * Complex.I))
      (Real.cos θ * s) := by
  have h1 := ((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h).mul_left (Complex.exp (θ * Complex.I))
  have h2 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h).mul_left (Complex.exp (-θ * Complex.I))
  convert! (h1.add h2).div_const 2 using 1
  · funext n
    simp only [Function.comp_apply, Equiv.subRight_apply, Equiv.coe_addRight, neighborAverage]
    have e1 : Complex.exp (θ * Complex.I) * ((c (n - 1) : ℂ) *
        Complex.exp ((n - 1 : ℤ) * θ * Complex.I)) =
          c (n - 1) * Complex.exp (n * θ * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have e2 : Complex.exp (-θ * Complex.I) * ((c (n + 1) : ℂ) *
        Complex.exp ((n + 1 : ℤ) * θ * Complex.I)) =
          c (n + 1) * Complex.exp (n * θ * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e1, e2]
    push_cast
    ring
  · rw [Complex.ofReal_cos, Complex.cos]
    ring

/-- The Fourier coefficients of `(cos θ + b (1 - cos θ)²) exp (-b (1 - cos θ))`. -/
@[expose] noncomputable def besselWeightTransverse (b : ℝ) (n : ℤ) : ℝ :=
  neighborAverage (besselWeight b) n + b * (besselWeight b n -
    2 * neighborAverage (besselWeight b) n + neighborAverage (neighborAverage (besselWeight b)) n)

/-- The coefficients are symmetric. -/
lemma besselWeightTransverse_neg (b : ℝ) (n : ℤ) :
    besselWeightTransverse b (-n) = besselWeightTransverse b n := by
  have h1 (n : ℤ) : neighborAverage (besselWeight b) (-n) = neighborAverage (besselWeight b) n := by
    rw [neighborAverage, neighborAverage, show -n - 1 = -(n + 1) by ring,
      show -n + 1 = -(n - 1) by ring, besselWeight_neg, besselWeight_neg, add_comm]
  have h2 : neighborAverage (neighborAverage (besselWeight b)) (-n) =
      neighborAverage (neighborAverage (besselWeight b)) n := by
    rw [neighborAverage, show -n - 1 = -(n + 1) by ring, show -n + 1 = -(n - 1) by ring, h1, h1,
      add_comm]
    rfl
  rw [besselWeightTransverse, besselWeightTransverse, h1, h2, besselWeight_neg]

/-- The Fourier series with the coefficients `besselWeightTransverse b n`. -/
lemma hasSum_besselWeightTransverse_mul_cexp (b θ : ℝ) :
    HasSum (fun n : ℤ => (besselWeightTransverse b n : ℂ) * Complex.exp (n * θ * Complex.I))
      (((Real.cos θ + b * (1 - Real.cos θ) ^ 2) * Real.exp (-(b * (1 - Real.cos θ))) : ℝ) : ℂ) := by
  have h0 := hasSum_besselWeight_mul_cexp b θ
  have h1 := hasSum_neighborAverage_mul_cexp h0
  have h2 := hasSum_neighborAverage_mul_cexp h1
  convert! h1.add (((h0.sub (h1.mul_left 2)).add h2).mul_left (b : ℂ)) using 1
  · funext n
    rw [besselWeightTransverse]
    push_cast
    ring
  · push_cast
    ring

/-- The series of the coefficients `besselWeightTransverse b n` converges absolutely. -/
lemma summable_besselWeightTransverse (b : ℝ) : Summable (besselWeightTransverse b) := by
  have h0 := hasSum_besselWeight b
  have h1 := h0.neighborAverage
  exact (h1.add (((h0.sub (h1.mul_left 2)).add h1.neighborAverage).mul_left b)).summable

/-!

## B. Small values of the parameter

-/

/-- For `b → 0` the coefficients `besselWeight b n / b` with `n ≠ 0` tend to `1 / 2` if `n` is `1`
or `-1`, and to zero otherwise. -/
lemma tendsto_besselWeight_div {n : ℤ} (hn : n ≠ 0) :
    Tendsto (fun b : ℝ => besselWeight b n / b) (𝓝[>] 0)
      (𝓝 (if n = 1 ∨ n = -1 then 1 / 2 else 0)) := by
  classical
  have h := tendsto_tsum_besselWeight_div (c := Pi.single n 1) (C := 1)
    (fun m => by rw [Pi.single_apply]; split_ifs <;> simp) (by simp [hn.symm])
  have h1 (b : ℝ) : ∑' m : ℤ, ((besselWeight b m / b : ℝ) : ℂ) * (Pi.single n 1 : ℤ → ℂ) m =
      ((besselWeight b n / b : ℝ) : ℂ) := by
    rw [tsum_eq_single n fun m hm => by simp [hm]]
    simp
  simp only [h1] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  have h3 : ((Pi.single n 1 : ℤ → ℂ) 1 + (Pi.single n 1 : ℤ → ℂ) (-1)) / 2 =
      ((if n = 1 ∨ n = -1 then 1 / 2 else 0 : ℝ) : ℂ) := by
    rcases eq_or_ne n 1 with rfl | h1
    · simp
    · rcases eq_or_ne n (-1) with rfl | h2
      · simp
      · simp [h1, h2, h1.symm, h2.symm]
  rw [h3] at h2
  exact h2

/-- The coefficient `besselWeight b 0` is at least `1 - b`. -/
lemma one_sub_le_besselWeight_zero (b : ℝ) : 1 - b ≤ besselWeight b 0 := by
  have h1 : 1 ≤ Real.besselI (0 : ℤ).natAbs b := by
    simpa using Real.one_le_besselI_zero_left b
  have h2 : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  rw [besselWeight_def]
  nlinarith [Real.exp_pos (-b)]

/-- The coefficients `besselWeight b n` are at most one. -/
lemma besselWeight_le_one {b : ℝ} (hb : 0 ≤ b) (n : ℤ) : besselWeight b n ≤ 1 :=
  le_hasSum (hasSum_besselWeight b) n fun m _ => besselWeight_nonneg hb m

/-- For `b → 0` the coefficient `besselWeight b 0` tends to one. -/
lemma tendsto_besselWeight_zero : Tendsto (fun b : ℝ => besselWeight b 0) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun b : ℝ => 1 - b) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun b : ℝ => 1 - b := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (Eventually.of_forall one_sub_le_besselWeight_zero)
    (eventually_mem_nhdsWithin.mono fun b hb => besselWeight_le_one (le_of_lt hb) 0)

/-- For `b → 0` the coefficients `besselWeight b n` with `n ≠ 0` tend to zero. -/
lemma tendsto_besselWeight_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    Tendsto (fun b : ℝ => besselWeight b n) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_besselWeight_div hn).mul h1
  rw [mul_zero] at h2
  refine h2.congr' (eventually_mem_nhdsWithin.mono fun b hb => ?_)
  exact div_mul_cancel₀ _ (ne_of_gt hb)

/-- For `b → 0` the coefficient `besselWeightTransverse b 0 / b` tends to two. -/
lemma tendsto_besselWeightTransverse_zero_div :
    Tendsto (fun b : ℝ => besselWeightTransverse b 0 / b) (𝓝[>] 0) (𝓝 2) := by
  have h0 := tendsto_besselWeight_zero
  have h1 := tendsto_besselWeight_of_ne_zero (n := 1) (by norm_num)
  have h2 := tendsto_besselWeight_of_ne_zero (n := 2) (by norm_num)
  have h1' := tendsto_besselWeight_div (n := 1) (by norm_num)
  simp only [true_or, ite_true] at h1'
  have h := h1'.add ((h0.sub (h1.const_mul 2)).add ((h0.add h2).div_const 2))
  have he : (1 / 2 + (1 - 2 * 0 + (1 + 0) / 2) : ℝ) = 2 := by norm_num
  rw [he] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun b hb => ?_)
  have hb' : b ≠ 0 := ne_of_gt hb
  have e1 : neighborAverage (besselWeight b) 0 = besselWeight b 1 := by
    simp [neighborAverage]
  have e2 : neighborAverage (neighborAverage (besselWeight b)) 0 =
      (besselWeight b 0 + besselWeight b 2) / 2 := by
    have e3 : besselWeight b (-2) = besselWeight b 2 := besselWeight_neg b 2
    simp only [neighborAverage]
    norm_num [e3]
    ring
  dsimp only
  rw [besselWeightTransverse, e1, e2]
  field_simp

/-- For `b → 0` the coefficient `besselWeightTransverse b 1` tends to `1 / 2`. -/
lemma tendsto_besselWeightTransverse_one :
    Tendsto (fun b : ℝ => besselWeightTransverse b 1) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h0 := tendsto_besselWeight_zero
  have h1 := tendsto_besselWeight_of_ne_zero (n := 1) (by norm_num)
  have h2 := tendsto_besselWeight_of_ne_zero (n := 2) (by norm_num)
  have h3 := tendsto_besselWeight_of_ne_zero (n := 3) (by norm_num)
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hC := (h0.add h2).div_const 2
  have h := hC.add (hb.mul ((h1.sub (hC.const_mul 2)).add ((h1.add ((h1.add h3).div_const
    2)).div_const 2)))
  have he : ((1 + 0) / 2 + 0 * (0 - 2 * ((1 + 0) / 2) + (0 + (0 + 0) / 2) / 2) : ℝ) = 1 / 2 := by
    norm_num
  rw [he] at h
  refine h.congr fun b => ?_
  have e1 : neighborAverage (besselWeight b) 1 = (besselWeight b 0 + besselWeight b 2) / 2 := by
    simp only [neighborAverage]
    norm_num
  have e2 : neighborAverage (neighborAverage (besselWeight b)) 1 =
      (besselWeight b 1 + (besselWeight b 1 + besselWeight b 3) / 2) / 2 := by
    simp only [neighborAverage]
    norm_num
  rw [besselWeightTransverse, e1, e2]

/-- The absolute values of the coefficients `besselWeightTransverse b n` other than those with
`n = 0, 1, -1` are bounded by the terms of a series with the sum at most `5 b`. -/
lemma exists_hasSum_abs_besselWeightTransverse_le {b : ℝ} (hb : 0 ≤ b) :
    ∃ z : ℤ → ℝ, (∀ n, 0 ≤ z n) ∧
      (∀ n, n ≠ 0 → n ≠ 1 → n ≠ -1 → |besselWeightTransverse b n| ≤ z n) ∧
        ∃ S ≤ 5 * b, HasSum z S := by
  classical
  set W := besselWeight b with hW
  have hW0 (n : ℤ) : 0 ≤ W n := besselWeight_nonneg hb n
  set U : ℤ → ℝ := fun n => if n = 0 then 0 else W n with hU
  have hU0 (n : ℤ) : 0 ≤ U n := by
    simp only [hU]
    split_ifs
    exacts [le_rfl, hW0 n]
  have hWs : HasSum W 1 := hasSum_besselWeight b
  have hUs : HasSum U (1 - W 0) := by
    have h := hWs.sub (hasSum_ite_eq (0 : ℤ) (W 0))
    refine h.congr_fun fun n => ?_
    simp only [hU]
    split_ifs with h0
    · rw [h0, sub_self]
    · rw [sub_zero]
  have h1 := hWs.neighborAverage
  have h2 := h1.neighborAverage
  refine ⟨fun n => neighborAverage U n + b * (W n + 2 * neighborAverage W n +
    neighborAverage (neighborAverage W) n), fun n => ?_, fun n hn0 hn1 hn2 => ?_,
    1 - W 0 + b * (1 + 2 * 1 + 1), ?_,
    hUs.neighborAverage.add (((hWs.add (h1.mul_left 2)).add h2).mul_left b)⟩
  · have e1 := neighborAverage_nonneg hU0 n
    have e2 := neighborAverage_nonneg hW0 n
    have e3 := neighborAverage_nonneg (neighborAverage_nonneg hW0) n
    have e4 := hW0 n
    positivity
  · have e1 : neighborAverage U n = neighborAverage W n := by
      have h3 : n - 1 ≠ 0 := by omega
      have h4 : n + 1 ≠ 0 := by omega
      simp only [neighborAverage, hU, h3, h4, ite_false]
    have e2 := neighborAverage_nonneg hW0 n
    have e3 := neighborAverage_nonneg (neighborAverage_nonneg hW0) n
    have e4 := hW0 n
    dsimp only
    rw [e1, besselWeightTransverse, abs_le]
    constructor
    · nlinarith [mul_nonneg hb e2, mul_nonneg hb e3, mul_nonneg hb e4]
    · nlinarith [mul_nonneg hb e2, mul_nonneg hb e3, mul_nonneg hb e4]
  · have := one_sub_le_besselWeight_zero b
    linarith

/-!

## C. The expression with Bessel functions

-/

/-- The recurrence relation of the weights in the integer `n`. -/
lemma besselWeight_sub_besselWeight {b : ℝ} (hb : b ≠ 0) (n : ℤ) :
    besselWeight b (n - 1) - besselWeight b (n + 1) = 2 * n / b * besselWeight b n := by
  have key (m : ℕ) : besselWeight b ((m : ℤ) - 1) - besselWeight b (m + 1) =
      2 * m / b * besselWeight b m := by
    rcases m with _ | m
    · simp
    · have h := Real.besselI_sub_besselI ((m : ℝ) + 1) hb
      have e1 : ((m + 1 : ℕ) : ℤ) - 1 = m := by push_cast; ring
      have e2 : ((m + 1 : ℕ) : ℤ) + 1 = (m + 2 : ℕ) := by push_cast; ring
      rw [e1, e2, besselWeight_def, besselWeight_def, besselWeight_def]
      simp only [Int.natAbs_natCast]
      push_cast
      rw [add_sub_cancel_right, show (m : ℝ) + 1 + 1 = m + 2 by ring] at h
      linear_combination Real.exp (-b) * h
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast key m
  · have h := key m
    rw [show -(m : ℤ) - 1 = -(m + 1) by ring, show -(m : ℤ) + 1 = -(m - 1) by ring,
      besselWeight_neg, besselWeight_neg, besselWeight_neg]
    push_cast
    linear_combination -h

/-- The coefficients in terms of Bessel functions. The average of the neighbours of
`besselWeight b n` is the product of `exp (-b)` and the derivative of the modified Bessel
function. -/
lemma besselWeightTransverse_eq {b : ℝ} (hb : b ≠ 0) (n : ℤ) :
    besselWeightTransverse b n = n ^ 2 / b * besselWeight b n +
      2 * b * (besselWeight b n - neighborAverage (besselWeight b) n) := by
  have h0 := besselWeight_sub_besselWeight hb n
  have h1 := besselWeight_sub_besselWeight hb (n - 1)
  have h2 := besselWeight_sub_besselWeight hb (n + 1)
  simp only [sub_add_cancel, add_sub_cancel_right] at h1 h2
  simp only [besselWeightTransverse, neighborAverage, sub_add_cancel, add_sub_cancel_right]
  push_cast at h1 h2
  field_simp at h0 h1 h2 ⊢
  linear_combination b * h1 - b * h2 + 2 * n * h0
