/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Fourier.ExpCos
/-!

# The weights `exp (-b) I_n(b)`

Modified Bessel functions as a probability distribution on the integers.

## i. Overview

For `b ≥ 0` the numbers `exp (-b) I_|n|(b)`, with the modified Bessel functions `I_n`, are a
probability distribution on the integers. They are the Fourier coefficients of the function
`exp (-b (1 - cos θ))`. All series converge absolutely.

## ii. Key results

- `besselWeight` : The weight `exp (-b) I_|n|(b)`.
- `summable_besselWeight` : Absolute convergence.
- `hasSum_besselWeight_mul_cexp` : The Fourier series of `exp (-b (1 - cos θ))`.
- `hasSum_besselWeight` : The weights have the sum one.
- `tendsto_tsum_besselWeight_div` : Averages with the weights for small `b`.

## iii. Table of contents

- A. The weights and their sum

## iv. References

* None.
-/

public section

open Filter Topology

open scoped Real Nat

/-!

## A. The weights and their sum

-/

/-- The weight `exp (-b) I_|n|(b)` of the integer `n`. -/
noncomputable def besselWeight (b : ℝ) (n : ℤ) : ℝ := Real.exp (-b) * Real.besselI n.natAbs b

/-- The weight in terms of the modified Bessel function. -/
lemma besselWeight_def (b : ℝ) (n : ℤ) :
    besselWeight b n = Real.exp (-b) * Real.besselI n.natAbs b := (rfl)

/-- The weights are symmetric. -/
@[simp]
lemma besselWeight_neg (b : ℝ) (n : ℤ) : besselWeight b (-n) = besselWeight b n := by
  rw [besselWeight_def, besselWeight_def, Int.natAbs_neg]

/-- The weights are not negative. -/
lemma besselWeight_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℤ) : 0 ≤ besselWeight b n := by
  rw [besselWeight_def]
  refine mul_nonneg (Real.exp_pos _).le ?_
  rcases hb.eq_or_lt with rfl | hb
  · rw [Real.besselI_zero]
    split_ifs <;> norm_num
  · exact (Real.besselI_pos (neg_one_lt_zero.trans_le n.natAbs.cast_nonneg) hb).le

/-- A bound for the modified Bessel functions from their power series. -/
lemma abs_besselI_natCast_le (n : ℕ) (x : ℝ) :
    |Real.besselI n x| ≤ (|x| / 2) ^ n / n ! * Real.exp ((x / 2) ^ 2) := by
  have hexp : HasSum (fun j : ℕ => (|x| / 2) ^ n / n ! * (((x / 2) ^ 2) ^ j / j !))
      ((|x| / 2) ^ n / n ! * Real.exp ((x / 2) ^ 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp ((x / 2) ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  rw [← Real.norm_eq_abs, ← (Real.hasSum_besselI_natCast n x).tsum_eq]
  refine tsum_of_norm_bounded hexp fun j => ?_
  have h1 : ‖(x / 2) ^ (2 * j + n) / (j ! * (j + n)! : ℝ)‖ =
      (|x| / 2) ^ n * ((x / 2) ^ 2) ^ j / (j ! * (j + n)!) := by
    rw [norm_div, norm_pow, Real.norm_eq_abs, abs_div, abs_two, Real.norm_of_nonneg (by positivity),
      pow_add, pow_mul, div_pow |x|, sq_abs, ← div_pow, mul_comm]
  have h2 : (n ! : ℝ) ≤ (j + n)! := by exact_mod_cast Nat.factorial_le (Nat.le_add_left n j)
  rw [h1, div_mul_div_comm, mul_comm (n ! : ℝ)]
  gcongr

/-- The inverse factorials of the absolute values of the integers are summable. -/
lemma summable_inv_factorial_natAbs : Summable fun n : ℤ => ((n.natAbs)! : ℝ)⁻¹ := by
  have h : Summable fun n : ℕ => ((n ! : ℕ) : ℝ)⁻¹ := by
    simpa using Real.summable_pow_div_factorial 1
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

/-- The series of the modified Bessel functions converges absolutely. -/
lemma summable_besselI_natAbs (x : ℝ) : Summable fun n : ℤ => Real.besselI n.natAbs x := by
  have h : Summable fun n : ℕ => (|x| / 2) ^ n / n ! := Real.summable_pow_div_factorial _
  have h' : Summable fun n : ℤ => (|x| / 2) ^ n.natAbs / (n.natAbs)! :=
    Summable.of_nat_of_neg (by simpa using h) (by simpa using h)
  exact Summable.of_norm_bounded (h'.mul_right (Real.exp ((x / 2) ^ 2))) fun n =>
    abs_besselI_natCast_le n.natAbs x

/-- The series of the weights converges absolutely. -/
lemma summable_besselWeight (b : ℝ) : Summable (besselWeight b) :=
  ((summable_besselI_natAbs b).mul_left (Real.exp (-b))).congr fun n => (besselWeight_def b n).symm

/-- The Fourier series of `exp (-b (1 - cos θ))` with the weights as coefficients. -/
lemma hasSum_besselWeight_mul_cexp (b θ : ℝ) :
    HasSum (fun n : ℤ => (besselWeight b n : ℂ) * Complex.exp (n * θ * Complex.I))
      (Real.exp (-(b * (1 - Real.cos θ))) : ℂ) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let f : C(AddCircle (2 * π), ℂ) :=
    ⟨fun θ => (Real.exp (b * Real.cos_periodic.lift θ) : ℂ), by
      have h : Continuous (Real.cos_periodic.lift : AddCircle (2 * π) → ℝ) :=
        continuous_quot_lift _ Real.continuous_cos
      fun_prop⟩
  have hcoeff (n : ℤ) : AddCircle.fourierCoeff f n = Real.besselI n.natAbs b := by
    have h := Real.integral_exp_mul_cos_sub_mul_fourier 0 b (-n)
    simp only [sub_zero, Int.natAbs_neg, AddCircle.fourier_eval_zero, one_mul] at h
    rw [← h, AddCircle.fourierCoeff]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, f, ContinuousMap.coe_mk, mul_comm]
  have hsum : Summable (AddCircle.fourierCoeff f) := by
    have h : Summable fun n : ℤ => ((Real.besselI n.natAbs b : ℝ) : ℂ) :=
      Complex.summable_ofReal.mpr (summable_besselI_natAbs b)
    exact h.congr fun n => (hcoeff n).symm
  have h := (AddCircle.hasSum_fourier_series_apply_of_summable hsum
    (θ : AddCircle (2 * π))).mul_left (Real.exp (-b) : ℂ)
  have hval : (Real.exp (-b) : ℂ) * f (θ : AddCircle (2 * π)) =
      (Real.exp (-(b * (1 - Real.cos θ))) : ℂ) := by
    simp only [f, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hval] at h
  refine h.congr_fun fun n => ?_
  rw [hcoeff, besselWeight_def, smul_eq_mul, AddCircle.fourier_coe_apply]
  push_cast
  rw [mul_assoc]
  congr 3
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The weights have the sum one. -/
lemma hasSum_besselWeight (b : ℝ) : HasSum (besselWeight b) 1 := by
  have h := hasSum_besselWeight_mul_cexp b 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Real.cos_zero,
    sub_self, neg_zero, Real.exp_zero] at h
  exact_mod_cast h

/-- For `0 < b ≤ 1` and `|n| ≥ m + 1` the weight divided by `b` is at most `e bᵐ / |n|!`. -/
private lemma abs_besselWeight_div_le {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) {m : ℕ} {n : ℤ}
    (hm : m + 1 ≤ n.natAbs) :
    |besselWeight b n / b| ≤ b ^ m * (Real.exp 1 * ((n.natAbs)! : ℝ)⁻¹) := by
  have hb0 : 0 ≤ b := hb.1.le
  have h1 := abs_besselI_natCast_le n.natAbs b
  have h2 : (|b| / 2) ^ n.natAbs ≤ b ^ (m + 1) := calc
    _ ≤ b ^ n.natAbs := by
        rw [abs_of_pos hb.1]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ _ := pow_le_pow_of_le_one hb0 hb.2 hm
  have h3 : Real.exp ((b / 2) ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith [hb.2])
  have h4 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [besselWeight_def, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hb.1,
    div_le_iff₀ hb.1]
  calc _ ≤ 1 * (b ^ (m + 1) / (n.natAbs)! * Real.exp 1) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by
        rw [pow_succ]
        ring

/-- The weights of `1` and `-1` divided by `b` tend to one half for `b → 0`. -/
private lemma tendsto_besselWeight_div_of_natAbs_eq_one {n : ℤ} (hn : n.natAbs = 1) :
    Tendsto (fun b : ℝ => besselWeight b n / b) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hexp : Tendsto (fun b : ℝ => Real.exp (-b) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : Continuous fun b : ℝ => Real.exp (-b) / 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := hexp.mul (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero 1)
  have hΓ : (Real.Gamma (1 + 1))⁻¹ = 1 := by
    rw [one_add_one_eq_two, Real.Gamma_two, inv_one]
  rw [hΓ, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  rw [besselWeight_def, hn, Real.rpow_neg_one, Nat.cast_one]
  field_simp

/-- The weights of the integers `n` with `|n| ≥ 2` divided by `b` tend to zero for `b → 0`. -/
private lemma tendsto_besselWeight_div_of_two_le {n : ℤ} (hn : 2 ≤ n.natAbs) :
    Tendsto (fun b : ℝ => besselWeight b n / b) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun b => b ^ 1 * (Real.exp 1 * ((n.natAbs)! : ℝ)⁻¹)) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with b hb using abs_besselWeight_div_le hb hn
  · have hc : Continuous fun b : ℝ => b ^ 1 * (Real.exp 1 * ((n.natAbs)! : ℝ)⁻¹) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For small `b` the weights divided by `b` are concentrated on the integers `1` and `-1`, apart
from the integer zero. -/
lemma tendsto_tsum_besselWeight_div {c : ℤ → ℂ} {C : ℝ} (hC : ∀ n, ‖c n‖ ≤ C) (h0 : c 0 = 0) :
    Tendsto (fun b : ℝ => ∑' n, (besselWeight b n / b : ℝ) * c n) (𝓝[>] 0)
      (𝓝 ((c 1 + c (-1)) / 2)) := by
  have hlim (n : ℤ) : Tendsto (fun b : ℝ => ((besselWeight b n / b : ℝ) : ℂ) * c n) (𝓝[>] 0)
      (𝓝 (if n = 1 ∨ n = -1 then c n / 2 else 0)) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [h0]
    split_ifs with hn
    · have h := ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_besselWeight_div_of_natAbs_eq_one (n := n) (by omega))).mul_const (c n)
      refine (h.congr fun b => rfl).trans (le_of_eq ?_)
      congr 1
      push_cast
      ring
    · have h := ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_besselWeight_div_of_two_le (n := n) (by omega))).mul_const (c n)
      simpa using h
  have hsum := tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℤ => Real.exp 1 * ((n.natAbs)! : ℝ)⁻¹ * C)
    ((summable_inv_factorial_natAbs.mul_left _).mul_right _) hlim (by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with b hb n
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [h0, mul_zero, norm_zero]
        positivity
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h := abs_besselWeight_div_le hb (m := 0) (Int.natAbs_pos.mpr hn0)
        rw [pow_zero, one_mul] at h
        exact mul_le_mul h (hC n) (norm_nonneg _) (by positivity))
  have hval : ∑' n : ℤ, (if n = 1 ∨ n = -1 then c n / 2 else 0) = (c 1 + c (-1)) / 2 := by
    rw [tsum_eq_sum (s := {1, -1}) fun n hn => ite_eq_right (by simpa using hn),
      Finset.sum_pair (by norm_num)]
    simp only [Int.reduceNeg, reduceCtorEq, or_false, ↓reduceIte, or_true]
    ring
  rwa [hval] at hsum
