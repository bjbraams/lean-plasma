/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.Polynomial.Pochhammer
/-!

# Associated Laguerre polynomials with a real parameter

The orthogonality and the norm of the associated Laguerre polynomials.

## i. Overview

For a real number `α > -1` the Sonine polynomial, or associated Laguerre polynomial, of degree `n`
is `∑ (-1)^i Γ(n + α + 1) / (Γ(α + i + 1) (n - i)! i!) x^i`. These polynomials are orthogonal on the
half-line with the weight `x^α exp(-x)`. The proof expresses the integral of the product with a
power `x^k` as a finite difference of order `n` of a polynomial of degree `k`.

## ii. Key results

- `soninePolynomial` : The polynomials.
- `integral_rpow_mul_soninePolynomial_of_lt` : The polynomial of degree `n` is orthogonal to lower
  powers.
- `integral_soninePolynomial_mul_of_ne` : Polynomials of different degrees are orthogonal.
- `integral_soninePolynomial_sq` : The normalization.

## iii. Table of contents

- A. The polynomials and their orthogonality

## iv. References

* None.
-/

@[expose] public section

open Polynomial MeasureTheory Finset
open Set (EqOn)
open scoped Nat fwdDiff

/-!

## A. The polynomials and their orthogonality

-/

variable {α : ℝ} {n m k : ℕ}

/-- The coefficient of `x ^ i` in the Sonine polynomial of degree `n`. -/
noncomputable def sonineCoeff (α : ℝ) (n i : ℕ) : ℝ :=
  (-1) ^ i * Real.Gamma (n + α + 1) / (Real.Gamma (α + i + 1) * (n - i)! * i !)

/-- The Sonine polynomial, or associated Laguerre polynomial, of degree `n` with parameter `α`. -/
noncomputable def soninePolynomial (α : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n + 1), monomial i (sonineCoeff α n i)

/-- The value of a Sonine polynomial. -/
lemma eval_soninePolynomial (α : ℝ) (n : ℕ) (x : ℝ) :
    (soninePolynomial α n).eval x = ∑ i ∈ range (n + 1), sonineCoeff α n i * x ^ i := by
  simp [soninePolynomial, Polynomial.eval_finsetSum]

/-- The Sonine polynomial of degree zero is one. -/
lemma soninePolynomial_zero (hα : -1 < α) : soninePolynomial α 0 = 1 := by
  have h : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp [soninePolynomial, sonineCoeff, h]

/-- The Sonine polynomial of degree one is `α + 1 - x`. -/
lemma eval_soninePolynomial_one (hα : -1 < α) (x : ℝ) :
    (soninePolynomial α 1).eval x = α + 1 - x := by
  have h : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1 : Real.Gamma (α + 1 + 1) = (α + 1) * Real.Gamma (α + 1) :=
    Real.Gamma_add_one (by linarith)
  have h2 : Real.Gamma (1 + α + 1) = (α + 1) * Real.Gamma (α + 1) := by
    rw [← h1]
    congr 1
    ring
  have h3 : α + 1 ≠ 0 := by linarith
  simp [eval_soninePolynomial, sonineCoeff, sum_range_succ, h1, h2]
  field_simp
  ring

/-- The Gamma function at an argument that is shifted by a natural number. -/
private lemma gamma_add_nat {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, ascPochhammer_succ_eval]
    ring

/-- The product of the weight and a power is integrable, and its integral is a Gamma function. -/
private lemma integral_weight (hα : -1 < α) (j : ℕ) :
    IntegrableOn (fun x => x ^ α * Real.exp (-x) * x ^ j) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-x) * x ^ j = Real.Gamma (α + j + 1) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpos : 0 < α + j + 1 := by linarith
  have heq : EqOn (fun x : ℝ => Real.exp (-x) * x ^ (α + j + 1 - 1))
      (fun x => x ^ α * Real.exp (-x) * x ^ j) (Set.Ioi 0) := fun x hx => by
    have hx0 : (0 : ℝ) < x := hx
    simp only
    rw [add_sub_cancel_right, Real.rpow_add hx0, Real.rpow_natCast]
    ring
  exact ⟨(Real.GammaIntegral_convergent hpos).congr_fun heq measurableSet_Ioi, by
    rw [Real.Gamma_eq_integral hpos, setIntegral_congr_fun measurableSet_Ioi heq]⟩

/-- The integral of the product of a Sonine polynomial and a power is a finite difference. -/
private lemma integral_eq_fwdDiff (hα : -1 < α) (n k : ℕ) :
    IntegrableOn (fun x => x ^ α * Real.exp (-x) * (x ^ k * (soninePolynomial α n).eval x))
        (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-x) * (x ^ k * (soninePolynomial α n).eval x) =
        (-1) ^ n * (Real.Gamma (n + α + 1) / n !) *
          Δ_[1]^[n] ((ascPochhammer ℝ k).comp (X + C (α + 1))).eval 0 := by
  have hfun : (fun x : ℝ => x ^ α * Real.exp (-x) * (x ^ k * (soninePolynomial α n).eval x)) =
      fun x => ∑ i ∈ range (n + 1), sonineCoeff α n i * (x ^ α * Real.exp (-x) * x ^ (k + i)) := by
    funext x
    rw [eval_soninePolynomial, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun i _ => ((integral_weight hα (k + i)).1.const_mul _), ?_⟩
  rw [integral_finsetSum _ fun i _ => ((integral_weight hα (k + i)).1.const_mul _),
    fwdDiff_iter_eq_sum_shift, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hpos : 0 < α + i + 1 := by linarith
  have hG : Real.Gamma (α + i + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [integral_const_mul, (integral_weight hα (k + i)).2]
  have h1 : α + ((k + i : ℕ) : ℝ) + 1 = α + i + 1 + k := by
    push_cast
    ring
  have h2 : ((ascPochhammer ℝ k).comp (X + C (α + 1))).eval (0 + i • (1 : ℝ)) =
      (ascPochhammer ℝ k).eval (α + i + 1) := by
    rw [eval_comp]
    congr 1
    simp only [nsmul_eq_mul, mul_one, zero_add, map_add, map_one, eval_add, eval_X, eval_C,
      eval_one]
    ring
  have h3 : (n.choose i : ℝ) = n ! / (i ! * (n - i)!) := Nat.cast_choose ℝ hin
  have h4 : ((-1 : ℝ)) ^ n * (-1) ^ (n - i) = (-1) ^ i := by
    rw [← pow_add, show n + (n - i) = 2 * (n - i) + i by omega, pow_add, pow_mul]
    simp
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [h1, gamma_add_nat hpos, h2, zsmul_eq_mul, sonineCoeff, ← h4]
  push_cast
  rw [h3]
  field_simp

/-- The Sonine polynomial of degree `n` is orthogonal to the powers with exponents less than `n`. -/
lemma integral_rpow_mul_soninePolynomial_of_lt (hα : -1 < α) (h : k < n) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-x) * (x ^ k * (soninePolynomial α n).eval x) =
      0 := by
  rw [(integral_eq_fwdDiff hα n k).2, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt]
  · simp
  · rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
    exact h

/-- The integral of the product of the Sonine polynomial of degree `n` and the power `x ^ n`. -/
lemma integral_rpow_mul_soninePolynomial_self (hα : -1 < α) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-x) * (x ^ n * (soninePolynomial α n).eval x) =
      (-1) ^ n * Real.Gamma (n + α + 1) := by
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  set P := (ascPochhammer ℝ n).comp (X + C (α + 1)) with hP
  have hdeg : P.natDegree = n := by
    rw [hP, natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
  have hlead : P.leadingCoeff = 1 := by
    rw [hP, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      (monic_ascPochhammer ℝ n).leadingCoeff, leadingCoeff_X_add_C, one_pow, one_mul]
  have h := P.fwdDiff_iter_degree_eq_factorial
  rw [hdeg, hlead] at h
  rw [(integral_eq_fwdDiff hα n n).2, ← hP, h]
  simp only [Pi.smul_apply, Pi.natCast_apply, smul_eq_mul, one_mul]
  field_simp

/-- The integral of the product of two Sonine polynomials as a sum over the powers in the second
one. -/
private lemma integral_mul_eq_sum (hα : -1 < α) (n m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-x) *
        ((soninePolynomial α n).eval x * (soninePolynomial α m).eval x) =
      ∑ k ∈ range (m + 1), sonineCoeff α m k * ∫ x in Set.Ioi (0 : ℝ),
        x ^ α * Real.exp (-x) * (x ^ k * (soninePolynomial α n).eval x) := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => ((integral_eq_fwdDiff hα n k).1.const_mul _)]
  congr 1
  funext x
  rw [eval_soninePolynomial α m, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- Sonine polynomials of different degrees are orthogonal with the weight `x ^ α exp(-x)`. -/
lemma integral_soninePolynomial_mul_of_ne (hα : -1 < α) (h : n ≠ m) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-x) *
      ((soninePolynomial α n).eval x * (soninePolynomial α m).eval x) = 0 := by
  wlog hnm : m < n generalizing n m
  · simp only [mul_comm ((soninePolynomial α n).eval _)]
    exact this h.symm (lt_of_le_of_ne (not_lt.mp hnm) h)
  rw [integral_mul_eq_sum hα]
  refine sum_eq_zero fun k hk => ?_
  rw [integral_rpow_mul_soninePolynomial_of_lt hα (by have := mem_range.mp hk; omega), mul_zero]

/-- The normalization of the Sonine polynomials. -/
lemma integral_soninePolynomial_sq (hα : -1 < α) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-x) * (soninePolynomial α n).eval x ^ 2 =
      Real.Gamma (n + α + 1) / n ! := by
  simp_rw [pow_two]
  rw [integral_mul_eq_sum hα, sum_range_succ, sum_eq_zero, zero_add,
    integral_rpow_mul_soninePolynomial_self hα, sonineCoeff]
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hG : Real.Gamma (α + n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h1 : ((-1 : ℝ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [add_comm (n : ℝ) α, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    field_simp
    linear_combination h1
  · intro k hk
    rw [integral_rpow_mul_soninePolynomial_of_lt hα (mem_range.mp hk), mul_zero]
