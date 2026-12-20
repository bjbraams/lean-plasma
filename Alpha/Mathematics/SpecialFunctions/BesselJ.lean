/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
/-!

# The Bessel functions `J₀` and `J₁` of a real variable

Real Bessel functions of order zero and one and their derivatives.

## i. Overview

Mathlib defines the Bessel function `Complex.besselJ a x` of complex order and argument. This file
introduces the real functions `J₀` and `J₁` of a real variable and their derivatives.

## ii. Key results

- `Real.besselJZero`, `Real.besselJOne` : The functions `J₀` and `J₁`.
- `Real.hasDerivAt_besselJZero` : The derivative of `J₀` is `-J₁`.
- `Real.hasDerivAt_mul_besselJOne` : The derivative of `x J₁(x)` is `x J₀(x)`.

## iii. Table of contents

- A. The functions and their derivatives
- B. Even functions as functions of the square

## iv. References

* None.
-/

public section

namespace Real

open Complex

/-!

## A. The functions and their derivatives

-/

/-- The Bessel function `J₀` of a real variable. -/
noncomputable def besselJZero (x : ℝ) : ℝ := (besselJ 0 x).re

/-- The Bessel function `J₁` of a real variable. -/
noncomputable def besselJOne (x : ℝ) : ℝ := (besselJ 1 x).re

/-- The Bessel function `J₀` as a value of the regularized hypergeometric function at `-(x / 2)²`.
-/
private lemma besselJZero_eq (x : ℝ) :
    besselJZero x = (regularizedHGFun 0 {((1 : ℝ) : ℂ)} ((-(x / 2) ^ 2 : ℝ) : ℂ)).re := by
  rw [besselJZero, besselJ_def]
  simp

/-- The complex value of `J₀` in terms of a hypergeometric function. -/
lemma ofReal_besselJZero (x : ℝ) :
    (besselJZero x : ℂ) = regularizedHGFun 0 {1} ((-(x / 2) ^ 2 : ℝ) : ℂ) := by
  have h := regularizedHGFun_zero_singleton_ofReal_im 1 (-(x / 2) ^ 2)
  rw [besselJZero_eq]
  rw [ofReal_one] at h ⊢
  apply Complex.ext
  · simp only [ofReal_re]
  · rw [h, ofReal_im]

/-- The Bessel function `J₁` as `x / 2` times a value of the regularized hypergeometric function at
`-(x / 2)²`. -/
private lemma besselJOne_eq (x : ℝ) :
    besselJOne x = x / 2 * (regularizedHGFun 0 {((2 : ℝ) : ℂ)} ((-(x / 2) ^ 2 : ℝ) : ℂ)).re := by
  have h : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [besselJOne, besselJ_def]
  simp only [cpow_one, one_add_one_eq_two]
  rw [h, re_ofReal_mul]
  push_cast
  rfl

/-- The value `J₀(0) = 1`. -/
@[simp]
lemma besselJZero_zero : besselJZero 0 = 1 := by
  simp [besselJZero, besselJ_zero]

/-- The value `J₁(0) = 0`. -/
@[simp]
lemma besselJOne_zero : besselJOne 0 = 0 := by
  simp [besselJOne, besselJ_zero]

/-- The derivative of `-(x / 2)²` is `-x / 2`. -/
private lemma hasDerivAt_arg (x : ℝ) : HasDerivAt (fun x : ℝ => -(x / 2) ^ 2) (-(x / 2)) x := by
  refine (((hasDerivAt_id x).div_const 2).fun_pow 2).fun_neg.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The derivative of `J₀` is `-J₁`. -/
lemma hasDerivAt_besselJZero (x : ℝ) : HasDerivAt besselJZero (-besselJOne x) x := by
  have h := (hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 (-(x / 2) ^ 2)).comp x
    (hasDerivAt_arg x)
  rw [funext besselJZero_eq]
  refine h.congr_deriv ?_
  have h2 : ((1 : ℝ) : ℂ) + 1 = ((2 : ℝ) : ℂ) := by push_cast; norm_num
  rw [besselJOne_eq, h2]
  ring

/-- The derivative of `x J₁(x)` is `x J₀(x)`. -/
lemma hasDerivAt_mul_besselJOne (x : ℝ) :
    HasDerivAt (fun x => x * besselJOne x) (x * besselJZero x) x := by
  have h := (hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 2 (-(x / 2) ^ 2)).comp x
    (hasDerivAt_arg x)
  have hf : (fun x => x * besselJOne x) = fun x =>
      x ^ 2 / 2 * (regularizedHGFun 0 {((2 : ℝ) : ℂ)} ((-(x / 2) ^ 2 : ℝ) : ℂ)).re := by
    funext x
    rw [besselJOne_eq]
    ring
  rw [hf]
  refine (((hasDerivAt_pow 2 x).div_const 2).fun_mul h).congr_deriv ?_
  have h1 := congrArg re (regularizedHGFun_zero_singleton_eq_mul_add_mul 1
    ((-(x / 2) ^ 2 : ℝ) : ℂ))
  have h2 : (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) := by push_cast; norm_num
  have h3 : (1 : ℂ) + 2 = ((2 : ℝ) : ℂ) + 1 := by push_cast; norm_num
  rw [h2, h3, one_mul, add_re, re_ofReal_mul] at h1
  rw [besselJZero_eq, ofReal_one, h1]
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-!

## B. Even functions as functions of the square

-/

/-- The function of `s` whose value at `s = x²` is `J₀(x)`. It is differentiable on the real
line. -/
noncomputable def besselJZeroSq (s : ℝ) : ℝ :=
  (regularizedHGFun 0 {((1 : ℝ) : ℂ)} ((-(s / 4) : ℝ) : ℂ)).re

/-- The function of `s` whose value at `s = x²` is `J₁(x) / x`. It is differentiable on the real
line. -/
noncomputable def besselJOneSq (s : ℝ) : ℝ :=
  (regularizedHGFun 0 {((2 : ℝ) : ℂ)} ((-(s / 4) : ℝ) : ℂ)).re / 2

/-- The function `besselJZeroSq` at `x²` is `J₀(x)`. -/
lemma besselJZeroSq_sq (x : ℝ) : besselJZeroSq (x ^ 2) = besselJZero x := by
  rw [besselJZeroSq, besselJZero_eq, show x ^ 2 / 4 = (x / 2) ^ 2 by ring]

/-- The function `besselJOneSq` at `x²`, multiplied by `x`, is `J₁(x)`. -/
lemma mul_besselJOneSq_sq (x : ℝ) : x * besselJOneSq (x ^ 2) = besselJOne x := by
  rw [besselJOneSq, besselJOne_eq, show x ^ 2 / 4 = (x / 2) ^ 2 by ring]
  ring

/-- The derivative of `-s / 4` is `-1 / 4`. -/
private lemma hasDerivAt_neg_div_four (s : ℝ) :
    HasDerivAt (fun s : ℝ => -(s / 4)) (-(1 / 4)) s := ((hasDerivAt_id s).div_const 4).fun_neg

/-- The derivative of `J₀` as a function of the square of its argument. -/
lemma hasDerivAt_besselJZeroSq (s : ℝ) :
    HasDerivAt besselJZeroSq (-(besselJOneSq s / 2)) s := by
  have h := (hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 (-(s / 4))).comp s
    (hasDerivAt_neg_div_four s)
  refine h.congr_deriv ?_
  have h2 : ((1 : ℝ) : ℂ) + 1 = ((2 : ℝ) : ℂ) := by push_cast; norm_num
  rw [besselJOneSq, h2]
  ring

/-- The derivative of `s J₁(√s) / √s` with respect to `s` is `J₀(√s) / 2`. -/
lemma hasDerivAt_mul_besselJOneSq (s : ℝ) :
    ∃ k' : ℝ, HasDerivAt besselJOneSq k' s ∧
      besselJOneSq s + s * k' = besselJZeroSq s / 2 := by
  have h := ((hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 2 (-(s / 4))).comp s
    (hasDerivAt_neg_div_four s)).div_const 2
  refine ⟨_, h, ?_⟩
  have h1 := congrArg re (regularizedHGFun_zero_singleton_eq_mul_add_mul 1
    ((-(s / 4) : ℝ) : ℂ))
  have h2 : (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) := by push_cast; norm_num
  have h3 : (1 : ℂ) + 2 = ((2 : ℝ) : ℂ) + 1 := by push_cast; norm_num
  rw [h2, h3, one_mul, add_re, re_ofReal_mul] at h1
  rw [besselJOneSq, besselJZeroSq, ofReal_one, h1]
  ring

end Real
